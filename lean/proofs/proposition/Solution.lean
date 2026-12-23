import Target

theorem ringPhase_add_pi_of_odd (d : ℤ) (hd : Odd d) (φ : ℝ) :
    Complex.exp (((-((d : ℝ) * (φ + Real.pi)) : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (((-((d : ℝ) * φ) : ℝ) : ℂ) * Complex.I) := by
  have harg :
      (((-((d : ℝ) * (φ + Real.pi)) : ℝ) : ℂ) * Complex.I) =
      (((-((d : ℝ) * φ) : ℝ) : ℂ) * Complex.I) +
        ((-d : ℤ) : ℂ) * (↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have ho : Odd (-d) := hd.neg
  rw [ho.neg_one_zpow]
  ring

theorem ringSinc_zero_of_even_difference {m n : ℤ} (h : Even (m - n))
    (hmn : m ≠ n) (hs : m + n ≠ 0) :
    Real.sinc (Real.pi / 2 * ((m^2 - n^2 : ℤ) : ℝ)) = 0 := by
  obtain ⟨k,hk⟩ := h
  let j := k * (m+n)
  have hsq : m^2-n^2 = 2*j := by
    unfold j
    calc
      m^2 - n^2 = (m-n)*(m+n) := by ring
      _ = 2 * (k*(m+n)) := by rw [hk]; ring
  have hj : j ≠ 0 := by
    apply mul_ne_zero _ hs
    intro hz
    apply hmn
    omega
  have har : Real.pi / 2 * ((m^2-n^2 : ℤ) : ℝ) = (j : ℝ) * Real.pi := by
    rw [hsq]
    push_cast
    ring
  rw [har, Real.sinc_of_ne_zero (mul_ne_zero (by exact_mod_cast hj) Real.pi_ne_zero),
    Real.sin_int_mul_pi, zero_div]

noncomputable def ringSummand (c : ℤ → ℂ) (φ : ℝ) (m n : ℤ) : ℝ :=
  ((m + n : ℤ) : ℝ) * Real.sinc (Real.pi / 2 * ((m^2-n^2 : ℤ) : ℝ)) *
    (starRingEnd ℂ (c m) * c n *
      Complex.exp (((-(((m-n : ℤ) : ℝ)*φ) : ℝ) : ℂ) * Complex.I)).re

theorem ringSummand_antipodal (c : ℤ → ℂ) (φ : ℝ) (m n : ℤ) :
    ringSummand c φ m n + ringSummand c (φ+Real.pi) m n =
      if n = m then 4 * (m : ℝ) * Complex.normSq (c m) else 0 := by
  by_cases he : n = m
  · subst n
    simp only [ringSummand, sub_self, Int.cast_zero, mul_zero, neg_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Real.sinc_zero, ite_true]
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    push_cast
    ring
  rw [ite_eq_right he]
  rcases Int.even_or_odd (m - n) with hp | hp
  · by_cases hs : m+n = 0
    · simp [ringSummand, hs]
    unfold ringSummand
    rw [ringSinc_zero_of_even_difference hp (Ne.symm he) hs]
    ring
  · unfold ringSummand
    rw [ringPhase_add_pi_of_odd _ hp, mul_neg, Complex.neg_re]
    ring

theorem wishpool_solution : wishpool_target_prop := by
  intro N c φ
  change Real.pi / 2 / Real.pi * (∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ringSummand c φ m n) +
    Real.pi / 2 / Real.pi * (∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ringSummand c (φ+Real.pi) m n) = _
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, ringSummand_antipodal]
  have hinner (m : ℤ) (hm : m ∈ Finset.Icc (-(N : ℤ)) N) :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        if n = m then 4 * (m : ℝ) * Complex.normSq (c m) else 0) =
        4 * ((m : ℝ) * Complex.normSq (c m)) := by
    rw [Finset.sum_eq_single_of_mem m hm (by intro n _ h; simp [h])]
    simp [mul_assoc]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hpi : Real.pi / 2 / Real.pi = 1 / 2 := by field_simp
  rw [hpi]
  ring
