-- Prove2me | solution 1 for InfoPotentialQIC.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:00:29.99021+00:00
-- url     : https://prove2.me/submissions/33cbc0e9-a901-4c79-aad5-3f3d22b61c7e

import Mathlib
import Definitions.hex_3f.hex_8e.Def_InfoPotentialQIC_Reduced

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC.AuxA5

open InfoPotentialQIC

theorem det_bool (M : Matrix Bool Bool ℂ) :
    M.det = M false false * M true true - M false true * M true false := by
  rw [← Matrix.det_reindex_self finTwoEquiv.symm M, Matrix.det_fin_two]
  simp [finTwoEquiv]

/-- Closed form of `d_ω(z)`. -/
theorem dOmega_eq (ω : ℂ) (z : ℝ) (hh : 1 - (1 - Complex.normSq ω) * z ^ 2 ≠ 0) :
    dOmega ω z = (aOf z) ^ 2 * ((aOf z) ^ 2 + Complex.normSq ω * z ^ 2 - 2 * aOf z * z * ω.re) /
      (1 - (1 - Complex.normSq ω) * z ^ 2) ^ 2 := by
  unfold dOmega
  rw [det_bool]
  simp only [ptraceL, Fintype.sum_bool, rhoTilde]
  simp only [ne_eq, not_true_eq_false, if_false, if_true, Bool.true_eq_false, Bool.false_eq_true]
  generalize hH : (1 - (1 - Complex.normSq ω) * z ^ 2) = H at hh ⊢
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, pow_two,
    Complex.normSq_apply]
  field_simp
  ring

theorem phiU_hasDerivAt (u : ℝ) (hu : 0 < u) :
    HasDerivAt (phiU u) ((u + 1) * (u + 2) / u * (1 + u) / (1 + u + u ^ 2 * (1 / 9)) ^ 2)
      (1 / 9) := by
  have h1 : HasDerivAt (fun d : ℝ => (u + 1) * (u + 2) / u * d) ((u + 1) * (u + 2) / u)
      (1 / 9) := by
    simpa using (hasDerivAt_id (1 / 9 : ℝ)).const_mul ((u + 1) * (u + 2) / u)
  have h2 : HasDerivAt (fun d : ℝ => 1 + u + u ^ 2 * d) (u ^ 2) (1 / 9) := by
    simpa using ((hasDerivAt_id (1 / 9 : ℝ)).const_mul (u ^ 2)).const_add (1 + u)
  have hne : (1 + u + u ^ 2 * (1 / 9)) ≠ 0 := by positivity
  have h3 : HasDerivAt (fun d : ℝ => (u + 1) * (u + 2) / u * d / (1 + u + u ^ 2 * d))
      ((((u + 1) * (u + 2) / u) * (1 + u + u ^ 2 * (1 / 9)) -
        (u + 1) * (u + 2) / u * (1 / 9) * u ^ 2) / (1 + u + u ^ 2 * (1 / 9)) ^ 2) (1 / 9) :=
    h1.div h2 hne
  have hfun : phiU u = fun d : ℝ => (u + 1) * (u + 2) / u * d / (1 + u + u ^ 2 * d) := by
    funext d; rfl
  rw [hfun]
  refine h3.congr_deriv ?_
  field_simp
  ring

theorem kappaU_eq (u : ℝ) (hu : 0 < u) :
    kappaU u = 2 / (3 * Real.sqrt 3) *
      ((u + 1) ^ 2 * (u + 2) / (u * (1 + u + u ^ 2 / 9) ^ 2)) := by
  unfold kappaU
  rw [(phiU_hasDerivAt u hu).deriv]
  field_simp
  ring

theorem part_ii (u : ℝ) (hu : 0 < u) :
    kappaU u = 2 * (u + 1) ^ 2 * (u + 2) / (3 * Real.sqrt 3 * u * (1 + u + u ^ 2 / 9) ^ 2) := by
  rw [kappaU_eq u hu]
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_mul_div_comm]
  congr 1 <;> ring

theorem part_iii (u : ℝ) (hu1 : 1 ≤ u) (hu2 : u ≤ 2) : 1 / 2 ≤ kappaU u := by
  have hu : 0 < u := by linarith
  rw [part_ii u hu]
  have h3 : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hQ : 0 < (1 + u + u ^ 2 / 9) ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity)]
  have hP : 21 / 8 * u * (1 + u + u ^ 2 / 9) ^ 2 ≤ 2 * (u + 1) ^ 2 * (u + 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hu2), sq_nonneg u,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hu2)) hu.le]
  have hm : 3 * Real.sqrt 3 * u * (1 + u + u ^ 2 / 9) ^ 2 ≤
      3 * (7 / 4) * u * (1 + u + u ^ 2 / 9) ^ 2 := by
    have : 0 ≤ u * (1 + u + u ^ 2 / 9) ^ 2 := by positivity
    nlinarith
  nlinarith

theorem T1_bound (z t H a : ℝ) (hz0 : 0 ≤ z) (hz2 : z ^ 2 ≤ 1 / 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hH1 : H ≤ 1) (hHlow : 1 - z ^ 2 ≤ H) (ha0 : 0 ≤ a) (ha2 : a ^ 2 = (1 - z ^ 2) / 3) :
    |(a ^ 4 + a ^ 2 * t * z ^ 2) / H ^ 2 - 1 / 9| ≤ 4 / 9 * z ^ 2 := by
  have hHpos : 0 < H := by linarith
  have hH2pos : 0 < H ^ 2 := by positivity
  have hH2 : H ^ 2 ≤ 1 := pow_le_one₀ hHpos.le hH1
  have ha4 : a ^ 4 = ((1 - z ^ 2) / 3) ^ 2 := by rw [← ha2]; ring
  rw [abs_le]
  constructor
  · have h0 : 0 ≤ a ^ 4 + a ^ 2 * t * z ^ 2 := by positivity
    have h1 : a ^ 4 + a ^ 2 * t * z ^ 2 ≤ (a ^ 4 + a ^ 2 * t * z ^ 2) / H ^ 2 := by
      rw [le_div_iff₀ hH2pos]
      exact mul_le_of_le_one_right h0 hH2
    have h2 : 1 / 9 - 2 / 9 * z ^ 2 ≤ a ^ 4 + a ^ 2 * t * z ^ 2 := by
      have h3 : 0 ≤ a ^ 2 * t * z ^ 2 := by positivity
      have h4 : 0 ≤ z ^ 4 := by positivity
      rw [ha4]
      nlinarith
    linarith
  · have h1 : (a ^ 4 + a ^ 2 * t * z ^ 2) / H ^ 2 ≤ 1 / 9 + 4 / 9 * z ^ 2 := by
      rw [div_le_iff₀ hH2pos]
      have hm : 3 / 4 ≤ 1 - z ^ 2 := by linarith
      have hHm : (1 - z ^ 2) ^ 2 ≤ H ^ 2 := by
        have : 0 ≤ 1 - z ^ 2 := by linarith
        exact pow_le_pow_left₀ this hHlow 2
      rw [ha4, ha2]
      have e1 := mul_le_mul_of_nonneg_left hHm (by positivity : (0 : ℝ) ≤ 1 / 9 + 4 / 9 * z ^ 2)
      have e2 := mul_le_mul_of_nonneg_left ht1
        (by apply mul_nonneg (by linarith) (sq_nonneg z) : (0 : ℝ) ≤ (1 - z ^ 2) / 3 * z ^ 2)
      have e3 : 0 ≤ z ^ 2 * (1 - z ^ 2) * (4 * (1 - z ^ 2) / 9 - 1 / 3) := by
        apply mul_nonneg (mul_nonneg (sq_nonneg z) (by linarith)) (by linarith)
      linear_combination e1 + e2 + e3
    linarith

theorem T2_bound (z s H : ℝ) (hz2 : z ^ 2 ≤ 1 / 4) (hs0 : 0 ≤ s) (hs2 : s ^ 2 = 1 - z ^ 2)
    (hH1 : H ≤ 1) (hHlow : 1 - z ^ 2 ≤ H) : |1 - s ^ 3 / H ^ 2| ≤ 3 * z ^ 2 := by
  have hHpos : 0 < H := by linarith
  have hH2pos : 0 < H ^ 2 := by positivity
  have hH2 : H ^ 2 ≤ 1 := pow_le_one₀ hHpos.le hH1
  have hs1 : s ≤ 1 := (sq_le_one_iff₀ hs0).mp (by rw [hs2]; nlinarith [sq_nonneg z])
  have hs2H : s ^ 2 ≤ H := by rw [hs2]; exact hHlow
  have hs4 : s ^ 4 ≤ H ^ 2 := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [this]
    exact pow_le_pow_left₀ (sq_nonneg s) hs2H 2
  have hss : 1 - z ^ 2 ≤ s := by
    have := mul_nonneg hs0 (sub_nonneg.mpr hs1)
    nlinarith
  rw [abs_le]
  constructor
  · have h1 : s ^ 3 / H ^ 2 ≤ 1 + 3 * z ^ 2 := by
      rw [div_le_iff₀ hH2pos]
      have e1 := mul_le_mul_of_nonneg_left hs4 (by positivity : (0 : ℝ) ≤ 1 + 3 * z ^ 2)
      have e2 : 1 ≤ (1 + 3 * z ^ 2) * s := by
        have f1 := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + 3 * z ^ 2) (sub_nonneg.mpr hss)
        have f2 : 0 ≤ z ^ 2 * (2 - 3 * z ^ 2) := mul_nonneg (sq_nonneg z) (by linarith)
        nlinarith
      have e3 : s ^ 3 ≤ (1 + 3 * z ^ 2) * s ^ 4 := by
        have := mul_le_mul_of_nonneg_left e2 (pow_nonneg hs0 3)
        nlinarith
      linarith
    linarith
  · have h1 : s ^ 3 ≤ s ^ 3 / H ^ 2 := by
      rw [le_div_iff₀ hH2pos]
      exact mul_le_of_le_one_right (pow_nonneg hs0 3) hH2
    have h2 : 1 - 3 * z ^ 2 ≤ s ^ 3 := by
      have e1 : s ^ 4 ≤ s ^ 3 := by
        have := mul_le_mul_of_nonneg_left hs1 (pow_nonneg hs0 3)
        nlinarith
      have e2 : s ^ 4 = (1 - z ^ 2) ^ 2 := by rw [← hs2]; ring
      have e3 : 0 ≤ z ^ 4 := by positivity
      nlinarith [sq_nonneg z]
    linarith

theorem coeff_bounds (u D : ℝ) (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (hD0 : 0 ≤ D) :
    (u + 1) ^ 2 * (u + 2) / (u * (1 + u + u ^ 2 / 9) ^ 2) ≤ 3 ∧
      u * (u + 1) ^ 2 * (u + 2) / ((1 + u + u ^ 2 * D) * (1 + u + u ^ 2 / 9) ^ 2) ≤ 3 := by
  have hu : 0 < u := by linarith
  have e1 : (1 + u) ^ 2 ≤ (1 + u + u ^ 2 / 9) ^ 2 := by
    have : 0 ≤ u ^ 2 / 9 := by positivity
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 3 * u)
    have e3 : (u + 1) ^ 2 * (u + 2) ≤ 3 * u * (1 + u) ^ 2 := by
      have : 0 ≤ (u + 1) ^ 2 := sq_nonneg _
      nlinarith
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have e0 : 1 + u ≤ 1 + u + u ^ 2 * D := by
      have : 0 ≤ u ^ 2 * D := by positivity
      linarith
    have e2 : (1 + u) * (1 + u) ^ 2 ≤ (1 + u + u ^ 2 * D) * (1 + u + u ^ 2 / 9) ^ 2 :=
      mul_le_mul e0 e1 (by positivity) (by positivity)
    have e3 : u * (u + 1) ^ 2 * (u + 2) ≤ 3 * ((1 + u) * (1 + u) ^ 2) := by
      have h0 : 0 ≤ (u + 1) ^ 2 := sq_nonneg _
      have h1 : u * (u + 2) ≤ 3 * (1 + u) := by nlinarith
      have := mul_le_mul_of_nonneg_left h1 h0
      nlinarith
    nlinarith

theorem second_order_identity (u D ℓ z x : ℝ) (hu : 0 < u) (hD0 : 0 ≤ D) :
    phiU u D - phiU u (1 / 9) + ℓ * ((u + 1) ^ 2 * (u + 2) / (u * (1 + u + u ^ 2 / 9) ^ 2)) * z * x =
      (u + 1) ^ 2 * (u + 2) / (u * (1 + u + u ^ 2 / 9) ^ 2) * (D - 1 / 9 + ℓ * z * x) -
        u * (u + 1) ^ 2 * (u + 2) / ((1 + u + u ^ 2 * D) * (1 + u + u ^ 2 / 9) ^ 2) *
          (D - 1 / 9) ^ 2 := by
  have hden1 : 0 < 1 + u + u ^ 2 * D := by positivity
  have hden0 : 0 < 1 + u + u ^ 2 / 9 := by positivity
  have hden0' : (1 + u + u ^ 2 * (1 / 9)) ≠ 0 := by positivity
  unfold phiU
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem core (u z t x a H D r3 : ℝ) (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hxt : x ^ 2 ≤ t) (hx1 : |x| ≤ 1) (ha0 : 0 ≤ a)
    (ha2 : a ^ 2 = (1 - z ^ 2) / 3) (hH : H = 1 - (1 - t) * z ^ 2)
    (hDeq : D = a ^ 2 * (a ^ 2 + t * z ^ 2 - 2 * a * z * x) / H ^ 2)
    (hr3sq : r3 ^ 2 = 3) (hr3pos : 0 < r3) :
    |phiU u D - phiU u (1 / 9) +
        2 / (3 * r3) * ((u + 1) ^ 2 * (u + 2) / (u * (1 + u + u ^ 2 / 9) ^ 2)) * z * x| ≤
      21 * z ^ 2 := by
  have hu : 0 < u := by linarith
  have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith
  have hH1 : H ≤ 1 := by rw [hH]; nlinarith
  have hHlow : 1 - z ^ 2 ≤ H := by rw [hH]; nlinarith
  have hHpos : 0 < H := by linarith
  have hr3lo : 5 / 3 ≤ r3 := by nlinarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 2 / (3 * r3) := ⟨_, rfl⟩
  rw [← hℓ]
  have hℓpos : 0 < ℓ := by rw [hℓ]; positivity
  have hℓle : ℓ ≤ 2 / 5 := by
    rw [hℓ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = r3 * a := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs2 : s ^ 2 = 1 - z ^ 2 := by rw [hs, mul_pow, hr3sq, ha2]; ring
  have h2a3 : 2 * a ^ 3 = ℓ * s ^ 3 := by
    rw [hℓ, hs, mul_pow]
    field_simp
    linear_combination (-a ^ 3) * hr3sq
  have hH2pos : 0 < H ^ 2 := by positivity
  have hT1 := T1_bound z t H a hz0 hz2 ht0 ht1 hH1 hHlow ha0 ha2
  have hT2 := T2_bound z s H hz2 hs0 hs2 hH1 hHlow
  -- (A) the linearization error
  have hA : |D - 1 / 9 + ℓ * z * x| ≤ 11 / 10 * z ^ 2 := by
    have e : ℓ * (1 - s ^ 3 / H ^ 2) = ℓ - 2 * a ^ 3 / H ^ 2 := by
      rw [mul_sub, mul_one, h2a3, mul_div_assoc]
    have hsplit : D - 1 / 9 + ℓ * z * x =
        ((a ^ 4 + a ^ 2 * t * z ^ 2) / H ^ 2 - 1 / 9) + ℓ * (1 - s ^ 3 / H ^ 2) * z * x := by
      rw [e, hDeq]
      field_simp
      ring
    have hT2' : |ℓ * (1 - s ^ 3 / H ^ 2) * z * x| ≤ 3 / 5 * z ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hℓpos, abs_of_nonneg hz0]
      calc ℓ * |1 - s ^ 3 / H ^ 2| * z * |x| ≤ (2 / 5) * (3 * z ^ 2) * (1 / 2) * 1 := by
            gcongr
        _ = 3 / 5 * z ^ 2 := by ring
    rw [hsplit]
    calc _ ≤ |(a ^ 4 + a ^ 2 * t * z ^ 2) / H ^ 2 - 1 / 9| + |ℓ * (1 - s ^ 3 / H ^ 2) * z * x| :=
          abs_add_le _ _
      _ ≤ 4 / 9 * z ^ 2 + 3 / 5 * z ^ 2 := add_le_add hT1 hT2'
      _ ≤ 11 / 10 * z ^ 2 := by nlinarith [sq_nonneg z]
  -- (B) the size of `d - d₀`
  have hB : |D - 1 / 9| ≤ z := by
    have h1 : |ℓ * z * x| ≤ 2 / 5 * z := by
      rw [abs_mul, abs_mul, abs_of_pos hℓpos, abs_of_nonneg hz0]
      calc ℓ * z * |x| ≤ 2 / 5 * z * 1 := by gcongr
        _ = 2 / 5 * z := by ring
    have h2 : D - 1 / 9 = (D - 1 / 9 + ℓ * z * x) - ℓ * z * x := by ring
    rw [h2]
    calc _ ≤ |D - 1 / 9 + ℓ * z * x| + |ℓ * z * x| := abs_sub _ _
      _ ≤ 11 / 10 * z ^ 2 + 2 / 5 * z := add_le_add hA h1
      _ ≤ z := by nlinarith
  have hD0 : 0 ≤ D := by
    rw [hDeq]
    apply div_nonneg _ (sq_nonneg _)
    apply mul_nonneg (sq_nonneg a)
    have h1 : 0 ≤ (a - z * x) ^ 2 := sq_nonneg _
    have h2 : z ^ 2 * x ^ 2 ≤ z ^ 2 * t := mul_le_mul_of_nonneg_left hxt (sq_nonneg z)
    nlinarith
  -- (C) the exact second-order identity and (D) the coefficient bounds
  rw [second_order_identity u D ℓ z x hu hD0]
  obtain ⟨hΦ1b, hRb⟩ := coeff_bounds u D hu1 hu2 hD0
  have hΦ10 : 0 ≤ (u + 1) ^ 2 * (u + 2) / (u * (1 + u + u ^ 2 / 9) ^ 2) := by positivity
  have hR0 : 0 ≤ u * (u + 1) ^ 2 * (u + 2) / ((1 + u + u ^ 2 * D) * (1 + u + u ^ 2 / 9) ^ 2) := by
    positivity
  have hY : (D - 1 / 9) ^ 2 ≤ z ^ 2 := by
    have := abs_le.mp hB
    exact sq_le_sq' this.1 this.2
  set Φ1 := (u + 1) ^ 2 * (u + 2) / (u * (1 + u + u ^ 2 / 9) ^ 2) with hΦ1
  set R := u * (u + 1) ^ 2 * (u + 2) / ((1 + u + u ^ 2 * D) * (1 + u + u ^ 2 / 9) ^ 2) with hR
  calc |Φ1 * (D - 1 / 9 + ℓ * z * x) - R * (D - 1 / 9) ^ 2|
      ≤ |Φ1 * (D - 1 / 9 + ℓ * z * x)| + |R * (D - 1 / 9) ^ 2| := abs_sub _ _
    _ = Φ1 * |D - 1 / 9 + ℓ * z * x| + R * (D - 1 / 9) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hΦ10, abs_mul, abs_of_nonneg hR0,
          abs_of_nonneg (sq_nonneg (D - 1 / 9))]
    _ ≤ 3 * (11 / 10 * z ^ 2) + 3 * z ^ 2 := by
        gcongr
    _ ≤ 21 * z ^ 2 := by nlinarith [sq_nonneg z]


theorem part_i (u z : ℝ) (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) (ω : ℂ)
    (hω : ‖ω‖ ≤ 1) :
    |phiU u (dOmega ω z) - phiU u (1 / 9) + kappaU u * z * ω.re| ≤ 21 * z ^ 2 := by
  have hu : 0 < u := by linarith
  have ht0 : 0 ≤ Complex.normSq ω := Complex.normSq_nonneg ω
  have ht1 : Complex.normSq ω ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ω]
  have hxt : ω.re ^ 2 ≤ Complex.normSq ω := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg ω.im]
  have hx1 : |ω.re| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [hxt, ht1]
  have ha0 : 0 ≤ aOf z := Real.sqrt_nonneg _
  have ha2 : (aOf z) ^ 2 = (1 - z ^ 2) / 3 := Real.sq_sqrt (by nlinarith)
  have hHpos : 0 < 1 - (1 - Complex.normSq ω) * z ^ 2 := by nlinarith
  rw [dOmega_eq ω z hHpos.ne', kappaU_eq u hu]
  exact core u z (Complex.normSq ω) ω.re (aOf z) (1 - (1 - Complex.normSq ω) * z ^ 2) _
    (Real.sqrt 3) hu1 hu2 hz0 hz1 ht0 ht1 hxt hx1 ha0 ha2 rfl rfl
    (Real.sq_sqrt (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))

end InfoPotentialQIC.AuxA5

open InfoPotentialQIC InfoPotentialQIC.AuxA5 in
theorem solution :
    (∀ u ∈ Set.Icc (1 : ℝ) 2, ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ ω : ℂ, ‖ω‖ ≤ 1 →
      |phiU u (dOmega ω z) - phiU u (1 / 9) + kappaU u * z * ω.re| ≤ 21 * z ^ 2) ∧
    (∀ u ∈ Set.Icc (1 : ℝ) 2,
      kappaU u = 2 * (u + 1) ^ 2 * (u + 2) / (3 * Real.sqrt 3 * u * (1 + u + u ^ 2 / 9) ^ 2)) ∧
    (∀ u ∈ Set.Icc (1 : ℝ) 2, 1 / 2 ≤ kappaU u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu z hz ω hω
    exact part_i u z hu.1 hu.2 hz.1 hz.2 ω hω
  · intro u hu
    exact part_ii u (by linarith [hu.1])
  · intro u hu
    exact part_iii u hu.1 hu.2
