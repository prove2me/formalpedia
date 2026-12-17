-- Prove2me | solution 1 for LeeYangTensors.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:59:55.714231+00:00
-- url     : https://prove2.me/submissions/0fd982ae-efe6-4eb0-8be3-b115ad8ec955

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic

open ComplexConjugate

open LeeYangTensors

namespace LY2

lemma genPoly_two (ψ : Tensor 2) (z : Fin 2 → ℂ) :
    genPoly ψ z = ψ ![0, 0] + ψ ![1, 0] * z 0 + ψ ![0, 1] * z 1 + ψ ![1, 1] * (z 0 * z 1) := by
  unfold genPoly
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Fin.sum_univ_two, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp
  ring

/-- An affine function `p + z q` has no zero in the open unit disk iff `p ≠ 0` and `|q| ≤ |p|`. -/
lemma affine_iff (p q : ℂ) : (∀ z : ℂ, ‖z‖ < 1 → p + z * q ≠ 0) ↔ (p ≠ 0 ∧ ‖q‖ ≤ ‖p‖) := by
  constructor
  · intro h
    have hp : p ≠ 0 := by
      have := h 0 (by simp)
      simpa using this
    refine ⟨hp, ?_⟩
    by_contra hlt
    push Not at hlt
    have hq : q ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg _))
    apply h (-p / q)
    · rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hq)]
      exact hlt
    · field_simp
      ring
  · rintro ⟨hp, hq⟩ z hz h0
    have h1 : z * q = -p := by linear_combination h0
    have h2 := congrArg norm h1
    rw [norm_mul, norm_neg] at h2
    have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have : ‖z‖ * ‖q‖ < ‖p‖ := by
      calc ‖z‖ * ‖q‖ ≤ ‖z‖ * ‖p‖ := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
        _ < 1 * ‖p‖ := mul_lt_mul_of_pos_right hz hpn
        _ = ‖p‖ := one_mul _
    linarith

lemma normsq_expand (d b c a z : ℂ) :
    ‖d + b * z‖ ^ 2 - ‖c + a * z‖ ^ 2 =
      (‖d‖ ^ 2 - ‖c‖ ^ 2) + 2 * ((conj d * b - conj c * a) * z).re +
        (‖b‖ ^ 2 - ‖a‖ ^ 2) * ‖z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im]
  ring

lemma key_identity (d b c a : ℂ) :
    ‖conj d * b - conj c * a‖ ^ 2 - (‖d‖ ^ 2 - ‖c‖ ^ 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) =
      ‖a * d - b * c‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The quadratic criterion: with `α = |d|²-|c|²`, `β = d̄b - c̄a`, `D = ad - bc`,
nonnegativity of `|d + bz|² - |c + az|²` on the open unit disk is equivalent to `|β| + |D| ≤ α`
(given `d ≠ 0`, `|b| ≤ |d|`). -/
lemma quad_iff (a b c d : ℂ) (hd : d ≠ 0) (hbd : ‖b‖ ≤ ‖d‖) :
    (∀ z : ℂ, ‖z‖ < 1 → ‖c + a * z‖ ≤ ‖d + b * z‖) ↔
      ‖b * conj d - a * conj c‖ + ‖a * d - b * c‖ ≤ ‖d‖ ^ 2 - ‖c‖ ^ 2 := by
  set α : ℝ := ‖d‖ ^ 2 - ‖c‖ ^ 2 with hα
  set γ : ℝ := ‖b‖ ^ 2 - ‖a‖ ^ 2 with hγ
  set β : ℂ := conj d * b - conj c * a with hβ
  set D : ℂ := a * d - b * c with hD
  have hβ' : b * conj d - a * conj c = β := by rw [hβ]; ring
  rw [hβ']
  have hid : ‖β‖ ^ 2 - α * γ = ‖D‖ ^ 2 := key_identity d b c a
  have hexp : ∀ z : ℂ, ‖d + b * z‖ ^ 2 - ‖c + a * z‖ ^ 2 =
      α + 2 * (β * z).re + γ * ‖z‖ ^ 2 := fun z => normsq_expand d b c a z
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  constructor
  · intro h
    -- the one-variable quadratic `q(t) = α - 2|β| t + γ t² ≥ 0` on `[0,1)`
    obtain ⟨u, hu1, hu2⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ β * conj u = (‖β‖ : ℂ) := by
      by_cases hb0 : β = 0
      · exact ⟨1, by simp, by simp [hb0]⟩
      · refine ⟨β / (‖β‖ : ℂ), ?_, ?_⟩
        · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hb0),
            div_self (norm_ne_zero_iff.mpr hb0)]
        · have hn : (‖β‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hb0
          rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
          field_simp
          push_cast
          ring
    have hq : ∀ t : ℝ, 0 ≤ t → t < 1 → 0 ≤ α - 2 * ‖β‖ * t + γ * t ^ 2 := by
      intro t ht0 ht1
      have hzt : ‖-(t : ℂ) * conj u‖ = t := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0,
          Complex.norm_conj, hu1, mul_one]
      have h1 := h (-(t : ℂ) * conj u) (by rw [hzt]; exact ht1)
      have h2 : 0 ≤ ‖d + b * (-(t : ℂ) * conj u)‖ ^ 2 - ‖c + a * (-(t : ℂ) * conj u)‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith
      rw [hexp, hzt] at h2
      have h3 : (β * (-(t : ℂ) * conj u)).re = -(t * ‖β‖) := by
        rw [show β * (-(t : ℂ) * conj u) = -(t : ℂ) * (β * conj u) by ring, hu2]
        simp
      rw [h3] at h2
      linarith
    have hα0 : 0 ≤ α := by
      have := hq 0 le_rfl one_pos
      simpa using this
    rcases lt_or_eq_of_le hα0 with hαpos | hα0'
    · -- `α > 0`
      have hαq : ∀ t : ℝ, 0 ≤ t → t < 1 →
          ‖D‖ ^ 2 * t ^ 2 ≤ (α - ‖β‖ * t) ^ 2 := by
        intro t ht0 ht1
        have h1 := hq t ht0 ht1
        have h2 : α * (α - 2 * ‖β‖ * t + γ * t ^ 2) = (α - ‖β‖ * t) ^ 2 - ‖D‖ ^ 2 * t ^ 2 := by
          rw [← hid]
          ring
        have h3 : 0 ≤ α * (α - 2 * ‖β‖ * t + γ * t ^ 2) := mul_nonneg hαpos.le h1
        linarith
      -- first `|β| ≤ α`
      have hβα : ‖β‖ ≤ α := by
        by_contra hlt
        push Not at hlt
        have hβpos : 0 < ‖β‖ := lt_trans hαpos hlt
        set t0 := α / ‖β‖ with ht0
        have ht00 : 0 < t0 := div_pos hαpos hβpos
        have ht01 : t0 < 1 := by rw [ht0, div_lt_one hβpos]; exact hlt
        have h1 := hαq t0 ht00.le ht01
        have h2 : α - ‖β‖ * t0 = 0 := by rw [ht0]; field_simp; ring
        rw [h2] at h1
        have hD0 : ‖D‖ = 0 := by
          have : ‖D‖ ^ 2 * t0 ^ 2 ≤ 0 := by simpa using h1
          have ht2 : 0 < t0 ^ 2 := by positivity
          have : ‖D‖ ^ 2 ≤ 0 := by nlinarith
          nlinarith [norm_nonneg D]
        have hD0' : a * d = b * c := by
          have := norm_eq_zero.mp hD0
          rw [hD] at this
          linear_combination this
        -- with `D = 0`: `d β = b α`
        have hdβ : d * β = b * (α : ℂ) := by
          have hn : ∀ w : ℂ, ((‖w‖ : ℂ)) ^ 2 = w * conj w := by
            intro w
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast
            ring
          rw [hβ, hα]
          push_cast
          rw [hn d, hn c]
          linear_combination (-conj c) * hD0'
        have h3 := congrArg norm hdβ
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hαpos] at h3
        have : ‖d‖ * ‖β‖ ≤ ‖d‖ * α := by rw [h3]; exact mul_le_mul_of_nonneg_right hbd hαpos.le
        have := le_of_mul_le_mul_left this hdn
        linarith
      by_contra hlt
      push Not at hlt
      have hsum : 0 < ‖β‖ + ‖D‖ := lt_of_le_of_lt hαpos.le hlt
      set t := (1 + α / (‖β‖ + ‖D‖)) / 2 with ht
      have hq1 : α / (‖β‖ + ‖D‖) < 1 := by rw [div_lt_one hsum]; exact hlt
      have hq0 : 0 ≤ α / (‖β‖ + ‖D‖) := div_nonneg hα0 hsum.le
      have ht1 : t < 1 := by rw [ht]; linarith
      have ht0 : 0 ≤ t := by rw [ht]; linarith
      have htgt : α < (‖β‖ + ‖D‖) * t := by
        have : α / (‖β‖ + ‖D‖) < t := by rw [ht]; linarith
        rwa [div_lt_iff₀ hsum, mul_comm] at this
      have hX : 0 ≤ α - ‖β‖ * t := by nlinarith
      have hXY : α - ‖β‖ * t < ‖D‖ * t := by linarith
      have h1 := hαq t ht0 ht1
      have : (α - ‖β‖ * t) ^ 2 < (‖D‖ * t) ^ 2 := pow_lt_pow_left₀ hXY hX two_ne_zero
      nlinarith
    · -- `α = 0`
      have hβ0 : ‖β‖ = 0 := by
        by_contra hne
        have hβpos : 0 < ‖β‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        set t := min (1 / 2) (‖β‖ / (|γ| + 1)) with ht
        have ht0 : 0 < t := lt_min (by norm_num) (div_pos hβpos (by positivity))
        have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have h1 := hq t ht0.le ht1
        rw [← hα0'] at h1
        have h2 : t ≤ ‖β‖ / (|γ| + 1) := min_le_right _ _
        have h3 : t * (|γ| + 1) ≤ ‖β‖ := by rwa [le_div_iff₀ (by positivity)] at h2
        have h4 : γ * t ≤ |γ| * t := mul_le_mul_of_nonneg_right (le_abs_self γ) ht0.le
        nlinarith
      have hD0 : ‖D‖ = 0 := by
        have : ‖D‖ ^ 2 = 0 := by rw [← hid, hβ0, ← hα0']; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      rw [hβ0, hD0, ← hα0']
      norm_num
  · intro h z hz
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hz1 : ‖z‖ ≤ 1 := hz.le
    have hre : -(‖β‖ * ‖z‖) ≤ (β * z).re := by
      have := Complex.abs_re_le_norm (β * z)
      rw [norm_mul] at this
      have := neg_abs_le (β * z).re
      linarith
    have hQ : 0 ≤ α + 2 * (β * z).re + γ * ‖z‖ ^ 2 := by
      rcases lt_or_eq_of_le (show 0 ≤ α from le_trans (by positivity) h) with hαpos | hα0
      · have h2 : α * (α - 2 * ‖β‖ * ‖z‖ + γ * ‖z‖ ^ 2) =
            (α - ‖β‖ * ‖z‖ - ‖D‖ * ‖z‖) * (α - ‖β‖ * ‖z‖ + ‖D‖ * ‖z‖) := by
          have : ‖β‖ ^ 2 - α * γ = ‖D‖ ^ 2 := hid
          nlinarith
        have hf1 : 0 ≤ α - ‖β‖ * ‖z‖ - ‖D‖ * ‖z‖ := by nlinarith [norm_nonneg β, norm_nonneg D]
        have hf2 : 0 ≤ α - ‖β‖ * ‖z‖ + ‖D‖ * ‖z‖ := by nlinarith [norm_nonneg β, norm_nonneg D]
        have h3 : 0 ≤ α * (α - 2 * ‖β‖ * ‖z‖ + γ * ‖z‖ ^ 2) := by
          rw [h2]
          exact mul_nonneg hf1 hf2
        have h4 : 0 ≤ α - 2 * ‖β‖ * ‖z‖ + γ * ‖z‖ ^ 2 := by
          by_contra hneg
          push Not at hneg
          have := mul_neg_of_pos_of_neg hαpos hneg
          linarith
        linarith
      · -- `α = 0`: then `β = 0`, `D = 0` and `γ = 0`
        have hβ0 : ‖β‖ = 0 := by
          have : ‖β‖ + ‖D‖ ≤ 0 := by rw [hα0]; exact h
          linarith [norm_nonneg β, norm_nonneg D]
        have hβ0' : β = 0 := norm_eq_zero.mp hβ0
        have hcd : ‖c‖ = ‖d‖ := by
          have : ‖d‖ ^ 2 = ‖c‖ ^ 2 := by linarith
          nlinarith [norm_nonneg c, norm_nonneg d]
        have hab : ‖b‖ = ‖a‖ := by
          have h1 : conj d * b = conj c * a := by
            have := hβ0'
            rw [hβ] at this
            linear_combination this
          have h2 := congrArg norm h1
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, hcd] at h2
          exact mul_left_cancel₀ hdn.ne' h2
        have hγ0 : γ = 0 := by rw [hγ, hab]; ring
        rw [hγ0, hβ0', ← hα0]
        simp
    have h2 := hexp z
    have h3 : ‖c + a * z‖ ^ 2 ≤ ‖d + b * z‖ ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3

end LY2

open LY2 in
theorem solution (ψ : Tensor 2) :
    IsLY 1 ψ ↔
      (ψ ![0, 0] ≠ 0 ∧ ‖ψ ![1, 0]‖ ≤ ‖ψ ![0, 0]‖ ∧
        ‖ψ ![1, 0] * conj (ψ ![0, 0]) - ψ ![1, 1] * conj (ψ ![0, 1])‖
            + ‖ψ ![1, 1] * ψ ![0, 0] - ψ ![1, 0] * ψ ![0, 1]‖
          ≤ ‖ψ ![0, 0]‖ ^ 2 - ‖ψ ![0, 1]‖ ^ 2) := by
  set d := ψ ![0, 0]
  set b := ψ ![1, 0]
  set c := ψ ![0, 1]
  set a := ψ ![1, 1]
  -- `ψ ∈ LY(1)` as a statement about the bi-affine polynomial
  have hLY : IsLY 1 ψ ↔ ∀ z0 : ℂ, ‖z0‖ < 1 → (d + z0 * b ≠ 0 ∧ ‖c + a * z0‖ ≤ ‖d + b * z0‖) := by
    constructor
    · intro h z0 hz0
      have h2 : ∀ z1 : ℂ, ‖z1‖ < 1 → (d + b * z0) + z1 * (c + a * z0) ≠ 0 := by
        intro z1 hz1
        have := h.2.2 ![z0, z1] (fun i => by fin_cases i <;> simpa)
        rw [genPoly_two] at this
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
        intro h0
        apply this
        linear_combination h0
      have h3 := (affine_iff _ _).mp h2
      refine ⟨by rw [mul_comm]; exact h3.1, h3.2⟩
    · intro h
      refine ⟨one_pos, fun _ => one_pos, ?_⟩
      intro z hz
      rw [genPoly_two]
      have h1 := h (z 0) (hz 0)
      have h2 : (d + b * z 0 ≠ 0 ∧ ‖c + a * z 0‖ ≤ ‖d + b * z 0‖) := by
        refine ⟨?_, h1.2⟩
        rw [mul_comm]
        exact h1.1
      have h3 := (affine_iff (d + b * z 0) (c + a * z 0)).mpr h2 (z 1) (hz 1)
      intro h0
      apply h3
      linear_combination h0
  rw [hLY]
  constructor
  · intro h
    have h1 : ∀ z0 : ℂ, ‖z0‖ < 1 → d + z0 * b ≠ 0 := fun z0 hz0 => (h z0 hz0).1
    obtain ⟨hd, hbd⟩ := (affine_iff d b).mp h1
    exact ⟨hd, hbd, (quad_iff a b c d hd hbd).mp (fun z hz => (h z hz).2)⟩
  · rintro ⟨hd, hbd, h5⟩ z0 hz0
    exact ⟨(affine_iff d b).mpr ⟨hd, hbd⟩ z0 hz0, (quad_iff a b c d hd hbd).mpr h5 z0 hz0⟩
