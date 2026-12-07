-- Prove2me | solution 1 for FiniteEnergyPlane.mobius_disk_automorphism
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T18:27:22.817027+00:00
-- url     : https://prove2.me/submissions/044c31f1-f895-44b5-8a99-76a60b966ca7

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib



namespace FiniteEnergyPlane

open Metric ComplexConjugate
open scoped Real

lemma mob_normSq_identity (a z : ℂ) :
    Complex.normSq (1 - conj a * z) - Complex.normSq (z - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma mob_re_den_pos {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 0 < (1 - conj a * z).re := by
  have h1 : (conj a * z).re ≤ ‖conj a * z‖ := Complex.re_le_norm _
  rw [norm_mul, Complex.norm_conj] at h1
  have h2 : ‖a‖ * ‖z‖ ≤ ‖a‖ := mul_le_of_le_one_right (norm_nonneg _) hz
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma mob_den_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have := mob_re_den_pos ha hz
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

lemma mob_sq_diff {a z : ℂ} :
    ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  have := mob_normSq_identity a z
  simp only [Complex.normSq_eq_norm_sq] at this
  exact this

lemma mob_norm_le {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖(z - a) / (1 - conj a * z)‖ ≤ 1 := by
  have hq := mob_den_ne ha hz
  have hqp : 0 < ‖1 - conj a * z‖ := norm_pos_iff.mpr hq
  rw [norm_div, div_le_one hqp]
  have hd := @mob_sq_diff a z
  have h1 : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    apply mul_nonneg <;> nlinarith [norm_nonneg a, norm_nonneg z]
  by_contra h
  push_neg at h
  nlinarith [norm_nonneg (z - a)]

lemma mob_norm_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖(z - a) / (1 - conj a * z)‖ < 1 := by
  have hq := mob_den_ne ha hz.le
  have hqp : 0 < ‖1 - conj a * z‖ := norm_pos_iff.mpr hq
  rw [norm_div, div_lt_one hqp]
  have hd := @mob_sq_diff a z
  have h1 : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    apply mul_pos <;> nlinarith [norm_nonneg a, norm_nonneg z]
  by_contra h
  push_neg at h
  nlinarith [norm_nonneg (z - a)]

lemma mob_one_sub_ne {a : ℂ} (ha : ‖a‖ < 1) : 1 - conj a * a ≠ 0 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  intro h
  have : ((‖a‖ ^ 2 : ℝ) : ℂ) = 1 := by linear_combination -h
  have h2 : ‖a‖ ^ 2 = 1 := by exact_mod_cast this
  nlinarith [norm_nonneg a]

/-- inverse formula: `φ ((b + a) / (1 + ā b)) = e^{iα} b`. -/
lemma mob_inv_eq {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) :
    let z := (b + a) / (1 + conj a * b)
    ‖z‖ ≤ 1 ∧ (‖b‖ < 1 → ‖z‖ < 1) ∧ (z - a) / (1 - conj a * z) = b := by
  intro z
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hz : z = (b - -a) / (1 - conj (-a) * b) := by
    simp only [z, map_neg, sub_neg_eq_add, neg_mul]
  have hd : 1 + conj a * b ≠ 0 := by
    have := mob_den_ne ha' hb; simpa [map_neg] using this
  refine ⟨hz ▸ mob_norm_le ha' hb, fun h => hz ▸ mob_norm_lt ha' h, ?_⟩
  have hzl : ‖z‖ ≤ 1 := hz ▸ mob_norm_le ha' hb
  have hq := mob_den_ne ha hzl
  rw [div_eq_iff hq]
  have hz' : z * (1 + conj a * b) = b + a := by
    simp only [z]; exact div_mul_cancel₀ _ hd
  linear_combination hz'

lemma mob_lift {a : ℂ} (ha : ‖a‖ < 1) (α : ℝ) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧
      ∀ t, Complex.exp (α * Complex.I) * ((ccwLoop 1 t - a) / (1 - conj a * ccwLoop 1 t)) =
        ccwLoop 1 (ψ t) := by
  set E : ℝ → ℂ := fun t => Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) with hE
  have hccw : ∀ t, ccwLoop 1 t = E t := fun t => by simp [ccwLoop, E]
  have hEn : ∀ t, ‖E t‖ = 1 := fun t => by simp only [E]; exact Complex.norm_exp_ofReal_mul_I _
  set q : ℝ → ℂ := fun t => 1 - conj a * E t with hqdef
  have hqre : ∀ t, 0 < (q t).re := fun t => mob_re_den_pos ha (hEn t).le
  have hq0 : ∀ t, q t ≠ 0 := fun t => mob_den_ne ha (hEn t).le
  have hEper : ∀ t, E (t + 1) = E t := by
    intro t
    have : (((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I) =
        ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by push_cast; ring
    simp only [E]; rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hEc : Continuous E := by
    simp only [E]; fun_prop
  refine ⟨fun t => t + α / (2 * π) - Complex.arg (q t) / π, ?_, ?_, ?_⟩
  · have hqc : Continuous q := by simp only [q]; fun_prop
    have harg : Continuous fun t => Complex.arg (q t) := by
      rw [continuous_iff_continuousAt]; intro t
      exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (hqre t)))).comp
        hqc.continuousAt
    fun_prop
  · intro t; simp only [q, hEper]; ring
  · intro t
    rw [hccw, hccw]
    set θ := Complex.arg (q t)
    set R : ℝ := ‖q t‖
    set X := Complex.exp (θ * Complex.I)
    set Y := Complex.exp (-(θ : ℂ) * Complex.I)
    set F := Complex.exp (-(((2 * π * t : ℝ) : ℂ)) * Complex.I)
    set e := Complex.exp (α * Complex.I)
    have hqX : q t = R * X := (Complex.norm_mul_exp_arg_mul_I (q t)).symm
    have hXY : X * Y = 1 := by
      simp only [X, Y]; rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    have hEF : E t * F = 1 := by
      simp only [E, F]; rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    have hconj : conj (q t) = 1 - a * F := by
      simp only [q, E, F, map_sub, map_one, map_mul, Complex.conj_conj, ← Complex.exp_conj,
        Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    have hconj2 : conj (q t) = R * Y := by
      rw [hqX, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [Y, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    have hRY : (R : ℂ) * Y = 1 - a * F := by rw [← hconj2, hconj]
    have harg : (((2 * π * (t + α / (2 * π) - θ / π) : ℝ) : ℂ) * Complex.I) =
        ((2 * π * t : ℝ) : ℂ) * Complex.I + α * Complex.I + (-(θ : ℂ) * Complex.I) +
          (-(θ : ℂ) * Complex.I) := by
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast; field_simp; ring
    have hrhs : E (t + α / (2 * π) - θ / π) = E t * e * Y * Y := by
      simp only [E]; rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_add]
    rw [hrhs, ← mul_div_assoc, div_eq_iff (hq0 t)]
    change e * (E t - a) = E t * e * Y * Y * q t
    linear_combination (-(E t * e * Y ^ 2)) * hqX - (E t * e * Y * R) * hXY - (E t * e) * hRY
      + (a * e) * hEF

theorem mobius_disk_automorphism_aux (a : ℂ) (ha : ‖a‖ < 1) (α : ℝ) (φ : ℂ → ℂ)
    (hφ : ∀ z, φ z = Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))) :
    (∀ z ∈ closedBall (0 : ℂ) 1, 1 - (starRingEnd ℂ) a * z ≠ 0 ∧
      HasDerivAt φ (Complex.exp (α * Complex.I) * (1 - (starRingEnd ℂ) a * a) /
        (1 - (starRingEnd ℂ) a * z) ^ 2) z) ∧
    Set.InjOn φ (closedBall 0 1) ∧ φ '' closedBall 0 1 = closedBall 0 1 ∧
    φ '' ball 0 1 = ball 0 1 ∧
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧
      ∀ t, φ (ccwLoop 1 t) = ccwLoop 1 (ψ t) := by
  have hφf : φ = fun z => Complex.exp (α * Complex.I) * ((z - a) / (1 - conj a * z)) :=
    funext hφ
  set e := Complex.exp (α * Complex.I) with he
  have hen : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hnorm : ∀ z, ‖φ z‖ = ‖(z - a) / (1 - conj a * z)‖ := fun z => by
    rw [hφ, norm_mul, hen, one_mul]
  -- surjectivity helper
  have hsurj : ∀ y : ℂ, ‖y‖ ≤ 1 → ∃ z, ‖z‖ ≤ 1 ∧ (‖y‖ < 1 → ‖z‖ < 1) ∧ φ z = y := by
    intro y hy
    set b := Complex.exp (-(α : ℂ) * Complex.I) * y
    have hbn : ‖b‖ = ‖y‖ := by
      simp only [b, norm_mul]
      rw [show -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    obtain ⟨h1, h2, h3⟩ := mob_inv_eq ha (hbn ▸ hy)
    refine ⟨_, h1, fun h => h2 (hbn ▸ h), ?_⟩
    rw [hφ, h3]
    simp only [b, e, ← mul_assoc, ← Complex.exp_add]
    ring_nf; rw [Complex.exp_zero, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    have hq := mob_den_ne ha hz'
    refine ⟨hq, ?_⟩
    rw [hφf]
    have h1 := HasDerivAt.div (HasDerivAt.sub (hasDerivAt_id z) (hasDerivAt_const z a))
      (HasDerivAt.sub (hasDerivAt_const z (1 : ℂ)) (HasDerivAt.const_mul (conj a) (hasDerivAt_id z))) hq
    have h2 := h1.const_mul e
    refine h2.congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]
    field_simp
    ring
  · intro z1 hz1 z2 hz2 h
    have hz1' : ‖z1‖ ≤ 1 := by simpa using hz1
    have hz2' : ‖z2‖ ≤ 1 := by simpa using hz2
    rw [hφ, hφ] at h
    have h' := mul_left_cancel₀ he0 h
    rw [div_eq_div_iff (mob_den_ne ha hz1') (mob_den_ne ha hz2')] at h'
    have h3 : (z1 - z2) * (1 - conj a * a) = 0 := by linear_combination h'
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact sub_eq_zero.mp h4
    · exact absurd h4 (mob_one_sub_ne ha)
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖z‖ ≤ 1 := by simpa using hz
      simpa [hnorm] using mob_norm_le ha hz'
    · intro hy
      have hy' : ‖y‖ ≤ 1 := by simpa using hy
      obtain ⟨z, hz, -, rfl⟩ := hsurj y hy'
      exact ⟨z, by simpa using hz, rfl⟩
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖z‖ < 1 := by simpa using hz
      simpa [hnorm] using mob_norm_lt ha hz'
    · intro hy
      have hy' : ‖y‖ < 1 := by simpa using hy
      obtain ⟨z, -, hz, rfl⟩ := hsurj y hy'.le
      exact ⟨z, by simpa using hz hy', rfl⟩
  · obtain ⟨ψ, h1, h2, h3⟩ := mob_lift ha α
    exact ⟨ψ, h1, h2, fun t => by rw [hφ]; exact h3 t⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped Real

theorem solution (a : ℂ) (ha : ‖a‖ < 1) (α : ℝ) (φ : ℂ → ℂ)
    (hφ : ∀ z, φ z = Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))) :
    (∀ z ∈ closedBall (0 : ℂ) 1, 1 - (starRingEnd ℂ) a * z ≠ 0 ∧
      HasDerivAt φ (Complex.exp (α * Complex.I) * (1 - (starRingEnd ℂ) a * a) /
        (1 - (starRingEnd ℂ) a * z) ^ 2) z) ∧
    Set.InjOn φ (closedBall 0 1) ∧ φ '' closedBall 0 1 = closedBall 0 1 ∧
    φ '' ball 0 1 = ball 0 1 ∧
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧
      ∀ t, φ (ccwLoop 1 t) = ccwLoop 1 (ψ t) :=
  mobius_disk_automorphism_aux a ha α φ hφ
