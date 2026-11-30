-- Prove2me | solution 1 for SubdetDiameter.Gauss.extreme_sub_linIndep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:40:32.938173+00:00
-- url     : https://prove2.me/submissions/44b2b3ec-c6b9-4db0-848a-7d04c022f97d

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
namespace SubdetDiameter.Gauss.Aux_extreme_sub_linIndep
theorem not_affine {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) (p q r : E)
    (hp : p ∈ Set.extremePoints ℝ S) (hq : q ∈ Set.extremePoints ℝ S)
    (hr : r ∈ Set.extremePoints ℝ S) (hpr : p ≠ r) (hqr : q ≠ r) (hpq : p ≠ q)
    (a b : ℝ) (hab : a + b = 1) (h : a • p + b • q = r) : False := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · 
    have hb : 1 < b := by linarith
    have hq' : q ∈ openSegment ℝ r p := by
      refine ⟨1 / b, -a / b, by positivity, div_pos (by linarith) (by linarith), ?_, ?_⟩
      · field_simp; linarith
      · rw [← h]
        have hb0 : b ≠ 0 := by linarith
        rw [smul_add, smul_smul, smul_smul]
        have : 1 / b * b = 1 := by field_simp
        rw [this, one_smul]
        have h2 : 1 / b * a + -a / b = 0 := by field_simp; ring
        rw [show (1 / b * a) • p + q + (-a / b) • p = q + (1 / b * a + -a / b) • p by module,
          h2, zero_smul, add_zero]
    exact hqr ((hq.2 hr.1 hp.1 hq').symm)
  · subst ha
    have : b = 1 := by linarith
    subst this
    simp at h
    exact hqr h
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · have ha1 : 1 < a := by linarith
      have hp' : p ∈ openSegment ℝ r q := by
        refine ⟨1 / a, -b / a, by positivity, div_pos (by linarith) (by linarith), ?_, ?_⟩
        · field_simp; linarith
        · rw [← h]
          have ha0 : a ≠ 0 := by linarith
          rw [smul_add, smul_smul, smul_smul]
          have : 1 / a * a = 1 := by field_simp
          rw [this, one_smul, add_assoc, ← add_smul]
          have : 1 / a * b + -b / a = 0 := by field_simp; ring
          rw [this, zero_smul, add_zero]
      exact hpr ((hp.2 hr.1 hq.1 hp').symm)
    · subst hb
      have : a = 1 := by linarith
      subst this
      simp at h
      exact hpr h
    · have hr' : r ∈ openSegment ℝ p q := ⟨a, b, ha, hb, hab, h⟩
      exact hpr (hr.2 hp.1 hq.1 hr')
end SubdetDiameter.Gauss.Aux_extreme_sub_linIndep
theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) (u v w : E)
    (hu : u ∈ Set.extremePoints ℝ S) (hv : v ∈ Set.extremePoints ℝ S)
    (hw : w ∈ Set.extremePoints ℝ S) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    LinearIndependent ℝ ![u - v, u - w] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases h0 : s + t = 0
  · have ht : t = -s := by linarith
    subst ht
    have : s • (w - v) = 0 := by
      rw [← hst]; module
    rcases smul_eq_zero.1 this with hs | hs
    · exact ⟨hs, by simp [hs]⟩
    · exact absurd (sub_eq_zero.1 hs).symm hvw
  · exfalso
    apply SubdetDiameter.Gauss.Aux_extreme_sub_linIndep.not_affine S v w u hv hw hu
      (Ne.symm huv) (Ne.symm huw) hvw (s / (s + t)) (t / (s + t))
    · field_simp
    · have h1 : (s + t) • u = s • v + t • w := by
        rw [← sub_eq_zero, ← hst]; module
      have : u = (s + t)⁻¹ • ((s + t) • u) := by
        rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [this, h1, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
