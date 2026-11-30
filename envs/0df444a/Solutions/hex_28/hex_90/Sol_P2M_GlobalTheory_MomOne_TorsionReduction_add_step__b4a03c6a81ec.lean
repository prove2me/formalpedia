-- Prove2me | solution 1 for P2M_GlobalTheory_MomOne_TorsionReduction_add_step__b4a03c6a81ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:55:44.157194+00:00
-- url     : https://prove2.me/submissions/72848251-3649-4cf9-9121-a57fbf4eb3d9

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Theorems.hex_aa.hex_5f.Thm_GlobalTheory_MomOne_TorsionReduction_neg_param
import Theorems.hex_81.hex_84.Thm_GlobalTheory_MomOne_TorsionReduction_chord
import Theorems.hex_dd.hex_08.Thm_GlobalTheory_UltrametricLineBounds_chord
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_56.hex_33.Thm_P2M_GlobalTheory_TorsionIntegral_norm_sub_le_max__e2b2ab2c4519
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TorsionReduction
open IsUltrametricDist WeierstrassCurve GlobalTheory.TorsionIntegral
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.MomOne.TorsionReduction
theorem _root_.solution [DecidableEq K] {W : Affine K} {M : ℝ} (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1)
    (h₃ : ‖W.a₃‖ ≤ 1) (h₄ : ‖W.a₄‖ ≤ 1) (h₆ : ‖W.a₆‖ ≤ 1) (hM : 1 < M)
    (P Q : W.Point) (hP : Near M P)
    (hQ : Near M Q) : Near M (P + Q) ∧ ‖param (P + Q) - param P - param Q‖ ≤ M⁻¹ := by
  have M0 : 0 ≤ M⁻¹ := inv_nonneg.2 (by linarith)
  rcases P with _ | ⟨x₁, y₁, k₁⟩
  · rw [← Affine.Point.zero_def, zero_add]
    refine ⟨hQ, ?_⟩
    simpa [Affine.Point.zero_def, param] using M0
  rcases Q with _ | ⟨x₂, y₂, k₂⟩
  · rw [← Affine.Point.zero_def, add_zero]
    refine ⟨hP, ?_⟩
    simpa [Affine.Point.zero_def, param] using M0
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine ⟨trivial, ?_⟩
    obtain ⟨rfl, rfl⟩ := hxy
    have := neg_param h₁ h₂ h₃ h₄ h₆ hM hQ ((Affine.equation_iff _ _).1 k₂.1)
    rw [← norm_neg]
    refine le_of_eq_of_le (congrArg norm ?_) this
    simp only [Affine.Point.zero_def, param, Affine.negY]
    ring
  have hp := Affine.addPolynomial_slope k₁.1 k₂.1 hxy
  rw [Affine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hp
  have hy₂ : y₂ = W.slope x₁ x₂ y₁ y₂ * x₂ + (y₁ - W.slope x₁ x₂ y₁ y₂ * x₁) := by
    by_cases hx : x₁ = x₂
    · have := Affine.Y_eq_of_Y_ne k₁.1 k₂.1 hx (fun h => hxy ⟨hx, h⟩)
      rw [← hx, ← this]; ring
    · rw [Affine.slope_of_X_ne hx]
      have := sub_ne_zero.2 hx
      field_simp
      ring
  have he := (Affine.equation_iff _ _).1 (Affine.equation_negAdd k₁.1 k₂.1 hxy)
  rw [Affine.Point.add_some hxy]
  simp only [Near, param, Affine.addY] at hP hQ ⊢
  generalize W.slope x₁ x₂ y₁ y₂ = l at hp hy₂ he ⊢
  have hb := congrArg Cubic.b hp
  have hc := congrArg Cubic.c hp
  have hd := congrArg Cubic.d hp
  simp only [Affine.negY, Affine.negAddY] at hb hc hd he ⊢
  generalize W.addX x₁ x₂ l = x₃ at hb hc hd he ⊢
  have t1 := chord (x₃ := x₃) (y₁ := y₁) (y₂ := y₂) (y₃ := l * (x₃ - x₁) + y₁) (l := l)
    (n := y₁ - l * x₁) h₁ h₂ h₃ h₄ h₆ hM (by linear_combination hb) (by linear_combination -hc)
    (by linear_combination hd) (by ring) hy₂ (by ring) hP hQ
  refine ⟨t1.1, ?_⟩
  have t2 := neg_param h₁ h₂ h₃ h₄ h₆ hM t1.1 he
  have := (norm_sub_le_max' _ _).trans (max_le t2 t1.2)
  refine le_of_eq_of_le (congrArg norm ?_) this
  ring
end GlobalTheory.MomOne.TorsionReduction
