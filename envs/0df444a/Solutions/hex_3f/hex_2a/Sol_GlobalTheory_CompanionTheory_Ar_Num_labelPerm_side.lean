-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.labelPerm_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:07:01.278378+00:00
-- url     : https://prove2.me/submissions/d94e94b7-9eac-48ad-a54b-50c5ba8d1edf

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
import Definitions.hex_f9.hex_29.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AbelianFrobeniusLiftStatement
import Definitions.hex_8d.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FrobeniusShapeOfSidePreservingStatement
import Definitions.hex_d4.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusLabelsShape
import Theorems.hex_a8.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Num_labelCx_labelPerm
import Theorems.hex_40.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Num_labelCx_rt
import Theorems.hex_b8.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_LabelCount_rt0_ne_neg
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution (H : Host E) (g : E ≃ₐ[ℚ] E) :
    (∀ σ, (labelPerm H g σ).isLeft = σ.isLeft) ∨ ∀ σ, (labelPerm H g σ).isLeft = σ.isRight := by
  have hsq : ((H.rt : 𝓞 E) : E) ^ 2 = -(H.d : E) := by
    have := congrArg (fun x : 𝓞 E => (x : E)) H.rt_sq
    simpa using this
  have hg : g (H.rt : E) ^ 2 = (H.rt : E) ^ 2 := by
    rw [← map_pow, hsq]
    simp
  have hne := LabelCount.rt0_ne_neg H
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hg with h | h
  · left
    intro σ
    have h1 := labelCx_labelPerm H g σ (H.rt : E)
    rw [h, labelCx_rt, labelCx_rt] at h1
    cases h2 : (labelPerm H g σ).isLeft <;> cases h3 : σ.isLeft <;> simp [h2, h3] at h1 ⊢
    · exact hne h1.symm
    · exact hne h1
  · right
    intro σ
    have h1 := labelCx_labelPerm H g σ (H.rt : E)
    rw [h, map_neg, labelCx_rt, labelCx_rt] at h1
    have hr : σ.isRight = !σ.isLeft := by cases σ <;> rfl
    rw [hr]
    cases h2 : (labelPerm H g σ).isLeft <;> cases h3 : σ.isLeft <;> simp [h2, h3] at h1 ⊢
    · exact hne h1.symm
    · exact hne h1
end GlobalTheory.CompanionTheory.Ar.Num
