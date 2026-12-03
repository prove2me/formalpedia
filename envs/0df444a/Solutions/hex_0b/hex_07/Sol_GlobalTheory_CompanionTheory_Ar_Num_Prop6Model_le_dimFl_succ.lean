-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.Prop6Model.le_dimFl_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:27:37.07288+00:00
-- url     : https://prove2.me/submissions/b2aa6eeb-892e-419c-ab7b-18f566a9f7ac

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MassFormulaConjugationAction
import Definitions.hex_7a.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DegreeEqCardToMultiset
import Definitions.hex_8c.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FractionRingRingEquiv
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Definitions.hex_a5.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_UniformizerDivisorCycleNumberStatement
import Definitions.hex_9a.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3PadicGlobalStatement
import Definitions.hex_d3.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumsVanishAtPlacesStatement
import Definitions.hex_8c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelGeometricGenericNumberStatement
import Definitions.hex_fa.hex_28.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootPowerSumMixedExpansionStatement
import Definitions.hex_f1.hex_53.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumTermDiscreteValuationStatement
import Definitions.hex_ee.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsometricFamilyIntersectionEqStatement
import Definitions.hex_06.hex_25.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumHeightChangeModel
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.Prop6Model
namespace GlobalTheory.CompanionTheory.Ar.Num.Prop6Model
theorem _root_.solution (Ψ : Type) [Fintype Ψ] (τ : Ψ) (N : ℕ) : N ≤ dimFl Ψ N + 1 := by
  have hc : 1 ≤ Fintype.card Ψ := Fintype.card_pos_iff.2 ⟨τ⟩
  have h1 : N * (N - 1) / 2 ≤ dimFl Ψ N := by
    unfold dimFl
    exact Nat.le_mul_of_pos_left _ hc
  have h2 : N ≤ N * (N - 1) / 2 + 1 := by
    rcases N with _ | _ | n
    · simp
    · simp
    · have h3 : (n + 1) * 2 ≤ (n + 1 + 1) * (n + 1 + 1 - 1) := by
        rw [Nat.add_sub_cancel]
        nlinarith
      have h4 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2 h3
      omega
  omega
end GlobalTheory.CompanionTheory.Ar.Num.Prop6Model
