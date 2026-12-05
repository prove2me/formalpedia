-- Prove2me | solution 1 for GlobalTheory.SeriesToClosure.Expn.term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:48:58.887927+00:00
-- url     : https://prove2.me/submissions/9e9c0d5f-3aa9-4878-9cd9-6efda3d2d91a

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Definitions.hex_96.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAndHasSumKAvg
import Definitions.hex_e7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactAverageKFiniteFiniteRank
import Definitions.hex_c0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddHsConjLe
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_d1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSmoothAutomorphicFunctionCompactFamilyAverageStatement
import Definitions.hex_ba.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactFiniteApproxIdentityStatement
import Definitions.hex_8c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RankOneOperatorMemOfTranslationAverageClosedStatement
import Definitions.hex_1c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TypeAtOfDiscreteSeries
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeriesToClosure
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)} {S : List (List (Mx n))} {v v' : ℕ → H} {ℓ : ℕ → (H →ₗ[ℂ] ℂ)} {C : ℕ → ℝ}
  {f f' : Mx n → ℂ}
namespace GlobalTheory.SeriesToClosure
namespace Expn
theorem _root_.solution (h : Expn ε σ S v ℓ C f) (c : H) {u : H} (hu : Sm ε σ u) (i : ℕ) :
    ‖⟪c, v i⟫_ℂ * ℓ i u‖ ≤ ‖c‖ * (C i * ‖v i‖) * sobNorm σ S u := by
  rw [norm_mul]
  exact (mul_le_mul (norm_inner_le_norm c (v i)) (h.1.2.2.1 i u hu) (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))
end Expn
end GlobalTheory.SeriesToClosure
