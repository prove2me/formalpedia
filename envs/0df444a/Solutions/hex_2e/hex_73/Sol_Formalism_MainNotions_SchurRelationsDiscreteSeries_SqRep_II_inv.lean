-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep.II_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:50:28.954172+00:00
-- url     : https://prove2.me/submissions/0b75feb9-e6d3-43a5-b61c-8831acccc942

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_d8.hex_bb.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_SqRep_inner_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure G} {σ : G → (H →L[ℂ] H)}
open Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep
theorem _root_.solution [μ.IsInvInvariant] (h : SqRep μ σ) (v w v' w' : H) : II μ σ v w v' w' = II μ σ w' v' w v := by
  unfold II
  rw [← integral_inv_eq_self (fun g => ⟪w, σ g v⟫_ℂ * star ⟪w', σ g v'⟫_ℂ) μ]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  show ⟪w, σ g⁻¹ v⟫_ℂ * star ⟪w', σ g⁻¹ v'⟫_ℂ = ⟪v', σ g w'⟫_ℂ * star ⟪v, σ g w⟫_ℂ
  have e1 : ⟪w, σ g⁻¹ v⟫_ℂ = star ⟪v, σ g w⟫_ℂ := by
    rw [← inner_conj_symm, h.inner_inv]; rfl
  have e2 : star ⟪w', σ g⁻¹ v'⟫_ℂ = ⟪v', σ g w'⟫_ℂ := by
    have : star ⟪w', σ g⁻¹ v'⟫_ℂ = ⟪σ g⁻¹ v', w'⟫_ℂ := inner_conj_symm _ _
    rw [this, h.inner_inv]
  rw [e1, e2, mul_comm]
end Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep
