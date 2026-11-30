-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.finrank_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:25:43.80533+00:00
-- url     : https://prove2.me/submissions/35c8aba6-0b47-457a-860c-782917df7dbc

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
import Theorems.hex_e5.hex_13.Thm_Formalism_MainNotions_S_Inh_obj_isHCParam_u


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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.MainNotions.UniformConstantsAndStatements ValuativeRel IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution (hW : LocalBesselAndTopKernel.AdmittedWeylDimension) {u : D.what₂.Word} {τ : D.what₂.Tau} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {z : Fin (2 * D.R.rS + D.R.k + 1) → ℂ} {π : MatKR D.R.k D.R.rS → (H →L[ℂ] H)}
    (h : IsColsType D u τ z π) : (Module.finrank ℂ H : ℝ) = dimU D u τ := by
  obtain ⟨g, -, hU⟩ := h
  exact hW D.R.k (uS D u τ) H _ (Inh.obj_isHCParam_u D.R (D.hcW u τ)).1 hU
end Formalism.MainNotions.SchurRelationsDiscreteSeries
