-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.fdeg_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:30:38.252471+00:00
-- url     : https://prove2.me/submissions/68338d44-7447-4630-a533-3d3a97ade249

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
import Theorems.hex_00.hex_70.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_SqRep_ortho
import Theorems.hex_d1.hex_25.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_sqRep_of_isDS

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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution {lam : Fin n → ℝ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (h : IsDS ε lam σ) :
    ∃ d : ℝ, IsFdeg (Formalism.REAL.muG ε) σ d := by
  have : CompleteSpace H := h.1
  have : Nontrivial H := h.2.1
  obtain ⟨d, hd, ho⟩ := (sqRep_of_isDS h).ortho
  exact ⟨d, hd, ho⟩
end Formalism.MainNotions.SchurRelationsDiscreteSeries
