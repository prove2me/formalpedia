-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.goodS_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:27:46.172336+00:00
-- url     : https://prove2.me/submissions/a937b2c0-6d60-4ac4-ae23-a3db23e72008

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
import Theorems.hex_1e.hex_17.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_l2SG_const_smul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants
variable (D : D7)
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution {lam : Fin (2 * D.R.rS + D.R.k + 1) → ℝ} {θ : ℝ} (hθ : 0 < θ) {W : LocW D.R.k D.R.rS}
    {A : LocS W} (hA : GoodS D lam A) : GoodS D lam (Aone D θ A) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hA
  refine ⟨h1, h2, h3, h4, h5, h6, h7, mul_pos hθ h8, ?_, ?_, h11⟩
  · show l2SG (ENNReal.ofReal θ • W.νS) A.Φ = ENNReal.ofReal (θ * A.cN * Module.finrank ℂ W.Wp)
    rw [l2SG_const_smul, h9, ← ENNReal.ofReal_mul hθ.le, mul_assoc]
  · show l2SG (ENNReal.ofReal θ • W.νS') A.Φ' = ENNReal.ofReal (θ * A.cN * Module.finrank ℂ W.Wq)
    rw [l2SG_const_smul, h10, ← ENNReal.ofReal_mul hθ.le, mul_assoc]
end Formalism.MainNotions.SchurRelationsDiscreteSeries
