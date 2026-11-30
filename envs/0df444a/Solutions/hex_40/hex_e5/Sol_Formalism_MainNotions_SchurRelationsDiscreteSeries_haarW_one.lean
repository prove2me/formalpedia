-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.haarW_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:31:33.962681+00:00
-- url     : https://prove2.me/submissions/b6bbfccb-aa36-4e70-b087-6c72dd7c30f1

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
import Theorems.hex_95.hex_1b.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_compact
import Theorems.hex_8a.hex_4f.Thm_Formalism_MainNotions_S_Inh_haar_probability_compact_subgroup
import Theorems.hex_c6.hex_83.Thm_Formalism_MainNotions_S_Inh_one_mem_unitary_stabilizer_set
import Theorems.hex_a5.hex_fe.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_inv_mem
import Theorems.hex_84.hex_d7.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_mul_mem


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution {k r : ℕ} (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (hT : 0 < Tz k r z) :
    ∃ μ : Measure (Mt k r), Formalism.MainNotions.S.IsHaarOn (UWset k r z) μ ∧ μ Set.univ = 1 :=
  Inh.haar_probability_compact_subgroup _ (Inh.one_mem_unitary_stabilizer_set _) (Inh.unitary_stabilizer_mul_mem _) (fun a => Hpk k r * aᴴ * Hpk k r)
    ((continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const)
    (Inh.unitary_stabilizer_inv_mem _) (Formalism.FourierDecayAlt.P.weyl_subgroup_compact k r z hz hT)
end Formalism.MainNotions.SchurRelationsDiscreteSeries
