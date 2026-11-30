-- Prove2me | solution 1 for GlobalTheory.FinTranslate.symplOH_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:17:22.008793+00:00
-- url     : https://prove2.me/submissions/d9ec8ae7-800a-420f-9bbc-1ce282071a0b

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Theorems.hex_0c.hex_23.Thm_GlobalTheory_FinTranslate_hO_herm
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
import Theorems.hex_ce.hex_5d.Thm_GlobalTheory_DualPairCheck_trace_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinTranslate
open GlobalTheory.DualPairCheck
variable {D : D7}
variable (S T : HSp D)
namespace GlobalTheory.FinTranslate
theorem _root_.solution (x y : WO S T) : symplOH S T y x = -symplOH S T x y := by
  unfold symplOH symplO
  rw [← trace_cA, map_mul, cA_incA, star_purely_imaginary_eq_neg, hO_herm, map_neg, neg_mul, map_neg, mul_neg]
end GlobalTheory.FinTranslate
