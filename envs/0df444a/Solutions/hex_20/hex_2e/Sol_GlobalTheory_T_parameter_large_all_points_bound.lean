-- Prove2me | solution 1 for GlobalTheory.T.parameter_large_all_points_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T07:27:33.162501+00:00
-- url     : https://prove2.me/submissions/daaf30cd-a0fb-4bc0-8b9c-7f4564fc7f80

import Mathlib
import Definitions.hex_61.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterLargeAllPointsBound
import Definitions.hex_f3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtPtsImp
import Definitions.hex_72.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterLargeAllPointsBoundStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_40.hex_f0.Thm_GlobalTheory_ExpTie_parOf_large


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.BigOn.AtPts fun Fm x _ i _ => ∀ j : Fin (Fm.D x i).R.m, (GlobalTheory.ExpTie.parOf (Fm.L x i) j).Large := by
  first | exact @GlobalTheory.ExpTie.parOf_large | exact GlobalTheory.ExpTie.parOf_large | (intros; apply GlobalTheory.ExpTie.parOf_large <;> assumption)
end _root_.GlobalTheory.T
