-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.liftRowCohC_of_dict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:06:09.585022+00:00
-- url     : https://prove2.me/submissions/d1b831ec-5fac-4457-b2d9-f7c8ad147418

import Mathlib
import Definitions.hex_25.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohF
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_75.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohD
import Theorems.hex_f6.hex_93.Thm_Formalism_L2_SG_Pf_RowForm_iotaDictNeed_of_iff
import Theorems.hex_02.hex_74.Thm_Formalism_L2_SG_Pf_RowForm_ratPtNeed_holds
import Theorems.hex_85.hex_29.Thm_Formalism_L2_SG_Pf_RowForm_frameCorrection_holds
import Theorems.hex_f2.hex_4f.Thm_Formalism_L2_SG_Pf_RowForm_liftRowCohC_of_frameFix
import Theorems.hex_c3.hex_f5.Thm_Formalism_L2_SG_Pf_toTermRel_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution (hD : IotaDictIff) : LiftRowCohC X Y u u' :=
  liftRowCohC_of_frameFix X Y u u' (ratPtNeed_holds X)
    (toTermRel_holds (X := X) (u := u) (u' := u') (F0 := X.Fu u) (F0' := X.Fu u'))
    (frameCorrection_holds X Y u u') (iotaDictNeed_of_iff X Y u u' hD)
end Formalism.L2.SG.Pf.RowForm
