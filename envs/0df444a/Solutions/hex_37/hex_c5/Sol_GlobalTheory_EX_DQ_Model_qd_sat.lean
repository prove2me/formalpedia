-- Prove2me | solution 1 for GlobalTheory.EX.DQ.Model.qd_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:59:50.063669+00:00
-- url     : https://prove2.me/submissions/8113fd5a-683c-4426-8711-557eacfb8aae

import Mathlib
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Theorems.hex_e0.hex_be.Thm_GlobalTheory_EX_DQ_Model_mtStable_sat
import Theorems.hex_1a.hex_33.Thm_GlobalTheory_EX_DQ_Model_tup_setMt
import Theorems.hex_53.hex_c7.Thm_GlobalTheory_EX_DQ_twAllAt_of_untwisted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DQ GlobalTheory.EX.DQ.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB NumberField
namespace GlobalTheory.EX.DQ.Model
theorem _root_.solution (D : D7) (h : TupUsedAt D) (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0)
    (O : Obj (satRec D)) : QD (satRec D) O :=
  ⟨(tup_setMt D _).2 h, twAllAt_of_untwisted _ _ hu, mtStable_sat D⟩
end GlobalTheory.EX.DQ.Model
