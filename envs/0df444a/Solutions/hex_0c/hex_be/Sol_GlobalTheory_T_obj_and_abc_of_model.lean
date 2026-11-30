-- Prove2me | solution 1 for GlobalTheory.T.obj_and_abc_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:33:40.602356+00:00
-- url     : https://prove2.me/submissions/f34e1b71-fd3a-4abb-bc72-b04e648249cc

import Mathlib
import Definitions.hex_bf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbc
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Theorems.hex_cf.hex_95.Thm_GlobalTheory_Models_model_obj_and_abc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (F : DFun R n G) {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt) (A : Ob k G) (N : Lats k n A.m), M.Model A N → F.Obj A ∧ ABC (F.D A) Dt.w Dt.wst N := by
  first | exact @GlobalTheory.Models.model_obj_and_abc | exact GlobalTheory.Models.model_obj_and_abc | (intros; apply GlobalTheory.Models.model_obj_and_abc <;> assumption)
end _root_.GlobalTheory.T
