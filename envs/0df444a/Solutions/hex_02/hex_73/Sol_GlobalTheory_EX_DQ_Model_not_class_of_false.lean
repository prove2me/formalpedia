-- Prove2me | solution 1 for GlobalTheory.EX.DQ.Model.not_class_of_false
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:03:01.967357+00:00
-- url     : https://prove2.me/submissions/4e348159-a593-4432-b5fa-50432c2972e9

import Mathlib
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
import Theorems.hex_76.hex_3b.Thm_GlobalTheory_EX_DQ_familyClass_points_satisfy_objectProperty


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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : ¬ cls7 (fun _ _ => False) Fm := fun h =>
  (Fm.toFamCore.exists_pt 0).elim fun x hx =>
    hx.2.2.2.elim fun i => familyClass_points_satisfy_objectProperty _ Fm h x hx.2.1 i
end GlobalTheory.EX.DQ.Model
