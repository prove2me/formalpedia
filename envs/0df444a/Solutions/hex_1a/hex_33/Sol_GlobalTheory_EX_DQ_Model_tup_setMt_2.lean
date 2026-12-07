-- Prove2me | solution 2 for GlobalTheory.EX.DQ.Model.tup_setMt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:02.014375+00:00
-- url     : https://prove2.me/submissions/64f16434-7095-4d0e-96fe-d5e1fcdfa649

import Mathlib
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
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
theorem solution (D : D7) (M) : TupUsedAt (setMt D M) ↔ TupUsedAt D := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
