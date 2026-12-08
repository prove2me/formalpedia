-- Prove2me | solution 3 for GlobalTheory.Mem.Top.pointPropertyOfObjects_eq_ptO
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:35:55.085358+00:00
-- url     : https://prove2.me/submissions/616149d9-8925-4803-973a-a6f416ce1598

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
theorem solution (QO : ∀ D : D7, Obj2 D → Prop) : pointPropertyOfObjects QO = ptO (fun D O => QO D (ofObj O)) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold pointPropertyOfObjects; try unfold ptO; try unfold ofObj; first | rfl | ring | abel | norm_num | simp_all | grind)
