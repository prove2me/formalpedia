-- Prove2me | solution 1 for GlobalTheory.Fc.LargeBaseCondition.passes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:18.44826+00:00
-- url     : https://prove2.me/submissions/e683c49f-40a7-4224-b0bb-1e9d8823e9d9

import Mathlib
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Theorems.hex_1a.hex_62.Thm_GlobalTheory_Fc_eventuallyAllScaleContexts_and_of_both
import Theorems.hex_2b.hex_a9.Thm_GlobalTheory_Fc_eventuallyAllScaleContexts_mono_of_imp
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_73.hex_75.Thm_GlobalTheory_Fc_RowE_imp
import Theorems.hex_77.hex_e2.Thm_GlobalTheory_Fc_Row_imp
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_a1.hex_b6.Thm_GlobalTheory_Mem_Top_EvG_inter
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_20.hex_be.Thm_GlobalTheory_Mem_Top_LgOn_inter
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96
import Theorems.hex_1a.hex_5c.Thm_P2M_GlobalTheory_Mem_Top_large__inter_5dff088e728b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
variable {KP : ∀ B : Base, Fr B.toPre → Prop} {Q Q' R R' : V4.Slot} {Bd : BdT} {Lk : LkT Bd}
namespace GlobalTheory.Fc
namespace LargeBaseCondition
theorem _root_.solution (h : LargeBaseCondition KP Q R) (h1 : V4.ExTrue KP Q) (h2 : V4.Export Q) (h3 : V4.Retwist Q Q') :
    V4.ExTrue KP (sAnd Q R) ∧ V4.Export (sAnd Q R) ∧ V4.Retwist (sAnd Q R) (sAnd Q' R) := by
  refine ⟨eventuallyAllScaleContexts_mono_of_imp ?_ (eventuallyAllScaleContexts_and_of_both h h1), eventuallyAllScaleContexts_mono_of_imp (fun _ H X f T c q => H X f T c q.1) h2, eventuallyAllScaleContexts_mono_of_imp ?_ h3⟩
  · intro K H
    refine (H.1.inter H.2).imp ?_
    intro B f T _ t k
    obtain ⟨C, W, V, S, N, G, c, q⟩ := t.2 k
    exact ⟨C, W, V, S, N, G, c, q, t.1 k C W V S N G c q⟩
  · intro K H X f T c q e A S₂ a
    obtain ⟨B', f', T', a1, a2, a3, a4, a5, a6⟩ := H X f T c q.1 e A S₂ a
    exact ⟨B', f', T', a1, a2, a3, a4, a5, fun C W V S N G c' q' =>
      ⟨(a6 C W V S N G c' q'.1).1, (a6 C W V S N G c' q'.1).2, q'.2⟩⟩
end LargeBaseCondition
end GlobalTheory.Fc
