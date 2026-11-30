-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vt_FQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:13:02.781348+00:00
-- url     : https://prove2.me/submissions/e3a5f00f-8fc1-424a-a4e5-7101daf2b2c9

import Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
import Definitions.hex_06.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LowestInvariantLeDelta
import Theorems.hex_9b.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vt_HtupW_le
import Theorems.hex_62.hex_9c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_Int_iff
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {p : ℕ} [Fact p.Prime] (X : Sys p) {j : ℕ} {F : X.Fm j} (hF : F ∈ X.FQ j) (c : X.Lv.comp j)
    (L : (X.Pj j).Tup) : F c L ∈ (X.Pj j).Vtup := by
  unfold Sys.FQ at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    have h := (mem_Int_iff X j x).1 hx
    by_cases hL : (X.Pj j).IsLatTup L
    · exact vt_HtupW_le (X.Pj j) L hL _ (h.1 c L hL)
    · rw [h.2.1 c L hL]; exact Submodule.zero_mem _
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx
end Formalism.MainNotions.FormalGroupSystem.Pf
