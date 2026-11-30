-- Prove2me | solution 1 for Formalism.MainNotions.FamCore.coverU_hyp_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:12:42.711525+00:00
-- url     : https://prove2.me/submissions/596742e9-227a-4179-b984-6301daf4fee1

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Theorems.hex_4a.hex_82.Thm_Formalism_MainNotions_wt_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions
namespace FamCore
theorem _root_.solution {eps : ℝ} (Fm : FamCore eps) (x : ℝ) (hx : Fm.x1 < x) (i0 : Fm.Ix x) :
    ∃ a b : ℕ → ℤ,
      (∀ t ∈ Fm.TTn x, aWin (Fm.L x i0) (a t) ∧ (Fm.L x i0).sc.b' ≤ (b t : ℝ) ∧ (b t : ℝ) ≤ Fm.bTop x) ∧
      ∀ t : (Fm.D x i0).host.TT, a (t : (Fm.D x i0).R.A).val = (Fm.L x i0).aT t ∧
        b (t : (Fm.D x i0).R.A).val = (Fm.L x i0).bT t := by
  exact wt_self (Fm.L x i0) (Fm.TTn x) (Fm.bTop x) (Fm.TT_eq x i0) (fun t => Fm.bT_le x hx i0 t)
end FamCore
end Formalism.MainNotions
