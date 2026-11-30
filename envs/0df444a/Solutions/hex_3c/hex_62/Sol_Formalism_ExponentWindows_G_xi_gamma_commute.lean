-- Prove2me | solution 1 for Formalism.ExponentWindows.G.xi_gamma_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:07:06.767534+00:00
-- url     : https://prove2.me/submissions/daba437e-a904-40a8-afc3-7c29535aaf28

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_00.hex_f6.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_mem_Xi
import Theorems.hex_3c.hex_66.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_gam
import Theorems.hex_b7.hex_1f.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_Ti_mem
import Theorems.hex_c0.hex_12.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_grd_cst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G
theorem _root_.solution : XiGam := by
  intro LL Ks Δ D _ _ _ _ _ Lev
  refine ⟨fun X f hf => ?_, fun d => grd_cst Lev.σ Lev.u d, fun d j => grd_cst (Lev.τ j) (Lev.a j) d⟩
  rw [mem_Xi] at hf ⊢
  intro i
  rw [cf_gam]
  exact Ti_mem Lev i (X i) (hf i)
end Formalism.ExponentWindows.G
