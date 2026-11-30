-- Prove2me | solution 1 for P2M_Formalism_MainNotions_TwistedPlaces_jA_spec__5f56230c5d37
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:26:54.161418+00:00
-- url     : https://prove2.me/submissions/4a8475c6-6a02-41c4-bfb3-0fd79f5c95cb

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_3a.hex_e1.Thm_Formalism_MainNotions_TwistedPlaces_lA_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (l : ℕ) (hl : 3 ≤ l) : lA L ≤ ((l : ℝ) - 1) ^ jA L l := by
  have h1 : (1 : ℝ) < (l : ℝ) - 1 := by
    have : (3 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have h2 : Real.logb ((l : ℝ) - 1) (lA L) ≤ (jA L l : ℝ) := by
    unfold jA
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast le_max_right _ _
  rw [← Real.rpow_natCast]
  exact (Real.logb_le_iff_le_rpow h1 (lA_pos L)).1 h2
end Formalism.MainNotions.TwistedPlaces
