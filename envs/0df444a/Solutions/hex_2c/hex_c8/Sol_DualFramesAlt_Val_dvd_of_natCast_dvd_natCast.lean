-- Prove2me | solution 1 for DualFramesAlt.Val.dvd_of_natCast_dvd_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:30.092977+00:00
-- url     : https://prove2.me/submissions/46e42961-f649-409d-88e2-670c1d17c43d

import Mathlib
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.Val
open scoped BigOperators
variable {p : ℕ} [hp : Fact p.Prime]
namespace DualFramesAlt.Val
theorem _root_.solution {m : ℕ} (h : (p : ℤ_[p]) ∣ (m : ℤ_[p])) : p ∣ m := by
  have h1 := (PadicInt.norm_lt_one_iff_dvd _).mpr h
  have h2 : ‖((m : ℤ) : ℤ_[p])‖ < 1 := by simpa using h1
  exact Int.natCast_dvd_natCast.mp ((PadicInt.norm_int_lt_one_iff_dvd _).mp h2)
end DualFramesAlt.Val
