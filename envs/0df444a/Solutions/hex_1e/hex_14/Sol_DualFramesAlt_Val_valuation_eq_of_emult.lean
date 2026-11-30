-- Prove2me | solution 1 for DualFramesAlt.Val.valuation_eq_of_emult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:37.811935+00:00
-- url     : https://prove2.me/submissions/8a4c919f-731f-4001-a175-8d09ecdcf889

import Mathlib
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
import Theorems.hex_69.hex_20.Thm_DualFramesAlt_Val_emult_eq_valuation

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
theorem _root_.solution {x : ℤ_[p]} {n : ℕ} (h : emultiplicity (p : ℤ_[p]) x = n) :
    x.valuation = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  rw [emult_eq_valuation hx] at h
  exact_mod_cast h
end DualFramesAlt.Val
