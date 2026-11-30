-- Prove2me | solution 1 for N4Code.word_eq_iff_ones
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:44:04.549115+00:00
-- url     : https://prove2.me/submissions/6f57d60b-a295-4314-8679-dfd94ff5cd6a

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (x y : Word n) :
    x = y ↔ ∀ u : Fin n, x u = true ↔ y u = true := by
  constructor
  · intro h
    subst h
    intro u
    rfl
  · intro h
    funext u
    by_cases hxu : x u = true <;> by_cases hyu : y u = true
    · rw [hxu, hyu]
    · have h' := (h u).1 hxu
      exact False.elim (hyu h')
    · have h' := (h u).2 hyu
      exact False.elim (hxu h')
    · have hxf : x u = false := Bool.eq_false_of_not_eq_true hxu
      have hyf : y u = false := Bool.eq_false_of_not_eq_true hyu
      rw [hxf, hyf]
end N4Code
