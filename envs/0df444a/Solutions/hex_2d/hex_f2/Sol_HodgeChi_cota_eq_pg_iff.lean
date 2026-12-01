-- Prove2me | solution 1 for HodgeChi.cota_eq_pg_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:10:58.502949+00:00
-- url     : https://prove2.me/submissions/bd1e3ccd-7b89-4846-94da-6ac158d66619

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
import Theorems.hex_e2.hex_09.Thm_HodgeChi_cota_lt_pg

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (m : ℕ) (hm : 2 ≤ m) : m - 2 = pg m 2 ↔ m = 2 ∨ m = 3 := by
  constructor
  · intro heq
    rcases Nat.lt_or_ge m 4 with h4 | h4
    · omega
    · exact absurd heq (by have := cota_lt_pg m h4; omega)
  · rintro (rfl | rfl) <;> decide
end HodgeChi
