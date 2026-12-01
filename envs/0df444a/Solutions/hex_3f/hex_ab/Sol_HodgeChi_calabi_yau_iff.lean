-- Prove2me | solution 1 for HodgeChi.calabi_yau_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:10:05.255744+00:00
-- url     : https://prove2.me/submissions/e5e9b3f7-a7a6-4102-9aa4-fa5c789507a5

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (m n : ℕ) : pg m n = 1 ↔ m = n + 1 := by
  unfold pg
  constructor
  · intro h; rcases Nat.choose_eq_one_iff.mp h with h0 | h1 <;> omega
  · intro h; subst h; simp [Nat.choose_self]
end HodgeChi
