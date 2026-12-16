-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a047239_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:44.740335+00:00
-- url     : https://prove2.me/submissions/d4f98faf-21c4-4888-9e6b-1be8512426ef

import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs
import Definitions.hex_32.hex_c3.Def_Sublemma_Defs_oeis_a047239

set_option autoImplicit false

open Sublemma.Defs.oeis_a047239

theorem solution : ∀ n : ℕ, 2 ≤ n → IsLeast {m | Cand n m} (a n) := by
  intro n hn
  refine ⟨⟨?_, ?_, fun i j k hi hij hjk hkn => ?_⟩, fun m ⟨_, hlo, hno⟩ => ?_⟩
  pick_goal 4
  · by_contra! hlt
    rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
    · unfold a at hlo hlt; split_ifs at hlo hlt <;> omega
    have h1 := hno 1 1 (2 * t - 1) le_rfl le_rfl (by omega) (by omega)
    have h2 := hno 1 1 (2 * t) le_rfl le_rfl (by omega) (by omega)
    have h3 := hno 1 2 (2 * t) le_rfl (by omega) (by omega) (by omega)
    have h4 := hno 2 2 (2 * t) (by omega) le_rfl (by omega) (by omega)
    unfold a at hlo hlt h1 h2 h3 h4; split_ifs at hlo hlt h1 h2 h3 h4 <;> omega
  all_goals unfold a; split_ifs <;> omega
