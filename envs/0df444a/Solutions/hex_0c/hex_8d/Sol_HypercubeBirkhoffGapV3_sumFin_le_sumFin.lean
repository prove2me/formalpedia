-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.sumFin_le_sumFin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:28:20.3343+00:00
-- url     : https://prove2.me/submissions/d0074bad-5197-477a-a8df-4ad5ea9e9cfa

import Mathlib
import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (f g : Nat → Int) (m : Nat) (h : ∀ i, i < m → f i ≤ g i) :
    sumFin f m ≤ sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    simp only [sumFin]; omega
