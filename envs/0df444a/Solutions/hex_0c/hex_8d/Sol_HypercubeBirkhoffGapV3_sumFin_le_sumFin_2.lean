-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.sumFin_le_sumFin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:30:40.286745+00:00
-- url     : https://prove2.me/submissions/24c0deee-1774-4e0a-8bdf-593da8e6003d

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (f g : Nat → Int) (m : Nat) (h : ∀ i, i < m → f i ≤ g i) :
    sumFin f m ≤ sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega
