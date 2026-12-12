-- Prove2me | solution 1 for Helfgott.S1_bound_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T04:45:43.721177+00:00
-- url     : https://prove2.me/submissions/f9204bbc-56c6-4a1d-9381-69e61a16d895
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_29.hex_a0.Def_V2T41c_S1Bound
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Theorems.hex_67.hex_a5.Thm_Helfgott_T2_le_book
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book

set_option maxHeartbeats 1000000

open Real Finset MeasureTheory
open TernaryGoldbach.Prelim

instance t2InputsS1 : TernaryGoldbach.MinorArcs.T2Inputs :=
  ⟨fun {S} hS => Helfgott.T2_le_book hS⟩

open TernaryGoldbach.MinorArcs

theorem solution {x U W : ℝ} (hx : 0 < x) (hW : 0 < W) (hU : 1 ≤ U) :
    TernaryGoldbach.MinorArcs.S1 x U W ≤ x / W * TernaryGoldbach.MinorArcs.H2 (x / (W * U)) +
      1.27 * (riemannZeta (3 / 2)).re ^ 3 * x ^ (3 / 2 : ℝ) / (W ^ (3 / 2 : ℝ) * U) :=
  haveI : Fact TernaryGoldbach.RamareMoebius := ⟨Helfgott.ramare_moebius_book⟩
  S1_bound hx hW hU
