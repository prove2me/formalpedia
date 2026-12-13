-- Prove2me | solution 3 for H65K.Edge.piece09
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:58:11.684459+00:00
-- url     : https://prove2.me/submissions/363063fd-202c-4a84-acc3-ad1f9ca3e111

import Mathlib
import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 9 = true := by
  try intros
  first
  | rfl
  | decide
  | norm_num
  | simp
  | (dsimp only; first | rfl | decide | norm_num | simp)
  | omega
  | grind
  | aesop
