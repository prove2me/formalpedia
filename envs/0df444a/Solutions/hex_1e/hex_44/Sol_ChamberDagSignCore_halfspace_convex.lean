-- Prove2me | solution 1 for ChamberDagSignCore.halfspace_convex
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:52:42.785819+00:00
-- url     : https://prove2.me/submissions/c35cecdb-3c8f-4187-be89-ea7d64789006

import Definitions.hex_59.hex_a2.Def_ChamberDagSignCore_96DTVT
import Theorems.hex_82.hex_91.Thm_ChamberDagSignCore_dotFin_linear

open ChamberDagSignCore

theorem solution {d : Nat} (a x y : Fin d → Int) (b l1 l2 : Int)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hx : b ≤ dotFin a x) (hy : b ≤ dotFin a y) :
    (l1 + l2) * b ≤ dotFin a (fun i => l1 * x i + l2 * y i) := by
  rw [dotFin_linear, Int.add_mul]
  have h1 : l1 * b ≤ l1 * dotFin a x := Int.mul_le_mul_of_nonneg_left hx hl1
  have h2 : l2 * b ≤ l2 * dotFin a y := Int.mul_le_mul_of_nonneg_left hy hl2
  omega
