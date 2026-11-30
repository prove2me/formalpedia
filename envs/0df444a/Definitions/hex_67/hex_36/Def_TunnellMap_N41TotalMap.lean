-- Prove2me | Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
-- name    : TunnellMap_N41TotalMap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T07:55:33.386137+00:00
-- url     : https://prove2.me/theorems/6736f63f-35f0-5303-b4c1-fae49d2215df
-- title:
--   N41 Total Map
-- statement:
--   Definitions and structural lemmas for N41 Total Map, from Aakash Gurung (GrgAakash/tunnell-two-to-one-map; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Two-to-one executable map between Tunnell representation sets development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Theorems.hex_16.hex_4b.Thm_TunnellMap_Examples41_balance_41
import Theorems.hex_2e.hex_d6.Thm_TunnellMap_Examples41_odd41

set_option autoImplicit true
namespace TunnellMap
namespace Examples41
open RecordDA
theorem natBalance_41 : Nat.card (BRep 41) = 2 * Nat.card (ARep 41) := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact balance_41
def tunnellMapTotal41 : BRep 41 → ARep 41 :=
  paperTunnellMapTotal odd41 pos41 squarefree41 natBalance_41
def completeFibreTable41 : List (Triple × Triple × Triple) :=
  [ (⟨-2, -1, -1⟩, ⟨-2, -1, -2⟩, ⟨4, -1, -1⟩),
    (⟨-2, -1,  1⟩, ⟨-2, -1,  2⟩, ⟨-4, -1, -1⟩),
    (⟨-2,  1, -1⟩, ⟨-2,  1, -2⟩, ⟨4, 1, -1⟩),
    (⟨-2,  1,  1⟩, ⟨-2,  1,  2⟩, ⟨-4, 1, -1⟩),
    (⟨ 2, -1, -1⟩, ⟨ 2, -1, -2⟩, ⟨4, -1, 1⟩),
    (⟨ 2, -1,  1⟩, ⟨ 2, -1,  2⟩, ⟨-4, -1, 1⟩),
    (⟨ 2,  1, -1⟩, ⟨ 2,  1, -2⟩, ⟨4, 1, 1⟩),
    (⟨ 2,  1,  1⟩, ⟨ 2,  1,  2⟩, ⟨-4, 1, 1⟩),
    (⟨-4, -3, 0⟩, ⟨-4, -3, 0⟩, ⟨2, 5, 1⟩),
    (⟨-4,  3, 0⟩, ⟨-4,  3, 0⟩, ⟨2, 5, -1⟩),
    (⟨0, -3, -1⟩, ⟨0, -3, -2⟩, ⟨-2, 5, 1⟩),
    (⟨0, -3,  1⟩, ⟨0, -3,  2⟩, ⟨-2, 5, -1⟩),
    (⟨0,  3, -1⟩, ⟨0,  3, -2⟩, ⟨2, -5, 1⟩),
    (⟨0,  3,  1⟩, ⟨0,  3,  2⟩, ⟨2, -5, -1⟩),
    (⟨4, -3, 0⟩, ⟨4, -3, 0⟩, ⟨-2, -5, 1⟩),
    (⟨4,  3, 0⟩, ⟨4,  3, 0⟩, ⟨-2, -5, -1⟩) ]
def completeFibreTableEdges41 : List (Triple × Triple) :=
  completeFibreTable41.flatMap fun row =>
    [(row.2.1, row.1), (row.2.2, row.1)]
def completeFibreTableTargets41 : List Triple :=
  completeFibreTable41.map Prod.fst
def executableMapGraphK41 : List (Triple × Triple) :=
  (bRepList 41).map fun p =>
    (p.1, (paperTunnellMapExecK pos41 squarefree41 t1 8 p).1)
def publicMapGraph41 : List (Triple × Triple) :=
  (bRepList 41).map fun p => (p.1, (tunnellMapTotal41 p).1)
def runTotalMapTests : IO Unit := do
  runCheck "public map on the first residual source"
    (decide (tunnellMapTotal41 sourceResidual41a = targetResidual41))
  runCheck "public map on the second residual source"
    (decide (tunnellMapTotal41 sourceResidual41b = targetResidual41))
  runCheck "public map on the first direct source"
    (decide (tunnellMapTotal41 sourceDirect41a = targetDirect41))
  runCheck "public map on the second direct source"
    (decide (tunnellMapTotal41 sourceDirect41b = targetDirect41))
  runCheck "public map agrees with the fallback version on all 32 sources"
    ((bRepList 41).all fun p =>
      decide (tunnellMapTotal41 p = paperTunnellMapExec pos41 squarefree41 t1 p))
  runCheck "complete sixteen-row fibre table"
    (decide (publicMapGraph41.Perm completeFibreTableEdges41))
  runCheck "sixteen table targets exhaust A_41"
    (decide (completeFibreTableTargets41.Perm ((aRepList 41).map Subtype.val)))
  IO.println ("fallback-free public map at n = 41: all executable tests passed")
end Examples41
end TunnellMap


