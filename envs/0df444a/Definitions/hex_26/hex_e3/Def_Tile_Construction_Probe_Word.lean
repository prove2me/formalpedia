-- Prove2me | Definitions.hex_26.hex_e3.Def_Tile_Construction_Probe_Word
-- name    : Tile_Construction_Probe_Word
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:04:09.0337+00:00
-- url     : https://prove2.me/theorems/26e3f5e9-bda9-47d9-8fd8-0d3ba2523150
-- title:
--   Tile.Construction.Probe.Word
-- statement:
--   The word layer of PROBE6: one pass decrements the counted probe word.
--
--   Definition layer of module `Tile.Construction.Probe.Word` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Word.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c4.hex_97.Def_Tile_Construction_Prefix_ReaderTriggerWord_grp
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Probe.Word

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym)

/-- The run of the PROBE6 driver over a bit string: `(written bits, final state)`. -/
def prun : PState → List Bool → List Bool × PState
  | s, [] => ([], s)
  | s, b :: w => ((pdelta s b).1 :: (prun (pdelta s b).2 w).1, (prun (pdelta s b).2 w).2)

/-- The end symbol `E = 001 000`. -/
def endSym : List Bool := [false, false, true, false, false, false]

/-- The probe word with value field `ds` (least significant digit first). -/
def probeWord (ds : List Bool) : List Bool :=
  true :: (sepSym false ++ ds.flatMap bitSym ++ sepSym false ++ endSym)

/-- Every value digit contributes six bits to the probe word. -/
theorem probeDigits_length (ds : List Bool) :
    (ds.flatMap bitSym).length = 6 * ds.length := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
      cases b <;> simp [bitSym] <;> omega

/-- A probe word has one launch bit, three six-bit framing symbols, and six
bits per value digit. -/
@[simp] theorem probeWord_length (ds : List Bool) :
    (probeWord ds).length = 19 + 6 * ds.length := by
  simp only [probeWord, List.length_cons, List.length_append]
  rw [probeDigits_length]
  simp only [sepSym, endSym, List.length_cons, List.length_nil]
  omega

/-- The ripple-borrow decrement: digits written and final borrow. -/
def decr : Bool → List Bool → List Bool × Bool
  | c, [] => ([], c)
  | c, v :: ds => (xor v c :: (decr (c && !v) ds).1, (decr (c && !v) ds).2)

/-- The value of a digit list, least significant first. -/
def val : List Bool → Nat
  | [] => 0
  | v :: ds => (if v then 1 else 0) + 2 * val ds

/-- The word written by the `k`-th probe pass (`k = 0`: the input). -/
def rowWord (ds : List Bool) : Nat → List Bool
  | 0 => ds
  | k + 1 => (decr true (rowWord ds k)).1

end Tile.Construction.Probe.Word


