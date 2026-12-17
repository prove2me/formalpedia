-- Prove2me | Definitions.hex_77.hex_01.Def_FbddLow_BinaryStorage
-- name    : FbddLow_BinaryStorage
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T01:11:32.661578+00:00
-- url     : https://prove2.me/theorems/7701b1a9-c1bf-5f85-878a-2b81d4d16e39
-- title:
--   One-hot list reads and writes with explicit traces
-- statement:
--   This module defines defaulting reads and Boolean-list writes by natural-number index, together with one-hot scan versions. The scan versions act at the first true index bit, return defaults or preserve the remaining list when the scan stops, and record a count of list-level operations. The count does not itself charge element representation or establish standard-machine runtime.
-- source:
--   Original P10 low-degree sparse-FBDD formalization using the public SparseBDD model https://prove2.me/definitions/84e421ab-4c17-590e-adbe-adf1cfc4211c .

import Definitions.hex_68.hex_f6.Def_FbddLow_BinaryOps

@[expose] public section

namespace FbddLow.BinaryStorage

/-- Read the `i`th list entry, with the element type's default. -/
def readAt {α : Type} [Inhabited α] : List α → ℕ → α
  | [], _ => default
  | x :: _, 0 => x
  | _ :: xs, i + 1 => readAt xs i





/-- Scan a one-hot index and a list together. The cost counts list-node
operations; the representation and movement of each entry are separate. -/
def readTrace {α : Type} [Inhabited α] : List α → List Bool → α × ℕ
  | [], _ => (default, 1)
  | _, [] => (default, 1)
  | x :: xs, b :: bs =>
      if b then (x, 2)
      else let rest := readTrace xs bs; (rest.1, rest.2 + 2)







/-- Update the `i`th Boolean if it exists; keep all other values. -/
def writeAt : List Bool → ℕ → Bool → List Bool
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: writeAt xs i v

/-- One-hot update on a Boolean list, with a bounded linked-list trace. -/
def writeTrace : List Bool → List Bool → Bool → List Bool × ℕ
  | [], _, _ => ([], 1)
  | xs, [], _ => (xs, 1)
  | x :: xs, b :: bs, v =>
      if b then (v :: xs, 2)
      else let rest := writeTrace xs bs v; (x :: rest.1, rest.2 + 2)
















end FbddLow.BinaryStorage


