-- Prove2me | Definitions.hex_53.hex_0f.Def_FbddLow_BinaryGrid
-- name    : FbddLow_BinaryGrid
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T02:36:39.5257+00:00
-- url     : https://prove2.me/theorems/530f72bd-ce29-541f-9d64-977739fcd981
-- title:
--   Bit-stream memo grid and layer construction
-- statement:
--   `gridRowTrace`, `gridPlaneTrace`, and `gridLayerTrace` map the bit-stream recurrence over residues, degrees, and DAG nodes, respectively, using a zero mask and the preceding memo layer. The raw variants perform the corresponding traversal over already prepared node, degree, and residue wire streams; `rawLayersTrace` builds from an all-false layer through the requested number of recurrences. The trace excludes preparation and decoding explicitly identified by the definitions. Counts are list/callback actions in the explicit model, not standard bit-machine or Lean-array complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_b8.hex_d8.Def_FbddLow_BinaryCell
import Mathlib.Data.List.FinRange

@[expose] public section

namespace FbddLow.BinaryStorage

/-- Mapping that evaluates each callback once and carries its actual trace. -/
def mapBitTrace {α β : Type} (f : α → β × ℕ) : List α → List β × ℕ
  | [] => ([], 0)
  | x :: xs =>
      let head := f x
      let tail := mapBitTrace f xs
      (head.1 :: tail.1, head.2 + tail.2 + 1)





/-- Trace all residue cells of a single degree. Graph-node conversion,
zero-set and prior-table representations, creation of `finRange`, and
integer-to-bit input preparation are not included in the cell trace. -/
def gridRowTrace {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer)
    (j : Fin s) (k : Fin (d + 1)) : List Bool × ℕ :=
  mapBitTrace (fun r : Fin p =>
    cellBitTrace (nodeBits (D.op j)) (zeroBits Z) (tableBits prev)
      (oneHotIndex k.val) (oneHotIndex r.val) p.bits r.val.bits) (List.finRange p)





def gridPlaneTrace {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer)
    (j : Fin s) : List (List Bool) × ℕ :=
  mapBitTrace (gridRowTrace (p := p) D Z prev j) (List.finRange (d + 1))





def gridLayerTrace {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer) :
    List (List (List Bool)) × ℕ :=
  mapBitTrace (gridPlaneTrace (d := d) (p := p) D Z prev) (List.finRange s)











/-- One residue carries both its one-hot table index and binary arithmetic
representation. The caller supplies already decoded, shared wire streams. -/
abbrev ResidueWire := List Bool × List Bool

def rawRowTrace (node : BitNode) (zero : List Bool) (prev : List (List (List Bool)))
    (degree p : List Bool) (residues : List ResidueWire) : List Bool × ℕ :=
  mapBitTrace (fun r => cellBitTrace node zero prev degree r.1 p r.2) residues

def rawPlaneTrace (node : BitNode) (zero : List Bool) (prev : List (List (List Bool)))
    (degrees : List (List Bool)) (p : List Bool) (residues : List ResidueWire) :
    List (List Bool) × ℕ :=
  mapBitTrace (fun k => rawRowTrace node zero prev k p residues) degrees

def rawLayerTrace (nodes : List BitNode) (zero : List Bool) (prev : List (List (List Bool)))
    (degrees : List (List Bool)) (p : List Bool) (residues : List ResidueWire) :
    List (List (List Bool)) × ℕ :=
  mapBitTrace (fun node => rawPlaneTrace node zero prev degrees p residues) nodes



def nodeWires {n s : ℕ} (D : SparseBDD.Dag n s) : List BitNode :=
  List.ofFn (fun j : Fin s => nodeBits (D.op j))

def degreeWires (d : ℕ) : List (List Bool) :=
  List.ofFn (fun k : Fin (d + 1) => oneHotIndex k.val)

def residueWires (p : ℕ) : List ResidueWire :=
  List.ofFn (fun r : Fin p => (oneHotIndex r.val, r.val.bits))





def zeroRowTrace (residues : List ResidueWire) : List Bool × ℕ :=
  mapBitTrace (fun _ => (false, 0)) residues

def zeroPlaneTrace (degrees : List (List Bool)) (residues : List ResidueWire) :
    List (List Bool) × ℕ :=
  mapBitTrace (fun _ => zeroRowTrace residues) degrees

def zeroLayerTrace (nodes : List BitNode) (degrees : List (List Bool))
    (residues : List ResidueWire) : List (List (List Bool)) × ℕ :=
  mapBitTrace (fun _ => zeroPlaneTrace degrees residues) nodes





/-- Build the next layers from the preceding bit table itself. Prepared graph,
degree and residue wires are reused; their creation and decoding are separate. -/
def rawLayersTrace (nodes : List BitNode) (zero : List Bool) (degrees : List (List Bool))
    (p : List Bool) (residues : List ResidueWire) : ℕ → List (List (List Bool)) × ℕ
  | 0 => zeroLayerTrace nodes degrees residues
  | t + 1 =>
      let previous := rawLayersTrace nodes zero degrees p residues t
      let next := rawLayerTrace nodes zero previous.1 degrees p residues
      (next.1, previous.2 + next.2 + 1)























end FbddLow.BinaryStorage


