-- Prove2me | Definitions.hex_f9.hex_a1.Def_SscPacketTable
-- name    : SscPacketTable
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:28.902173+00:00
-- url     : https://prove2.me/theorems/f9a1c0eb-b91b-5138-bb82-514345681e12
-- title:
--   Finite immutable packet descriptions
-- statement:
--   Packet rows and source powers are encoded as port indices, fixed coefficients and target vectors. Their values can be evaluated at new port bits without storing a table of all bit assignments.

import Definitions.hex_f8.hex_82.Def_SscGridEvaluation
import Definitions.hex_72.hex_8b.Def_SscPacketEvaluation

namespace Ssc.D1

/-- An indexed port bit contributes its stored coefficient when set. -/
abbrev PortForm (X : Type) := List (ℕ × X)

structure PacketRow (X : Type) (m : ℕ) where
  selectorPort : ℕ
  columns : PortForm X
  modes : Vector X m

/-- Immutable data for a packet created at one precision. Every pointer is a local bit
position or a coordinate in a finite vector. No vertex-evaluation function is stored. -/
structure PacketTable (X : Type) (m : ℕ) where
  target : Vector ℕ m
  rows : List (PacketRow X m)
  sources : List (ℕ × PortForm X)

namespace RingCode

def formAt {X : Type} (ops : RingCode X) (bits : List Bool) (form : PortForm X) : X :=
  form.foldr (fun t x => if bits[t.1]?.getD false then ops.add t.2 x else x) ops.zero

def readRow {X : Type} {m : ℕ} (ops : RingCode X) (one : X) (bits : List Bool) (row : PacketRow X m) : X × Vector X m :=
  let c := ops.formAt bits row.columns
  if bits[row.selectorPort]?.getD false then (c,row.modes)
  else (ops.sub one c,row.modes.map (fun x => ops.sub ops.zero x))

/-- Select an affine term in each row, consuming one unit of its target exponent.
A fold processes alternatives sequentially. -/
def coefficient {X : Type} {m : ℕ} (ops : RingCode X) (one : X) :
    List (X × Vector X m) → Vector ℕ m → X
  | [], target => if ∀ i : Fin m, target.get i=0 then one else ops.zero
  | row::rows, target =>
    let constantPart := ops.mul row.1 (coefficient ops one rows target)
    (List.finRange m).foldr (fun i tail => if target.get i=0 then tail else
      let smaller := Vector.ofFn (fun j => if j=i then target.get j-1 else target.get j)
      ops.add (ops.mul (row.2.get i) (coefficient ops one rows smaller)) tail) constantPart

def packetAt {X : Type} {m : ℕ} (ops : RingCode X) (one : X) (T : PacketTable X m) (bits : List Bool) : X :=
  let c := ops.coefficient one (T.rows.map (ops.readRow one bits)) T.target
  let sources := T.sources.foldr (fun s acc => ops.mul (ops.power one (ops.formAt bits s.2) s.1) acc) one
  ops.mul c sources

end RingCode
end Ssc.D1


