-- Prove2me | Definitions.hex_10.hex_ad.Def_P06_BinaryDAGBitEncodingModel
-- name    : P06_BinaryDAGBitEncodingModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T16:49:16.548483+00:00
-- url     : https://prove2.me/theorems/10ad203f-8172-5cf5-b8f7-bae0f755b100
-- title:
--   Lossless bit encoding of fixed-block binary DAGs
-- statement:
--   Canonical self-delimiting List Bool encoding for generated binary circuit DAG nodes, with bounded decoding of every reference address. The model explicitly depends on the published fixed-block binary DAG definition.
-- source:
--   A machine-encoding refinement of the published P06_BinaryCircuitDAGTruncationModel (definition 28747f9d-a328-55fc-99c6-3cf773d5e3ba); the theorem is restricted to actual node round-trip, exact graph-node count, and encoded bit length.

import Mathlib.Data.Nat.Digits.Lemmas
import Definitions.hex_28.hex_74.Def_P06_BinaryCircuitDAGTruncationModel

set_option autoImplicit false

namespace PitAuditBinaryEncoding

/-- Least-significant-bit-first canonical binary numeral (zero is empty). -/
def naturalBits (n : Nat) : List Bool :=
  (Nat.digits 2 n).map (fun d => d == 1)

def bitsNatural (bits : List Bool) : Nat :=
  Nat.ofDigits 2 (bits.map fun b => if b then 1 else 0)

theorem bitsNatural_naturalBits (n : Nat) : bitsNatural (naturalBits n) = n := by
  unfold bitsNatural naturalBits
  rw [List.map_map]
  change Nat.ofDigits 2 ((Nat.digits 2 n).map (fun d => if d == 1 then 1 else 0)) = n
  have hmap :
      (Nat.digits 2 n).map (fun d => if d == 1 then 1 else 0) = Nat.digits 2 n := by
    conv_rhs => rw [← List.map_id (Nat.digits 2 n)]
    apply List.map_congr_left
    intro d hd
    have hdlt : d < 2 := Nat.digits_lt_base (by decide) hd
    interval_cases d <;> rfl
  rw [hmap, Nat.ofDigits_digits]

def frame (bits : List Bool) : List Bool :=
  bits.flatMap (fun b => [true, b]) ++ [false]

def readFrame : List Bool → Option (List Bool × List Bool)
  | false :: tail => some ([], tail)
  | true :: b :: tail =>
      match readFrame tail with
      | none => none
      | some (bits, rest) => some (b :: bits, rest)
  | _ => none

theorem readFrame_frame (bits tail : List Bool) :
    readFrame (frame bits ++ tail) = some (bits, tail) := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
      simp only [frame, List.append_assoc, List.cons_append, List.nil_append] at ih
      simp only [frame, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.nil_append, readFrame, ih]

def encodeNaturals : List Nat → List Bool
  | [] => [false]
  | n :: ns => true :: (frame (naturalBits n) ++ encodeNaturals ns)

def decodeNaturalsAux : Nat → List Bool → Option (List Nat)
  | 0, _ => none
  | _ + 1, [false] => some []
  | fuel + 1, true :: tail =>
      match readFrame tail with
      | none => none
      | some (bits, rest) => (decodeNaturalsAux fuel rest).map (fun ns => bitsNatural bits :: ns)
  | _, _ => none

def decodeNaturals (bits : List Bool) : Option (List Nat) :=
  decodeNaturalsAux bits.length bits

theorem decodeNaturalsAux_encode (ns : List Nat) (fuel : Nat)
    (hfuel : ns.length < fuel) :
    decodeNaturalsAux fuel (encodeNaturals ns) = some ns := by
  induction ns generalizing fuel with
  | nil =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel => rfl
  | cons n ns ih =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have htail : ns.length < fuel := by simp only [List.length_cons] at hfuel; omega
          simp only [encodeNaturals, decodeNaturalsAux, readFrame_frame]
          rw [ih fuel htail, bitsNatural_naturalBits]
          rfl

theorem encodeNaturals_length_ge (ns : List Nat) : ns.length < (encodeNaturals ns).length := by
  induction ns with
  | nil => simp [encodeNaturals]
  | cons n ns ih => simp only [encodeNaturals, List.length_cons, List.length_append]; omega

theorem decodeNaturals_encode (ns : List Nat) : decodeNaturals (encodeNaturals ns) = some ns :=
  decodeNaturalsAux_encode ns _ (encodeNaturals_length_ge ns)

/-- A serialized actual node uses a tag followed by the input label, or by
    the three (gate, degree, slot) coordinates of each reference. -/
structure NodeRecord where
  tag : Nat
  fields : List Nat
  deriving DecidableEq, Repr

inductive NodeKind where
  | zero | one | input (label : Nat) | wire (gate degree slot : Nat)
  | add (lg ld ls rg rd rs : Nat) | mul (lg ld ls rg rd rs : Nat)
  deriving DecidableEq, Repr

def recordOfKind : NodeKind → NodeRecord
  | .zero => ⟨0, []⟩
  | .one => ⟨1, []⟩
  | .input v => ⟨2, [v]⟩
  | .wire g d s => ⟨3, [g, d, s]⟩
  | .add lg ld ls rg rd rs => ⟨4, [lg, ld, ls, rg, rd, rs]⟩
  | .mul lg ld ls rg rd rs => ⟨5, [lg, ld, ls, rg, rd, rs]⟩

def kindOfRecord : NodeRecord → Option NodeKind
  | ⟨0, []⟩ => some .zero
  | ⟨1, []⟩ => some .one
  | ⟨2, [v]⟩ => some (.input v)
  | ⟨3, [g, d, s]⟩ => some (.wire g d s)
  | ⟨4, [lg, ld, ls, rg, rd, rs]⟩ => some (.add lg ld ls rg rd rs)
  | ⟨5, [lg, ld, ls, rg, rd, rs]⟩ => some (.mul lg ld ls rg rd rs)
  | _ => none

theorem kindOfRecord_recordOfKind (n : NodeKind) :
    kindOfRecord (recordOfKind n) = some n := by
  cases n <;> rfl

def recordNaturals (r : NodeRecord) : List Nat := r.tag :: r.fields

def naturalsRecord : List Nat → Option NodeRecord
  | [] => none
  | tag :: fields => some ⟨tag, fields⟩

def encodeNodeRecord (r : NodeRecord) : List Bool := encodeNaturals (recordNaturals r)

def decodeNodeRecord (bits : List Bool) : Option NodeRecord :=
  (decodeNaturals bits).bind naturalsRecord

theorem decodeNodeRecord_encode (r : NodeRecord) :
    decodeNodeRecord (encodeNodeRecord r) = some r := by
  simp [decodeNodeRecord, encodeNodeRecord, decodeNaturals_encode,
    recordNaturals, naturalsRecord]

def recordBits (n : NodeKind) : List Bool := encodeNodeRecord (recordOfKind n)

theorem decode_recordBits (n : NodeKind) :
    decodeNodeRecord (recordBits n) = some (recordOfKind n) := decodeNodeRecord_encode _

/-- All six wire tags, including both arithmetic operators, have distinct
    canonical records; labels and address coordinates remain full naturals. -/
theorem recordOfKind_injective : Function.Injective recordOfKind := by
  intro a b h
  have ha := congrArg kindOfRecord h
  rw [kindOfRecord_recordOfKind, kindOfRecord_recordOfKind] at ha
  exact Option.some.inj ha

def parseKinds : List Nat → Option (List NodeKind)
  | [] => some []
  | 0 :: ns => (parseKinds ns).map (NodeKind.zero :: ·)
  | 1 :: ns => (parseKinds ns).map (NodeKind.one :: ·)
  | 2 :: v :: ns => (parseKinds ns).map (NodeKind.input v :: ·)
  | 3 :: g :: d :: s :: ns => (parseKinds ns).map (NodeKind.wire g d s :: ·)
  | 4 :: lg :: ld :: ls :: rg :: rd :: rs :: ns =>
      (parseKinds ns).map (NodeKind.add lg ld ls rg rd rs :: ·)
  | 5 :: lg :: ld :: ls :: rg :: rd :: rs :: ns =>
      (parseKinds ns).map (NodeKind.mul lg ld ls rg rd rs :: ·)
  | _ => none

def flattenedKinds (nodes : List NodeKind) : List Nat :=
  nodes.flatMap (fun n => recordNaturals (recordOfKind n))

def encodeNodeList (nodes : List NodeKind) : List Bool :=
  encodeNaturals (flattenedKinds nodes)

def decodeNodeList (bits : List Bool) : Option (List NodeKind) :=
  (decodeNaturals bits).bind parseKinds

theorem parseKinds_flattened (nodes : List NodeKind) :
    parseKinds (flattenedKinds nodes) = some nodes := by
  induction nodes with
  | nil => rfl
  | cons n ns ih =>
      change parseKinds (recordNaturals (recordOfKind n) ++ flattenedKinds ns) =
        some (n :: ns)
      cases n <;> simp [recordNaturals, recordOfKind, parseKinds, ih]

theorem decodeNodeList_encode (nodes : List NodeKind) :
    decodeNodeList (encodeNodeList nodes) = some nodes := by
  simp [decodeNodeList, encodeNodeList, decodeNaturals_encode, parseKinds_flattened]

theorem naturalBits_length_le (n k : Nat) (h : n < 2 ^ k) :
    (naturalBits n).length ≤ k := by
  simp only [naturalBits, List.length_map]
  exact (Nat.digits_length_le_iff (by decide) n).mpr h

/-- Exact bit count: one sequence terminator plus a two-bit framed payload
    and one delimiter per canonical binary digit of every natural. -/
theorem encodeNaturals_length_exact (ns : List Nat) :
    (encodeNaturals ns).length =
      1 + ns.foldr (fun n acc => 2 * (naturalBits n).length + 2 + acc) 0 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
      have hf : (frame (naturalBits n)).length =
          2 * (naturalBits n).length + 1 := by
        simp [frame, List.length_flatMap, Nat.mul_comm]
      simp only [encodeNaturals, List.length_cons, List.length_append]
      simp only [List.foldr_cons]
      change (frame (naturalBits n)).length +
          (encodeNaturals ns).length + 1 =
        1 + (2 * (naturalBits n).length + 2 +
          ns.foldr (fun n acc => 2 * (naturalBits n).length + 2 + acc) 0)
      rw [hf, ih]
      omega

theorem encodeNodeList_length_exact (nodes : List NodeKind) :
    (encodeNodeList nodes).length =
      1 + (flattenedKinds nodes).foldr
        (fun n acc => 2 * (naturalBits n).length + 2 + acc) 0 := by
  exact encodeNaturals_length_exact (flattenedKinds nodes)

open PitAuditCircuit

/-- The actual public-DAG node is converted to a tagged record without
    truncating a label or reference coordinate. -/
noncomputable def kindOfBinaryNode {s d : Nat} : BinaryNode s d → NodeKind
  | .zero => .zero
  | .one => .one
  | .input v => .input v
  | .wire a => .wire a.gate.val a.degree.val a.slot.val
  | .add a b => .add a.gate.val a.degree.val a.slot.val b.gate.val b.degree.val b.slot.val
  | .mul a b => .mul a.gate.val a.degree.val a.slot.val b.gate.val b.degree.val b.slot.val

/-- Nodes are enumerated in gate, degree, slot order over the complete fixed
    block layout. -/
noncomputable def generatedBinaryNodes {s : Nat} (d : Nat) (c : Circuit s) :
    List (BinaryNode s d) :=
  (List.finRange s).flatMap fun i =>
    (List.finRange (d + 1)).flatMap fun k =>
      (List.finRange (layerWidth d)).map fun q =>
        binaryLayerNode d c ⟨i, k, q⟩

noncomputable def generatedNodeKinds {s : Nat} (d : Nat) (c : Circuit s) : List NodeKind :=
  (generatedBinaryNodes d c).map kindOfBinaryNode

def decodeBlockAddr {s d : Nat} (g degree slot : Nat) : Option (BlockAddr s d) :=
  if hg : g < s then
    if hd : degree < d + 1 then
      if hs : slot < layerWidth d then
        some ⟨⟨g, hg⟩, ⟨degree, hd⟩, ⟨slot, hs⟩⟩
      else none
    else none
  else none

/-- Decode references only when all three address bounds are satisfied. -/
def decodeNodeKind {s d : Nat} : NodeKind → Option (BinaryNode s d)
  | .zero => some .zero
  | .one => some .one
  | .input v => some (.input v)
  | .wire g degree slot => (decodeBlockAddr g degree slot).map BinaryNode.wire
  | .add lg ld ls rg rd rs => do
      let left ← decodeBlockAddr lg ld ls
      let right ← decodeBlockAddr rg rd rs
      pure (.add left right)
  | .mul lg ld ls rg rd rs => do
      let left ← decodeBlockAddr lg ld ls
      let right ← decodeBlockAddr rg rd rs
      pure (.mul left right)

def decodeNodeKinds {s d : Nat} : List NodeKind → Option (List (BinaryNode s d))
  | [] => some []
  | node :: nodes => do
      let decoded ← decodeNodeKind node
      let rest ← decodeNodeKinds nodes
      pure (decoded :: rest)

noncomputable def dagEncoding {s : Nat} (d : Nat) (c : Circuit s) : List Bool :=
  encodeNodeList (generatedNodeKinds d c)

noncomputable def dagDecoding {s : Nat} (d : Nat) (c : Circuit s) (bits : List Bool) :
    Option (List (BinaryNode s d)) :=
  (decodeNodeList bits).bind decodeNodeKinds

/-- Maximum of the actual serialized fields, including labels and addresses. -/
noncomputable def dagMaxField {s : Nat} (d : Nat) (c : Circuit s) : Nat :=
  (flattenedKinds (generatedNodeKinds d c)).foldr Nat.max 0

noncomputable def dagFieldBitWidth {s : Nat} (d : Nat) (c : Circuit s) : Nat :=
  Nat.clog 2 (dagMaxField d c + 1)

end PitAuditBinaryEncoding


