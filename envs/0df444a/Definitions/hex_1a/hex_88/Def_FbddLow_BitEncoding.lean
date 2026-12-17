-- Prove2me | Definitions.hex_1a.hex_88.Def_FbddLow_BitEncoding
-- name    : FbddLow_BitEncoding
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T02:46:05.630956+00:00
-- url     : https://prove2.me/theorems/1a88a47f-ec4b-5913-9a40-c503ca41b9a6
-- title:
--   Bit-array encoding, decoding, and flat serialization of sparse DAGs
-- statement:
--   Defines Boolean-array encodings for finite indices, node operations, live-set characteristic vectors, and complete array-encoded DAGs. Decoding checks prescribed widths, one-hot index fields, operation/live-array sizes, and the explicit DAG live-set validity conditions; the flat format orders root bits, node records, then live rows. Its trace functions count the listed list/array conversions, scans, and construction charges in their explicit abstract model, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_ab.hex_52.Def_FbddLow_InstrumentedScan

@[expose] public section

namespace FbddLow

/-- A concrete bit vector stored as an array of Boolean bits. -/
abbrev BitWord := Array Bool

/-- Fixed-width one-hot encoding of a finite index. -/
def encodeFinBits {N : ℕ} (i : Fin N) : BitWord :=
  Array.ofFn (fun j : Fin N => decide (j = i))

/-- Decode a one-hot vector by selecting the least set coordinate. Invalid or
non-one-hot words are rejected by the surrounding validation predicate. -/
def decodeFinBits {N : ℕ} (bits : BitWord) : Option (Fin N) :=
  let ones := Finset.univ.filter (fun i : Fin N => bits.getD i.val false)
  if hWidth : bits.size = N then
    if hCard : ones.card = 1 then
      if h : ones.Nonempty then some (ones.min' h) else none
    else
      none
  else
    none










/-- Fixed layout for a node. `isTest` selects the constructor; inactive fields
are still concrete bits (all zero on encoded leaves). -/
structure NodeBits (n s : ℕ) where
  isTest : Bool
  outValue : Bool
  varBits : BitWord
  low : BitWord
  high : BitWord
  deriving Repr

/-- Encode every field of an operation in fixed-width one-hot form. -/
def encodeNodeBits {n s : ℕ} : SparseBDD.Op n s → NodeBits n s
  | .out b =>
      ⟨false, b, Array.replicate n false,
        Array.replicate s false, Array.replicate s false⟩
  | .test i l r =>
      ⟨true, false, encodeFinBits i, encodeFinBits l, encodeFinBits r⟩

/-- Decode a node, rejecting a test node if any finite-index field is not a
valid one-hot word of the prescribed width. -/
def decodeNodeBits {n s : ℕ} (b : NodeBits n s) : Option (SparseBDD.Op n s) :=
  if b.varBits.size = n ∧ b.low.size = s ∧ b.high.size = s then
    if b.isTest then do
      let i ← decodeFinBits b.varBits
      let l ← decodeFinBits b.low
      let r ← decodeFinBits b.high
      pure (.test i l r)
    else
      pure (.out b.outValue)
  else
    none














/-- Encode a finite variable subset as an explicit n-bit characteristic vector. -/
def encodeFinsetBits {n : ℕ} (A : Finset (Fin n)) : BitWord :=
  Array.ofFn (fun i : Fin n => decide (i ∈ A))

/-- Decode a live-set vector by retaining precisely its set coordinates. -/
def decodeFinsetBits {n : ℕ} (bits : BitWord) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => bits.getD i.val false)

/-- Decode one characteristic vector and charge its n coordinate reads and
the subsequent finite-set construction pass. -/
def decodeFinsetBitsTrace {n : ℕ} (bits : BitWord) :
    Finset (Fin n) × ℕ :=
  let live := decodeFinsetBits bits
  (live, n + live.card + 1)

theorem decodeFinsetBitsTrace_fst {n : ℕ} (bits : BitWord) :
    (decodeFinsetBitsTrace (n := n) bits).1 =
      decodeFinsetBits (n := n) bits := by
  rfl





theorem encodeFinsetBits_size {n : ℕ} (A : Finset (Fin n)) :
    (encodeFinsetBits A).size = n := by
  simp [encodeFinsetBits]

/-- A complete node table and live-set/root payload made only of bit arrays. -/
structure EncodedDagBits (n s : ℕ) where
  rootBits : BitWord
  opBits : Array (NodeBits n s)
  liveBits : Array BitWord

/-- Serialize every runtime field of an explicit DAG to fixed-width one-hot
index vectors, operation tag/value bits, and live-set characteristic vectors. -/
def encodeDagBits {n s : ℕ} (E : ArrayEncodedDag n s) :
    EncodedDagBits n s :=
  ⟨encodeFinBits E.root, E.opData.map encodeNodeBits,
    E.liveData.map encodeFinsetBits⟩

/-- Recursive executable decoder for node lists. -/
def decodeNodeList {n s : ℕ} : List (NodeBits n s) →
    Option (List (SparseBDD.Op n s))
  | [] => some []
  | b :: bs => do
      let op ← decodeNodeBits b
      let rest ← decodeNodeList bs
      pure (op :: rest)

/-- Decode a node array; failure means at least one test-node field was not a
valid one-hot vector. -/
def decodeNodeArray {n s : ℕ} (xs : Array (NodeBits n s)) :
    Option (Array (SparseBDD.Op n s)) :=
  (decodeNodeList xs.toList).map List.toArray



















/-- Boolean test for finite-set inclusion, implemented by scanning the actual
list of elements of the left set. -/
def finsetSubsetB {n : ℕ} (A B : Finset (Fin n)) : Bool :=
  (List.finRange n).all (fun i => decide (i ∉ A ∨ i ∈ B))













theorem finsetSubsetB_eq_true {n : ℕ} (A B : Finset (Fin n)) :
    finsetSubsetB A B = true ↔ A ⊆ B := by
  constructor
  · intro h i hi
    have hall := (List.all_eq_true.mp h) i (by simp)
    simp only [decide_eq_true_eq] at hall
    exact hall.elim (fun hnot => (hnot hi).elim) id
  · intro h
    apply List.all_eq_true.mpr
    intro i hi
    simp only [decide_eq_true_eq]
    by_cases hiA : i ∈ A
    · exact Or.inr (h hiA)
    · exact Or.inl hiA

/-- The semantic validity condition on decoded operation/live arrays. -/
def decodedArraysValid {n s : ℕ} (ops : Array (SparseBDD.Op n s))
    (live : Array (Finset (Fin n))) (j : Fin s) : Prop :=
  match ops.getD j.val (.out false) with
  | .out _ => live.getD j.val ∅ = ∅
  | .test i l r =>
      l < j ∧ r < j ∧ i ∈ live.getD j.val ∅ ∧
        live.getD l.val ∅ ⊆ (live.getD j.val ∅).erase i ∧
        live.getD r.val ∅ ⊆ (live.getD j.val ∅).erase i

/-- Executable check for one node's dependency/live-set conditions. -/
def decodedArraysValidAtB {n s : ℕ} (ops : Array (SparseBDD.Op n s))
    (live : Array (Finset (Fin n))) (j : Fin s) : Bool :=
  match ops.getD j.val (.out false) with
  | .out _ => decide (live.getD j.val ∅ = ∅)
  | .test i l r =>
      decide (l < j) && decide (r < j) &&
        decide (i ∈ live.getD j.val ∅) &&
        finsetSubsetB (live.getD l.val ∅) ((live.getD j.val ∅).erase i) &&
        finsetSubsetB (live.getD r.val ∅) ((live.getD j.val ∅).erase i)







theorem decodedArraysValidAtB_iff {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array (Finset (Fin n))) (j : Fin s) :
    decodedArraysValidAtB ops live j = true ↔ decodedArraysValid ops live j := by
  cases h : ops.getD j.val (.out false) with
  | out b => simp [decodedArraysValidAtB, decodedArraysValid, h]
  | test i l r =>
      simp [decodedArraysValidAtB, decodedArraysValid, h, finsetSubsetB_eq_true,
        and_assoc]

/-- Executable finite validation pass over every node. -/
def decodedArraysValidB {n s : ℕ} (ops : Array (SparseBDD.Op n s))
    (live : Array (Finset (Fin n))) : Bool :=
  (List.finRange s).all (fun j => decodedArraysValidAtB ops live j)













theorem decodedArraysValidB_iff {n s : ℕ}
    (ops : Array (SparseBDD.Op n s)) (live : Array (Finset (Fin n))) :
    decodedArraysValidB ops live = true ↔ ∀ j, decodedArraysValid ops live j := by
  simp [decodedArraysValidB, decodedArraysValidAtB_iff, List.mem_finRange]

/-- Check that a table contains exactly n-bit live-set vectors. -/
def liveVectorsWidthOk {n : ℕ} (xs : Array BitWord) : Bool :=
  xs.toList.all (fun bits => decide (bits.size = n))

/-- Instrument the per-vector width scan. The recursive charge counts one
width comparison and one list-cell visit per vector. -/
def liveVectorWidthListTrace {n : ℕ} : List BitWord → Bool × ℕ
  | [] => (true, 1)
  | bits :: rest =>
      let tail := liveVectorWidthListTrace (n := n) rest
      (decide (bits.size = n) && tail.1, 1 + tail.2)

theorem liveVectorWidthListTrace_fst {n : ℕ} (xs : List BitWord) :
    (liveVectorWidthListTrace (n := n) xs).1 =
      xs.all (fun bits => decide (bits.size = n)) := by
  induction xs with
  | nil => simp [liveVectorWidthListTrace]
  | cons bits xs ih => simp [liveVectorWidthListTrace, ih]



/-- Instrument the array-to-list pass as well as the width scan. -/
def liveVectorsWidthOkTrace {n : ℕ} (xs : Array BitWord) : Bool × ℕ :=
  let run := liveVectorWidthListTrace (n := n) xs.toList
  (run.1, run.2 + xs.size)

theorem liveVectorsWidthOkTrace_fst {n : ℕ} (xs : Array BitWord) :
    (liveVectorsWidthOkTrace (n := n) xs).1 =
      liveVectorsWidthOk (n := n) xs := by
  simp [liveVectorsWidthOkTrace, liveVectorWidthListTrace_fst,
    liveVectorsWidthOk]



def decodeFinsetBitsListTrace {n : ℕ} :
    List BitWord → List (Finset (Fin n)) × ℕ
  | [] => ([], 1)
  | bits :: rest =>
      let head := decodeFinsetBitsTrace (n := n) bits
      let tail := decodeFinsetBitsListTrace (n := n) rest
      (head.1 :: tail.1, 1 + head.2 + tail.2)

theorem decodeFinsetBitsListTrace_fst {n : ℕ} (xs : List BitWord) :
    (decodeFinsetBitsListTrace (n := n) xs).1 =
      xs.map (decodeFinsetBits (n := n)) := by
  induction xs with
  | nil => rfl
  | cons bits xs ih => simp [decodeFinsetBitsListTrace, decodeFinsetBitsTrace_fst, ih]





def decodeFinsetBitsArrayTrace {n : ℕ} (xs : Array BitWord) :
    Array (Finset (Fin n)) × ℕ :=
  let run := decodeFinsetBitsListTrace (n := n) xs.toList
  (run.1.toArray, xs.size + run.2 + run.1.length)

theorem decodeFinsetBitsArrayTrace_fst {n : ℕ} (xs : Array BitWord) :
    (decodeFinsetBitsArrayTrace (n := n) xs).1 =
      xs.map (decodeFinsetBits (n := n)) := by
  simp only [decodeFinsetBitsArrayTrace, Prod.fst]
  rw [decodeFinsetBitsListTrace_fst]
  ext i <;> simp





/-- Decode a complete payload, rejecting malformed widths, malformed one-hot
indices, and graphs that fail the explicit DAG/live-set validity predicate. -/
def decodeDagBits {n s : ℕ} (bits : EncodedDagBits n s) :
    Option (ArrayEncodedDag n s) :=
  if hRoot : bits.rootBits.size = s then
    if hLiveSize : bits.liveBits.size = s then
      if hLiveWidth : liveVectorsWidthOk (n := n) bits.liveBits = true then do
        let root ← decodeFinBits bits.rootBits
        let ops ← decodeNodeArray bits.opBits
        let live := bits.liveBits.map decodeFinsetBits
        if hOps : ops.size = s then
          if hLive : live.size = s then
            if hValid : decodedArraysValidB ops live = true then
              some ⟨root, ops, live, hOps, hLive,
                (decodedArraysValidB_iff ops live).mp hValid⟩
            else
              none
          else
            none
        else
          none
      else
        none
    else
      none
  else
    none



/-- Assemble already decoded DAG components while checking their declared
sizes and the verified live-set invariant. -/
def decodedDagFinish {n s : ℕ} (root : Fin s)
    (ops : Array (SparseBDD.Op n s)) (live : Array (Finset (Fin n))) :
    Option (ArrayEncodedDag n s) :=
  if hOps : ops.size = s then
    if hLive : live.size = s then
      if hValid : decodedArraysValidB ops live = true then
        some ⟨root, ops, live, hOps, hLive,
          (decodedArraysValidB_iff ops live).mp hValid⟩
      else none
    else none
  else none























/-- Fixed-order flat record for one node: tag, output bit, variable one-hot,
then low and high child one-hots. -/
def flattenNodeRecord {n s : ℕ} (b : NodeBits n s) : List Bool :=
  [b.isTest, b.outValue] ++ b.varBits.toList ++ b.low.toList ++ b.high.toList

/-- Split one fixed-width node record into its five fields. -/
def unflattenNodeRecord {n s : ℕ} (bits : List Bool) : Option (NodeBits n s) :=
  match bits with
  | tag :: value :: rest =>
      if h : rest.length = n + s + s then
        some ⟨tag, value, (rest.take n).toArray,
          ((rest.drop n).take s).toArray, (rest.drop (n + s)).toArray⟩
      else
        none
  | _ => none









/-- Flatten node records in table order. -/
def flattenNodeBitsList {n s : ℕ} : List (NodeBits n s) → List Bool
  | [] => []
  | b :: bs => flattenNodeRecord b ++ flattenNodeBitsList bs

/-- Flatten live vectors in table order. -/
def flattenWordList : List BitWord → List Bool
  | [] => []
  | b :: bs => b.toList ++ flattenWordList bs

/-- Canonical flat wire order: root bits, node records in node order, then live
vectors in node order. -/
def flattenDagBits {n s : ℕ} (bits : EncodedDagBits n s) : List Bool :=
  bits.rootBits.toList ++ flattenNodeBitsList bits.opBits.toList ++
    flattenWordList bits.liveBits.toList
def unflattenNodeBitsList {n s : ℕ} : Nat → List Bool →
    Option (List (NodeBits n s))
  | 0, bits => if bits.isEmpty then some [] else none
  | k + 1, bits => do
      let b ← unflattenNodeRecord (bits.take (2 + n + s + s))
      let rest ← unflattenNodeBitsList k (bits.drop (2 + n + s + s))
      pure (b :: rest)





def unflattenWordList (width : Nat) : Nat → List Bool → Option (List BitWord)
  | 0, bits => if bits.isEmpty then some [] else none
  | k + 1, bits => do
      let w := (bits.take width).toArray
      let rest ← unflattenWordList width k (bits.drop width)
      pure (w :: rest)






/-- Parse a single flat bitstring using the public dimensions as fixed field
widths. The root is first, followed by s node records, followed by s live rows. -/
def unflattenDagBits {n s : ℕ} (flat : List Bool) :
    Option (EncodedDagBits n s) :=
  if flat.length = s + s * (2 + n + s + s) + s * n then
    let root := (flat.take s).toArray
    let rest := flat.drop s
    let nodeStream := rest.take (s * (2 + n + s + s))
    let liveStream := rest.drop (s * (2 + n + s + s))
    do
      let ops ← unflattenNodeBitsList (n := n) (s := s) s nodeStream
      let lives ← unflattenWordList n s liveStream
      pure ⟨root, ops.toArray, lives.toArray⟩
  else
    none

















/-- Decode a flat wire payload to a semantically valid array DAG. -/
def decodeFlatDagBits {n s : ℕ} (flat : List Bool) :
    Option (ArrayEncodedDag n s) :=
  (unflattenDagBits flat).bind decodeDagBits







/-- Instrumented linked-list prefix read: the counter charges one list node
for every recursive pattern match, including the terminating case. -/
def wireTakeTrace {α : Type} : List α → ℕ → List α × ℕ
  | _, 0 => ([], 1)
  | [], _ + 1 => ([], 1)
  | x :: xs, n + 1 =>
      let rest := wireTakeTrace xs n
      (x :: rest.1, rest.2 + 1)

def wireDropTrace {α : Type} : List α → ℕ → List α × ℕ
  | xs, 0 => (xs, 1)
  | [], _ + 1 => ([], 1)
  | _ :: xs, n + 1 =>
      let rest := wireDropTrace xs n
      (rest.1, rest.2 + 1)









/-- Node-record parser with explicit length, take and drop list-node charges. -/
def unflattenNodeRecordTrace {n s : ℕ} (bits : List Bool) :
    Option (NodeBits n s) × ℕ :=
  match bits with
  | tag :: value :: rest =>
      if h : rest.length = n + s + s then
        let v := wireTakeTrace rest n
        let rem := wireDropTrace rest n
        let l := wireTakeTrace rem.1 s
        let r := wireDropTrace rest (n + s)
        (some ⟨tag, value, v.1.toArray, l.1.toArray, r.1.toArray⟩,
          rest.length + 3 + v.2 + rem.2 + l.2 + r.2 +
            v.1.length + l.1.length + r.1.length)
      else
        (none, rest.length + 3)
  | _ => (none, 1)



def unflattenNodeBitsListTrace {n s : ℕ} :
    ℕ → List Bool → Option (List (NodeBits n s)) × ℕ
  | 0, bits => (if bits.isEmpty then some [] else none, 1)
  | k + 1, bits =>
      let chunk := wireTakeTrace bits (2 + n + s + s)
      let rest := wireDropTrace bits (2 + n + s + s)
      let node := unflattenNodeRecordTrace (n := n) (s := s) chunk.1
      let tail := unflattenNodeBitsListTrace k rest.1
      (do
        let b ← node.1
        let xs ← tail.1
        pure (b :: xs),
        1 + chunk.2 + rest.2 + node.2 + tail.2)










def unflattenWordListTrace (width : ℕ) :
    ℕ → List Bool → Option (List BitWord) × ℕ
  | 0, bits => (if bits.isEmpty then some [] else none, 1)
  | k + 1, bits =>
      let chunk := wireTakeTrace bits width
      let rest := wireDropTrace bits width
      let tail := unflattenWordListTrace width k rest.1
      (do
        let xs ← tail.1
        pure (chunk.1.toArray :: xs),
        1 + chunk.2 + rest.2 + tail.2)







def unflattenDagBitsTrace {n s : ℕ} (flat : List Bool) :
    Option (EncodedDagBits n s) × ℕ :=
  if flat.length = s + s * (2 + n + s + s) + s * n then
    let root := wireTakeTrace flat s
    let rest := wireDropTrace flat s
    let nodeStream := wireTakeTrace rest.1 (s * (2 + n + s + s))
    let liveStream := wireDropTrace rest.1 (s * (2 + n + s + s))
    let ops := unflattenNodeBitsListTrace (n := n) (s := s) s nodeStream.1
    let lives := unflattenWordListTrace n s liveStream.1
    let result := do
      let opList ← ops.1
      let liveList ← lives.1
      pure ⟨root.1.toArray, opList.toArray, liveList.toArray⟩
    let conversions := match ops.1, lives.1 with
      | some opList, some liveList => opList.length + liveList.length
      | _, _ => 0
    (result, flat.length + 1 + root.2 + rest.2 + nodeStream.2 +
      liveStream.2 + ops.2 + lives.2 + root.1.length + conversions)
  else
    (none, flat.length + 1)


















































end FbddLow


