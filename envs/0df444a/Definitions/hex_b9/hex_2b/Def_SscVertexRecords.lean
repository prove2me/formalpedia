-- Prove2me | Definitions.hex_b9.hex_2b.Def_SscVertexRecords
-- name    : SscVertexRecords
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:52.38876+00:00
-- url     : https://prove2.me/theorems/b92b772d-9286-5d61-8c15-728e136b707f
-- title:
--   Tagged vertex and graph tape records for active recursion frames
-- statement:
--   Original indices and immutable packet descriptors form self-delimiting vertex records. A graph frame stores its dimensions, ordered port lists and vertices on a binary tape. Polynomial budgets bound individual records and whole frames.

import Definitions.hex_c4.hex_7e.Def_SscFiniteCalls
import Definitions.hex_cb.hex_4c.Def_SscPacketCodec
import Definitions.hex_3a.hex_31.Def_SscPacketNumbering

namespace Ssc.D1

theorem TapeCodec.natural_exact : TapeCodec.natural.Exact := by
  intro x rest
  induction x with
  | zero => rfl
  | succ x ih =>
    change Ssc.D1.TapeCodec.unaryRead ((List.replicate (x+1) true++[false])++rest)=_
    rw [List.replicate_succ]
    change (Ssc.D1.TapeCodec.unaryRead ((List.replicate x true++[false])++rest)).map _=_
    change Ssc.D1.TapeCodec.unaryRead ((List.replicate x true++[false])++rest)=_ at ih
    rw [ih]
    rfl

theorem TapeCodec.natural_size (i : ℕ) : (TapeCodec.natural.write i).length=i+1 := by simp [TapeCodec.natural]

/-- An original vertex is identified by its side and index. A new vertex owns the data
of a single creation call. Retaining a vertex never introduces another level of evaluation. -/
inductive VertexRecord (l r d k : ℕ) where
  | left (i : Fin l)
  | right (i : Fin r)
  | packet (birth modes : ℕ) (data : PacketTable (SampleBlock d k birth) modes)

namespace VertexRecord

variable {l r d k : ℕ}

def write : VertexRecord l r d k → List Bool
  | .left i => false::false::TapeCodec.natural.write i.val
  | .right i => false::true::TapeCodec.natural.write i.val
  | .packet v m T => true::(TapeCodec.natural.write v++(TapeCodec.natural.write m++
      (TapeCodec.packet (TapeCodec.block d k v) m).write T))

def parse (l r d k : ℕ) : List Bool → Option (VertexRecord l r d k × List Bool)
  | false::false::raw => do
    let (i,rest) ← TapeCodec.natural.parse raw
    if h : i<l then return (.left ⟨i,h⟩,rest) else none
  | false::true::raw => do
    let (i,rest) ← TapeCodec.natural.parse raw
    if h : i<r then return (.right ⟨i,h⟩,rest) else none
  | true::raw => do
    let (v,next) ← TapeCodec.natural.parse raw
    let (m,more) ← TapeCodec.natural.parse next
    let (t,rest) ← (TapeCodec.packet (TapeCodec.block d k v) m).parse more
    return (.packet v m t,rest)
  | _ => none

/-- Interpret an immutable descriptor against the original graph and fixed polynomial. -/
noncomputable def value {f : Polynomial ℤ} (mon : f.Monic) (low : ∀ v, Vector (ZMod (2^v)) (d+1))
    (root : PortNetwork (integralTower f (k+1))) : VertexRecord root.left root.right d k → List Bool → integralTower f (k+1)
  | .left i, bits => root.leftEntry i bits
  | .right i, bits => root.rightEntry i bits
  | .packet v _ T, bits =>
    let ops := RingCode.tower (t:=k) v (low v)
    let scalar := RingCode.towerScalar (t:=k) (low v)
    freezeEntry mon (k+1) v (RingCode.decodeTower f v (ops.packetAt (scalar 1) T bits))

/-- Budget for any one tagged vertex record at any depth, in bits. Here E is the edge
count of the root and V is its number of vertices. The formula is polynomial in all parameters. -/
def bitBudget (s E prec d k V : ℕ) : ℕ :=
  let b := prec+64*E*s
  let modes := s*b
  let width := (k+1)*(d+1)*b
  let form := E+1+E*(2*s+1+width)
  V+3+1+(b+1)+(modes+1)+
    (modes*(b+1)+(s+1)+s*((2*s+1)+form+modes*width)+(modes+1)+modes*((b+1)+form))

/-- Allocate a packet record using the concrete row and column coefficients at its birth. -/
noncomputable def fromPacket (l r : ℕ) {K : Type} [Fintype K] [DecidableEq K] {n a groups d k v : ℕ}
    (L : TileLayout K n a groups) (low : Vector (ZMod (2^v)) (d+1)) (shift : Grid a)
    (point : SampleBlock d k v) (g : Fin groups) (key : K) (β : ModeCode (L.counts v) v) : VertexRecord l r d k :=
  let ops := RingCode.tower (t:=k) v low
  let scalar := RingCode.towerScalar (t:=k) low
  let W := L.matrixCode ops v scalar shift point
  let Q := L.rowCode ops v scalar (fun j => scalar (j:ZMod (2^v))) shift point
  .packet v _ (L.numberedPacket ops (fun j=>scalar (j:ZMod (2^v))) W Q g key β)

end VertexRecord

/-- The entries in a stored frame are interpreted in the left and right orders of its graph. -/
def PortNetwork.entryOf {A : Type} (G : PortNetwork A) : Fin G.left ⊕ Fin G.right → List Bool → A :=
  Sum.elim G.leftEntry G.rightEntry

/-- Each vertex stores its ordered port numbers followed by its tagged entry record. -/
def VertexRecord.withPorts {n l r d k : ℕ} (ports : List (Fin n)) (z : VertexRecord l r d k) : List Bool :=
  TapeCodec.natural.write ports.length++(ports.flatMap (fun i=>TapeCodec.natural.write i.val)++z.write)

def PortNetwork.frameBits {A : Type} {l r d k : ℕ} (G : PortNetwork A)
    (refs : Fin G.left ⊕ Fin G.right → VertexRecord l r d k) : List Bool :=
  TapeCodec.natural.write G.edges++(TapeCodec.natural.write G.left++(TapeCodec.natural.write G.right++
    ((List.finRange G.left).flatMap (fun i => (refs (.inl i)).withPorts (G.leftPort i))++
      (List.finRange G.right).flatMap (fun i => (refs (.inr i)).withPorts (G.rightPort i)))))

def VertexRecord.frameBudget (s C E prec d k V : ℕ) : ℕ :=
  let vertices := V+3*(C*s)*E
  let record := bitBudget s E prec d k V
  E+vertices+3+vertices*(record+1)+2*E*(E+1)

/-- Ordinary lists appear on the tape; port bounds are a property of the graph that wrote them. -/
structure RecordedGraph (l r d k : ℕ) where
  edges : ℕ
  left : List (List ℕ × VertexRecord l r d k)
  right : List (List ℕ × VertexRecord l r d k)

def VertexRecord.tapeCodec (l r d k : ℕ) : TapeCodec (VertexRecord l r d k) := ⟨write,parse l r d k⟩

def graphRowCodec (l r d k : ℕ) : TapeCodec (List ℕ × VertexRecord l r d k) :=
  TapeCodec.natural.list.pair (VertexRecord.tapeCodec l r d k)

def readFrame (l r d k : ℕ) (raw : List Bool) : Option (RecordedGraph l r d k × List Bool) := do
  let (e,a) ← TapeCodec.natural.parse raw
  let (nl,b) ← TapeCodec.natural.parse a
  let (nr,c) ← TapeCodec.natural.parse b
  let (left,leftover) ← (graphRowCodec l r d k).items nl c
  let (right,tail) ← (graphRowCodec l r d k).items nr leftover
  return (⟨e,left,right⟩,tail)

def PortNetwork.recordsOf {A : Type} {l r d k : ℕ} (G : PortNetwork A)
    (refs : Fin G.left ⊕ Fin G.right → VertexRecord l r d k) : RecordedGraph l r d k :=
  ⟨G.edges, (List.finRange G.left).map (fun i=>((G.leftPort i).map Fin.val,refs (.inl i))),
    (List.finRange G.right).map (fun i=>((G.rightPort i).map Fin.val,refs (.inr i)))⟩

end Ssc.D1


