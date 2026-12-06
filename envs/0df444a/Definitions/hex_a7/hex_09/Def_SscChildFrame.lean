-- Prove2me | Definitions.hex_a7.hex_09.Def_SscChildFrame
-- name    : SscChildFrame
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:59.496504+00:00
-- url     : https://prove2.me/theorems/a709cc1e-bf3a-52cd-8192-6373c579a62b
-- title:
--   Writing a child graph from its parent and packet tags
-- statement:
--   Computes renumbered retained rows, packet incidence lists and the complete serialized child directory.

import Definitions.hex_b2.hex_82.Def_SscChildMembership
import Definitions.hex_95.hex_c2.Def_SscDirectoryPlan

namespace Ssc.D1.ChildFrame

open WordCode WordFunction WordRecords PortDirectory ChildMembership EndpointMachine LayoutView

def dimension (col : Bool) (dir : List Bool) := if col then right dir else left dir
def sideData (col : Bool) (dir : List Bool) := if col then rtape dir else ltape dir
def selected (col : Bool) (layout : List Bool) (i g v : ℕ) := decide (vertexGroup col layout i v=g)
def keptCount (col : Bool) (dir layout : List Bool) (i g : ℕ) := (WordSelection.indices (dimension col dir) (selected col layout i g)).length

def retained (col : Bool) (dir layout : List Bool) (a i g v : ℕ) :=
  let r := PackingPair.index v (sideData col dir)
  let mapped := arrayWords (degree r) (fun j=>natWord (childId col layout a i g (edges dir) (portAt r j)))
  framed (framed (natWord (degree r)) mapped) (rest r)

def retainedSide (col : Bool) (dir layout : List Bool) (a i g : ℕ) :=
  (List.range (dimension col dir)).flatMap (fun v=>if selected col layout i g v then framed (retained col dir layout a i g v) [] else [])

def keyCount (n a : ℕ) := min (3*n) (packetCopies n a*4096^a)
def inPacket (layout : List Bool) (a i g n k j : ℕ) := decide (keyAt layout (parent layout a i g n j)=k)

def packet (dir layout tags : List Bool) (a i g k : ℕ) :=
  let n := edges dir
  let e := childCount layout a i g n
  let p := inPacket layout a i g n k
  framed (framed (natWord (WordSelection.indices e p).length) (WordSelection.table e p)) (PackingPair.index k tags)

def build (dir layout tags : List Bool) (a i g : ℕ) :=
  let e := childCount layout a i g (edges dir)
  let c := keptCount false dir layout i g+keptCount true dir layout i g
  let k := keyCount (edges dir) a
  let old := retainedSide false dir layout a i g++retainedSide true dir layout a i g
  let packets := arrayWords k (packet dir layout tags a i g)
  envelope e c k old packets

variable {t : ℕ} {d x tag : Store t→List Bool} {a i g v k j n : Store t→ℕ}

def dimWord (col : Bool) (D : Routine d) : Number (fun s=>dimension col (d s)) := by
  cases col
  · exact readLeft D
  · exact readRight D

def sideWord (col : Bool) (D : Routine d) : Routine (fun s=>sideData col (d s)) := by
  cases col
  · exact leftSide D
  · exact rightSide D

def chosen (col : Bool) (X : Routine x) (I : Number i) (G : Number g) (V : Number v) :
    Truth (fun s=>selected col (x s) (i s) (g s) (v s)) :=
  eqTest (vertex col X I V) G

noncomputable def numKept (col : Bool) (D : Routine d) (X : Routine x) (I : Number i) (G : Number g) :
    Number (fun s=>keptCount col (d s) (x s) (i s) (g s)) :=
  let pred := chosen col (lift X) (lift I) (lift G) (size (argument 0))
  (WordSelection.count pred (dimWord col D)).convert (fun s=>by simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,keptCount])

noncomputable def renumber (col : Bool) (D : Routine d) (X : Routine x) (A : Number a) (I : Number i) (G : Number g) (V : Number v) :
    Routine (fun s=>retained col (d s) (x s) (a s) (i s) (g s) (v s)) :=
  let r := selectWord (sideWord col D) V
  let cnt := degreeWord r
  let port := edgeWord (lift r) (size (argument 0))
  let addr := newId col (lift X) (lift A) (lift I) (lift G) (lift (readEdges D)) port
  let ps := writeArray addr cnt
  (framedWord (framedWord cnt ps) (tailWords r)).convert (fun s=>by
    simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,retained,PackingPair.index])

noncomputable def writeRetained (col : Bool) (D : Routine d) (X : Routine x) (A : Number a) (I : Number i) (G : Number g) :
    Routine (fun s=>retainedSide col (d s) (x s) (a s) (i s) (g s)) :=
  let pos := size (argument (0:Fin (t+1)))
  let p := chosen col (lift X) (lift I) (lift G) pos
  let row := renumber col (lift D) (lift X) (lift A) (lift I) (lift G) pos
  let emit := whenTrue p (framedWord row (literal [])) (literal [])
  (tabulate emit (dimWord col D)).convert (fun s=>by simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,retainedSide])

def numKeys (N : Number n) (A : Number a) : Number (fun s=>keyCount (n s) (a s)) :=
  let cap := times (constant 3) N
  (smaller cap (times (PlacementNumber.copies N A) (cappedPower (constant 4096) A cap))).convert (fun s=>by
    apply congrArg natWord
    exact PlacementArithmetic.clampProduct ..)

noncomputable def wireIn (X : Routine x) (A : Number a) (I : Number i) (G : Number g) (N : Number n) (K : Number k) (J : Number j) :
    Truth (fun s=>inPacket (x s) (a s) (i s) (g s) (n s) (k s) (j s)) :=
  eqTest (LayoutView.key X (parentId X A I G N J)) K

noncomputable def writePacket (D : Routine d) (X : Routine x) (T : Routine tag) (A : Number a) (I : Number i) (G : Number g) (K : Number k) :
    Routine (fun s=>packet (d s) (x s) (tag s) (a s) (i s) (g s) (k s)) :=
  let E := readEdges D
  let cnt := sizeOfChild X A I G E
  let p := wireIn (lift X) (lift A) (lift I) (lift G) (lift E) (lift K) (size (argument 0))
  let ps := framedWord (WordSelection.count p cnt) (WordSelection.collect p cnt)
  (framedWord ps (selectWord T K)).convert (fun s=>by
    simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,packet,PackingPair.index])

noncomputable def writeFrame (D : Routine d) (X : Routine x) (T : Routine tag) (A : Number a) (I : Number i) (G : Number g) :
    Routine (fun s=>build (d s) (x s) (tag s) (a s) (i s) (g s)) :=
  let size := readEdges D
  let e := sizeOfChild X A I G size
  let v := plus (numKept false D X I G) (numKept true D X I G)
  let k := numKeys size A
  let old := join (writeRetained false D X A I G) (writeRetained true D X A I G)
  let rows := writePacket (lift D) (lift X) (lift T) (lift A) (lift I) (lift G) (WordFunction.size (argument 0))
  (framedWord e (framedWord v (framedWord k (framedWord old (writeArray rows k))))).convert (fun s=>by
    simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,build,envelope])

end Ssc.D1.ChildFrame


