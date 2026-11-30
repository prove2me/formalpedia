-- Prove2me | Definitions.hex_a4.hex_c8.Def_B66P0302
-- name    : B66P0302
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:38:37.177438+00:00
-- url     : https://prove2.me/theorems/a4c8a3e6-fe28-51c8-98c8-b903125ce26e
-- title:
--   Binary four-point incidence repairs in a quotient-layer model
-- statement:
--   A binary affine space with a fixed six-point base, plus zero-sum four-point incidence rows, the no-single-layer repair predicate and the finite family of minimum-size supports.
-- source:
--   Formalized research result, inventory entry P03-02.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

namespace P0302

/- The six base points are represented by their four-bit coordinates
   0, 1, 2, 4, 8, 15.  An edge mask records the two base-point indices
   whose xor is the given difference (indices 0 through 5). -/
def basePoints : Fin 6 → Fin 16
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 8
  | ⟨5, _⟩ => 15

def edgeMask (d : Nat) : Nat :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    if i.val < j.val ∧ ((basePoints i).val ^^^ (basePoints j).val = d)
    then 2 ^ i.val + 2 ^ j.val else 0

def xorDifference (d e : Fin 16) : Nat :=
  d.val ^^^ e.val

/-- Two ordered differences qualify when each is an actual base edge and
    their three differences have pairwise disjoint base-edge endpoints. -/
def matchingDifferences (d e : Fin 16) : Bool :=
  (edgeMask d.val != 0) && (edgeMask e.val != 0) &&
    (edgeMask (xorDifference d e) != 0) &&
    (edgeMask d.val &&& edgeMask e.val == 0) &&
    (edgeMask d.val &&& edgeMask (xorDifference d e) == 0) &&
    (edgeMask e.val &&& edgeMask (xorDifference d e) == 0)

def matchingDifferencePairs : Finset (Fin 16 × Fin 16) :=
  Finset.univ.filter (fun p => matchingDifferences p.1 p.2)

def xor16 (a b : Fin 16) : Fin 16 :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n:=4) a.isLt b.isLt⟩

abbrev LayerLabel (q : ℕ) := Fin (2^q)

def zeroLayer (q : ℕ) : LayerLabel q := ⟨0,Nat.two_pow_pos _⟩

def sumLayer {q : ℕ} (u v : LayerLabel q) : LayerLabel q :=
  ⟨u.val ^^^ v.val,Nat.xor_lt_two_pow u.isLt v.isLt⟩

abbrev RawPoint := ℕ×ℕ

def pointXor (p q : RawPoint) : RawPoint := (p.1^^^q.1,p.2^^^q.2)

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def subsetParities : List ℕ→List ℕ
  | [] => [0]
  | r::rs => let s := subsetParities rs; s ++ s.map (fun u=>u^^^r)

def rawBase : List RawPoint := [(0,0),(1,0),(2,0),(4,0),(8,0),(15,0)]

def rawPointAt (xs : List RawPoint) (i : ℕ) : RawPoint := ((rawBase++xs)[i]?).getD (0,0)

def quads (n : ℕ) : List Quad :=
  let r := List.range n
  r.flatMap fun i => (r.filter (i<·)).flatMap fun j =>
    (r.filter (j<·)).flatMap fun k => (r.filter (k<·)).map fun l=>(i,j,k,l)

def allows (layer : Option ℕ) (p : RawPoint) : Bool :=
  match layer with
  | none => true
  | some l => (p.2==0)||(p.2==l)

def allInLayer (xs : List RawPoint) (layer : Option ℕ) (t : Quad) : Bool :=
  let (i,j,k,l) := t
  allows layer (rawPointAt xs i) && allows layer (rawPointAt xs j) &&
    allows layer (rawPointAt xs k) && allows layer (rawPointAt xs l)

def quadSum (z : ℕ→RawPoint) (t : Quad) : RawPoint :=
  let (i,j,k,l) := t
  pointXor (pointXor (z i) (z j)) (pointXor (z k) (z l))

def quadMask (t : Quad) : ℕ :=
  let (i,j,k,l) := t
  2^i+2^j+2^k+2^l

def rawRows (xs : List RawPoint) (layer : Option ℕ) : List ℕ :=
  ((quads (6+xs.length)).filter fun t=>(quadSum (rawPointAt xs) t == (0,0)) && allInLayer xs layer t).map quadMask

def repairs (xs : List RawPoint) (layer : Option ℕ := none) : Bool :=
  (subsetParities (rawRows xs layer)).contains 63

def hasSingleLayerRepair (xs : List RawPoint) : Bool := xs.any fun x=>repairs xs (some x.2)

def crossRepairs (xs : List RawPoint) : Bool := repairs xs none && !hasSingleLayerRepair xs

abbrev Ambient (q : ℕ) := Fin 16×LayerLabel q

def ambientSum {q : ℕ} (x y : Ambient q) : Ambient q := (xor16 x.1 y.1,sumLayer x.2 y.2)

def baseSupport (q : ℕ) : Finset (Ambient q) := Finset.univ.image (fun i=> (basePoints i,zeroLayer q))

def IsAmbientAffine {q : ℕ} (e : Equiv.Perm (Ambient q)) : Prop :=
  ∀ x y z,e (ambientSum (ambientSum x y) z)=ambientSum (ambientSum (e x) (e y)) (e z)

def contiguousLayers : List ℕ → Bool
  | [] => true
  | a::tail => decide (tail.Pairwise (fun b c=>c=a→b=a)) && contiguousLayers tail

def layerBlockOrder (ls : List ℕ) : Bool :=
  decide (ls.Pairwise (fun a b=>ls.count b≤ls.count a)) && contiguousLayers ls

def rawAmbient {q : ℕ} (p : Ambient q) : RawPoint := (p.1.val,p.2.val)

/-- The support is outside the base layer. Index its points by consecutive
layers, largest first, and consider all four-point zero sums, with row
addition given by symmetric difference. The target is the six base
points, and no single exterior layer may already reach it. -/
def CrossRepairSupport {q : ℕ} (s : Finset (Ambient q)) : Prop :=
  ∃ xs : List (Ambient q), xs.toFinset=s ∧ xs.Nodup ∧
    (∀ p∈xs,p.2≠zeroLayer q) ∧ layerBlockOrder ((xs.map rawAmbient).map Prod.snd)=true ∧
    crossRepairs (xs.map rawAmbient)=true

/-- Unordered five-point cross-layer repair supports in quotient dimension `q`. -/
noncomputable def fiveRepairSupports (q : ℕ) : Finset (Finset (Ambient q)) := by
  classical
  exact Finset.univ.filter (fun s=>s.card=5 ∧ CrossRepairSupport s)

end P0302


