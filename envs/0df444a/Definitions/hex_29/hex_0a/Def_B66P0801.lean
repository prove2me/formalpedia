-- Prove2me | Definitions.hex_29.hex_0a.Def_B66P0801
-- name    : B66P0801
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:33:39.675883+00:00
-- url     : https://prove2.me/theorems/290a7264-63ef-521b-92d2-1e2095faf9cd
-- title:
--   Signed 2-CNF projected-counting tables
-- statement:
--   Definitions of legal nice decompositions, signed residual clauses, the cached binary skeleton and ternary state recurrences, arithmetic work, and direct existential projection counts.
-- source:
--   Formalized research result, inventory entry P08-01.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
noncomputable section

namespace SignedTwoCNF

abbrev Lit (V : Type) := V × Bool
abbrev Clause (V : Type) := Finset (Lit V)
abbrev Formula (V : Type) := Finset (Clause V)

def litSat {V : Type} (x : V → Bool) (l : Lit V) : Prop := x l.1 = l.2

def clauseSat {V : Type} (x : V → Bool) (c : Clause V) : Prop :=
  ∃ l ∈ c, litSat x l

def sat {V : Type} (x : V → Bool) (F : Formula V) : Prop :=
  ∀ c ∈ F, clauseSat x c

def positive {V : Type} (a : V) : Lit V := (a, true)
def negative {V : Type} (a : V) : Lit V := (a, false)

def hasBoth {V : Type} (c : Clause V) (a : V) : Prop :=
  positive a ∈ c ∧ negative a ∈ c

def tautological {V : Type} (c : Clause V) : Prop :=
  ∃ a, hasBoth c a

def cleanFormula {V : Type} (F : Formula V) : Formula V := by
  classical
  exact F.filter fun c => decide (¬ tautological c)

def auxFree {V : Type} (a : V) (c : Clause V) : Prop :=
  positive a ∉ c ∧ negative a ∉ c

def posParent {V : Type} (a : V) (c : Clause V) : Prop :=
  positive a ∈ c ∧ negative a ∉ c

def negParent {V : Type} (a : V) (c : Clause V) : Prop :=
  negative a ∈ c ∧ positive a ∉ c

def eraseAux {V : Type} [DecidableEq V] (a : V) (c : Clause V) : Clause V :=
  (c.erase (positive a)).erase (negative a)

def resolvent {V : Type} [DecidableEq V] (a : V) (p n : Clause V) : Clause V :=
  eraseAux a p ∪ eraseAux a n

/-- One-step Davis–Putnam elimination after removing tautological input clauses.
Every produced resolvent is formed from complementary signed occurrences of `a`. -/
def eliminate {V : Type} [DecidableEq V] (a : V) (F : Formula V) : Formula V := by
  classical
  let G := cleanFormula F
  let keep := G.filter fun c => decide (auxFree a c)
  let pos := G.filter fun c => decide (posParent a c)
  let neg := G.filter fun c => decide (negParent a c)
  exact keep ∪ (pos ×ˢ neg).image fun pair => resolvent a pair.1 pair.2

/-- The precomputed set of genuine binary clauses in a formula. -/
def binaryPart {V : Type} (F : Formula V) : Formula V :=
  F.filter fun c => decide (c.card = 2)

/-- The true binary resolvents are determined solely by pairs in the old binary part. -/
def binaryResolvents {V : Type} [DecidableEq V] (a : V) (F : Formula V) : Formula V := by
  classical
  let G := binaryPart (cleanFormula F)
  let pos := G.filter fun c => decide (posParent a c)
  let neg := G.filter fun c => decide (negParent a c)
  exact (pos ×ˢ neg).image fun pair => resolvent a pair.1 pair.2

end SignedTwoCNF

open scoped BigOperators
noncomputable section

/-!
A three-state coordinate has a bottom element and two incomparable signed
values.  `TriProd h` is the finite product of `h` such coordinates.
-/

namespace TernaryJoin

inductive SignState where
  | none
  | pos
  | neg
  deriving DecidableEq

instance : Fintype SignState :=
  ⟨{.none,.pos,.neg},by intro x; cases x <;> simp⟩

abbrev TriProd : Nat → Type
  | 0 => Unit
  | n + 1 => SignState × TriProd n

instance (n : Nat) : Fintype (TriProd n) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
      letI : Fintype (TriProd n) := ih
      exact inferInstance

instance (n : Nat) : DecidableEq (TriProd n) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
      letI : DecidableEq (TriProd n) := ih
      exact inferInstance

abbrev Table (h : Nat) := TriProd h → ℤ

/- One positive zeta pass: recursively transform each of the three slices,
   then add the bottom slice into each signed slice. -/
def zeta : {h : Nat} → Table h → Table h
  | 0, f => f
  | n + 1, f => fun s =>
      let z0 := zeta (fun t => f (.none, t))
      let zp := zeta (fun t => f (.pos, t))
      let zn := zeta (fun t => f (.neg, t))
      match s.1 with
      | .none => z0 s.2
      | .pos => zp s.2 + z0 s.2
      | .neg => zn s.2 + z0 s.2

/- Inverse pass subtracts the bottom slice from both signed slices, and then
   recursively inverts each tail dimension. -/
def mobius : {h : Nat} → Table h → Table h
  | 0, f => f
  | n + 1, f => fun s =>
      let m0 := mobius (fun t => f (.none, t))
      let mp := mobius (fun t => f (.pos, t) - f (.none, t))
      let mn := mobius (fun t => f (.neg, t) - f (.none, t))
      match s.1 with
      | .none => m0 s.2
      | .pos => mp s.2
      | .neg => mn s.2

def fastJoin {h : Nat} (f g : Table h) : Table h := mobius (fun t => zeta f t*zeta g t)

/- Each dimension performs exactly two additions (or subtractions) per tail
state, in addition to recursively processing the three slices. -/
def passOps : Nat → Nat
  | 0 => 0
  | n + 1 => 3 * passOps n + 2 * 3 ^ n

def joinOps (h : Nat) : Nat := 3 * passOps h + 3^h

end TernaryJoin

open scoped BigOperators

namespace ProjectedHistogram

noncomputable def pushTable {S T : Type} [Fintype S]
    (f : S→ℤ) (step : S→Option T) (t : T) : ℤ := by
  classical
  exact ∑ s, if step s=some t then f s else 0

end ProjectedHistogram

namespace SignedTwoCNF

open TernaryJoin

section Finite
variable {V : Type} [Fintype V] [DecidableEq V]

def signOf (F : Formula V) (a : V) : SignState :=
  if {positive a} ∈ F then .pos else if {negative a} ∈ F then .neg else .none

end Finite

end SignedTwoCNF

namespace SignedTwoCNF

/-- A rooted nice decomposition with an explicit node that assigns each
clause to a bag containing both of its variables. -/
inductive Decomposition (V : Type) where
  | leaf
  | introduce (a : V) (sub : Decomposition V)
  | clause (c : Clause V) (sub : Decomposition V)
  | forget (a : V) (sub : Decomposition V)
  | join (left right : Decomposition V)

variable {V : Type} [DecidableEq V]

namespace Decomposition

def bag : Decomposition V→Finset V
  | .leaf => ∅
  | .introduce a t => insert a (bag t)
  | .clause _ t => bag t
  | .forget a t => (bag t).erase a
  | .join t _ => bag t

def seen : Decomposition V→Finset V
  | .leaf => ∅
  | .introduce a t => insert a (seen t)
  | .clause _ t => seen t
  | .forget _ t => seen t
  | .join t u => seen t ∪ seen u

def clauseFits (c : Clause V) (W : Finset V) : Prop :=
  ∀ l∈c, l.1∈W

def formula : Decomposition V→Formula V
  | .leaf => ∅
  | .introduce _ t | .forget _ t => formula t
  | .clause c t => insert c (formula t)
  | .join t u => formula t ∪ formula u

/-- At a join, the active bag is exactly the intersection of variables in
both subtree domains, so independent forgotten assignments never overlap. -/
def valid : Decomposition V→Prop
  | .leaf => True
  | .introduce a t => valid t ∧ a∉seen t
  | .clause c t => valid t ∧ c.card≤2 ∧ clauseFits c (bag t)
  | .forget a t => valid t ∧ a∈bag t
  | .join t u => valid t ∧ valid u ∧ bag t=bag u ∧ seen t∩seen u=bag t

def substitute (orig x : V→Bool) (c : Clause V) : Formula V :=
  if ∃ l∈c, orig l.1=true ∧ x l.1=l.2 then ∅
  else {c.filter fun l=>orig l.1=false}

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Decomposition

def originalVars (orig : V→Bool) (S : Finset V) : Finset V := S.filter (fun i=>orig i=true)

def auxiliaryVars (orig : V→Bool) (S : Finset V) : Finset V := S.filter (fun i=>orig i=false)

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

open TernaryJoin

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev BoundaryValues (orig : V→Bool) (t : Decomposition V) := ↥(originalVars orig (bag t)) → Bool
abbrev BoundaryUnits (orig : V→Bool) (t : Decomposition V) := ↥(auxiliaryVars orig (bag t)) → SignState
abbrev InteriorValues (orig : V→Bool) (t : Decomposition V) := ↥(originalVars orig (seen t \ bag t)) → Bool

def decodeKey {orig : V→Bool} {t : Decomposition V} (s : BoundaryUnits orig t) : V→SignState :=
  fun v=>if h:v∈auxiliaryVars orig (bag t) then s ⟨v,h⟩ else .none

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

variable {V : Type} [DecidableEq V]

def restrictAssign {A B : Finset V} {S : Type} (h : A⊆B) (f : ↥B→S) : ↥A→S :=
  fun a=>f ⟨a.val,h a.2⟩

end Decomposition
end SignedTwoCNF

namespace TernaryJoin

/-- Ordered dimension vector used by the shared ternary transform. -/
def functionAsTuple : (n : ℕ)→(Fin n→SignState) ≃ TriProd n
  | 0 => {
      toFun := fun _=>()
      invFun := fun _=>Fin.elim0
      left_inv := fun _=>by funext i; exact Fin.elim0 i
      right_inv := fun s=>by cases s; rfl }
  | n+1 => (Fin.consEquiv (fun _ : Fin (n+1)=>SignState)).symm.trans
      (Equiv.prodCongr (Equiv.refl SignState) (functionAsTuple n))

end TernaryJoin

namespace SignedTwoCNF
namespace Decomposition

open TernaryJoin

variable {V : Type} [DecidableEq V]

noncomputable def tupleOrder (orig : V→Bool) (t : Decomposition V) :
    BoundaryUnits orig t ≃ TriProd (auxiliaryVars orig (bag t)).card :=
  (Equiv.arrowCongr (Finset.equivFin (auxiliaryVars orig (bag t))) (Equiv.refl SignState)).trans
    (functionAsTuple (auxiliaryVars orig (bag t)).card)

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

open TernaryJoin ProjectedHistogram

variable {V : Type} [Fintype V] [DecidableEq V]

def equalDomains {A B : Finset V} {H : Type} (eq : A=B) : (↥A→H) ≃ (↥B→H) :=
  Equiv.arrowCongr (Equiv.subtypeEquivRight (fun v=>by rw [eq])) (Equiv.refl H)

def alignOriginal {orig : V→Bool} {t u : Decomposition V} (same : bag t=bag u) :
    BoundaryValues orig t ≃ BoundaryValues orig u := equalDomains (congrArg (originalVars orig) same)

noncomputable def alignTuple (orig : V→Bool) {t u : Decomposition V} (same : bag t=bag u) :
    BoundaryUnits orig u ≃ TriProd (auxiliaryVars orig (bag t)).card :=
  (equalDomains (congrArg (auxiliaryVars orig) same.symm)).trans (tupleOrder orig t)

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

open ProjectedHistogram TernaryJoin

variable {V : Type} [Fintype V] [DecidableEq V]

def valueAtBoundary {orig : V→Bool} {t : Decomposition V} (b : BoundaryValues orig t) : V→Bool :=
  fun v=>if h:v∈originalVars orig (bag t) then b ⟨v,h⟩ else false

def introBoundary {orig : V→Bool} {a : V} {t : Decomposition V} :
    BoundaryValues orig (.introduce a t)→BoundaryValues orig t :=
  restrictAssign (fun _ m=>let ⟨M,O⟩ := Finset.mem_filter.1 m
    Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem M,O⟩)

def introduceStep (orig : V→Bool) (a : V) (t : Decomposition V)
    (s : BoundaryUnits orig t) : Option (BoundaryUnits orig (.introduce a t)) :=
  some (fun i=>decodeKey s i.val)

theorem original_forget_aux {orig : V→Bool} (a : V) (t : Decomposition V) (O : orig a=false) :
    originalVars orig (bag (.forget a t))=originalVars orig (bag t) := by
  ext v
  by_cases eq : v=a <;> simp [originalVars,bag,eq,O]

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

open TernaryJoin ProjectedHistogram

variable {V : Type} [Fintype V] [DecidableEq V]

theorem auxiliary_forget_orig {orig : V→Bool} (a : V) (t : Decomposition V) (O : orig a=true) :
    auxiliaryVars orig (bag (.forget a t))=auxiliaryVars orig (bag t) := by
  ext v
  by_cases eq : v=a <;> simp [auxiliaryVars,bag,eq,O]

def olderBoundary {orig : V→Bool} {a : V} {t : Decomposition V}
    (b : BoundaryValues orig (.forget a t)) (value : Bool) : BoundaryValues orig t :=
  fun v=>if h:v.val=a then value else b ⟨v.val,
    let ⟨M,O⟩ := Finset.mem_filter.1 v.2
    Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨h,M⟩,O⟩⟩

end Decomposition
end SignedTwoCNF

namespace TernaryJoin

open scoped BigOperators

def Within {h : Nat} (K : ℤ) (f : Table h) : Prop := ∀ i,0≤f i ∧ f i≤K

/-- Bound all input/output table entries and recursively materialized
slice-transform outputs, not just the final zeta value. -/
def forwardTrace : {h : Nat}→ℤ→Table h→Prop
  | 0, K, f => Within K f
  | n+1, K, f => Within K f ∧ Within K (zeta f) ∧
      ∀ c : SignState, @forwardTrace n K (fun t=>f (c,t))

def inverseSlice {h : Nat} (f : Table (h+1)) (c : SignState) : Table h :=
  match c with
  | .none => fun s=>f (.none,s)
  | .pos => fun s=>f (.pos,s)-f (.none,s)
  | .neg => fun s=>f (.neg,s)-f (.none,s)

/-- The inverse trace includes subtraction outputs, each passed as an
input to the next recursive stage. -/
def inverseTrace : {h : Nat}→ℤ→Table h→Prop
  | 0, K, f => Within K f
  | n+1, K, f => Within K f ∧ Within K (mobius f) ∧
      ∀ c : SignState, @inverseTrace n K (inverseSlice f c)

end TernaryJoin

namespace ProjectedHistogram

open TernaryJoin

variable {A B : Type} [Fintype A] [Fintype B]

end ProjectedHistogram

namespace SignedTwoCNF
namespace Decomposition

open ProjectedHistogram TernaryJoin

variable {V : Type} [Fintype V] [DecidableEq V]

def updateSkeleton (orig : V→Bool) (a : V) (S : Formula V) : Formula V :=
  if orig a then S else binaryPart (cleanFormula (eliminate a S))

def unitsInside {orig : V→Bool} {t : Decomposition V} (s : BoundaryUnits orig t) : Formula V :=
  ((auxiliaryVars orig (bag t)).attach.filter fun a=>s a≠.none).image
    (fun a=>({(a.val,decide (s a=.pos))}:Clause V))

def localKey (orig : V→Bool) (t : Decomposition V) (F : Formula V) : Option (BoundaryUnits orig t) :=
  let C := cleanFormula F
  if (∅:Clause V)∉C ∧ ∀ a∈auxiliaryVars orig (bag t),¬({positive a}∈C ∧ {negative a}∈C) then
    some (fun a=>signOf C a.val)
  else none

def evalClauseStep (orig : V→Bool) (t : Decomposition V) (c : Clause V)
    (S : Formula V) (b : BoundaryValues orig t) (s : BoundaryUnits orig t) : Option (BoundaryUnits orig (.clause c t)) :=
  localKey orig (.clause c t) (substitute orig (valueAtBoundary b) c ∪ (S∪unitsInside s))

def evalForgetStep (orig : V→Bool) (a : V) (t : Decomposition V) (S : Formula V)
    (s : BoundaryUnits orig t) : Option (BoundaryUnits orig (.forget a t)) :=
  localKey orig (.forget a t) (eliminate a (S∪unitsInside s))

/-- Dense table semantics. A push is implemented by one scatter per child
address, suppressing rejected transitions; joins materialize the transform
slices once. The stored binary part is passed upward, never recomputed. -/
structure BagData (orig : V→Bool) (t : Decomposition V) where
  skeleton : Formula V
  entries : BoundaryValues orig t→BoundaryUnits orig t→ℤ

noncomputable def evaluate (orig : V→Bool) : (t : Decomposition V)→valid t→BagData orig t
  | .leaf, _ => ⟨∅,fun _ _=>1⟩
  | .introduce a t, ok =>
      let E := evaluate orig t ok.1
      ⟨E.skeleton,fun b=>pushTable (E.entries (introBoundary b)) (introduceStep orig a t)⟩
  | .clause c t, ok =>
      let E := evaluate orig t ok.1
      ⟨binaryPart (cleanFormula (substitute orig (fun _=>false) c))∪E.skeleton,
        fun b=>pushTable (E.entries b) (evalClauseStep orig t c E.skeleton b)⟩
  | .forget a t, ok =>
      let E := evaluate orig t ok.1
      ⟨updateSkeleton orig a E.skeleton,fun b s=>
        if h : orig a=true then
          let r := equalDomains (auxiliary_forget_orig a t h) s
          E.entries (olderBoundary b false) r+E.entries (olderBoundary b true) r
        else pushTable (E.entries (equalDomains (original_forget_aux a t (Bool.eq_false_of_not_eq_true h)) b))
          (evalForgetStep orig a t E.skeleton) s⟩
  | .join t u, ok =>
      let L := evaluate orig t ok.1
      let R := evaluate orig u ok.2.1
      let same := ok.2.2.1
      ⟨L.skeleton∪R.skeleton,fun b s=>fastJoin
        (fun l=>L.entries b ((tupleOrder orig t).symm l))
        (fun r=>R.entries (alignOriginal same b) ((alignTuple orig same).symm r))
        (tupleOrder orig t s)⟩

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

open ProjectedHistogram TernaryJoin

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Width is the maximum bag cardinality, not treewidth minus one. -/
def bagWidth : Decomposition V→Nat
  | .leaf => 0
  | .introduce a t => max (bag (.introduce a t)).card (bagWidth t)
  | .clause _ t => bagWidth t
  | .forget a t => max (bag (.forget a t)).card (bagWidth t)
  | .join t u => max (bagWidth t) (bagWidth u)

def nodeCount : Decomposition V→Nat
  | .leaf => 1
  | .introduce _ t | .clause _ t | .forget _ t => nodeCount t+1
  | .join t u => nodeCount t+nodeCount u+1

def valueCount (orig : V→Bool) (t : Decomposition V) : Nat := 2^(originalVars orig (bag t)).card
def signCount (orig : V→Bool) (t : Decomposition V) : Nat := (auxiliaryVars orig (bag t)).card
def slots (orig : V→Bool) (t : Decomposition V) : Nat := valueCount orig t * 3^signCount orig t

/-- Arithmetic on materialized counting tables. Scatter has at most one
addition per source entry, even if different sources share a destination.
The join charge counts each butterfly once, on equally ordered slices. -/
def arithmeticWork (orig : V→Bool) : Decomposition V→Nat
  | .leaf => 0
  | .introduce a t => arithmeticWork orig t + valueCount orig (.introduce a t)*3^signCount orig t
  | .clause _ t => arithmeticWork orig t + slots orig t
  | .forget _ t => arithmeticWork orig t + slots orig t
  | .join t u => arithmeticWork orig t + arithmeticWork orig u + valueCount orig t*joinOps (signCount orig t)

def projectionSize (orig : V→Bool) := (originalVars orig (Finset.univ : Finset V)).card

/-- The actual join's two forward transforms, pointwise products and all
intermediate inverse subtraction outputs obey the same bound. -/
def joinFits (orig : V→Bool) (t u : Decomposition V) (ok : valid (.join t u))
    (b : BoundaryValues orig t) (K : ℤ) : Prop :=
  let L := fun p=>(evaluate orig t ok.1).entries b ((tupleOrder orig t).symm p)
  let R := fun p=>(evaluate orig u ok.2.1).entries (alignOriginal ok.2.2.1 b) ((alignTuple orig ok.2.2.1).symm p)
  forwardTrace K L ∧ forwardTrace K R ∧ inverseTrace K (fun p=>zeta L p*zeta R p)

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

open ProjectedHistogram TernaryJoin

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev ProjectedAssignment (orig : V→Bool) := ↥(originalVars orig (Finset.univ : Finset V))→Bool

noncomputable def projectedCount (orig : V→Bool) (t : Decomposition V) : ℤ := by
  classical
  exact ∑ x : ProjectedAssignment orig,
    if ∃ y : V→Bool, sat y (formula t) ∧ ∀ a : (originalVars orig Finset.univ),y a.val=x a then 1 else 0

end Decomposition
end SignedTwoCNF


