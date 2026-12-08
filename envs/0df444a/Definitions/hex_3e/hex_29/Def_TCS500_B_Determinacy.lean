-- Prove2me | Definitions.hex_3e.hex_29.Def_TCS500_B_Determinacy
-- name    : TCS500_B_Determinacy
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:39.623026+00:00
-- url     : https://prove2.me/theorems/3e2911da-8b6d-5033-a7f8-31bc75523e54
-- title:
--   TCS500 · Determinacy of infinite games
-- statement:
--   Defines infinite plays, strategies and the determinacy predicate in the formal game model.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-6646.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Determinacy.lean

import Definitions.hex_f0.hex_16.Def_TCS500_C_ArithmeticLogic

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupB/Determinacy.lean -/
section
namespace Atlas500.B.Determinacy
open Atlas500.GroupC
/-! First-order models may be ill-founded externally. No global well-foundedness
or choice axiom is put on their membership relation. The set operations here are
definitional expansions with uniqueness supplied by extensionality. -/
structure Model (A : Type) where
  mem : A → A → Prop
  empty : A
  pairSet : A → A → A
  union : A → A
  power : A → A
  omega : A
def Model.sub {A} (M : Model A) (x y : A) := ∀ z, M.mem z x → M.mem z y
def Model.ordPair {A} (M : Model A) (x y : A) := M.pairSet (M.pairSet x x) (M.pairSet x y)
def Model.sc {A} (M : Model A) (x : A) := M.union (M.pairSet x (M.pairSet x x))
def Model.inductiveSet {A} (M : Model A) (X : A) := M.mem M.empty X ∧ ∀ n, M.mem n X → M.mem (M.sc n) X
def Model.entry {A} (M : Model A) (G x y : A) := M.mem (M.ordPair x y) G
inductive Formula where
  | eq (i j : Nat) | mem (i j : Nat) | conj (f g : Formula) | neg (f : Formula) | ex (f : Formula)
def Formula.val {A} (M : Model A) (v : Nat → A) : Formula → Prop
  | .eq i j => v i=v j | .mem i j => M.mem (v i) (v j)
  | .conj f g => f.val M v ∧ g.val M v | .neg f => ¬f.val M v | .ex f => ∃ x, f.val M (BA.push x v)
def zf {A} (M : Model A) : Prop :=
  (∀ x y, (∀ z, M.mem z x ↔ M.mem z y) → x=y) ∧ (∀ z, ¬M.mem z M.empty) ∧
  (∀ x y z, M.mem z (M.pairSet x y) ↔ z=x ∨ z=y) ∧
  (∀ x z, M.mem z (M.union x) ↔ ∃ y, M.mem y x ∧ M.mem z y) ∧
  (∀ x z, M.mem z (M.power x) ↔ M.sub z x) ∧
  M.inductiveSet M.omega ∧ (∀ X, M.inductiveSet X → M.sub M.omega X) ∧
  (∀ x, x≠M.empty → ∃ y, M.mem y x ∧ ∀ z, M.mem z y → ¬M.mem z x) ∧
  (∀ (f : Formula) v x, ∃ y, ∀ z, M.mem z y ↔ M.mem z x ∧ f.val M (BA.push z v)) ∧
  ∀ (f : Formula) v x, let R (a b : A) := f.val M (BA.push a (BA.push b v))
    (∀ a, M.mem a x → ∃! b, R a b) → ∃ y, ∀ b, M.mem b y ↔ ∃ a, M.mem a x ∧ R a b
/-- Internal set of ordered pairs which gives exactly one value in the specified
codomain for every member of the domain. Both predicates used below are first-order. -/
def mapOn {A} (M : Model A) (f : A) (D C : A → Prop) :=
  (∀ t, M.mem t f → ∃ a b, t=M.ordPair a b ∧ D a ∧ C b) ∧
  ∀ a, D a → ∃! b, C b ∧ M.entry f a b
abbrev Nums {A} (M : Model A) := {a : A // M.mem a M.omega}
/-- The graphs of addition and multiplication must be *internal sets*. This
excludes external solutions of recurrences on a nonstandard natural-number sort. -/
structure Arithmetic {A} (M : Model A) where
  zeroNat : M.mem M.empty M.omega
  closedNat : ∀ x : Nums M, M.mem (M.sc x) M.omega
  add : Nums M → Nums M → Nums M
  mul : Nums M → Nums M → Nums M
  graph (f : Bool) : A
  represents : ∀ b (x y z : Nums M), M.entry (graph b) (M.ordPair x y) z ↔ (if b then mul x y else add x y)=z
  addZero : ∀ x, add x ⟨M.empty,zeroNat⟩=x
  addSucc : ∀ (x y : Nums M), add x ⟨M.sc y,closedNat y⟩ = ⟨M.sc (add x y),closedNat _⟩
  mulZero : ∀ x, mul x ⟨M.empty,zeroNat⟩=⟨M.empty,zeroNat⟩
  mulSucc : ∀ (x y : Nums M), mul x ⟨M.sc y,closedNat y⟩ = add (mul x y) x
def arithmetic {A} {M : Model A} (a : Arithmetic M) : RCA.Model (Nums M) :=
  ⟨⟨M.empty,a.zeroNat⟩,fun x => ⟨M.sc x,a.closedNat x⟩,a.add,a.mul,∅⟩

def DC {A} (M : Model A) := ∀ S R x, M.mem x S →
  (∀ z, M.mem z R → ∃ i j, M.mem i S ∧ M.mem j S ∧ z=M.ordPair i j) →
  (∀ i, M.mem i S → ∃ j, M.mem j S ∧ M.entry R i j) →
  ∃ f, mapOn M f (M.mem · M.omega) (M.mem · S) ∧ M.entry f M.empty x ∧
    ∀ i u v, M.mem i M.omega → M.entry f i u → M.entry f (M.sc i) v → M.entry R u v

def play {A} (M : Model A) (f : A) := mapOn M f (M.mem · M.omega) (M.mem · M.omega)
def AD {A} (M : Model A) (a : Arithmetic M) := ∀ W, (∀ f, M.mem f W → play M f) →
  ∃ (first : Bool) (σ : A),
    let turn (i : Nums M) := (∃ j, a.add j j=i) ↔ first=true
    let history (h : A) (i : Nums M) := mapOn M h (M.mem · i.val) (M.mem · M.omega)
    mapOn M σ (fun h => ∃ i, turn i ∧ history h i) (M.mem · M.omega) ∧
    ∀ f, play M f →
      (∀ i h, turn i → history h i → M.sub h f → ∀ v, M.entry σ h v → M.entry f i v) →
      (M.mem f W ↔ first=true)

def realSet {A} (M : Model A) (x : A) := M.sub x M.omega
def reducible {A} (M : Model A) (a : Arithmetic M) (x y : A) :=
  let d := arithmetic a
  ∃ e, ∀ n : Nums M,
    (M.mem n.val x → RCA.compute d e n (fun i => M.mem i.val y) (some (d.s d.z))) ∧
    (¬M.mem n.val x → RCA.compute d e n (fun i => M.mem i.val y) (some d.z))
def both {A} (M : Model A) (a : Arithmetic M) (x y : A) := reducible M a x y ∧ reducible M a y x
def onCone {A} (M : Model A) (a : Arithmetic M) (P : A → Prop) :=
  ∃ b, realSet M b ∧ ∀ x, realSet M x → reducible M a b x → P x
def invariant {A} (M : Model A) (a : Arithmetic M) (f : A) :=
  mapOn M f (realSet M) (realSet M) ∧
  ∀ x y u v, M.entry f x u → M.entry f y v → both M a x y → both M a u v
def above {A} (M : Model A) (a : Arithmetic M) (f : A) :=
  onCone M a (fun x => ∀ y, M.entry f x y → reducible M a x y)
def leM {A} (M : Model A) (a : Arithmetic M) (f g : A) :=
  onCone M a (fun x => ∀ u v, M.entry f x u → M.entry g x v → reducible M a u v)
def jumpOf {A} (M : Model A) (a : Arithmetic M) (f g : A) :=
  ∀ x y z, M.entry f x y → M.entry g x z → ∀ i : Nums M,
    M.mem i.val z ↔ RCA.halts (arithmetic a) i (fun j => M.mem j.val y)

/-- A von Neumann ordinal in the internal universe. Well-order is tested on
internal subsets, so this does not assume external well-foundedness. -/
def ordinal {A} (M : Model A) (o : A) :=
  (∀ x, M.mem x o → M.sub x o) ∧
  (∀ x, M.mem x o → ∀ y, M.mem y o → x=y ∨ M.mem x y ∨ M.mem y x) ∧
  ∀ S, M.sub S o → (∃ x, M.mem x S) →
    ∃ x, M.mem x S ∧ ∀ y, M.mem y S → x=y ∨ M.mem x y

/-- A surjective internal rank map identifies precisely the equivalence classes
of the full cone preorder with the elements of one internal ordinal, in order.
This expresses the well-order and uses the actual ordinal successor for jumps. -/
def conjecture {A} (M : Model A) (a : Arithmetic M) :=
  let F := fun f => invariant M a f ∧ above M a f
  (∀ f, invariant M a f → (∃ y, realSet M y ∧ onCone M a (fun x => ∀ u, M.entry f x u → both M a u y)) ∨ above M a f) ∧
  ∃ height rank, ordinal M height ∧ mapOn M rank F (M.mem · height) ∧
    (∀ i, M.mem i height → ∃ f, F f ∧ M.entry rank f i) ∧
    (∀ f g u v, F f → F g → M.entry rank f u → M.entry rank g v →
      (leM M a f g ↔ u=v ∨ M.mem u v)) ∧
    (∀ f, F f → ∃ g u, F g ∧ jumpOf M a f g ∧ M.entry rank f u ∧ M.entry rank g (M.sc u))

/-- A negative submission must refute the conjecture in every allowed universe. -/
def tcs6646 (answer : Bool) : Prop := ∀ (A : Type) (M : Model A), zf M → ∀ a : Arithmetic M,
  DC M → AD M a → (conjecture M a ↔ answer = true)
end Atlas500.B.Determinacy
end


/-- The TCS-6646 predicate from this collection of definitions. -/
noncomputable def TCS500_B_Determinacy := @Atlas500.B.Determinacy.tcs6646


