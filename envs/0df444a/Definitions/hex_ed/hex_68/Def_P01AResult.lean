-- Prove2me | Definitions.hex_ed.hex_68.Def_P01AResult
-- name    : P01AResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T23:53:25.943204+00:00
-- url     : https://prove2.me/theorems/ed68d390-f256-5592-a90d-6fe2eca919e1
-- title:
--   Mixed-size symmetric blocks admit a sparse fan-in-three circuit — model
-- statement:
--   Finite true sets on grouped bits, weight signatures and compositional upper bounds for fan-in-three Boolean circuits with reusable wires.
-- source:
--   P01, 20261206T132600Z.

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Positivity
@[expose] public section
set_option Elab.async false

open Finset
namespace MixedBlocks
open Classical
noncomputable section

abbrev Signal (X : Type) := X → Prop

def gate {X : Type} (g : Prop → Prop → Prop → Prop) (a b c : Signal X) : Signal X :=
  fun x => g (a x) (b x) (c x)

/-- Fan-in three Boolean circuits with free fanout. A state lists available wires
by semantics. Sequential composition keeps the first outputs for reuse. -/
inductive Build {X : Type} : Set (Signal X) → ℕ → Set (Signal X) → Prop where
  | wires {I J n} (h : J ⊆ I) : Build I n J
  | single {I : Set (Signal X)} {a b c : Signal X}
      (g : Prop → Prop → Prop → Prop) (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) :
      Build I 1 {gate g a b c}
  | seq {I A B n m} (p : Build I n A) (q : Build (I ∪ A) m B) :
      Build I (n+m) (A ∪ B)
  | weaken {I J A B n m} (p : Build I n A) (inp : I ⊆ J) (cost : n ≤ m)
      (out : B ⊆ A) : Build J m B

abbrev Word {b : ℕ} (d : Fin b → ℕ) := (i : Fin b) → Finset (Fin (d i))
abbrev Sizes (r : ℕ) := Fin r → ℕ
abbrev one (r : ℕ) : Sizes r := fun _ => 1
abbrev Data {b s : ℕ} (d : Sizes b) (u : Sizes s) (r : ℕ) := Word d × Word u × Word (one r)

def weights {b : ℕ} {d : Sizes b} (x : Word d) : Sizes b := fun i => (x i).card

def signature {b s r : ℕ} {d : Sizes b} {u : Sizes s} (x : Data d u r) :
    Sizes b × Sizes s × Sizes r := (weights x.1, weights x.2.1, weights x.2.2)

def wires {X : Type} {b : ℕ} {d : Sizes b} (proj : X → Word d) : Set (Signal X) :=
  { f | ∃ i : Fin b, ∃ j : Fin (d i), f = fun x => j ∈ proj x i }

def inputs {b s : ℕ} (d : Sizes b) (u : Sizes s) (r : ℕ) : Set (Signal (Data d u r)) :=
  {fun _ => True, fun _ => False} ∪ wires (d:=d) Prod.fst ∪
    wires (d:=u) (fun x => x.2.1) ∪ wires (d:=one r) (fun x => x.2.2)

def space {b s : ℕ} (L : ℕ) (u : Sizes s) (_d : Sizes b) : ℕ :=
  2^b * (L+b).choose b * ∏ j, (u j + 1)

/-- The integer threshold on L includes the sharp floor D / log₂(M/D).
The true set is a union of weight orbits; singleton blocks represent free bits. -/
def Bound {b s : ℕ} (d : Sizes b) (u : Sizes s) (r D M L : ℕ)
    (F : Finset (Data d u r)) : Prop :=
  let V := (F.image signature).card
  let B := space L u d
  let m := (∑ i, d i) + (∑ j, u j) + r
  V ≤ min (2^D) (2^r * B) ∧
  Build (inputs d u r) (6*m + 5*B + 2*2^r + 2*V) {fun x => x ∈ F}

end
end MixedBlocks


