-- Prove2me | Definitions.hex_28.hex_99.Def_E677TheoremSeries
-- name    : E677TheoremSeries
-- status  : Definition
-- author  : @omegaestable
-- created : 2026-11-29T01:26:08.569019+00:00
-- url     : https://prove2.me/theorems/28991b12-0552-54e4-a7e1-af03e20571e7
-- title:
--   Finite E677 theorem-series vocabulary (T220–T230)
-- statement:
--   Reusable Lean definitions for the principal statements in the finite E677 research records T220 through T230. They define goodness and badness, fixing chains, finite-magma embeddings, congruence simplicity, primality by binary terms, sparse Latin comparisons, affine block operations, and the construction predicates used by the submitted open problems. This module contains definitions only and makes no claim that the open theorems are proved.
-- source:
--   Finite E677 => E255 research corpus, theorem records T220–T230: theory/03-lifting/PROJECTIVE_MATRIX_LIFT.md; theory/07-limits-and-refutations/OCCUPANCY_NILPOTENT_COUNTEREXAMPLE.md; theory/01-structure/RAW_AFFINE_BLOCK_COVERAGE.md; theory/03-lifting/AFFINE_UNIFORM_QA_ALL_PRIMES.md; theory/00-spine/FINITE_E677_COMPLETION.md through theory/00-spine/SPARSE_LATIN_DENSITY.md (2026-11-10 through 2026-11-28).

import Definitions.hex_b7.hex_3d.Def_FiniteMagmaE677
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

namespace E677TheoremSeries

universe u v w

def GoodAt {α : Type u} (op : α → α → α) (x : α) : Prop :=
  op (op (op x x) x) x = x

def BadAt {α : Type u} (op : α → α → α) (x : α) : Prop :=
  ¬ GoodAt op x

def Idempotent {α : Type u} (op : α → α → α) : Prop :=
  ∀ x, op x x = x

def RightBijectiveAt {α : Type u} (op : α → α → α) (x : α) : Prop :=
  Function.Bijective (fun a => op a x)

def Latin {α : Type u} (op : α → α → α) : Prop :=
  (∀ a, Function.Bijective (op a)) ∧
  (∀ b, Function.Bijective (fun a => op a b))

def Preserves {α : Type u} {β : Type v}
    (opα : α → α → α) (opβ : β → β → β) (f : α → β) : Prop :=
  ∀ x y, f (opα x y) = opβ (f x) (f y)

def Closed {α : Type u} (op : α → α → α) (S : Set α) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → op x y ∈ S

def IdempotentOn {α : Type u} (op : α → α → α) (S : Set α) : Prop :=
  ∀ ⦃x⦄, x ∈ S → op x x = x

def Subquasigroup {α : Type u} (op : α → α → α) (S : Set α) : Prop :=
  Closed op S ∧
  (∀ ⦃a z⦄, a ∈ S → z ∈ S → ∃! y, y ∈ S ∧ op a y = z) ∧
  (∀ ⦃b z⦄, b ∈ S → z ∈ S → ∃! x, x ∈ S ∧ op x b = z)

def Generates {α : Type u} (op : α → α → α) (x : α) : Prop :=
  ∀ S : Set α, x ∈ S → Closed op S → S = Set.univ

def HasFixingChain {α : Type u} (op : α → α → α) : Prop :=
  ∃ a b c, op a b = b ∧ op b c = c

def IsCongruence {α : Type u} (op : α → α → α) (r : α → α → Prop) : Prop :=
  Equivalence r ∧
  ∀ ⦃a a' b b'⦄, r a a' → r b b' → r (op a b) (op a' b')

def Simple {α : Type u} (op : α → α → α) : Prop :=
  ∀ r : α → α → Prop, IsCongruence op r →
    (∀ x y, r x y) ∨ (∀ x y, r x y ↔ x = y)

def SameSquares {α : Type u} (op₁ op₂ : α → α → α) : Prop :=
  ∀ x, op₁ x x = op₂ x x

def SameProductsOfSquares {α : Type u} (op₁ op₂ : α → α → α) : Prop :=
  ∀ x y, op₁ (op₁ x x) (op₁ y y) = op₂ (op₂ x x) (op₂ y y)

def RowDiscrepancyAtMost {α : Type u} [Fintype α]
    (op₁ op₂ : α → α → α) (d : ℕ) : Prop := by
  classical
  exact ∀ x, Finset.card (Finset.univ.filter (fun y => op₁ x y ≠ op₂ x y)) ≤ d

def ColumnDiscrepancyAtMost {α : Type u} [Fintype α]
    (op₁ op₂ : α → α → α) (d : ℕ) : Prop := by
  classical
  exact ∀ y, Finset.card (Finset.univ.filter (fun x => op₁ x y ≠ op₂ x y)) ≤ d

def UnarySquare {α : Type u} (op : α → α → α) (x : α) : α := op x x

def UnaryTheta {α : Type u} (op : α → α → α) (x : α) : α := op (op x x) x

def SharesUnaryData {α : Type u} (op₁ op₂ : α → α → α) : Prop :=
  (∀ x, UnarySquare op₁ x = UnarySquare op₂ x) ∧
  (∀ x, UnaryTheta op₁ x = UnaryTheta op₂ x) ∧
  (∀ x, op₁ x (UnaryTheta op₁ x) = op₂ x (UnaryTheta op₂ x))

def T220BlockOperation
    (p r : ℕ) [Fact p.Prime]
    {Q : Type u} (qop : Q → Q → Q)
    (A : Q → Q → Matrix (Fin r) (Fin r) (ZMod p))
    (a : Q → Q → (Fin r → ZMod p) → ZMod p)
    (b : Q → Q → (Fin r → ZMod p) → (Fin r → ZMod p)) :
    (Q × (Fin r → ZMod p)) → (Q × (Fin r → ZMod p)) →
      (Q × (Fin r → ZMod p)) :=
  fun x y =>
    (qop x.1 y.1, a x.1 y.1 x.2 • (A x.1 y.1).mulVec y.2 + b x.1 y.1 x.2)

def T220Hypotheses
    (p r : ℕ) [Fact p.Prime]
    {Q : Type u} [Fintype Q]
    (qop : Q → Q → Q)
    (A : Q → Q → Matrix (Fin r) (Fin r) (ZMod p))
    (a : Q → Q → (Fin r → ZMod p) → ZMod p)
    (b : Q → Q → (Fin r → ZMod p) → (Fin r → ZMod p)) : Prop :=
  (∀ u v, IsUnit (A u v).det) ∧
  (∀ u v i, a u v i ≠ 0) ∧
  FiniteMagmaE677.E677 (T220BlockOperation p r qop A a b)

def OccupancyMatrix {n : ℕ} (op : Fin n → Fin n → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun x z => Finset.card (Finset.univ.filter (fun a => op a x = z))

def T221Conclusion : Prop :=
  ∃ op : Fin 275 → Fin 275 → Fin 275,
    FiniteMagmaE677.E677 op ∧ Idempotent op ∧
    ∃ f g h : Fin 275 → ℝ,
      f ≠ 0 ∧
      (OccupancyMatrix op).mulVec f = 0 ∧
      (OccupancyMatrix op).transpose.mulVec f = 250 • g ∧
      g ≠ 0 ∧
      (OccupancyMatrix op).mulVec g = 2 • f ∧
      (OccupancyMatrix op).mulVec h = 250 • g

def T222BlockOperation
    {Q : Type u} {V : Type v} [AddCommGroup V]
    (qop : Q → Q → Q)
    (A : Q → Q → V →+ V)
    (B : Q → Q → V ≃+ V)
    (c : Q → Q → V) :
    (Q × V) → (Q × V) → (Q × V) :=
  fun x y =>
    (qop x.1 y.1, A x.1 y.1 x.2 + B x.1 y.1 y.2 + c x.1 y.1)

def T222Conclusion
    {Q : Type u} {V : Type v} [Fintype Q] [Fintype V] [AddCommGroup V]
    (qop : Q → Q → Q)
    (A : Q → Q → V →+ V)
    (B : Q → Q → V ≃+ V)
    (c : Q → Q → V)
    (selected : Q → Q → Prop) : Prop :=
  FiniteMagmaE677.E677 (T222BlockOperation qop A B c) →
  ∀ (κ : Type w) (f r : Q × V → κ),
    (∀ x y, r (T222BlockOperation qop A B c x y) = f y) →
    ∀ u v, selected u v →
      (∀ i h, A u v h = 0 → f (u, i + h) = f (u, i)) ∧
      (∀ j h, h ∈ Set.range ((B u v).symm.toAddMonoidHom.comp (A u v)) →
        f (v, j + h) = f (v, j))

def T223QuotientOp (u v : ZMod 7) : ZMod 7 := v + 4 * u + 1

def T223Operation (p : ℕ) [Fact p.Prime]
    (a b c : ZMod 7 → ZMod p) :
    (ZMod p × ZMod 7) → (ZMod p × ZMod 7) → (ZMod p × ZMod 7) :=
  fun x y =>
    let s := 4 * x.2 + 1
    (a s * x.1 + b s * y.1 + c s, T223QuotientOp x.2 y.2)

def T223Conclusion (p : ℕ) [Fact p.Prime]
    (a b c : ZMod 7 → ZMod p) : Prop :=
  (∀ s, b s ≠ 0) →
  FiniteMagmaE677.E677 (T223Operation p a b c) →
  (∀ s t, (a s, b s, c s) = (a t, b t, c t)) ∧
  FiniteMagmaE677.E255 (T223Operation p a b c)

def T224Conclusion {α : Type u} [Fintype α] [Nonempty α]
    (op : α → α → α) : Prop := by
  classical
  exact
  ∃ C : ℕ, ∀ n : ℕ, C ≤ n →
    ∃ opN : Fin n → Fin n → Fin n, ∃ e : α ↪ Fin n,
      FiniteMagmaE677.E677 opN ∧
      Preserves op opN e ∧
      (∀ x, GoodAt op x ↔ GoodAt opN (e x)) ∧
      (∀ z, z ∉ Set.range e → GoodAt opN z ∧ RightBijectiveAt opN z) ∧
      Finset.card (Finset.univ.filter (fun z =>
        z ∉ Set.range e ∧ opN z z ≠ z)) ≤ C

inductive BinaryTerm (n : ℕ) where
  | var : Fin n → BinaryTerm n
  | mul : BinaryTerm n → BinaryTerm n → BinaryTerm n

def BinaryTerm.eval {α : Type u} {n : ℕ} (op : α → α → α)
    (xs : Fin n → α) : BinaryTerm n → α
  | .var i => xs i
  | .mul s t => op (s.eval op xs) (t.eval op xs)

def Primal {α : Type u} (op : α → α → α) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ f : (Fin n → α) → α,
    ∃ t : BinaryTerm n, ∀ xs, t.eval op xs = f xs

def CommonTransport {α : Type u} (op : α → α → α) (a : α) : Prop :=
  ∀ x, ∃ c e,
    op (op e a) (op c (op x (op x (op (op a x) a)))) = op (op e x) x

def T225Conclusion {α : Type u} [Fintype α] [Nonempty α]
    (op : α → α → α) (bad : α) : Prop :=
  BadAt op bad →
  ∃ (β : Type v) (_ : Fintype β) (_ : Nonempty β)
      (opβ : β → β → β) (b a : β),
    FiniteMagmaE677.E677 opβ ∧ BadAt opβ b ∧
    (∀ x, Generates opβ x) ∧
    (∀ x, GoodAt opβ (opβ x x)) ∧
    Primal opβ ∧ CommonTransport opβ a

def T226Conclusion {α : Type u} [Fintype α] [Nonempty α]
    (op : α → α → α) (bad : α) : Prop := by
  classical
  exact
  BadAt op bad →
  ∃ (β : Type v) (_ : Fintype β) (_ : Nonempty β)
      (opβ latinβ : β → β → β) (b : β) (C : ℕ),
    FiniteMagmaE677.E677 opβ ∧ BadAt opβ b ∧
    FiniteMagmaE677.E677 latinβ ∧ Latin latinβ ∧
    Primal opβ ∧ Primal latinβ ∧
    Finset.card (Finset.univ.filter (fun x => opβ b x ≠ x)) ≤ C ∧
    (∀ x, opβ b x = x → RightBijectiveAt opβ x) ∧
    RowDiscrepancyAtMost opβ latinβ C ∧
    ColumnDiscrepancyAtMost opβ latinβ C

def T227Conclusion {α : Type u} [Fintype α] [Nonempty α]
    (op : α → α → α) (bad : α) : Prop :=
  BadAt op bad →
  ∃ (β : Type v) (_ : Fintype β) (_ : Nonempty β)
      (opβ : β → β → β) (b : β) (P F D : Set β),
    FiniteMagmaE677.E677 opβ ∧ BadAt opβ b ∧ Simple opβ ∧
    (∀ x, BadAt opβ x → Generates opβ x) ∧
    Set.PairwiseDisjoint Set.univ (fun i : Fin 3 => ![P, F, D] i) ∧
    Subquasigroup opβ P ∧ Subquasigroup opβ F ∧ Subquasigroup opβ D ∧
    IdempotentOn opβ P ∧ IdempotentOn opβ F ∧ IdempotentOn opβ D ∧
    (∀ x, opβ x x ≠ x → opβ x x ∈ P) ∧
    (∀ x, opβ x x ≠ x → UnaryTheta opβ x ∈ F) ∧
    (∀ x q, opβ x x ≠ x → opβ (UnaryTheta opβ x) q = x → q ∈ D)

def FiniteE677ImpliesE255 : Prop :=
  ∀ (α : Type u) [Fintype α] [Nonempty α] (op : α → α → α),
    FiniteMagmaE677.E677 op → FiniteMagmaE677.E255 op

def EveryFiniteE677HasFixingChain : Prop :=
  ∀ (α : Type u) [Fintype α] [Nonempty α] (op : α → α → α),
    FiniteMagmaE677.E677 op → HasFixingChain op

def T229Conclusion {α : Type u} [Fintype α] [Nonempty α]
    (op : α → α → α) (bad : α) : Prop :=
  BadAt op bad →
  ∃ (β : Type v) (_ : Fintype β) (_ : Nonempty β)
      (ops : Bool → Bool → β → β → β) (c₀ c₁ : β),
    (∀ i j, FiniteMagmaE677.E677 (ops i j)) ∧
    (∀ i j, SameSquares (ops false false) (ops i j)) ∧
    (∀ i j, SameProductsOfSquares (ops false false) (ops i j)) ∧
    (∀ i j, GoodAt (ops i j) c₀ ↔ i = true) ∧
    (∀ i j, GoodAt (ops i j) c₁ ↔ j = true) ∧
    Latin (ops true true)

def T230Conclusion {α : Type u} [Fintype α] [Nonempty α]
    (op : α → α → α) (bad : α) : Prop := by
  classical
  exact
  BadAt op bad →
  ∃ k : ℕ, 2 ≤ k ∧ ∀ N : ℕ, ∃ n : ℕ,
    N ≤ n ∧ Nat.Prime n ∧
    ∃ host comparison : Fin n → Fin n → Fin n,
      FiniteMagmaE677.E677 host ∧
      FiniteMagmaE677.E677 comparison ∧ Latin comparison ∧
      (∀ x, BadAt host x → Generates host x) ∧
      Simple host ∧ SharesUnaryData host comparison ∧
      (Finset.card (Finset.univ.filter (GoodAt host))) ^ k ≤ n ^ (k - 1) ∧
      ∃ d : ℕ, d ^ 100 ≤ n ∧
        RowDiscrepancyAtMost host comparison d ∧
        ColumnDiscrepancyAtMost host comparison d

end E677TheoremSeries


