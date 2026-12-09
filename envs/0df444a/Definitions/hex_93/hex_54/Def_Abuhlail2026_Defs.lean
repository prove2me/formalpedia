-- Prove2me | Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
-- name    : Abuhlail2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T16:48:57.288792+00:00
-- url     : https://prove2.me/theorems/9354efb4-6e23-509c-ad8e-3f2725fe87bf
-- title:
--   Demirings, ideals, subtractive closure, prime, semiprime, maximal, irreducible ideals and their k-versions; the example semirings
-- statement:
--   A demiring has a commutative associative addition and an associative multiplication distributing over it on both sides. An ideal is a nonempty subset closed under addition and under multiplication by any element on either side. The subtractive closure of $A$ is $\{s : s+a=a' \text{ for some } a,a'\in A\}$; $A$ is subtractive if it contains its closure. $AB$ is the set of nonempty finite sums of products $xy$, $x\in A$, $y\in B$. Prime, semiprime, maximal, irreducible and strongly irreducible ideals are the usual tests against all ideals; their k-versions test only against subtractive ideals. Also: local units, coatomic, max-subtractive, maximality-transferring, k-bounded, bi-nucleus, SICP; and the example semirings $B(3,2)$, the chain $0<1<b<t$, $S_\vee(N_5^\sharp)$, $\mathbb Z/p$ with zero multiplication, and $(\mathbb N,+,\cdot)$.
-- source:
--   J. Abuhlail, On the Exchange Principle for Semirings, arXiv:2612.11527v1 (2026), Sections 1 to 4

import Mathlib

/-!
# Definitions for Abuhlail (2026), *On the Exchange Principle for Semirings*

Source: Jawad Abuhlail, arXiv:2612.11527v1 (2026), Sections 1 to 4.

A demiring (1.1) is a set with a commutative associative addition and an associative
multiplication that distributes over the addition from both sides; no zero, no one and no
absorbing zero are assumed. The operations are carried explicitly, as fields of the structure
`Demiring S`, so that one carrier type (for example `Fin 3`) can host the tables of the paper's
examples. Ideals are subsets of the carrier (1.2). `R.subClosure A` is the subtractive closure
`{s | s + a = a' for some a, a' ∈ A}` (1.5), and `R.prod A B` is the set of nonempty finite sums
of products `x * y` with `x ∈ A`, `y ∈ B` (Remarks 1.3 (2)). Every "k-" notion below is the
paper's restricted version that only tests subtractive ideals.
-/

namespace Abuhlail2026

/-- A demiring (1.1): `(S, add)` is a commutative semigroup, `(S, mul)` is a semigroup and
`mul` distributes over `add` from both sides. -/
structure Demiring (S : Type*) where
  add : S → S → S
  mul : S → S → S
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

namespace Demiring

variable {S : Type*} (R : Demiring S)

/-- Commutative demiring: the multiplication is commutative. -/
def IsCommutative : Prop := ∀ a b, R.mul a b = R.mul b a

/-- Unital demiring: the multiplication has an identity. -/
def IsUnital : Prop := ∃ e, ∀ x, R.mul e x = x ∧ R.mul x e = x

/-- Local units (Definition 2.7). -/
def HasLocalUnits : Prop :=
  ∀ F : Finset S, F.Nonempty → ∃ e, R.mul e e = e ∧ ∀ x ∈ F, R.mul e x = x ∧ R.mul x e = x

/-- A two-sided ideal (1.2): nonempty, closed under addition, and absorbing multiplication by any
element on either side. -/
def IsIdeal (I : Set S) : Prop :=
  I.Nonempty ∧ (∀ a ∈ I, ∀ b ∈ I, R.add a b ∈ I) ∧ ∀ s, ∀ a ∈ I, R.mul s a ∈ I ∧ R.mul a s ∈ I

/-- The subtractive closure `{s | s + a = a' for some a, a' ∈ A}` (1.5). -/
def subClosure (A : Set S) : Set S := {s | ∃ a ∈ A, ∃ a' ∈ A, R.add s a = a'}

/-- A subtractive subset (1.5): nonempty and containing its subtractive closure. -/
def IsSubtractive (A : Set S) : Prop := A.Nonempty ∧ R.subClosure A ⊆ A

/-- A subtractive ideal (k-ideal). -/
def IsKIdeal (I : Set S) : Prop := R.IsIdeal I ∧ R.IsSubtractive I

/-- `InProd R A B s`: `s` is a nonempty finite sum of products `x * y` with `x ∈ A`, `y ∈ B`. -/
inductive InProd (A B : Set S) : S → Prop
  | mul {x y : S} : x ∈ A → y ∈ B → InProd A B (R.mul x y)
  | add {u v : S} : InProd A B u → InProd A B v → InProd A B (R.add u v)

/-- The product `AB` of two subsets (Remarks 1.3 (2)). -/
def prod (A B : Set S) : Set S := {s | R.InProd A B s}

/-- Prime ideal (2.1). -/
def IsPrime (P : Set S) : Prop :=
  R.IsIdeal P ∧ P ≠ Set.univ ∧
    ∀ I J, R.IsIdeal I → R.IsIdeal J → R.prod I J ⊆ P → I ⊆ P ∨ J ⊆ P

/-- k-prime ideal (2.1): a proper subtractive ideal that passes the prime test against
subtractive ideals. -/
def IsKPrime (P : Set S) : Prop :=
  R.IsKIdeal P ∧ P ≠ Set.univ ∧
    ∀ I J, R.IsKIdeal I → R.IsKIdeal J → R.prod I J ⊆ P → I ⊆ P ∨ J ⊆ P

/-- Completely prime ideal (2.1). -/
def IsCompletelyPrime (P : Set S) : Prop :=
  R.IsIdeal P ∧ P ≠ Set.univ ∧ ∀ a b, R.mul a b ∈ P → a ∈ P ∨ b ∈ P

/-- Semiprime ideal (Definition 2.15). -/
def IsSemiprime (Q : Set S) : Prop :=
  R.IsIdeal Q ∧ Q ≠ Set.univ ∧ ∀ I, R.IsIdeal I → R.prod I I ⊆ Q → I ⊆ Q

/-- k-semiprime ideal (Definition 2.15). -/
def IsKSemiprime (Q : Set S) : Prop :=
  R.IsKIdeal Q ∧ Q ≠ Set.univ ∧ ∀ I, R.IsKIdeal I → R.prod I I ⊆ Q → I ⊆ Q

/-- Maximal ideal (Definition 2.8): maximal among proper ideals. -/
def IsMaximal (m : Set S) : Prop :=
  R.IsIdeal m ∧ m ≠ Set.univ ∧ ∀ K, R.IsIdeal K → m ⊆ K → K = m ∨ K = Set.univ

/-- k-maximal ideal (Definition 2.8): maximal among proper subtractive ideals. -/
def IsKMaximal (m : Set S) : Prop :=
  R.IsKIdeal m ∧ m ≠ Set.univ ∧ ∀ K, R.IsKIdeal K → m ⊆ K → K = m ∨ K = Set.univ

/-- Irreducible ideal (Definition 4.1). -/
def IsIrreducible (P : Set S) : Prop :=
  R.IsIdeal P ∧ P ≠ Set.univ ∧ ∀ I J, R.IsIdeal I → R.IsIdeal J → I ∩ J = P → I = P ∨ J = P

/-- Strongly irreducible ideal (Definition 4.1). -/
def IsStronglyIrreducible (P : Set S) : Prop :=
  R.IsIdeal P ∧ P ≠ Set.univ ∧ ∀ I J, R.IsIdeal I → R.IsIdeal J → I ∩ J ⊆ P → I ⊆ P ∨ J ⊆ P

/-- k-irreducible ideal (Definition 4.1). -/
def IsKIrreducible (P : Set S) : Prop :=
  R.IsKIdeal P ∧ P ≠ Set.univ ∧ ∀ I J, R.IsKIdeal I → R.IsKIdeal J → I ∩ J = P → I = P ∨ J = P

/-- Strongly k-irreducible ideal (Definition 4.1). -/
def IsStronglyKIrreducible (P : Set S) : Prop :=
  R.IsKIdeal P ∧ P ≠ Set.univ ∧
    ∀ I J, R.IsKIdeal I → R.IsKIdeal J → I ∩ J ⊆ P → I ⊆ P ∨ J ⊆ P

/-- Coatomic (Definition 3.6): every proper ideal lies in a maximal ideal. -/
def IsCoatomic : Prop := ∀ I, R.IsIdeal I → I ≠ Set.univ → ∃ m, R.IsMaximal m ∧ I ⊆ m

/-- k-coatomic (Definition 3.6): every proper subtractive ideal lies in a k-maximal ideal. -/
def IsKCoatomic : Prop := ∀ I, R.IsKIdeal I → I ≠ Set.univ → ∃ m, R.IsKMaximal m ∧ I ⊆ m

/-- Max-subtractive (Definition 3.6): every maximal ideal is subtractive. -/
def IsMaxSubtractive : Prop := ∀ m, R.IsMaximal m → R.IsSubtractive m

/-- Maximality-transferring (Definition 3.6): every k-maximal ideal is maximal. -/
def IsMaximalityTransferring : Prop := ∀ m, R.IsKMaximal m → R.IsMaximal m

/-- k-bounded (Definition 3.18): the subtractive closure of a proper ideal is proper. -/
def IsKBounded : Prop := ∀ I, R.IsIdeal I → I ≠ Set.univ → R.subClosure I ≠ Set.univ

/-- Bi-nucleus (Definition 4.4): the subtractive closure commutes with binary intersections of
two-sided ideals. -/
def IsBiNucleus : Prop :=
  ∀ I J, R.IsIdeal I → R.IsIdeal J → R.subClosure (I ∩ J) = R.subClosure I ∩ R.subClosure J

/-- SICP (Definition 4.7): every proper ideal lies in a strongly irreducible ideal. -/
def HasSICP : Prop :=
  ∀ I, R.IsIdeal I → I ≠ Set.univ → ∃ P, R.IsStronglyIrreducible P ∧ I ⊆ P

/-- k-SICP (Definition 4.7): every proper subtractive ideal lies in a strongly k-irreducible
ideal. -/
def HasKSICP : Prop :=
  ∀ I, R.IsKIdeal I → I ≠ Set.univ → ∃ P, R.IsStronglyKIrreducible P ∧ I ⊆ P

end Demiring

/-- The semiring `B(3, 2)` of Example 3.15 on `{0, 1, 2}`. -/
def B32 : Demiring (Fin 3) where
  add := fun x y => ![![0, 1, 2], ![1, 2, 2], ![2, 2, 2]] x y
  mul := fun x y => ![![0, 0, 0], ![0, 1, 2], ![0, 2, 2]] x y
  add_assoc := by decide
  add_comm := by decide
  mul_assoc := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- The semiring of Example 4.6 on the chain `0 < 1 < b < t`, encoded as `0, 1, 2, 3`:
addition is `max`, and multiplication is the table of the paper. -/
def C4 : Demiring (Fin 4) where
  add := fun x y => max x y
  mul := fun x y => ![![0, 0, 0, 0], ![0, 1, 2, 3], ![0, 2, 3, 3], ![0, 3, 3, 3]] x y
  add_assoc := by decide
  add_comm := by decide
  mul_assoc := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- The semiring `S_∨(N₅♯)` of Example 4.3 (Proposition 1.6 (1)): the pentagon
`0 < a < c < t`, `0 < b < t` with a new top `1♯`, encoded as `0, a, b, c, t, 1♯ = 0, …, 5`.
Addition is the join; `x · y = y` if `x = 1♯`, `x` if `y = 1♯`, and `0` otherwise. -/
def SN5 : Demiring (Fin 6) where
  add := fun x y =>
    ![![0, 1, 2, 3, 4, 5], ![1, 1, 4, 3, 4, 5], ![2, 4, 2, 4, 4, 5], ![3, 3, 4, 3, 4, 5],
      ![4, 4, 4, 4, 4, 5], ![5, 5, 5, 5, 5, 5]] x y
  mul := fun x y => if x = 5 then y else if y = 5 then x else 0
  add_assoc := by decide
  add_comm := by decide
  mul_assoc := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- `Z/pZ` with its usual addition and zero multiplication (Example 2.12). -/
def zeroMulZMod (p : ℕ) : Demiring (ZMod p) where
  add := (· + ·)
  mul := fun _ _ => 0
  add_assoc := add_assoc
  add_comm := add_comm
  mul_assoc := fun _ _ _ => rfl
  left_distrib := fun _ _ _ => (add_zero 0).symm
  right_distrib := fun _ _ _ => (add_zero 0).symm

/-- The semiring `W = (ℕ, +, ·)` of whole numbers (Example 3.16). -/
def natW : Demiring ℕ where
  add := (· + ·)
  mul := (· * ·)
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  mul_assoc := Nat.mul_assoc
  left_distrib := Nat.mul_add
  right_distrib := Nat.add_mul

end Abuhlail2026


