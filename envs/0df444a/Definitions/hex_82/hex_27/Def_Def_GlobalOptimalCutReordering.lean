-- Prove2me | Definitions.hex_82.hex_27.Def_Def_GlobalOptimalCutReordering
-- name    : Def_GlobalOptimalCutReordering
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T15:02:29.324304+00:00
-- url     : https://prove2.me/theorems/822745cc-a7b2-5f25-9814-3546d1797e23
-- title:
--   Explicit ROABP semantics and Nisan cut ranks
-- statement:
--   Def.lean defines explicit bounded-degree variable-width coefficient-matrix ROABPs, formal path-sum coefficients, all Nisan cut matrices and their ranks, Kendall distance, the algebraic width bound and the separate zero-polynomial convention. An explicit scalar handles constants when n=0. The target does not define an algorithm or measure its operations or storage.
-- source:
--   Research candidate NOTE:176, source commit cdd65cfb91ed5caa9a103c91955fa52e5f927b69.

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace GlobalOptimalCutReordering
open Classical
noncomputable section

/-- A layered ROABP with genuinely varying layer widths. `order i` is the variable
read by layer i. Coefficients are supplied explicitly as finite coefficient
matrices up to the common declared degree bound D. -/
structure ExplicitROABP (F : Type*) [Field F] (n D : ℕ) where
  order : Equiv.Perm (Fin n)
  scalar : F
  width : Fin (n + 1) → ℕ
  leftWidth : width 0 = 1
  rightWidth : width (Fin.last n) = 1
  edge : (i : Fin n) → Fin (D + 1) → Fin (width i.castSucc) →
    Fin (width i.succ) → F

abbrev ROABPPath {F : Type*} [Field F] {n D : ℕ} (A : ExplicitROABP F n D) :=
  (j : Fin (n + 1)) → Fin (A.width j)

/-- The coefficient contributed by a single complete state path. -/
def pathCoefficient {F : Type*} [Field F] {n D : ℕ}
    (A : ExplicitROABP F n D) (p : ROABPPath A) (e : Fin n → ℕ) : F :=
  ∏ i : Fin n,
    if h : e (A.order i) ≤ D then
      A.edge i ⟨e (A.order i), Nat.lt_succ_iff.mpr h⟩
        (p i.castSucc) (p i.succ)
    else 0

def isCompletePath {F : Type*} [Field F] {n D : ℕ}
    (A : ExplicitROABP F n D) (p : ROABPPath A) : Prop :=
  p 0 = ⟨0, by rw [A.leftWidth]; omega⟩ ∧
    p (Fin.last n) = ⟨0, by rw [A.rightWidth]; omega⟩

/-- Formal coefficient semantics: sum all source-to-sink path contributions,
including cancellation. Thus the represented polynomial is specified without
assuming any output representation or coefficient oracle. -/
def formalCoefficient {F : Type*} [Field F] {n D : ℕ}
    (A : ExplicitROABP F n D) (e : Fin n → ℕ) : F :=
  A.scalar * ∑ p : ROABPPath A, if isCompletePath A p then pathCoefficient A p e else 0

def sameFormalPolynomial {F : Type*} [Field F] {n D : ℕ}
    (A B : ExplicitROABP F n D) : Prop :=
  ∀ e : Fin n → ℕ, formalCoefficient A e = formalCoefficient B e

/-- Exponents on the first k variables in an order, extended by zero elsewhere. -/
def prefixExponent {n k D : ℕ} (σ : Equiv.Perm (Fin n)) (hk : k ≤ n)
    (a : Fin k → Fin (D + 1)) : Fin n → ℕ := fun v =>
  let p := σ.symm v
  if h : p.val < k then (a ⟨p.val, h⟩ : ℕ) else 0

/-- Exponents on the remaining variables in an order, extended by zero elsewhere. -/
def suffixExponent {n k D : ℕ} (σ : Equiv.Perm (Fin n)) (hk : k ≤ n)
    (b : Fin (n - k) → Fin (D + 1)) : Fin n → ℕ := fun v =>
  let p := σ.symm v
  if h : k ≤ p.val then (b ⟨p.val - k, by omega⟩ : ℕ) else 0

def cutCoefficientMatrix {F : Type*} [Field F] {n D : ℕ}
    (A : ExplicitROABP F n D) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin k → Fin (D + 1)) (Fin (n - k) → Fin (D + 1)) F :=
  fun a b => formalCoefficient A
    (fun v => prefixExponent A.order hk a v + suffixExponent A.order hk b v)

def nisanCutRank {F : Type*} [Field F] {n D : ℕ}
    (A : ExplicitROABP F n D) (k : ℕ) (hk : k ≤ n) : ℕ :=
  (cutCoefficientMatrix A k hk).rank

def internalCutWidths {F : Type*} [Field F] {n D : ℕ}
    (A : ExplicitROABP F n D) (k : Fin n) : ℕ := A.width k.succ

def kendallDistance {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij =>
    ij.1.val < ij.2.val ∧
      ((σ.symm ij.1).val < (σ.symm ij.2).val) ≠
        ((τ.symm ij.1).val < (τ.symm ij.2).val)).card


/-- The complete all-cuts reordering claim. The nonzero output is a concrete
layered ROABP, not an assumed representation: its path coefficient semantics
must agree at every exponent, and each internal width is the Nisan rank of the
corresponding flattened coefficient matrix. The zero case deliberately has
implementation width one although every coefficient-matrix rank is zero. -/
def GlobalOptimalCutReorderingStatement : Prop :=
  ∀ (F : Type*) [Field F] [DecidableEq F] (n D w : ℕ)
    (A : ExplicitROABP F n D) (τ : Equiv.Perm (Fin n)),
    (∀ j : Fin (n + 1), A.width j ≤ w) →
    let K := kendallDistance A.order τ
    let δ := D + 1
    let r := (Nat.sqrt (8 * K + 1) - 1) / 2
    let W := max 1 w * δ ^ r
    ∃ (B : ExplicitROABP F n D),
      B.order = τ ∧ sameFormalPolynomial A B ∧
      ((∀ e : Fin n → ℕ, formalCoefficient A e = 0) ∧
        (∀ k : Fin n, internalCutWidths B k = 1) ∨
       (∃ e : Fin n → ℕ, formalCoefficient A e ≠ 0) ∧
        (∀ k : Fin n, internalCutWidths B k =
          nisanCutRank B k.val.succ (by omega)) ∧
        (∀ k : Fin n, internalCutWidths B k ≤ W))


end
end GlobalOptimalCutReordering


