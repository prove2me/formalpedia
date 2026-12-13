-- Prove2me | Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
-- name    : Ragel2026DetRank_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:11.632658+00:00
-- url     : https://prove2.me/theorems/84a9f4b3-8de2-5deb-b787-3d8df6570e03
-- title:
--   Determinant and permanent tensors, tensor rank, the character sum on GL_n(F_2), supports
-- statement:
--   TensorSpace F n is the n-fold tensor power of the dual space of F^n. coordForm j is the dual basis functional e*_j. detTensor = sum over permutations of sgn(s) e*_{s(1)} ⊗ ... ⊗ e*_{s(n)}; perTensor is the same without signs. IsRankOne T: T = l_1 ⊗ ... ⊗ l_n for some functionals (zero allowed, as in the paper). tensorRank T: the least R such that T is a sum of R rank-1 tensors. evalRows T X: the value T(X_1, ..., X_n) at the rows of X. sgn a = (-1)^a for a in F_2. charSum U = (1/|GL_n(F_2)|) times the sum over X in GL_n(F_2) of (-1)^{tr(U X^T)}. D n j = product over i < j of (2^{n-i} - 1). glSupport T = the set of X in GL_n(F_2) with T(X_1, ..., X_n) = 1. partialId n k: the diagonal matrix with k leading ones. rowsOn w S: the matrix with row w_r for r in S and zero rows otherwise.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Section 1 (tensors, rank), Section 2 (character sum, supports, M_k, W_S, D_j)

import Mathlib

/-!
# Definitions for I. Ragel, "The Tensor Rank of the n × n Determinant over F₂ is 2ⁿ - n"
(arXiv:2612.14642)

The paper's index set `[n] = {1, …, n}` is `Fin n = {0, …, n-1}`, and `F₂` is `ZMod 2`.
The tensor space `((Fⁿ)^*)^{⊗ n}` is the tensor power of the dual space
`Module.Dual F (Fin n → F)`.
-/

open Finset Module
open scoped TensorProduct

namespace Ragel2026DetRank

/-- The tensor space `((Fⁿ)^*)^{⊗ n}`. -/
abbrev TensorSpace (F : Type) [Field F] (n : ℕ) : Type :=
  ⨂[F] _ : Fin n, Dual F (Fin n → F)

/-- The standard dual basis functional `e*_j`, with `e*_j(v) = v_j`. -/
noncomputable def coordForm (F : Type) [Field F] {n : ℕ} (j : Fin n) : Dual F (Fin n → F) :=
  LinearMap.proj j

/-- The determinant tensor `det_n = ∑_σ sgn(σ) e*_{σ(1)} ⊗ ⋯ ⊗ e*_{σ(n)}`. -/
noncomputable def detTensor (F : Type) [Field F] (n : ℕ) : TensorSpace F n :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : F) • ⨂ₜ[F] r : Fin n, coordForm F (σ r)

/-- The permanent tensor `per_n = ∑_σ e*_{σ(1)} ⊗ ⋯ ⊗ e*_{σ(n)}`. -/
noncomputable def perTensor (F : Type) [Field F] (n : ℕ) : TensorSpace F n :=
  ∑ σ : Equiv.Perm (Fin n), ⨂ₜ[F] r : Fin n, coordForm F (σ r)

/-- `T` is rank-1 in the paper's sense: `T = ℓ₁ ⊗ ⋯ ⊗ ℓₙ` for some linear functionals `ℓᵣ`
(zero functionals are allowed, as in the paper). -/
def IsRankOne {F : Type} [Field F] {n : ℕ} (T : TensorSpace F n) : Prop :=
  ∃ l : Fin n → Dual F (Fin n → F), T = ⨂ₜ[F] r : Fin n, l r

/-- The tensor rank `Trank_F(T)`: the least `R` such that `T` is a sum of `R` rank-1 tensors. -/
noncomputable def tensorRank {F : Type} [Field F] {n : ℕ} (T : TensorSpace F n) : ℕ :=
  sInf {R : ℕ | ∃ t : Fin R → TensorSpace F n, (∀ i, IsRankOne (t i)) ∧ T = ∑ i, t i}

/-- The value `T(X₁, …, Xₙ)` of a tensor, viewed as an `n`-linear form, at the rows of `X`.
It is linear in `T` and sends `ℓ₁ ⊗ ⋯ ⊗ ℓₙ` to `∏ᵣ ℓᵣ(Xᵣ)`. -/
noncomputable def evalRows {F : Type} [Field F] {n : ℕ} (T : TensorSpace F n)
    (X : Matrix (Fin n) (Fin n) F) : F :=
  PiTensorProduct.dualDistrib T (⨂ₜ[F] r : Fin n, X r)

/-- The sign `(-1)^a` for `a ∈ F₂`, as a rational number. -/
def sgn (a : ZMod 2) : ℚ := (-1) ^ a.val

/-- The normalized character sum of Lemma 1,
`(1 / |GLₙ(F₂)|) ∑_{X ∈ GLₙ(F₂)} (-1)^{tr(U Xᵀ)}`. -/
noncomputable def charSum {n : ℕ} (U : Matrix (Fin n) (Fin n) (ZMod 2)) : ℚ :=
  (1 / (Fintype.card (GL (Fin n) (ZMod 2)) : ℚ)) *
    ∑ X : GL (Fin n) (ZMod 2), sgn (Matrix.trace (U * (X : Matrix (Fin n) (Fin n) (ZMod 2)).transpose))

/-- `D_j = ∏_{i < j} (2^{n-i} - 1)`, the denominators in Lemma 1 (used for `j ≤ n`). -/
def D (n j : ℕ) : ℚ := ∏ i ∈ range j, ((2 : ℚ) ^ (n - i) - 1)

/-- The support `A(T) = {X ∈ GLₙ(F₂) : T(X₁, …, Xₙ) = 1}`. -/
noncomputable def glSupport {n : ℕ} (T : TensorSpace (ZMod 2) n) : Finset (GL (Fin n) (ZMod 2)) :=
  univ.filter fun X => evalRows T (X : Matrix (Fin n) (Fin n) (ZMod 2)) = 1

/-- The diagonal matrix `M_k` whose first `k` diagonal entries are `1` and all other entries `0`. -/
def partialId (n k : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.diagonal fun i => if i.val < k then 1 else 0

/-- The matrix `W_S` whose `r`-th row is `w_r` if `r ∈ S` and `0` otherwise. -/
def rowsOn {n : ℕ} (w : Fin n → Fin n → ZMod 2) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun r => if r ∈ S then w r else 0

end Ragel2026DetRank


