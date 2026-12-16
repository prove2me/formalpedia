-- Prove2me | Definitions.hex_21.hex_d8.Def_BurauFaithful_FoxCalculus
-- name    : BurauFaithful_FoxCalculus
-- status  : Definition
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:01:53.621684+00:00
-- url     : https://prove2.me/theorems/21d8f732-8fed-5f92-a901-9082f2470060
-- title:
--   Abelianized Fox derivatives on the free group ($x_k \mapsto t$)
-- statement:
--   Let $F_n=\langle x_1,\dots,x_n\rangle$ be the free group (generators indexed by `Fin n`, index $j$ standing for $x_{j+1}$). For a direction $x_j$, the Fox derivative $\partial/\partial x_j:\mathbb Z[F_n]\to\mathbb Z[F_n]$ is determined by $\partial x_k/\partial x_j=\delta_{jk}$ and the product rule $\partial(uv)/\partial x_j=\partial u/\partial x_j+u\,\partial v/\partial x_j$.
--
--   This file defines its image under the abelianization $\mathbb Z[F_n]\to\mathbb Z[t,t^{-1}]$ that sends **every** generator $x_k$ to $t$. We write $D_j(w)\in\mathbb Z[t,t^{-1}]$ for this abelianized derivative (Lean: `foxAb n j w`). It is characterised by
--   $$D_j(x_k)=\delta_{jk},\qquad D_j(uv)=D_j(u)+t^{e(u)}D_j(v),$$
--   where $e(u)\in\mathbb Z$ is the exponent sum of $u$. In particular $D_j(x_k^{-1})=-t^{-1}\delta_{jk}$.
--
--   Concretely, $D_j$ is read off a group homomorphism $F_n\to GL_2(\mathbb Z[t,t^{-1}])$ (Lean: `foxHom n j`) sending $x_k\mapsto\begin{pmatrix}t&\delta_{jk}\\0&1\end{pmatrix}$. The image of $w$ is $\begin{pmatrix}t^{e(w)}&D_j(w)\\0&1\end{pmatrix}$, and $D_j(w)$ is its upper-right entry.
--
--   This is the algebraic form of the homology classes used in Section 2 of the source to define the Moody polynomial: the Burau matrix of a braid is the matrix of abelianized Fox derivatives of Artin's action on $F_n$ (see the theorem `BurauFaithful.burau_eq_fox_jacobian`).
-- source:
--   Bharathram–Birman–Brendle, The Burau representation of B4 is faithful, arXiv:2607.05283v2, Section 2 (homological definition of the Moody polynomial); Fox, Free differential calculus I, Ann. of Math. 57 (1953).

import Mathlib

/-!
# Abelianized Fox derivatives on the free group

For the free group `F_n = ⟨x_1, …, x_n⟩` (generators indexed by `Fin n`) and an index `j`,
the Fox derivative `∂/∂x_j : ℤ[F_n] → ℤ[F_n]` is characterised by
`∂x_k/∂x_j = δ_{jk}` and the product rule `∂(uv)/∂x_j = ∂u/∂x_j + u · ∂v/∂x_j`.
Following the paper (Section 2) we only need its image under the abelianization map
`ℤ[F_n] → ℤ[t, t⁻¹]` sending **every** generator `x_k` to `t`.  This abelianized
derivative `D_j : F_n → ℤ[t, t⁻¹]` satisfies
* `D_j(x_k) = δ_{jk}`,
* `D_j(uv) = D_j(u) + t^{e(u)} D_j(v)`, where `e(u)` is the exponent sum of `u`,
and hence `D_j(x_k⁻¹) = -t⁻¹ δ_{jk}`.

We realise `D_j` through the group homomorphism `F_n → GL_2(ℤ[t, t⁻¹])`,
`x_k ↦ !![t, δ_{jk}; 0, 1]`: the image of `w` is `!![t^{e(w)}, D_j(w); 0, 1]`, and
`D_j(w)` is read off as its upper right entry.
-/

namespace BurauFaithful

open LaurentPolynomial

/-- The matrix `!![t, δ_{jk}; 0, 1]` attached to the generator `x_k` (for the derivative in
the direction `x_j`). -/
noncomputable def foxGenMatrix (n : ℕ) (j k : Fin n) : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  !![T 1, if k = j then 1 else 0; 0, 1]

/-- The inverse matrix `!![t⁻¹, -t⁻¹ δ_{jk}; 0, 1]`. -/
noncomputable def foxGenMatrixInv (n : ℕ) (j k : Fin n) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  !![T (-1), -(T (-1) * if k = j then 1 else 0); 0, 1]

lemma foxGenMatrix_mul_inv (n : ℕ) (j k : Fin n) :
    foxGenMatrix n j k * foxGenMatrixInv n j k = 1 := by
  have h : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; norm_num
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [foxGenMatrix, foxGenMatrixInv, Matrix.mul_apply, Fin.sum_univ_two, h]

lemma foxGenMatrixInv_mul (n : ℕ) (j k : Fin n) :
    foxGenMatrixInv n j k * foxGenMatrix n j k = 1 := by
  have h : (T (-1) : LaurentPolynomial ℤ) * T 1 = 1 := by rw [← T_add]; norm_num
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [foxGenMatrix, foxGenMatrixInv, Matrix.mul_apply, Fin.sum_univ_two, h]

/-- The invertible matrix attached to the generator `x_k`. -/
noncomputable def foxGen (n : ℕ) (j k : Fin n) : (Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ))ˣ :=
  ⟨foxGenMatrix n j k, foxGenMatrixInv n j k, foxGenMatrix_mul_inv n j k,
    foxGenMatrixInv_mul n j k⟩

/-- The homomorphism `F_n → GL_2(ℤ[t, t⁻¹])`, `x_k ↦ !![t, δ_{jk}; 0, 1]`. -/
noncomputable def foxHom (n : ℕ) (j : Fin n) :
    FreeGroup (Fin n) →* (Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ))ˣ :=
  FreeGroup.lift (foxGen n j)

/-- The abelianized Fox derivative `D_j(w) ∈ ℤ[t, t⁻¹]` of `w ∈ F_n` with respect to `x_j`,
i.e. the image of `∂w/∂x_j` under `x_k ↦ t` for all `k`. -/
noncomputable def foxAb (n : ℕ) (j : Fin n) (w : FreeGroup (Fin n)) : LaurentPolynomial ℤ :=
  ((foxHom n j w : (Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ))ˣ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) 0 1

end BurauFaithful


