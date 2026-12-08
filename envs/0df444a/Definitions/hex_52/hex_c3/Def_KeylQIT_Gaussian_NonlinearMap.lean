-- Prove2me | Definitions.hex_52.hex_c3.Def_KeylQIT_Gaussian_NonlinearMap
-- name    : KeylQIT_Gaussian_NonlinearMap
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:18:20.160487+00:00
-- url     : https://prove2.me/theorems/52c3da01-b89d-5671-84ec-e424f360d8bc
-- title:
--   Eqs. (3.67)–(3.68): the nonlinear matrix map $\alpha_N\mapsto\alpha_{N+1}$ with pseudo inverse (footnote 6) (corrected: blocks of size $2n$ and $\sigma_A$ for $N\ge1$)
-- statement:
--   The sequence of matrices of Eqs. (3.67)–(3.68), p. 40. Write $\alpha_N=\begin{pmatrix}A_N&C_N\\C_N^T&B_N\end{pmatrix}$. Given $\alpha_0$ (Alice's block $A_0$, Bob's block $B_0$, off-diagonal block $C_0$),
--   $$A_{N+1}=B_{N+1}=A_N-\mathrm{Re}(X_N),\qquad C_{N+1}=-\mathrm{Im}(X_N),\qquad X_N=C_N(B_N-i\sigma_B)^{-1}C_N^T,$$
--   if $\alpha_N-i\sigma\ge0$, and $\alpha_{N+1}=0$ otherwise. The inverse is the pseudo inverse (footnote 6: $AA^{-1}=A^{-1}A$ is the projector onto the range of $A$), here the Moore–Penrose inverse $M^+=(M^*M)^+M^*$ with $(M^*M)^+$ from the spectral decomposition ($0^{-1}=0$). `gklcA α₀ N` is $A_N$ and `gklcCNorm α₀ N` is the operator norm $\|C_N\|$ (Euclidean norms).
--
--   **Formalization Note.** $B_{N+1}=A_N-\mathrm{Re}(X_N)$ has the size $2n\times2n$ of Alice's block, so for $N\ge1$ every block of $\alpha_N$ is $2n\times2n$ and the symplectic matrix of its $B$ block (in $X_N$ and in $\sigma=\sigma_A\oplus\sigma_B$ of the test $\alpha_N-i\sigma\ge0$) is $\sigma_A$. The page's "sequence of $2n+2m\times2n+2m$ matrices" and $\sigma_B$ are literally meaningful only for $N=0$ (or $n=m$); the Lean uses Bob's sizes and $\sigma_B$ at $N=0$ and Alice's sizes and $\sigma_A$ for $N\ge1$. $\alpha_{N+1}=0$ is represented by zero blocks.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Eqs. (3.67)–(3.68) and footnote 6, p. 40

import Definitions.hex_65.hex_71.Def_KeylQIT_Gaussian_Basic

noncomputable section

open Complex
open scoped Matrix ComplexOrder

namespace KeylQIT.Gaussian

/-!
# The nonlinear matrix map `α_N ↦ α_{N+1}` of Eqs. (3.67)–(3.68)

M. Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, Section 3.3.3,
p. 40 (PDF 41), with footnote 6 (pseudo inverse).

`α_N = [[A_N, C_N], [C_Nᵀ, B_N]]` (3.67). Given `α_0`, `A_{N+1} = B_{N+1} = A_N − Re(X_N)`,
`C_{N+1} = −Im(X_N)` if `α_N − iσ ≥ 0`, and `α_{N+1} = 0` otherwise, with
`X_N = C_N (B_N − iσ_B)⁻¹ C_Nᵀ` and the pseudo inverse when `B_N − iσ_B` is singular (3.68).
Since `B_{N+1} = A_N − Re(X_N)` has the size of Alice's block, for `N ≥ 1` all blocks have
Alice's size `2n × 2n` and the symplectic matrix of the `B` block is `σ_A`; only `α_0` has the
`(2n + 2m) × (2n + 2m)` shape.
-/

/-- Pseudo inverse of a Hermitian matrix from its spectral decomposition: the eigenvalues are
inverted, with `0⁻¹ = 0`. Then `M M⁺ = M⁺ M` is the projector onto the range of `M`
(footnote 6, p. 40). -/
def hermPinv {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    Matrix n n ℂ :=
  (hM.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((hM.eigenvalues i : ℂ))⁻¹) *
      star (hM.eigenvectorUnitary : Matrix n n ℂ)

/-- The (Moore–Penrose) pseudo inverse `M⁺ = (Mᴴ M)⁺ Mᴴ` of a square complex matrix. For a
Hermitian `M` (the case `B_N − iσ_B` of (3.68)) it satisfies `M M⁺ = M⁺ M =` the projector onto
the range of `M`, which is footnote 6; for an invertible `M` it is `M⁻¹`. -/
def pinv {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : Matrix n n ℂ :=
  hermPinv (Matrix.isHermitian_conjTranspose_mul_self M) * Mᴴ

/-- Operator norm `‖C‖` of a real `a × b` matrix, as a map `ℝ^b → ℝ^a` with Euclidean norms. -/
def matOpNorm {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (C : Matrix a b ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin C)‖

open Classical in
/-- One step of (3.68): from the blocks `A` (size `a`), `B` (size `b`), `C` (`a × b`) of `α_N`
and the symplectic matrices `σ_a`, `σ_b` of the two blocks, return
`(A_{N+1}, B_{N+1}, C_{N+1}) = (A − Re X, A − Re X, −Im X)`, `X = C (B − iσ_b)⁺ Cᵀ`, if
`α_N − iσ ≥ 0` (with `σ = σ_a ⊕ σ_b`), and `(0, 0, 0)` otherwise. -/
def gklcStep {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (σa : Matrix a a ℝ) (σb : Matrix b b ℝ) (A : Matrix a a ℝ) (B : Matrix b b ℝ)
    (C : Matrix a b ℝ) : Matrix a a ℝ × Matrix a a ℝ × Matrix a a ℝ :=
  if (complexify (Matrix.fromBlocks A C Cᵀ B) -
      I • complexify (Matrix.fromBlocks σa 0 0 σb)).PosSemidef then
    let X : Matrix a a ℂ :=
      (C.map (fun r => (r : ℂ))) * pinv (complexify B - I • complexify σb) *
        (Cᵀ.map (fun r => (r : ℂ)))
    (A - X.map Complex.re, A - X.map Complex.re, -X.map Complex.im)
  else (0, 0, 0)

/-- Alice's block `A_0` of `α_0` (3.67). -/
def blockA {ιA ιB : Type} (α : Matrix ((ιA ⊕ ιB) × Fin 2) ((ιA ⊕ ιB) × Fin 2) ℝ) :
    Matrix (ιA × Fin 2) (ιA × Fin 2) ℝ :=
  fun x y => α (Sum.inl x.1, x.2) (Sum.inl y.1, y.2)

/-- Bob's block `B_0` of `α_0` (3.67). -/
def blockB {ιA ιB : Type} (α : Matrix ((ιA ⊕ ιB) × Fin 2) ((ιA ⊕ ιB) × Fin 2) ℝ) :
    Matrix (ιB × Fin 2) (ιB × Fin 2) ℝ :=
  fun x y => α (Sum.inr x.1, x.2) (Sum.inr y.1, y.2)

/-- The off-diagonal block `C_0` of `α_0` (3.67) (rows Alice, columns Bob). -/
def blockC {ιA ιB : Type} (α : Matrix ((ιA ⊕ ιB) × Fin 2) ((ιA ⊕ ιB) × Fin 2) ℝ) :
    Matrix (ιA × Fin 2) (ιB × Fin 2) ℝ :=
  fun x y => α (Sum.inl x.1, x.2) (Sum.inr y.1, y.2)

/-- The blocks `(A_{k+1}, B_{k+1}, C_{k+1})` of `α_{k+1}`, `k ∈ ℕ`, all of Alice's size. -/
def gklcTail {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (α0 : Matrix ((ιA ⊕ ιB) × Fin 2) ((ιA ⊕ ιB) × Fin 2) ℝ) :
    ℕ → Matrix (ιA × Fin 2) (ιA × Fin 2) ℝ × Matrix (ιA × Fin 2) (ιA × Fin 2) ℝ ×
      Matrix (ιA × Fin 2) (ιA × Fin 2) ℝ
  | 0 => gklcStep (sympl ιA) (sympl ιB) (blockA α0) (blockB α0) (blockC α0)
  | k + 1 =>
      gklcStep (sympl ιA) (sympl ιA) (gklcTail α0 k).1 (gklcTail α0 k).2.1
        (gklcTail α0 k).2.2

/-- `A_N`, `N ∈ ℕ`, the upper left block of `α_N` (3.67)–(3.68). -/
def gklcA {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (α0 : Matrix ((ιA ⊕ ιB) × Fin 2) ((ιA ⊕ ιB) × Fin 2) ℝ) :
    ℕ → Matrix (ιA × Fin 2) (ιA × Fin 2) ℝ
  | 0 => blockA α0
  | N + 1 => (gklcTail α0 N).1

/-- `‖C_N‖`, `N ∈ ℕ`, the operator norm of the off-diagonal block of `α_N` (3.67)–(3.68). -/
def gklcCNorm {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (α0 : Matrix ((ιA ⊕ ιB) × Fin 2) ((ιA ⊕ ιB) × Fin 2) ℝ) : ℕ → ℝ
  | 0 => matOpNorm (blockC α0)
  | N + 1 => matOpNorm (gklcTail α0 N).2.2

end KeylQIT.Gaussian


