-- Prove2me | Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic
-- name    : UnivCorrDetect_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:54:47.085725+00:00
-- url     : https://prove2.me/theorems/65c15705-a816-5cb6-83dc-53aeb6393df6
-- title:
--   Finite systems, tensor powers, cq states, tests, POVMs, trace norm, message counts and $N^{\otimes n}\otimes\mathrm{id}$
-- statement:
--   Standing conventions of Section II (p. 3) and the objects shared by all results.
--
--   * Systems are finite index types; $\mathcal D(\mathcal H)$ is the set of density matrices (published `QAlgorithms.IsDensityMatrix`). A probability vector is $p\ge0$ with $\sum_xp(x)=1$ (zeros allowed).
--   * A **test** is $0\le P\le I$ (p. 7); a **projector** is $P=P^\dagger=P^2$; a **POVM** $\{\Lambda_i\}$ has $\Lambda_i\ge0$, $\sum_i\Lambda_i=I$.
--   * $\rho^{\otimes n}$ is indexed by $X^n$ (`Fin n → a`), entry $\prod_k\rho_{i_k j_k}$; $\rho_1\otimes\cdots\otimes\rho_n$ likewise. $p^{\otimes k}(s)=\prod_jp(s_j)$.
--   * The cq state $\rho_{XB}=\sum_xp(x)|x\rangle\langle x|\otimes\rho^x_B$.
--   * The trace norm $\|A\|_1=\operatorname{Tr}\sqrt{A^\dagger A}$.
--   * The message count of rate $R$ at block length $n$ is $M_n=\lceil2^{nR}\rceil$.
--   * For a channel $N$ (published `WildeQIT.QChannel`, Kraus operators $K_i$): $(N\otimes\mathrm{id}_C)(\rho)=\sum_i(K_i\otimes I)\rho(K_i\otimes I)^\dagger$ and $(N^{\otimes n}\otimes\mathrm{id}_C)(\rho)=\sum_{i_1,\dots,i_n}(K_{i_1}\otimes\cdots\otimes K_{i_n}\otimes I)\rho(\cdots)^\dagger$.
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Section II, p. 3; Section III.A, p. 7

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement

/-!
# Finite quantum systems, tensor powers, tests and channels

Watanabe–Matsuura–Takagi, *All you need is the universal correlation detector*, arXiv:2609.29954v1,
Section II (p. 3), Section III.A (p. 7), and the channel conventions of pp. 7, 10, 16.

* Systems are finite index types; `D(H)` is the set of density matrices, the published
  `QAlgorithms.IsDensityMatrix` (positive semidefinite, trace one).
* `ρ^{⊗n}` is a matrix indexed by `Fin n → a` (register `k` carries copy `k`); a product of
  different states `ρ^{x_1} ⊗ ⋯ ⊗ ρ^{x_n}` is `tensorProd`. For a bipartite `ρ_{XB}`, `ρ_{XB}^{⊗n}`
  lives on `Fin n → X × B`, and `ρ_X^{⊗n} ⊗ ρ_B^{⊗n}` is written on the same register layout as
  `(ρ_X ⊗ ρ_B)^{⊗n}`.
* A quantum channel is the published `WildeQIT.QChannel` (Choi–Kraus form). `N ⊗ id_C` and
  `N^{⊗n} ⊗ id_C` act through the Kraus operators `K_i ⊗ I` and `K_{i_1} ⊗ ⋯ ⊗ K_{i_n} ⊗ I`.
* Partial traces are the published `QAlgorithms.traceLeft` (trace out the first factor) and
  `QAlgorithms.traceRight` (trace out the second factor).
-/

namespace UnivCorrDetect

open Matrix
open scoped Kronecker ComplexOrder

variable {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
  [DecidableEq a] [DecidableEq b] [DecidableEq c]

/-- A probability vector on a finite alphabet (zeros allowed). -/
def IsProbVec (p : a → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- A test (two-outcome POVM element) `0 ≤ P ≤ I` (p. 7). -/
def IsTest (P : Matrix a a ℂ) : Prop := P.PosSemidef ∧ (1 - P).PosSemidef

/-- An orthogonal projector `P = P† = P²`. -/
def IsProjector (P : Matrix a a ℂ) : Prop := P.IsHermitian ∧ P * P = P

/-- A POVM with outcome set `ι`: positive semidefinite elements summing to the identity. -/
def IsPOVM {ι : Type} [Fintype ι] (Λ : ι → Matrix a a ℂ) : Prop :=
  (∀ i, (Λ i).PosSemidef) ∧ ∑ i, Λ i = 1

/-- The tensor power `ρ^{⊗n}`, indexed by `Fin n → a`. For `n = 0` it is the `1 × 1` matrix `1`. -/
def tensorPow (ρ : Matrix a a ℂ) (n : ℕ) : Matrix (Fin n → a) (Fin n → a) ℂ :=
  Matrix.of fun i j => ∏ k, ρ (i k) (j k)

/-- The product state `ρ_1 ⊗ ⋯ ⊗ ρ_n` of a family of matrices, indexed by `Fin n → a`. -/
def tensorProd {n : ℕ} (ρs : Fin n → Matrix a a ℂ) : Matrix (Fin n → a) (Fin n → a) ℂ :=
  Matrix.of fun i j => ∏ k, ρs k (i k) (j k)

/-- The i.i.d. probability `p^{⊗k}(s) = ∏_j p(s_j)` of a string `s ∈ X^k`. -/
def iidProb (p : a → ℝ) {k : ℕ} (s : Fin k → a) : ℝ := ∏ j, p (s j)

/-- The classical–quantum state `ρ_{XB} = Σ_x p(x) |x⟩⟨x|_X ⊗ ρ^x_B` (p. 7). -/
def cqState (p : a → ℝ) (ρs : a → Matrix b b ℂ) : Matrix (a × b) (a × b) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then (p i.1 : ℂ) * ρs i.1 i.2 j.2 else 0

/-- The trace norm `‖A‖₁ = Tr √(A† A)`. -/
noncomputable def traceNorm (A : Matrix a a ℂ) : ℝ :=
  (cfc Real.sqrt (Aᴴ * A)).trace.re

/-- The number of messages `M_n = ⌈2^{nR}⌉` of a code of real rate `R` and block length `n`
(at least `2^{nR}` messages; `1` when `R ≤ 0`). -/
noncomputable def msgCount (R : ℝ) (n : ℕ) : ℕ := ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊

/-- `(N ⊗ id_C)(ρ)` for a channel `N : D(H_a) → D(H_b)` and `ρ` on `a ⊗ c`. -/
def chanApplyId (N : WildeQIT.QChannel a b) (ρ : Matrix (a × c) (a × c) ℂ) :
    Matrix (b × c) (b × c) ℂ :=
  ∑ i, (N.K i ⊗ₖ (1 : Matrix c c ℂ)) * ρ * (N.K i ⊗ₖ (1 : Matrix c c ℂ))ᴴ

/-- The Kraus operator `K_{i_1} ⊗ ⋯ ⊗ K_{i_n}` of `N^{⊗n}`. -/
def chanTensorPowKraus (N : WildeQIT.QChannel a b) (n : ℕ) (i : Fin n → N.ι) :
    Matrix (Fin n → b) (Fin n → a) ℂ :=
  Matrix.of fun y x => ∏ k, N.K (i k) (y k) (x k)

/-- `(N^{⊗n} ⊗ id_C)(ρ)` for `ρ` on `a^{⊗n} ⊗ c`: `n` uses of the channel `N` on the registers
`Fin n → a`, the identity on `c`. -/
def chanTensorPowApplyId (N : WildeQIT.QChannel a b) (n : ℕ)
    (ρ : Matrix ((Fin n → a) × c) ((Fin n → a) × c) ℂ) :
    Matrix ((Fin n → b) × c) ((Fin n → b) × c) ℂ :=
  ∑ i : Fin n → N.ι, (chanTensorPowKraus N n i ⊗ₖ (1 : Matrix c c ℂ)) * ρ *
    (chanTensorPowKraus N n i ⊗ₖ (1 : Matrix c c ℂ))ᴴ

end UnivCorrDetect


