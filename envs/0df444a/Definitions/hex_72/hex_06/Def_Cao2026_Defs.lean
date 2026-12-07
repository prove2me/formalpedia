-- Prove2me | Definitions.hex_72.hex_06.Def_Cao2026_Defs
-- name    : Cao2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-07T11:07:52.282076+00:00
-- url     : https://prove2.me/theorems/7206b613-0bca-576d-94e2-c55c983ec7ae
-- title:
--   RDIEP, SDIEP and SNIEP spectra; the matrices D4, D5, the tuple Λ4 and the quartic Q
-- statement:
--   $\Lambda\in\mathbb R^n$ is in $\mathrm{RDIEP}_n$ (resp. $\mathrm{SDIEP}_n$, $\mathrm{SNIEP}_n$) if some doubly stochastic (resp. symmetric doubly stochastic, symmetric entrywise nonnegative) $n\times n$ real matrix $M$ has $\operatorname{charpoly}M=\prod_i(X-\Lambda_i)$. $D_4=A_4/20$ and $D_5=A_5/16$ are the matrices of (1) and (8), $\Lambda_4=(1,(\sqrt{209}-3)/20,1/2,(-\sqrt{209}-3)/20)$ and $Q=65536x^4+65536x^3-16640x^2-32704x-7973$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Section 1, equations (1) and (8), Lemmas 2.1 and 3.2

import Mathlib

/-!
# Definitions for Cao (2026), *The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue
Problems Are Different for All n ≥ 4*

Source: Sen Cao, arXiv:2612.07048v1 (2026).

A real `n`-tuple `Λ` is *realized* by a real `n × n` matrix `M` when the characteristic polynomial
of `M` is `∏ᵢ (X - Λᵢ)`, i.e. `Λ` lists the eigenvalues of `M` with algebraic multiplicity, in any
order. `RDIEP n`, `SDIEP n` and `SNIEP n` are the sets of real `n`-tuples realized by a doubly
stochastic matrix, by a symmetric doubly stochastic matrix and by a symmetric entrywise nonnegative
matrix. Doubly stochastic is Mathlib's `doublyStochastic`: nonnegative entries, every row sum and
every column sum equal to `1`.
-/

namespace Cao2026

open Polynomial Matrix

/-- `RDIEP n`: the real `n`-tuples that are the spectrum of an `n × n` doubly stochastic matrix. -/
def RDIEP (n : ℕ) : Set (Fin n → ℝ) :=
  {Λ | ∃ M : Matrix (Fin n) (Fin n) ℝ, M ∈ doublyStochastic ℝ (Fin n) ∧
    M.charpoly = ∏ i, (X - C (Λ i))}

/-- `SDIEP n`: the real `n`-tuples that are the spectrum of an `n × n` symmetric doubly stochastic
matrix. -/
def SDIEP (n : ℕ) : Set (Fin n → ℝ) :=
  {Λ | ∃ M : Matrix (Fin n) (Fin n) ℝ, M ∈ doublyStochastic ℝ (Fin n) ∧ M.IsSymm ∧
    M.charpoly = ∏ i, (X - C (Λ i))}

/-- `SNIEP n`: the real `n`-tuples that are the spectrum of an `n × n` symmetric entrywise
nonnegative matrix. -/
def SNIEP (n : ℕ) : Set (Fin n → ℝ) :=
  {Λ | ∃ M : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ M i j) ∧ M.IsSymm ∧
    M.charpoly = ∏ i, (X - C (Λ i))}

/-- The matrix `D₄ = A₄ / 20` of equation (1). -/
noncomputable def D4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 20 : ℝ) • !![12, 3, 5, 0; 8, 12, 0, 0; 0, 0, 0, 20; 0, 5, 15, 0]

/-- The spectrum of `D₄` from Lemma 2.1: `1`, `(√209 - 3)/20`, `1/2`, `(-√209 - 3)/20`. -/
noncomputable def Λ4 : Fin 4 → ℝ :=
  ![1, (Real.sqrt 209 - 3) / 20, 1 / 2, (-Real.sqrt 209 - 3) / 20]

/-- The matrix `D₅ = A₅ / 16` of equation (8). -/
noncomputable def D5 : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 16 : ℝ) • !![0, 0, 4, 5, 7; 5, 0, 11, 0, 0; 0, 15, 0, 1, 0; 6, 0, 1, 0, 9; 5, 1, 0, 10, 0]

/-- The quartic factor `Q` of Lemma 3.2. -/
noncomputable def Q5 : ℝ[X] :=
  65536 * X ^ 4 + 65536 * X ^ 3 - 16640 * X ^ 2 - 32704 * X - 7973

end Cao2026


