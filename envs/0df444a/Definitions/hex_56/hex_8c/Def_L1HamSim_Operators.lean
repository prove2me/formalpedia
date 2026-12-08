-- Prove2me | Definitions.hex_56.hex_8c.Def_L1HamSim_Operators
-- name    : L1HamSim_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:39:29.586423+00:00
-- url     : https://prove2.me/theorems/568ca6d2-07a1-5120-9bb8-fa242f2dccba
-- title:
--   Matrices, spectral norm $\|\cdot\|_\infty$, unitary channels $\rho\mapsto U\rho U^\dagger$, piecewise continuity
-- statement:
--   Operators act on $\mathbb C^n$ and are $n\times n$ complex matrices (`Mat n`). Linear maps on the space of matrices (channels) are represented as functions $\mathrm{Mat}\,n\to\mathrm{Mat}\,n$; composition of channels is composition of functions.
--
--   - `specNorm A` $=\|A\|_\infty=\max_{|\psi\rangle}\|A|\psi\rangle\|_2$ (Eq. (10)), the spectral norm, i.e. the operator norm of $A$ on the Euclidean space $\mathbb C^n$.
--   - `adMap U` is the map $\rho\mapsto U\rho U^\dagger$ (Eq. (8), Lemma 2); for unitary $U$ it is the unitary channel of $U$.
--   - `PiecewiseContinuousOn H a b`: $H$ is continuous on $[a,b]$ except at finitely many points (Section 3.1, p. 14), i.e. there is a finite set $S$ with $H$ continuous on $[a,b]\setminus S$.
--
--   The diamond norm (17), $\|\mathcal E\|_\diamond=\max\{\|(\mathcal E\otimes1_{\mathcal H})(B)\|_1:\|B\|_1\le1\}$ with $B$ on $\mathcal H\otimes\mathcal H$ and **no factor $1/2$**, is the published `RandomDimReduction.Channel.diamond` (reference system of the input dimension, valued in $[0,\infty]$).
-- source:
--   D. W. Berry, A. M. Childs, Y. Su, X. Wang, N. Wiebe, Time-dependent Hamiltonian simulation with L1-norm scaling, arXiv:1906.07115v2, Section 2.2, Eqs. (10), (17), pp. 6-7; Eq. (8), p. 6; Section 3.1, p. 14

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

/-!
# Matrices, spectral norm, unitary channels, piecewise continuity

Berry, Childs, Su, Wang, Wiebe, *Time-dependent Hamiltonian simulation with L1-norm scaling*,
arXiv:1906.07115v2, Section 2.1 (p. 5, Eq. (8)), Section 2.2 (pp. 6-7, Eqs. (10), (17)),
Section 3.1 (p. 14).

Operators act on `ℂ^n` and are `n × n` complex matrices (`Mat n`). Linear maps on the space of
matrices ("channels") are represented as functions `Mat n → Mat n`; their composition is function
composition and their difference is the pointwise difference.

* `specNorm A = ‖A‖_∞`, the spectral norm (Eq. (10): `max_{|ψ⟩} ‖A|ψ⟩‖₂`, the largest singular
  value), i.e. the operator norm of `A` on the Euclidean space `ℂ^n` (Mathlib's `L2Operator` norm).
* `adMap U ρ = U ρ U†`, the channel of a matrix `U` (Eq. (8), Lemma 2): for unitary `U` it is the
  unitary channel of the paper.
* The diamond norm (17), `‖Φ‖_⋄ = max{‖(Φ ⊗ 1)(B)‖₁ : ‖B‖₁ ≤ 1}` over `B` on `ℂ^n ⊗ ℂ^n`, unhalved,
  is the published `RandomDimReduction.Channel.diamond` (values in `[0, ∞]`, reference system of
  the input dimension, placed on the left); it is used directly in the theorems.
* `PiecewiseContinuousOn H a b`: `H` is continuous on `[a, b]` except at finitely many points
  (Section 3.1, p. 14: "continuous except on a finite number of points").
-/

namespace L1HamSim

/-- `n × n` complex matrices: operators on `ℂ^n`. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The spectral norm `‖A‖_∞` (largest singular value; Eq. (10), p. 6): the operator norm of `A`
on the Euclidean space `ℂ^n` (Mathlib's `Matrix.Norms.L2Operator` norm). -/
def specNorm {n : ℕ} (A : Mat n) : ℝ := ‖A‖

/-- The map `ρ ↦ U ρ U†` (Eq. (8), p. 6; Lemma 2, p. 7). For a unitary `U` this is the unitary
channel associated with `U`. -/
def adMap {n : ℕ} (U : Mat n) (ρ : Mat n) : Mat n := U * ρ * Uᴴ

/-- `H` is continuous on `[a, b]` except at finitely many points (p. 14): there is a finite set
`S` such that the restriction of `H` to `[a, b] \ S` is continuous. -/
def PiecewiseContinuousOn {n : ℕ} (H : ℝ → Mat n) (a b : ℝ) : Prop :=
  ∃ S : Finset ℝ, ContinuousOn H (Set.Icc a b \ (S : Set ℝ))

end L1HamSim


