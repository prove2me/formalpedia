-- Prove2me | Definitions.hex_42.hex_14.Def_HamSimOptLB_TimeEvolution
-- name    : HamSimOptLB_TimeEvolution
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:45.583485+00:00
-- url     : https://prove2.me/theorems/4214948a-6e2b-5aeb-9225-be1e30057991
-- title:
--   Piecewise-constant Hamiltonians $H(\tau)=\sum_ja_jh_j(\tau)$, their time-ordered evolution and their classical oracle
-- statement:
--   $e^{-i\tau H}$ is the matrix exponential. A **piecewise-constant time-dependent Hamiltonian** with $L$ terms on $(0,t]$ is given by breakpoints $\tau_0,\dots,\tau_m$ and terms $h_j(\tau)$ ($j=1,\dots,L$). It is **admissible** (Eqs. (1)–(2)) if $0=\tau_0<\tau_1<\dots<\tau_m=t$, the terms are constant on every piece $(\tau_k,\tau_{k+1}]$, and for every $\tau\in(0,t]$ each $h_j(\tau)$ is Hermitian, $2$-local and of operator norm $\|h_j(\tau)\|=1$, and the $L$ terms $h_1(\tau),\dots,h_L(\tau)$ are pairwise distinct.
--
--   For coefficients $a$, $H(\tau)=\sum_ja_jh_j(\tau)$; its **ideal evolution** $\mathcal T\exp\big(-i\int_0^tH(\tau)\,d\tau\big)$ is the time-ordered product
--   $$U_H=e^{-i(\tau_m-\tau_{m-1})H(\tau_m)}\cdots e^{-i(\tau_1-\tau_0)H(\tau_1)},$$
--   the first piece acting first. Its **classical oracle** $O_H$ (Definition B.5) answers a query $(j,\tau)\in[L]\times(0,t]$ with $(a_j,h_j(\tau))$.
--
--   The operator norm is the published `SparseHamSim.opNorm` (spectral norm).
-- source:
--   A. Zlokapa, R. R. Allen, A. W. Harrow, Optimal Lower Bounds for Hamiltonian Simulation, arXiv:2607.19852v1, Eqs. (1)-(2), p. 1; Theorems 1-2, p. 3; Definition B.5, p. 9

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_71.hex_61.Def_HamSimOptLB_Basic

/-!
# Piecewise-constant time-dependent Hamiltonians `H(τ) = ∑_j a_j h_j(τ)`, their time-ordered
evolution and their classical oracle

Zlokapa, Allen, Harrow, *Optimal Lower Bounds for Hamiltonian Simulation*, arXiv:2607.19852v1,
Eqs. (1)-(2) (p. 1), Theorems 1-2 (p. 3) and Definition B.5 (p. 9).

* `evolve τ H = e^{−iτH}` (matrix exponential).
* A piecewise-constant Hamiltonian on `(0, t]` is given by a partition
  `0 = τ_0 < τ_1 < ⋯ < τ_m = t` and terms `h τ j` (`j = 0, …, L-1` for the paper's
  `h_1, …, h_L`) that are constant on every piece `(τ_k, τ_{k+1}]`. It is admissible for Eq. (1)
  if every term `h_j(τ)`, `τ ∈ (0, t]`, is Hermitian, has operator norm `1` and is 2-local, and the
  terms are pairwise distinct.
* The ideal evolution `T exp(−i∫_0^t H(τ)dτ)` of `H(τ) = ∑_j a_j h_j(τ)` is the time-ordered product
  `e^{−i(τ_m − τ_{m−1})H_{m−1}} ⋯ e^{−i(τ_1 − τ_0)H_0}` (later pieces act last).
* The classical oracle `O_H` of Definition B.5 answers a query `(j, τ) ∈ [L] × (0, t]` with
  `(a_j, h_j(τ))`.

The operator norm is the published `SparseHamSim.opNorm` (spectral norm).
-/

namespace HamSimOptLB

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `e^{−iτH}`. -/
noncomputable def evolve (τ : ℝ) (H : Op X) : Op X :=
  NormedSpace.exp ((-(Complex.I * (τ : ℂ))) • H)

/-- A piecewise-constant time-dependent family of `L` terms on the register `X`: breakpoints
`τs 0, …, τs m` and terms `h τ j` at time `τ`. -/
structure PWHamiltonian (X : Type) (L : ℕ) where
  /-- Number of pieces. -/
  m : ℕ
  /-- Breakpoints `τ_0, …, τ_m`. -/
  τs : Fin (m + 1) → ℝ
  /-- The term `h_j(τ)` (0-based `j`). -/
  h : ℝ → Fin L → Op X

/-- Admissibility for Eqs. (1)-(2) on `(0, t]`: `0 = τ_0 < ⋯ < τ_m = t`, the terms are constant on
each piece `(τ_k, τ_{k+1}]`, and at every `τ ∈ (0, t]` every term is Hermitian, 2-local, of operator
norm `1`, and the `L` terms are pairwise distinct. -/
def PWHamiltonian.IsAdmissible {L : ℕ} (H : PWHamiltonian X L) (t : ℝ) : Prop :=
  H.τs 0 = 0 ∧ H.τs (Fin.last H.m) = t ∧ StrictMono H.τs ∧
    (∀ k : Fin H.m, ∀ τ ∈ Set.Ioc (H.τs k.castSucc) (H.τs k.succ), H.h τ = H.h (H.τs k.succ)) ∧
    (∀ τ ∈ Set.Ioc (0 : ℝ) t, ∀ j, (H.h τ j).IsHermitian ∧
      SparseHamSim.opNorm (H.h τ j) = 1 ∧ IsLocal 2 (H.h τ j)) ∧
    (∀ τ ∈ Set.Ioc (0 : ℝ) t, Function.Injective (H.h τ))

/-- `H(τ) = ∑_j a_j h_j(τ)`. -/
def PWHamiltonian.ham {L : ℕ} (H : PWHamiltonian X L) (a : Fin L → ℝ) (τ : ℝ) : Op X :=
  ∑ j, ((a j : ℝ) : ℂ) • H.h τ j

/-- The ideal evolution `T exp(−i∫_0^t H(τ)dτ)` of the piecewise-constant `H(τ) = ∑_j a_j h_j(τ)`:
the ordered product `e^{−i(τ_m−τ_{m−1})H(τ_m)} ⋯ e^{−i(τ_1−τ_0)H(τ_1)}`, the first piece acting
first. -/
noncomputable def PWHamiltonian.evolution {L : ℕ} (H : PWHamiltonian X L) (a : Fin L → ℝ) :
    Op X :=
  (List.ofFn fun k : Fin H.m =>
    evolve (H.τs k.succ - H.τs k.castSucc) (H.ham a (H.τs k.succ))).reverse.prod

/-- The classical oracle `O_H` (Definition B.5): the query `(j, τ) ∈ [L] × (0, t]` returns
`(a_j, h_j(τ))`. -/
def PWHamiltonian.oracle {L : ℕ} (H : PWHamiltonian X L) (a : Fin L → ℝ) (t : ℝ) :
    Fin L × Set.Ioc (0 : ℝ) t → ℝ × Op X :=
  fun q => (a q.1, H.h q.2 q.1)

end HamSimOptLB


