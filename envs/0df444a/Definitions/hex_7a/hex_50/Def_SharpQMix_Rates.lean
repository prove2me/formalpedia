-- Prove2me | Definitions.hex_7a.hex_50.Def_SharpQMix_Rates
-- name    : SharpQMix_Rates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:45.083897+00:00
-- url     : https://prove2.me/theorems/7a50eef1-9b19-5f7a-ad8b-e03729f37dde
-- title:
--   Average states $\bar\rho(t)$ of evolving ensembles and the reduced state $\operatorname{Tr}_{Bb}|\psi(t)\rangle\langle\psi(t)|$
-- statement:
--   All Hilbert spaces are finite dimensional.
--
--   1. For a **binary ensemble** $\mathcal E=\{(1-p,\rho_1),(p,\rho_2)\}$ whose constituent $\rho_2$ evolves under a Hamiltonian $H$, the average state is $\bar\rho(t)=(1-p)\rho_1+p\,e^{itH}\rho_2e^{-itH}$.
--   2. For an **ensemble** $\{(p_i,\rho_i)\}$ whose constituents evolve under Hamiltonians $H_i$, $\bar\rho(t)=\sum_i p_i\,e^{itH_i}\rho_ie^{-itH_i}$.
--   3. For a pure state $|\psi\rangle\in\mathcal H_a\otimes\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_b$ and a bipartite interaction $H_{AB}$ acting as $H=\mathbf 1_a\otimes H_{AB}\otimes\mathbf 1_b$, the evolved state is $\psi(t)=e^{-itH}\psi$, and its reduced state across the cut $aA\,|\,Bb$ is $\operatorname{Tr}_{Bb}|\psi(t)\rangle\langle\psi(t)|$.
--
--   The **mixing rate** is the derivative at $t=0$ of the von Neumann entropy $S(\bar\rho(t))$ (Eq. (20)), and the **entangling rate** $\Gamma(H,\psi)$ is the derivative at $t=0$ of the entanglement entropy $S(\operatorname{Tr}_{Bb}|\psi(t)\rangle\langle\psi(t)|)$ (p. 1).
--
--   **Formalization Note** The basis of $\mathcal H_a\otimes\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_b$ is indexed by $(a\times A)\times(B\times b)$, so the published partial trace `WildeQIT.partialTraceRight` traces out $Bb$. The evolution $e^{-itH}$ of the pure state is a reading of 'evolving under'; the opposite sign changes $\Gamma$ to $-\Gamma$ and leaves $|\Gamma|$ unchanged.
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, p. 1 (binary ensemble, entangling rate), p. 3 (Eq. (20), Theorem 2)

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

/-!
# Mixing and entangling dynamics

A. Stottmeister, arXiv:2609.39814v1, p. 1 (binary ensemble, entangling rate) and p. 3, Eq. (20)
and Theorem 2. All Hilbert spaces are finite dimensional (p. 3).

* Binary ensemble `E = {(1 − p, ρ₁), (p, ρ₂)}`: `ρ̄(t) = (1 − p)ρ₁ + p e^{itH} ρ₂ e^{−itH}`.
* General ensemble `{(pᵢ, ρᵢ)}`: `ρ̄(t) = ∑ᵢ pᵢ e^{itHᵢ} ρᵢ e^{−itHᵢ}`.
* Entangling: `|ψ⟩ ∈ H_a ⊗ H_A ⊗ H_B ⊗ H_b`, `H = 1_a ⊗ H_AB ⊗ 1_b`, `ψ(t) = e^{−itH} ψ`, and
  the reduced state of `aA` is `Tr_{Bb} |ψ(t)⟩⟨ψ(t)|`.
-/

open Matrix
open scoped ComplexOrder

namespace SharpQMix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Average state of the binary ensemble whose second constituent evolves under `H`:
`ρ̄(t) = (1 − p)ρ₁ + p e^{itH} ρ₂ e^{−itH}` (p. 3). -/
noncomputable def binaryMix (p : ℝ) (ρ₁ ρ₂ Hm : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ₁ + (p : ℂ) • evolve Hm t ρ₂

/-- Average state of the ensemble `{(pᵢ, ρᵢ)}` whose constituents evolve under `Hᵢ`:
`ρ̄(t) = ∑ᵢ pᵢ e^{itHᵢ} ρᵢ e^{−itHᵢ}` (p. 3). -/
noncomputable def ensembleMix {m : Type*} [Fintype m] (p : m → ℝ) (ρ Hm : m → Matrix n n ℂ)
    (t : ℝ) : Matrix n n ℂ :=
  ∑ i, (p i : ℂ) • evolve (Hm i) t (ρ i)

/-- The interaction `H = 1_a ⊗ H_AB ⊗ 1_b` on `H_a ⊗ H_A ⊗ H_B ⊗ H_b`, with the basis of the full
space indexed by `(a × A) × (B × b)` (the cut `aA | Bb`). -/
def embedAB {a A B b : Type} [DecidableEq a] [DecidableEq b] (HAB : Matrix (A × B) (A × B) ℂ) :
    Matrix ((a × A) × (B × b)) ((a × A) × (B × b)) ℂ :=
  Matrix.of fun x y =>
    if x.1.1 = y.1.1 ∧ x.2.2 = y.2.2 then HAB (x.1.2, x.2.1) (y.1.2, y.2.1) else 0

/-- The reduced state on `aA` of the evolved pure state:
`Tr_{Bb} |ψ(t)⟩⟨ψ(t)|` with `ψ(t) = e^{−itH} ψ` and `H = 1_a ⊗ H_AB ⊗ 1_b`. -/
noncomputable def reducedState {a A B b : Type} [Fintype a] [Fintype A] [Fintype B] [Fintype b]
    [DecidableEq a] [DecidableEq A] [DecidableEq B] [DecidableEq b]
    (HAB : Matrix (A × B) (A × B) ℂ) (ψ : (a × A) × (B × b) → ℂ) (t : ℝ) :
    Matrix (a × A) (a × A) ℂ :=
  let ψt := NormedSpace.exp ((-(Complex.I * (t : ℂ))) • embedAB (a := a) (b := b) HAB) *ᵥ ψ
  WildeQIT.partialTraceRight (Matrix.vecMulVec ψt (star ψt))

end SharpQMix


