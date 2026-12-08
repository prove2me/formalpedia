-- Prove2me | Definitions.hex_28.hex_f5.Def_MayersUSQC_BB84
-- name    : MayersUSQC_BB84
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:23.574925+00:00
-- url     : https://prove2.me/theorems/28f564ce-e6ff-5985-81c3-e1f46772d923
-- title:
--   The BB84 states $\Psi(\alpha,\theta)$ on $(\mathbb C^2)^{\otimes E}$, pure states and POVMs
-- statement:
--   A basis is $+$ (rectilinear) or $\times$ (diagonal). The BB84 states (Fig. 1) are $\Psi(0,+)=|0\rangle$, $\Psi(1,+)=|1\rangle$, $\Psi(0,\times)=(|0\rangle+|1\rangle)/\sqrt2$, $\Psi(1,\times)=(|0\rangle-|1\rangle)/\sqrt2$, and for strings $\alpha\in\{0,1\}^E$, $\theta\in\{+,\times\}^E$ the state of the photons in $E$ is $|\Psi(\alpha,\theta)\rangle=\bigotimes_{i\in E}\Psi(\alpha[i],\theta[i])$. A POVM with outcomes $x$ is a family of positive semidefinite operators $E_x$ with $\sum_xE_x=I$ (Section 3.3); $|\psi\rangle\langle\psi|$ is the pure-state operator.
--
--   **Formalization Note** A basis is a `Bool` (`false` = $+$, `true` = $\times$). $(\mathbb C^2)^{\otimes E}$ is $\mathbb C^{\{0,1\}^E}$, with computational basis indexed by the strings $E\to$ `ZMod 2`. The paper allows any realization of the BB84 states ("the proof remains the same"); this is the one of Fig. 1. No published POVM predicate is reused: `FuchsVdGraaf.IsPOVM` indexes outcomes by `Fin m`, while outcomes here are strings and arbitrary finite types.
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Section 4.1, Step 1 and Fig. 1, pp. 367–368; Section 3.3, p. 362

import Mathlib

/-!
# The BB84 states

Mayers, *Unconditional Security in Quantum Cryptography*, arXiv:quant-ph/9802025 (J. ACM 48(3)
text), Section 4.1, Step 1 and Fig. 1, pp. 367–368.

A basis is a `Bool`: `false` is the rectilinear basis `+`, `true` the diagonal basis `×`. The
state space of one photon is `ℂ²` with computational basis `|0⟩, |1⟩` indexed by `ZMod 2`; the
state space of the photons at a finite set of positions `ι` is `(ℂ²)^{⊗ι}`, the vectors indexed by
strings `ι → ZMod 2`.
-/

namespace MayersUSQC

open scoped ComplexOrder

/-- Fig. 1 (p. 368): the BB84 states `Ψ(0,+) = |0⟩` (0°), `Ψ(1,+) = |1⟩` (90°),
`Ψ(0,×) = (|0⟩ + |1⟩)/√2` (45°), `Ψ(1,×) = (|0⟩ − |1⟩)/√2` (−45°). -/
noncomputable def qubitState (x : ZMod 2) (θ : Bool) : ZMod 2 → ℂ :=
  fun y => if θ then (if x = 1 ∧ y = 1 then -1 else 1) / (Real.sqrt 2 : ℂ)
    else if y = x then 1 else 0

/-- p. 367: for `α ∈ {0,1}^ι` and bases `θ ∈ {+,×}^ι`, the state `|Ψ(α, θ)⟩ = ⊗_{i ∈ ι}
Ψ(α[i], θ[i])` of the photons in `ι`. -/
noncomputable def bb84 {ι : Type*} [Fintype ι] (α : ι → ZMod 2) (θ : ι → Bool) :
    (ι → ZMod 2) → ℂ :=
  fun y => ∏ i, qubitState (α i) (θ i) (y i)

/-- The pure-state density matrix `|ψ⟩⟨ψ|`. -/
def pureState {n : Type*} (ψ : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec ψ (star ψ)

/-- A POVM with outcomes `ι` on `ℂ^n`: positive semidefinite operators summing to the identity. -/
def IsPOVM {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n] (E : ι → Matrix n n ℂ) : Prop :=
  (∀ i, (E i).PosSemidef) ∧ ∑ i, E i = 1

end MayersUSQC


