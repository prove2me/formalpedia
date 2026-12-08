-- Prove2me | Definitions.hex_d7.hex_12.Def_KeylQIT_EntMeasures_PureAxioms
-- name    : KeylQIT_EntMeasures_PureAxioms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:22:27.351661+00:00
-- url     : https://prove2.me/theorems/d7122321-4ddc-5cd9-862f-10d49d373382
-- title:
--   Axioms E0–E5 for an entanglement measure on pure states
-- statement:
--   For a family $E$ of real functions read only at pure states $|\psi\rangle\langle\psi|$ ($\psi$ a unit vector), the Axioms E0–E5 of Subsection 5.1.1, each imposed at the pure states it involves:
--
--   * **E0** $E(|\psi\rangle\langle\psi|)\ge0$;
--   * **E1** $E$ vanishes on separable pure states; $E(|\psi\rangle\langle\psi|)\le E(|\Omega\rangle\langle\Omega|)=\log_2 d$ for $\psi\in\mathbb C^d\otimes\mathbb C^d$ and maximally entangled $\Omega$;
--   * **E2** $E(|\varphi\rangle\langle\varphi|)\le E(|\psi\rangle\langle\psi|)$ when an LOCC channel maps $|\psi\rangle\langle\psi|$ to $|\varphi\rangle\langle\varphi|$;
--   * **E3** convexity when $\rho$, $\sigma$ and $\lambda\rho+(1-\lambda)\sigma$ are all pure;
--   * **E4** (5.1) for sequences of pure states of $\mathcal H_N\otimes\mathcal H_N$;
--   * **E5** $E(\sigma\otimes\rho)=E(\sigma)+E(\rho)$ for pure $\sigma,\rho$ of the same $\mathcal H\otimes\mathcal K$.
--
--   `PureAxiomsE0toE5 E` is their conjunction.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Subsections 5.1.1–5.1.2 and Theorem 5.1.2, pp. 62–65

import Mathlib
import Definitions.hex_0b.hex_a9.Def_DHRUniq_BipartiteFunctional
import Definitions.hex_fc.hex_ef.Def_DHRUniq_IsUnitVec
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_7d.hex_4b.Def_ObliviousRSP_pureState
import Definitions.hex_cf.hex_ba.Def_KeylQIT_EntMeasures_IsSeparable
import Definitions.hex_bb.hex_6f.Def_KeylQIT_EntMeasures_IsMaxEntVec
import Definitions.hex_3e.hex_34.Def_KeylQIT_EntMeasures_bipTensor

open Filter Topology
open ObliviousRSP (pureState)

namespace KeylQIT.EntMeasures

/-!
# Axioms E0–E5 for an entanglement measure on pure states (Keyl, Subsections 5.1.1–5.1.2)

Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, pp. 62–65.
Theorem 5.1.2 speaks of "an entanglement measure on pure states which satisfies Axioms E0 – E5".
Such a measure is a family `E` of functions on the pure states `|ψ⟩⟨ψ|` (`ψ` a unit vector,
published `DHRUniq.IsUnitVec`; `|ψ⟩⟨ψ|` is the published `ObliviousRSP.pureState`) of all finite
dimensional bipartite systems; it is a `DHRUniq.BipartiteFunctional` read only at pure states.
Each axiom of Subsection 5.1.1 is stated for the pure states it involves: wherever the axiom
evaluates `E` at a state, that state is required to be pure.
-/

/-- **Axiom E0 on pure states**: `E(|ψ⟩⟨ψ|) ≥ 0`. -/
def PureAxiomE0 (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ),
    DHRUniq.IsUnitVec ψ → 0 ≤ E (pureState ψ)

/-- **Axiom E1 on pure states**: `E` vanishes on separable pure states, and
`E(|ψ⟩⟨ψ|) ≤ E(|Ω⟩⟨Ω|) = log₂ d` for pure states of `H ⊗ H`, `d = dim H`, `Ω` maximally
entangled. -/
def PureAxiomE1 (E : DHRUniq.BipartiteFunctional) : Prop :=
  (∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ),
      DHRUniq.IsUnitVec ψ → IsSeparable (pureState ψ) → E (pureState ψ) = 0) ∧
    ∀ ⦃a : Type⦄ [Fintype a] [DecidableEq a] (Ω ψ : a × a → ℂ),
      IsMaxEntVec Ω → DHRUniq.IsUnitVec ψ →
        E (pureState ψ) ≤ E (pureState Ω) ∧ E (pureState Ω) = Real.logb 2 (Fintype.card a)

/-- **Axiom E2 on pure states**: `E(|φ⟩⟨φ|) ≤ E(|ψ⟩⟨ψ|)` whenever an LOCC channel `T` maps
`|ψ⟩⟨ψ|` to the pure state `|φ⟩⟨φ|`. -/
def PureAxiomE2 (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ ⦃a b a' b' : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (T : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ)
    (ψ : a × b → ℂ) (φ : a' × b' → ℂ),
    WildeQIT.EntManip.IsLOCC T → DHRUniq.IsUnitVec ψ → DHRUniq.IsUnitVec φ →
      T (pureState ψ) = pureState φ → E (pureState φ) ≤ E (pureState ψ)

/-- **Axiom E3 on pure states**: `E(λρ + (1 − λ)σ) ≤ λE(ρ) + (1 − λ)E(σ)` whenever `ρ`, `σ` and
`λρ + (1 − λ)σ` are pure and `0 ≤ λ ≤ 1`. -/
def PureAxiomE3 (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ φ χ : a × b → ℂ) (t : ℝ),
    DHRUniq.IsUnitVec ψ → DHRUniq.IsUnitVec φ → DHRUniq.IsUnitVec χ → 0 ≤ t → t ≤ 1 →
      pureState χ = ((t : ℂ)) • pureState ψ + ((1 - t : ℝ) : ℂ) • pureState φ →
        E (pureState χ) ≤ t * E (pureState ψ) + (1 - t) * E (pureState φ)

/-- **Axiom E4 on pure states** ((5.1)): for Hilbert spaces `H_N = ℂ^{h N}` and unit vectors
`ψ_N, φ_N ∈ H_N ⊗ H_N` with `‖|ψ_N⟩⟨ψ_N| − |φ_N⟩⟨φ_N|‖₁ → 0`,
`(E(|ψ_N⟩⟨ψ_N|) − E(|φ_N⟩⟨φ_N|)) / (1 + log₂ dim H_N) → 0`. -/
def PureAxiomE4 (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ (h : ℕ → Type) [∀ N, Fintype (h N)] [∀ N, DecidableEq (h N)]
    (ψ φ : ∀ N, h N × h N → ℂ),
    (∀ N, DHRUniq.IsUnitVec (ψ N)) → (∀ N, DHRUniq.IsUnitVec (φ N)) →
    Tendsto (fun N => WildeQIT.traceNorm (pureState (ψ N) - pureState (φ N))) atTop (𝓝 0) →
      Tendsto (fun N => (E (pureState (ψ N)) - E (pureState (φ N))) /
        (1 + Real.logb 2 (Fintype.card (h N)))) atTop (𝓝 0)

/-- **Axiom E5 on pure states**: for pure states `σ = |φ⟩⟨φ|`, `ρ = |ψ⟩⟨ψ|` of the same
`H ⊗ K`, `E(σ ⊗ ρ) = E(σ) + E(ρ)` (tensor factors reshuffled, `bipTensor`; `σ ⊗ ρ` is again
pure). -/
def PureAxiomE5 (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (φ ψ : a × b → ℂ),
    DHRUniq.IsUnitVec φ → DHRUniq.IsUnitVec ψ →
      E (bipTensor (pureState φ) (pureState ψ)) = E (pureState φ) + E (pureState ψ)

/-- `E` is an entanglement measure on pure states satisfying Axioms E0 – E5 (Theorem 5.1.2). -/
def PureAxiomsE0toE5 (E : DHRUniq.BipartiteFunctional) : Prop :=
  PureAxiomE0 E ∧ PureAxiomE1 E ∧ PureAxiomE2 E ∧ PureAxiomE3 E ∧ PureAxiomE4 E ∧ PureAxiomE5 E

end KeylQIT.EntMeasures


