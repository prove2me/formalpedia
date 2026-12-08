-- Prove2me | Definitions.hex_48.hex_b0.Def_QMA2QuantumSep_Disentangler
-- name    : QMA2QuantumSep_Disentangler
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:55:36.698104+00:00
-- url     : https://prove2.me/theorems/48b015e2-4fb6-5964-bd27-32a8c9d6492c
-- title:
--   Trace distance, separable states and $(\varepsilon,\delta)$-disentanglers (Definition 2.1)
-- statement:
--   - The trace distance of $\rho,\sigma$ is $\tfrac12\|\rho-\sigma\|_1$, $\|X\|_1=\operatorname{Tr}\sqrt{X^\dagger X}$.
--   - A state on $\mathbb C^a\otimes\mathbb C^b$ is **separable** if it is a finite convex combination of product states $\rho_A\otimes\rho_B$ of density matrices.
--   - **Definition 2.1.** Let $\Lambda:B(\mathbb C^{2^m})\to B(\mathbb C^D\otimes\mathbb C^D)$ be a quantum channel (linear, completely positive, trace preserving). $\Lambda$ is an **$(\varepsilon,\delta)$-disentangler** if (1) for every input state $\rho$ there is a separable state $\sigma$ with $\tfrac12\|\Lambda(\rho)-\sigma\|_1\le\varepsilon$, and (2) for every separable state $\sigma$ there is an input state $\rho$ with $\tfrac12\|\Lambda(\rho)-\sigma\|_1\le\delta$. $m$ is the number of input qubits and $D$ the output dimension.
--
--   **Formalization Note** The input space is $\mathbb C^{\mathrm{In}}$ for a finite type (bit strings of length $m$ in the theorems). Channels use the published `MatrixMap`, `IsCompletelyPositive` and `IsTracePreserving`; the trace norm is the published `WildeQIT.traceNorm`. The published `ArgmaxDeFinetti.Supplement.IsDisentangler` is not reused: it writes both clauses with infima and depends on a channel module absent from this workspace; the definition here is Definition 2.1 word for word.
-- source:
--   Bostanci et al., arXiv:2609.02865v1, Definition 2.1, p. 8; §3, p. 9

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled

set_option autoImplicit false

open Matrix

/-!
Trace distance, separable states and `(ε, δ)`-disentanglers (arXiv:2609.02865v1, Definition 2.1,
p. 8; §3, pp. 8–9: finite-dimensional complex spaces, density operators, trace distance `½‖·‖₁`).
-/

namespace QMA2QuantumSep

/-- The trace distance `½ ‖ρ − σ‖₁`, with the published trace norm `‖X‖₁ = Tr √(X†X)`. -/
noncomputable def traceDist {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (1 / 2) * WildeQIT.traceNorm (ρ - σ)

/-- A separable state on `ℂ^a ⊗ ℂ^b`: a (finite) convex combination of product states `ρ_A ⊗ ρ_B`
of density operators. -/
def IsSeparable {a b : Type} [Fintype a] [Fintype b] (σ : Matrix (a × b) (a × b) ℂ) : Prop :=
  σ ∈ convexHull ℝ {τ | ∃ (ρA : Matrix a a ℂ) (ρB : Matrix b b ℂ), WildeQIT.IsDensityOperator ρA ∧
    WildeQIT.IsDensityOperator ρB ∧ τ = Matrix.kroneckerMap (· * ·) ρA ρB}

/-- An `(ε, δ)`-disentangler `Λ : B(ℂ^{2^m}) → B(ℂ^D ⊗ ℂ^D)` (Definition 2.1, p. 8), with input
space `ℂ^In` (`In = Fin m → Bool` for `m` input qubits) and output dimension `D`: a quantum channel
(a linear, completely positive, trace-preserving map) such that
1. for every input state `ρ` there is a separable `σ` with `½‖Λ(ρ) − σ‖₁ ≤ ε`, and
2. for every separable `σ` there is an input state `ρ` with `½‖Λ(ρ) − σ‖₁ ≤ δ`. -/
def IsDisentangler {In : Type} [Fintype In] [DecidableEq In] {D : ℕ}
    (Λ : MatrixMap In (Fin D × Fin D) ℂ) (ε δ : ℝ) : Prop :=
  Λ.IsCompletelyPositive ∧ Λ.IsTracePreserving ∧
  (∀ ρ : Matrix In In ℂ, WildeQIT.IsDensityOperator ρ →
    ∃ σ : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ, IsSeparable σ ∧ traceDist (Λ ρ) σ ≤ ε) ∧
  (∀ σ : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ, IsSeparable σ →
    ∃ ρ : Matrix In In ℂ, WildeQIT.IsDensityOperator ρ ∧ traceDist (Λ ρ) σ ≤ δ)

end QMA2QuantumSep


