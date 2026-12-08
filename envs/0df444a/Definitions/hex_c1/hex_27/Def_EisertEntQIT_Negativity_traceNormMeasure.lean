-- Prove2me | Definitions.hex_c1.hex_27.Def_EisertEntQIT_Negativity_traceNormMeasure
-- name    : EisertEntQIT_Negativity_traceNormMeasure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:06:01.086966+00:00
-- url     : https://prove2.me/theorems/c1276292-8d49-574a-8d32-6e9a4aa6f99b
-- title:
--   The trace-norm measure $E_T(\sigma)=\min_{\rho\in\mathcal D_\sigma(\mathcal H)}\|\sigma-\rho\|$
-- statement:
--   For an operator $\sigma$ on $\mathbb C^m\otimes\mathbb C^n$, $\mathcal D_\sigma(\mathcal H)=\{\rho\in\mathcal D(\mathcal H):\operatorname{tr}_A[\rho]=\operatorname{tr}_A[\sigma],\ \operatorname{tr}_B[\rho]=\operatorname{tr}_B[\sigma]\}$ is the set of separable states locally identical to $\sigma$ (Eq. (2.26), p. 27), and the **trace-norm measure** is $E_T(\sigma)=\min_{\rho\in\mathcal D_\sigma(\mathcal H)}\|\sigma-\rho\|$ (Eq. (7.21), p. VII).
--
--   **Formalization Note** The minimum is written as the infimum of the values $\|\sigma-\rho\|$, $\rho\in\mathcal D_\sigma(\mathcal H)$. For a state $\sigma$ this set is nonempty (it contains $\operatorname{tr}_B[\sigma]\otimes\operatorname{tr}_A[\sigma]$) and bounded below by $0$, so the infimum is the true one, and it is attained because $\mathcal D_\sigma(\mathcal H)$ is compact (as the book notes), so it equals the book's minimum.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Eq. (2.26), p. 27, and Eq. (7.21), p. VII

import Mathlib
import Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic

set_option autoImplicit false

/-!
# The trace-norm measure `E_T`

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1:
`D_σ(H) = {ρ ∈ D(H) | tr_A[ρ] = tr_A[σ], tr_B[ρ] = tr_B[σ]}`, the separable states locally
identical to `σ` (Eq. (2.26), p. 27), and `E_T(σ) = min_{ρ ∈ D_σ(H)} ‖σ − ρ‖` (Eq. (7.21), p. VII).

The minimum is written as the infimum `sInf` of the set of values `‖σ − ρ‖`, `ρ ∈ D_σ(H)`. For a
state `σ` this set is nonempty (it contains `‖σ − tr_B[σ] ⊗ tr_A[σ]‖`) and bounded below by `0`,
so `sInf` is its true infimum; the book notes that `D_σ(H)` is compact, so the infimum is attained
and equals the book's minimum.
-/

namespace EisertEntQIT.Negativity

open Matrix

/-- `D_σ(H)`: separable states with the same two marginals as `σ` (Eq. (2.26), p. 27). -/
def locallyIdenticalSeparable {m n : Type} [Fintype m] [Fintype n]
    (σ : Matrix (m × n) (m × n) ℂ) : Set (Matrix (m × n) (m × n) ℂ) :=
  {ρ | IsSeparable ρ ∧ partialTraceA ρ = partialTraceA σ ∧ partialTraceB ρ = partialTraceB σ}

/-- The trace-norm measure `E_T(σ) = min_{ρ ∈ D_σ(H)} ‖σ − ρ‖` (Eq. (7.21), p. VII). -/
noncomputable def traceNormMeasure {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (σ : Matrix (m × n) (m × n) ℂ) : ℝ :=
  sInf ((fun ρ => traceNorm (σ - ρ)) '' locallyIdenticalSeparable σ)

end EisertEntQIT.Negativity


