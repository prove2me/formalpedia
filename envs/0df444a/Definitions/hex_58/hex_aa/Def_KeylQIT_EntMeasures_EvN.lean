-- Prove2me | Definitions.hex_58.hex_aa.Def_KeylQIT_EntMeasures_EvN
-- name    : KeylQIT_EntMeasures_EvN
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:20:09.141749+00:00
-- url     : https://prove2.me/theorems/58aa14ef-c2da-5fad-9347-7b721d6c9303
-- title:
--   Reduced von Neumann entropy $E_{vN}(\rho)=-\operatorname{tr}[\operatorname{tr}_{\mathcal H}\rho\log_2(\operatorname{tr}_{\mathcal H}\rho)]$ ((5.3), in bits)
-- statement:
--   For $\rho\in\mathcal S(\mathcal H\otimes\mathcal K)$, $E_{vN}(\rho)=-\operatorname{tr}\big[\operatorname{tr}_{\mathcal H}\rho\,\log_2(\operatorname{tr}_{\mathcal H}\rho)\big]$, the von Neumann entropy in bits of the restriction of $\rho$ to $\mathcal K$. `EvNFunctional` is the same quantity as a family of functions over all bipartite systems.
--
--   **Formalization Note** The book prints $\ln$ in (5.3). Axiom E1 normalizes entanglement measures to $\log_2 d$, and with $\ln$ the entropy of a Bell state would be $\ln2\ne1$, so the logarithm is base 2 (declared as a correction in Theorem 5.1.2). $\operatorname{tr}_{\mathcal H}$ is the published `WildeQIT.partialTraceLeft`; $\log$ is the continuous functional calculus `cfc (Real.logb 2)`, which gives $0\log0=0$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (5.3), p. 64

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_0b.hex_a9.Def_DHRUniq_BipartiteFunctional

namespace KeylQIT.EntMeasures

/-- **Reduced von Neumann entropy** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Equation (5.3), p. 64): `E_vN(ρ) = −tr[tr_H ρ log(tr_H ρ)]`, the von
Neumann entropy of the restriction `tr_H ρ` of `ρ ∈ S(H ⊗ K)` to `K`, **in bits** (`log₂`).

**Formalization Note** `H = ℂ^a`, `K = ℂ^b`; `tr_H` is the published
`WildeQIT.partialTraceLeft`. The logarithm is base 2: the book prints `ln` in (5.3), but Axiom
E1 normalizes an entanglement measure to `log₂ d` on maximally entangled states of `ℂ^d ⊗ ℂ^d`,
and with `ln` `E_vN` would take the value `ln 2 ≠ 1` on a Bell state, so `E_vN` would violate E1
and Theorem 5.1.2 would be false (declared correction). `log σ` is the continuous functional
calculus `cfc (Real.logb 2) σ`; as `Real.logb 2 0 = 0` this gives `0 log 0 = 0`. The value is
only used at states. -/
noncomputable def EvN {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  -(Matrix.trace (WildeQIT.partialTraceLeft ρ * cfc (Real.logb 2) (WildeQIT.partialTraceLeft ρ))).re

/-- `E_vN` as a family of functions over all finite dimensional bipartite systems (the published
`DHRUniq.BipartiteFunctional`). -/
noncomputable def EvNFunctional : DHRUniq.BipartiteFunctional :=
  fun ⦃_a _b : Type⦄ [Fintype _a] [DecidableEq _a] [Fintype _b] [DecidableEq _b] ρ => EvN ρ

end KeylQIT.EntMeasures


