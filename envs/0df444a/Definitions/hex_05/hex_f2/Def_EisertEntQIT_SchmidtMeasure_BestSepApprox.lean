-- Prove2me | Definitions.hex_05.hex_f2.Def_EisertEntQIT_SchmidtMeasure_BestSepApprox
-- name    : EisertEntQIT_SchmidtMeasure_BestSepApprox
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:06:15.399142+00:00
-- url     : https://prove2.me/theorems/05f255c2-b0b8-5e79-b4c3-93b426e02852
-- title:
--   Weight $\lambda(\rho)$ of the separable part in the best separable approximation $\rho=\lambda\rho_s+(1-\lambda)\delta\rho$ (Eq. (1.26))
-- statement:
--   Every state has a unique decomposition $\rho=\lambda\rho_s+(1-\lambda)\delta\rho$ (Eq. (1.26)), with $\rho_s$ separable, $\delta\rho$ a state with no product vector in its range, and $\lambda$ maximal: the **best separable approximation**. Here $\lambda(\rho)$ is defined as the largest $t\in[0,1]$ such that $\rho=t\rho_s+(1-t)\delta$ with $\rho_s$ fully separable and $\delta$ a state. Two qubits means $\mathcal H=\mathbb C^2\otimes\mathbb C^2$.
--
--   **Formalization Note** `bsaWeight ρ = sSup (SepWeights ρ)` with `SepWeights ρ = {t ∈ [0,1] | ∃ ρs δ, ρs fully separable, δ a state, ρ = tρs + (1−t)δ}`. For a state the set contains $0$ and lies in $[0,1]$, and it is closed because the separable states are compact, so the supremum is the book's maximum. The maximal weight is the weight of the book's normal form: if $\lambda<1$ and $\delta$ had a product vector in its range, more weight could be moved to $\rho_s$.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, §1.3.1, p. 16, Eq. (1.26); Corollary 2.25, p. 49

import Mathlib
import Definitions.hex_e2.hex_1c.Def_EisertEntQIT_SchmidtMeasure_Basic

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.SchmidtMeasure

/-!
# The weight of the best separable approximation

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, §1.3.1,
p. 16 (Eq. (1.26)), used in Corollary 2.25 (p. 49).

Every state has a unique decomposition `ρ = λ ρ_s + (1 − λ) δρ` (Eq. (1.26)) with `ρ_s`
separable, `δρ` a state with no product vector in its range, and `λ` maximal (the *best
separable approximation*). `bsaWeight ρ` is that `λ`: the largest weight `t ∈ [0,1]` such that
`ρ = t ρ_s + (1 − t) δ` with `ρ_s` (fully) separable and `δ` a state. (When this maximum is
`< 1`, the remainder `δ` has no product vector in its range, since otherwise more weight could
be moved to `ρ_s`.) The set always contains `t = 0` once a separable state exists, is contained
in `[0,1]`, and is closed (the separable states are compact), so the supremum is attained.
-/

variable {N : ℕ} {ι : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- The weights `t ∈ [0,1]` with `ρ = t ρ_s + (1 − t) δ`, `ρ_s` fully separable, `δ` a state. -/
def SepWeights (ρ : Op ι) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ ∃ ρs δ : Op ι, IsFullySeparable ρs ∧ IsDensity δ ∧
    ρ = (t : ℂ) • ρs + ((1 - t : ℝ) : ℂ) • δ}

/-- Eq. (1.26): the weight `λ(ρ)` of the separable part in the best separable approximation
`ρ = λ(ρ) ρ_s + (1 − λ(ρ)) δρ` (the maximal separable weight). -/
noncomputable def bsaWeight (ρ : Op ι) : ℝ :=
  sSup (SepWeights ρ)

/-- Two qubits, `H = ℂ² ⊗ ℂ²`. -/
abbrev TwoQubits : Fin 2 → Type := fun _ => Fin 2

end EisertEntQIT.SchmidtMeasure


