-- Prove2me | Definitions.hex_02.hex_2c.Def_QBehNSA_Dimension
-- name    : QBehNSA_Dimension
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:57.935572+00:00
-- url     : https://prove2.me/theorems/022c9506-626d-58af-8c4e-d130b0b431b3
-- title:
--   Realization dimensions with and without free shared randomness; $D_m$ and $D^{\mathrm{sr}}_m$
-- statement:
--   A behavior $p$ has a **realization with local dimensions $(d_A,d_B)$** if $p\in\mathcal C_q$ is witnessed by a density matrix on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$ and POVMs on the two factors. It has such a realization **with free shared randomness** if $p=\int r_\omega\,d\mu(\omega)$ for a probability measure $\mu$ and a measurable family of behaviors $r_\omega$, each with a realization with local dimensions $(d_A,d_B)$. $D(p)$ (resp. $D^{\mathrm{sr}}(p)$) is the least $D$ such that $p$ has a realization (resp. with free shared randomness) with both local dimensions at most $D$; for $p=p_{\alpha_m}$ these are $D_m$ and $D^{\mathrm{sr}}_m$ of Corollary S14.
--
--   **Formalization Note** The integral is taken coordinatewise; each $r_\omega$ has coordinates in $[0,1]$, so a measurable family is integrable. The least element is `sInf` over $\mathbb N$; Corollary S14 also asserts realizations exist, so the infima are attained.
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Corollary S14 and its proof, pp. 12-13; Eq. (15), p. 3

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models

open MeasureTheory

namespace QBehNSA

/-!
# Realization dimensions with and without shared randomness

Gao, Ji, Liu, *Quantum Behaviors Are Not Semialgebraic*, arXiv:2609.18865v1, Corollary S14 and
its proof, pp. 12–13; Eq. (15), p. 3.

* A realization with local dimensions `(dA, dB)` is `IsQRealization p dA dB` (a density matrix
  on `ℂ^dA ⊗ ℂ^dB` and POVMs).
* `IsQRealizationSR p dA dB` (shared classical randomness free): `p = ∫ r_ω dμ(ω)` for a
  probability measure `μ` on a measurable space `Ω` and a measurable family of behaviors `r_ω`,
  each realizable with local dimensions `(dA, dB)`. The integral is taken coordinatewise; each
  `r_ω` has coordinates in `[0, 1]`, so a measurable family is integrable. `Ω : Type`.
* `minDim p = D` and `minDimSR p = D^sr`: the least `D` such that `p` has a realization
  (resp. with shared randomness) with both local dimensions at most `D` (`sInf` over `ℕ`; the
  corollary also asserts that these sets are nonempty, so the infima are attained).
-/

/-- A realization with shared classical randomness and local quantum dimensions `(dA, dB)`
(arXiv:2609.18865v1, proof of Corollary S14, p. 13): `p = ∫ r_ω dμ(ω)` with `μ` a probability
measure and `ω ↦ r_ω` measurable, each `r_ω` realizable with local dimensions `(dA, dB)`. -/
def IsQRealizationSR {X Y : Type} {mA mB : ℕ} (p : Behavior X Y mA mB) (dA dB : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (r : Ω → Behavior X Y mA mB),
    (∀ x, Measurable fun ω => r ω x) ∧ (∀ ω, IsQRealization (r ω) dA dB) ∧
    ∀ x, p x = ∫ ω, r ω x ∂μ

/-- `D_m`-type quantity: the least `D` such that `p` has a finite-dimensional realization with
both local dimensions at most `D` (arXiv:2609.18865v1, Corollary S14, p. 12). -/
noncomputable def minDim {X Y : Type} {mA mB : ℕ} (p : Behavior X Y mA mB) : ℕ :=
  sInf {D | ∃ dA dB, dA ≤ D ∧ dB ≤ D ∧ IsQRealization p dA dB}

/-- `D^sr_m`-type quantity: the least `D` such that `p` has a realization with free shared
randomness and both local dimensions at most `D` (arXiv:2609.18865v1, Corollary S14, p. 12). -/
noncomputable def minDimSR {X Y : Type} {mA mB : ℕ} (p : Behavior X Y mA mB) : ℕ :=
  sInf {D | ∃ dA dB, dA ≤ D ∧ dB ≤ D ∧ IsQRealizationSR p dA dB}

end QBehNSA


