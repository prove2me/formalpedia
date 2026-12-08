-- Prove2me | Definitions.hex_b1.hex_4d.Def_TriangleMagic_RandomState
-- name    : TriangleMagic_RandomState
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:29:43.039618+00:00
-- url     : https://prove2.me/theorems/b14d86b9-3b11-5b47-ab32-dfe05ce1be2b
-- title:
--   The random mixed-state distribution $\pi_{d,k}$ (Definition 1): partial trace of a Haar-random pure state, and its event probabilities
-- statement:
--   **Definition 1.** A $d$-dimensional mixed state $\rho$ is sampled from $\pi_{d,k}$ when $\rho=\mathrm{Tr}_k|\Psi\rangle\langle\Psi|$ with $|\Psi\rangle$ a Haar-random pure state of $\mathbb C^d\otimes\mathbb C^k$. Here $d=2^n$.
--
--   The Haar law of $|\Psi\rangle$ is the normalized surface measure on the unit sphere of $\mathbb C^{dk}$ (the unique unitarily invariant probability measure on it; global phases do not affect $|\Psi\rangle\langle\Psi|$). The coordinates of $\mathbb C^{2^nk}$ are identified with the product basis $|x\rangle|a\rangle$ ($x\in\{0,1\}^n$, $a<k$) by a fixed bijection. For a set $S$ of $n$-qubit operators, `piProb n k S` is the measure of $\{\Psi:\mathrm{Tr}_k|\Psi\rangle\langle\Psi|\in S\}$.
--
--   **Formalization Note** The sphere measure is the published `DesignTest.haarState (2^n k)`. It is invariant under coordinate permutations, so the choice of bijection does not matter. `piProb` evaluates the (outer) measure of the preimage instead of a push-forward measure, so no measurability side condition is needed: for a measurable event it equals $\Pr_{\pi_{2^n,k}}$, and for any event it bounds the probability from above.
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Definition 1, p. 4

import Mathlib
import Definitions.hex_56.hex_be.Def_TriangleMagic_Basic
import Definitions.hex_d5.hex_c2.Def_DesignTest_haarState

set_option autoImplicit false

/-!
# The random mixed-state distribution `π_{d,k}` (Definition 1)

arXiv:2512.16777v2, Definition 1, p. 4: `ρ = Tr_k |Ψ⟩⟨Ψ|` with `|Ψ⟩` a Haar-random pure state of
`ℂ^d ⊗ ℂ^k`, here with `d = 2ⁿ`.

The Haar law of the pure state `|Ψ⟩ ∈ ℂ^{dk}` is the published `DesignTest.haarState (d k)`: the
normalized surface measure on the unit sphere of `ℂ^{dk}`, the unique unitarily invariant
probability measure on it (global phases do not change `|Ψ⟩⟨Ψ|`). The coordinates of `ℂ^{dk}`
(`Fin (2ⁿ k)`) are identified with the product basis `|x⟩|a⟩`, `x ∈ {0,1}ⁿ`, `a < k`, by a fixed
bijection; the law is invariant under every permutation of coordinates, so the choice does not
matter.
-/

namespace TriangleMagic

open MeasureTheory

/-- A fixed bijection between the product basis `{0,1}ⁿ × {0, …, k − 1}` of `ℂ^{2ⁿ} ⊗ ℂ^k` and the
coordinates `Fin (2ⁿ k)` of `ℂ^{2ⁿ k}`. -/
def prodBasisEquiv (n k : ℕ) : (Fin n → Bool) × Fin k ≃ Fin (2 ^ n * k) :=
  (Equiv.prodCongr
      ((Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finFunctionFinEquiv)
      (Equiv.refl (Fin k))).trans finProdFinEquiv

/-- `Tr_k |Ψ⟩⟨Ψ|` for `|Ψ⟩ ∈ ℂ^{2ⁿ} ⊗ ℂ^k` (published `WildeQIT.partialTraceRight`). -/
def reducedState {n k : ℕ} (Ψ : EuclideanSpace ℂ (Fin (2 ^ n * k))) : Mat n :=
  WildeQIT.partialTraceRight (proj fun i => Ψ (prodBasisEquiv n k i))

/-- The probability `Pr_{ρ ∼ π_{2ⁿ,k}}[ρ ∈ S]`: the (outer) measure of `{Ψ | Tr_k |Ψ⟩⟨Ψ| ∈ S}`
under the Haar measure on unit vectors `Ψ ∈ ℂ^{2ⁿ} ⊗ ℂ^k`. For a measurable event this is the
probability under the push-forward law `π_{2ⁿ,k}`; for any event it is an upper bound on its
inner probability, so an upper bound on `piProb` bounds the event's probability. -/
noncomputable def piProb (n k : ℕ) (S : Set (Mat n)) : ENNReal :=
  DesignTest.haarState (2 ^ n * k)
    {Ψ | reducedState (Ψ : EuclideanSpace ℂ (Fin (2 ^ n * k))) ∈ S}

end TriangleMagic


