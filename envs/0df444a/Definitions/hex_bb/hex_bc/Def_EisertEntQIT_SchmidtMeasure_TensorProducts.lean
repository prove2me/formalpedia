-- Prove2me | Definitions.hex_bb.hex_bc.Def_EisertEntQIT_SchmidtMeasure_TensorProducts
-- name    : EisertEntQIT_SchmidtMeasure_TensorProducts
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:06:15.361783+00:00
-- url     : https://prove2.me/theorems/bbbc5e8a-2bda-53e4-8138-d1a4d57728a2
-- title:
--   Tensor products of $N$-partite systems held by the same parties ($\sigma\otimes\rho$, $\sigma^{\otimes n}$) and the $N$-party GHZ vector (Eq. (2.141))
-- statement:
--   In Lemmas 2.19-2.21 the parties $A_1,\dots,A_N$ share several $N$-partite systems, and party $A_k$ holds the $k$-th factor of every one of them ("states of quantum systems held by the same parties"). The composite is again an $N$-partite system.
--
--   * For $\sigma$ on a system with local bases $\iota_k$ and $\rho$ on a system with local bases $\iota'_k$, $\sigma\otimes\rho$ is the operator on the $N$-partite system with local bases $\iota_k\times\iota'_k$, $\langle x|\sigma\otimes\rho|y\rangle=\langle x^{1}|\sigma|y^{1}\rangle\langle x^{2}|\rho|y^{2}\rangle$, where $x^1=(x_k^1)_k$ and $x^2=(x_k^2)_k$ are the two components of $x_k=(x_k^1,x_k^2)$.
--   * $\sigma^{\otimes n}$ is the operator on the $N$-partite system with local bases $\iota_k^{n}$ (party $k$ holds the $k$-th factor of each of the $n$ copies), $\langle x|\sigma^{\otimes n}|y\rangle=\prod_{c=1}^n\langle x_{\cdot c}|\sigma|y_{\cdot c}\rangle$; $\sigma^{\otimes0}$ is the $1\times1$ matrix $1$.
--   * The $N$-party **GHZ vector** on $\mathbb C^{d_1}\otimes\cdots\otimes\mathbb C^{d_N}$ is $(|0^{\otimes N}\rangle+|1^{\otimes N}\rangle)/\sqrt2$ (Eq. (2.141)), with $|0\rangle,|1\rangle$ the first two computational basis vectors of each factor.
--
--   **Formalization Note** The GHZ vector is defined for every `d`; it is a unit vector when every $d_k\ge2$ and $N\ge1$, which Lemma 2.18 assumes.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, §2.3.1, p. 47, Lemmas 2.18-2.21, Eq. (2.141)

import Mathlib
import Definitions.hex_e2.hex_1c.Def_EisertEntQIT_SchmidtMeasure_Basic

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.SchmidtMeasure

/-!
# Tensor products held by the same parties, and the GHZ state

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, §2.3.1,
p. 47 (Lemmas 2.18-2.21, Eq. (2.141)).

* In Lemmas 2.19-2.21 the parties `A_1, …, A_N` share several `N`-partite systems: party `A_k`
  holds the `k`-th factor of every system ("states of quantum systems held by the same
  parties"). The composite is again an `N`-partite system, with local basis `ι k × ι' k`
  (`groupedKron`) or `Fin n → ι k` (`tensorPow`, `n` copies).
* `groupedKron σ ρ` is `σ ⊗ ρ` with this grouping:
  `⟨x|σ ⊗ ρ|y⟩ = ⟨x¹|σ|y¹⟩ ⟨x²|ρ|y²⟩`, where `x¹ = (x_k.1)_k`, `x² = (x_k.2)_k`.
* `tensorPow σ n` is `σ^{⊗n}`: `⟨x|σ^{⊗n}|y⟩ = ∏_{c<n} ⟨x_{·,c}|σ|y_{·,c}⟩`, with
  `x_{·,c} = (x_k(c))_k` the basis configuration of copy `c`. (`σ^{⊗0}` is the `1 × 1` matrix
  `1`.)
* `ghz d` is the `N`-party GHZ vector `(|0^{⊗N}⟩ + |1^{⊗N}⟩)/√2` (Eq. (2.141)) in
  `ℂ^{d_1} ⊗ … ⊗ ℂ^{d_N}`, with `|0⟩, |1⟩` the first two computational basis vectors of each
  factor (it needs `d_k ≥ 2`).
-/

variable {N : ℕ}

/-- `σ ⊗ ρ` for two `N`-partite systems held by the same parties: party `k` holds the `k`-th
factor of both, i.e. the local basis `ι k × ι' k`. -/
def groupedKron {ι ι' : Fin N → Type*} (σ : Op ι) (ρ : Op ι') :
    Op (fun k => ι k × ι' k) :=
  fun x y => σ (fun k => (x k).1) (fun k => (y k).1) * ρ (fun k => (x k).2) (fun k => (y k).2)

/-- `σ^{⊗n}`: `n` copies of the `N`-partite system, party `k` holding the `k`-th factor of every
copy (local basis `Fin n → ι k`). -/
def tensorPow {ι : Fin N → Type*} (σ : Op ι) (n : ℕ) : Op (fun k => Fin n → ι k) :=
  fun x y => ∏ c : Fin n, σ (fun k => x k c) (fun k => y k c)

/-- Eq. (2.141): the `N`-party GHZ vector `(|0^{⊗N}⟩ + |1^{⊗N}⟩)/√2` on
`ℂ^{d_1} ⊗ … ⊗ ℂ^{d_N}` (computational basis `Fin (d k)` of party `k`). -/
noncomputable def ghz (d : Fin N → ℕ) : Vec (fun k => Fin (d k)) :=
  fun x =>
    (if ∀ k, (x k : ℕ) = 0 then ((Real.sqrt 2)⁻¹ : ℂ) else 0) +
      (if ∀ k, (x k : ℕ) = 1 then ((Real.sqrt 2)⁻¹ : ℂ) else 0)

end EisertEntQIT.SchmidtMeasure


