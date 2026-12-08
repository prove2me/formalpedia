-- Prove2me | Definitions.hex_3c.hex_fc.Def_DepolGaussian_Capacity
-- name    : DepolGaussian_Capacity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:26.294457+00:00
-- url     : https://prove2.me/theorems/3cfce2a0-4e70-5cdc-9261-140c66f876e9
-- title:
--   Quantum capacity $Q(\mathcal N)=\sup_n\frac1n\max_\rho I_c(\rho,\mathcal N^{\otimes n})$ and the depolarizing threshold $p_{\mathrm{th}}$
-- statement:
--   For a qubit channel $\mathcal N$, the **quantum capacity** is the regularized coherent information (Eq. (I.11))
--   $$Q(\mathcal N)=\sup_{n\ge1}\frac1n\sup_\rho I_c(\rho,\mathcal N^{\otimes n}),$$
--   entropies in bits, the inner supremum over all states $\rho$ on $(\mathbb C^2)^{\otimes n}$, given by their purifications $\psi\in\mathbb C^r\otimes(\mathbb C^2)^{\otimes n}$.
--
--   The **threshold** of the qubit depolarizing channel $\mathcal D_p=\mathcal D_{1-4p/3}$ is $p_{\mathrm{th}}=\sup\{p\in[0,3/4]:Q(\mathcal D_p)>0\}$ (p. 1).
--
--   **Formalization Note** $Q$ takes values in the extended reals; it is a supremum of reals bounded by $1$. The paper writes $Q=\lim_n=\sup_n$ (Eq. (I.11)); the supremum form is used. The set defining $p_{\mathrm{th}}$ contains $p=0$ and is bounded by $3/4$, so its real supremum is not a default value.
-- source:
--   R. G. Ahmed, S. Bhalerao, S. Lee, F. Leditzky, D. Leung, L. Schaeffer, G. Smith, A depolarizing choir sings in Gaussian harmony, arXiv:2609.39747v3, p. 1 (threshold); p. 2 and Eq. (I.11), p. 9 (Q)

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

/-!
# Quantum capacity and the threshold of the qubit depolarizing channel

Ahmed et al., arXiv:2609.39747v3: p. 1 (threshold `p_th`), p. 2 (`Q`), Eqs. (I.10)–(I.12) p. 9.

* `quantumCapacity Φ = sup_{n ≥ 1} (1/n) sup_ρ I_c(ρ, Φ^{⊗n})` (Eq. (I.11),
  `lim_n = sup_n`), for a qubit channel `Φ`, valued in `EReal`. The inner supremum runs over all
  states `ρ` on `(ℂ²)^{⊗n}` through their purifications `ψ` on `ℂ^r ⊗ (ℂ²)^{⊗n}` (every state
  has one with `r = 2ⁿ`, and `I_c` does not depend on the purification).
* `depolThreshold = sup {p ∈ [0, 3/4] : Q(D_p) > 0}` with `D_p = D_{1 − 4p/3}` (p. 1:
  "the supremum value of the noise parameter p for which the quantum capacity of D_p is
  positive, called the threshold p_th").
-/

noncomputable section

namespace DepolGaussian

/-- The regularized coherent information (quantum capacity) of a qubit channel `Φ`
(Eq. (I.11)): `Q(Φ) = sup_{n ≥ 1} (1/n) sup_ρ I_c(ρ, Φ^{⊗n})`, entropies in bits. -/
def quantumCapacity (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) : EReal :=
  ⨆ (n : ℕ) (_ : 1 ≤ n) (r : ℕ) (ψ : Fin r × (Fin n → Fin 2) → ℂ) (_ : IsUnitVec ψ),
    ((cohInfo (mapTpow Φ n) ψ / n : ℝ) : EReal)

/-- The threshold `p_th = sup {p ∈ [0, 3/4] : Q(D_p) > 0}` of the qubit depolarizing channel,
`D_p = D_η` with `η = 1 − 4p/3` (p. 1, Eq. (1)). The set contains `p = 0` and is bounded by
`3/4`. -/
def depolThreshold : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ p ≤ 3 / 4 ∧ 0 < quantumCapacity (depol (1 - 4 * p / 3))}

end DepolGaussian


