-- Prove2me | Definitions.hex_ca.hex_e2.Def_EqTransfers_PGA
-- name    : EqTransfers_PGA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:15.845332+00:00
-- url     : https://prove2.me/theorems/cae20548-ce77-5576-b3f4-8bbef30581bc
-- title:
--   The projected-gradient iteration (5.3)
-- statement:
--   Iteration (5.3) with learning rate $\eta$:
--
--   1. $\pi^{(1)}_i$ is uniform on $A_i$ (`uniformProfile`).
--   2. $u_i^{(t)}(a_i)=\sum_{j=1}^N\mathbb E_{a'\sim\pi^{(t)}}[U_j(a_i,a'_{-i})]$ (`payoffVector`).
--   3. $\pi^{(t+1)}_i=\mathrm{Proj}_{\Delta_{A_i}}(\pi^{(t)}_i+\eta u^{(t)}_i)$ (`pgaStep`).
--   4. `pgaIter u η t` is $\pi^{(t)}$ for $t\ge1$.
--
--   The payments $p^{(t)}_{i\to j}$ of (5.3) are `transferPayment u π^(t) i j`.
--
--   **Formalization Note** $u^{(t)}_i$ is defined by the paper's formula; its equality with $\nabla_iSW$ is Lemma B.2. The value at $t=0$ is a placeholder (uniform) and is never used.
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, (5.3), p. 13

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic

namespace EqTransfers

/-!
# The projected-gradient iteration (5.3)

Liu, Farina and Ozdaglar, *Equilibrium with Internal Transfers*, arXiv:2606.20960v1, (5.3), p. 13.

**Formalization Note.**
* `uniformProfile` is `π^(1)`: every player uniform on its action set (p. 13).
* `payoffVector u π i a = ∑_{j=1}^N E_{a'∼π}[U_j(a, a'_{-i})]` is `u_i^(t)(a_i)` of (5.3), defined
  by the paper's formula (its equality with `∇_i SW` is Lemma B.2, a separate milestone).
* `pgaStep u η π` is one step of (5.3): `π_i ↦ Proj_{Δ_{A_i}}(π_i + η u_i)` for every player,
  with the blockwise Euclidean projection `projSimplex`.
* `pgaIter u η t` is `π^(t)` for `t ≥ 1`: `pgaIter u η 1 = π^(1)` and
  `pgaIter u η (t + 1) = pgaStep u η (pgaIter u η t)` for `t ≥ 1`. The value at `t = 0` (no
  timestep `0` in the paper) is also the uniform profile and is never used.
* The payments `p^(t)_{i→j}` of (5.3) are `transferPayment u (pgaIter u η t) i j`
  (`Definitions.Def_EqTransfers_SETE`).
-/

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- The profile in which every player plays the uniform distribution on its actions. -/
noncomputable def uniformProfile : ∀ i, S i → ℝ :=
  fun i => uniformLottery (S i)

/-- `u_i(a_i) = ∑_{j=1}^N E_{a'∼π}[U_j(a_i, a'_{-i})]` (5.3). -/
def payoffVector (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) : ∀ i, S i → ℝ :=
  fun i a => ∑ j, AGT.expectedPayoff u (unilDev π i a) j

/-- One step of (5.3): `π_i^(t+1) = Proj_{Δ_{A_i}}(π_i^(t) + η u_i^(t))` for every player `i`. -/
noncomputable def pgaStep (u : Fin N → (∀ i, S i) → ℝ) (η : ℝ) (π : ∀ i, S i → ℝ) :
    ∀ i, S i → ℝ :=
  fun i => projSimplex (fun a => π i a + η * payoffVector u π i a)

/-- The iterates `π^(t)` of (5.3), `t ≥ 1`, from the uniform profile `π^(1)`. -/
noncomputable def pgaIter (u : Fin N → (∀ i, S i) → ℝ) (η : ℝ) : ℕ → (∀ i, S i → ℝ)
  | 0 => uniformProfile
  | 1 => uniformProfile
  | (t + 2) => pgaStep u η (pgaIter u η (t + 1))

end EqTransfers


