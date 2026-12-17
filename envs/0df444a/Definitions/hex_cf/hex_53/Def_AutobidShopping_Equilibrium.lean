-- Prove2me | Definitions.hex_cf.hex_53.Def_AutobidShopping_Equilibrium
-- name    : AutobidShopping_Equilibrium
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:17:56.185481+00:00
-- url     : https://prove2.me/theorems/cf534842-93f5-55b0-8830-3fe566ad73a1
-- title:
--   Autobidding equilibrium (Definition 1)
-- statement:
--   **Definition 1** (p. 8). Given the instance $(n,m,K,v,c)$, a payment rule $M\in\{GSP,VCG\}$ and a cap $A$, a pair $(\alpha,\pi)$ with $\alpha\in[1,A]^n$ and $\pi$ a probability distribution over all rankings $\Omega$ is an *autobidding equilibrium* if, with the uniform bids $b_{ij}=\alpha_i v_{ij}$:
--
--   - (a) every ranking in the support of $\pi$ is valid under $b$;
--   - (b) $V_i(\pi)\ge P^M_i(\pi,b)$ for every bidder $i$;
--   - (c) for every bidder $i$, $V_i(\pi)>P^M_i(\pi,b)$ implies $\alpha_i=A$.
--
--   Here $V_i(\pi)=\mathbb E_{a\sim\pi}V_i(a)$ and $P^M_i(\pi,b)=\mathbb E_{a\sim\pi}P^M_i(a,b)$.
--
--   **Formalization Note** The cap $A$ is an explicit real parameter (the paper takes it "sufficiently large"); $\pi$ is a nonnegative function on the finite set $\Omega$ summing to $1$.
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Definition 1, p. 8

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments

namespace AutobidShopping

/-!
# Autobidding equilibrium (Definition 1)

Dütting, Li, Paes Leme, Spendlove and Teng, *Autobidding Equilibria in Sponsored Shopping*,
arXiv:2602.21966v2, Section 2.4, Definition 1, p. 8.

**Formalization Note.**
* The position auction `G = (n, m, K, (v_ij), (c_k), M)` is the data `v`, `c`, `M`; the cap
  `A` of the multipliers is a separate real parameter.
* `IsAutobidEq v c A M α π` says: `α ∈ [1, A]^n`; `π` is a probability distribution over all
  rankings `Ω`; with the uniform bids `b_ij = α_i v_ij`,
  (a) every ranking in the support of `π` is valid under `b`;
  (b) `V_i(π) ≥ P^M_i(π, b)` for every bidder `i`;
  (c) `V_i(π) > P^M_i(π, b)` (strict slack) implies `α_i = A`.
  Here `V_i(π) = E_{a∼π} V_i(a)` and `P^M_i(π, b) = E_{a∼π} P^M_i(a, b)` (pp. 6–7).
-/

/-- `V_i(π) = E_{a∼π}[V_i(a)]` (p. 6). -/
def expValue {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (π : Alloc n m → ℝ) (i : Fin n) : ℝ :=
  expect π fun a => bidderValue v c a i

/-- `P^M_i(π, b) = E_{a∼π}[P^M_i(a, b)]` (pp. 6–7). -/
noncomputable def expPayment {n m K : ℕ} (M : Mechanism) (c : Fin K → ℝ) (b : Item n m → ℝ)
    (π : Alloc n m → ℝ) (i : Fin n) : ℝ :=
  expect π fun a => payment M c b a i

/-- Definition 1 (p. 8): `(α, π)` is an autobidding equilibrium of the position auction with
values `v`, click-through rates `c`, payment rule `M` and multiplier cap `A`. -/
def IsAutobidEq {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (A : ℝ) (M : Mechanism)
    (α : Fin n → ℝ) (π : Alloc n m → ℝ) : Prop :=
  (∀ i, α i ∈ Set.Icc 1 A) ∧ IsDistribution π ∧
    -- (a) bid-consistent allocation
    IsValidDist (uniformBids α v) π ∧
    -- (b) ROI feasibility
    (∀ i, expPayment M c (uniformBids α v) π i ≤ expValue v c π i) ∧
    -- (c) maximal autobidding
    (∀ i, expPayment M c (uniformBids α v) π i < expValue v c π i → α i = A)

end AutobidShopping


