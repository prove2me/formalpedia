-- Prove2me | Definitions.hex_b1.hex_89.Def_AutobidShopping_Smoothed
-- name    : AutobidShopping_Smoothed
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:17:49.355032+00:00
-- url     : https://prove2.me/theorems/b1898ddb-3bd9-55fc-b564-f1363b45a807
-- title:
--   Smoothed auction, induced allocation law and smoothed autobidding equilibrium
-- statement:
--   The smoothed framework of Section 3 (pp. 9–11), for a noise level $\varepsilon>0$.
--
--   1. **Perturbed bids.** $\tilde b_{ij}(\alpha_i)=\alpha_i v_{ij}+\xi_{ij}$ with $\xi_{ij}$ i.i.d. uniform on $[0,\varepsilon]$.
--   2. **Smoothed value and payment.** $V^\varepsilon_i(\alpha)=\mathbb E_\xi[V_i(\tilde b(\alpha))]$, $P^{M,\varepsilon}_i(\alpha)=\mathbb E_\xi[P^M_i(\tilde b(\alpha))]$, evaluated at the valid ranking of $\tilde b(\alpha)$ (unique with probability $1$); the value uses the true values, the payment the perturbed bids.
--   3. **Induced law.** $\pi^{(\varepsilon)}(\alpha)(a)=\Pr_\xi[a \text{ is the ranking chosen under } \tilde b(\alpha)]$.
--   4. **Smoothed autobidding equilibrium** (Theorem 2): $\alpha\in[1,A]^n$ such that for every bidder $i$, $V^\varepsilon_i(\alpha)\ge P^{M,\varepsilon}_i(\alpha)-\varepsilon m$, and $V^\varepsilon_i(\alpha)>P^{M,\varepsilon}_i(\alpha)$ implies $\alpha_i=A$.
--
--   **Formalization Note** $\mathbb E_\xi[f]=(\varepsilon^{nm})^{-1}\int_{[0,\varepsilon]^{nm}}f(\xi)\,d\xi$ with Lebesgue measure. Inside the integral the ranking of $\tilde b$ is chosen by a fixed deterministic tie-break (`sortedAlloc`: sort by bid, ties by the canonical item order); ties form a null set, so this changes no expectation. The integrands are bounded and piecewise affine on finitely many polyhedral regions, hence integrable.
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Section 3.1–3.2, pp. 9–11

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments

namespace AutobidShopping

/-!
# The smoothed auction, its induced allocation law and smoothed autobidding equilibria

Dütting, Li, Paes Leme, Spendlove and Teng, *Autobidding Equilibria in Sponsored Shopping*,
arXiv:2602.21966v2, Section 3.1 (pp. 9–10, Theorem 2) and Section 3.2 (p. 11, `π^(ε_t)`).

**Formalization Note.**
* The noise `ξ = (ξ_ij)` is uniform on the box `[0, ε]^{nm}`: the expectation `E_ξ[f(ξ)]` is
  `(ε^{nm})⁻¹ ∫_{[0,ε]^{nm}} f(ξ) dξ` with Lebesgue measure on `Item n m → ℝ` (the product of the
  normalized uniform laws on `[0, ε]`, i.e. the i.i.d. `U[0, ε]` noise of p. 9).
* The perturbed bid is `b̃_ij(α_i) = α_i v_ij + ξ_ij`.
* Inside the integrals the valid allocation under `b̃` is chosen by a fixed deterministic
  tie-break (`sortedAlloc`: sort by bid, non-increasing, ties broken by the canonical row-major
  order of the items). Ties occur only on a finite union of hyperplanes, a null set (p. 9–10), so
  this choice does not change any of the expectations; it is the paper's "unique valid allocation
  with probability 1". `sortedAlloc b` is valid under `b` for every `b`.
* `smoothedValue = V^ε_i(α) = E_ξ[V_i(b̃(α))]` and `smoothedPayment = P^{M,ε}_i(α) =
  E_ξ[P^M_i(b̃(α))]` (p. 9): the value uses the true values `v`, the payment the perturbed bids.
  Both integrands are bounded on the box and piecewise affine on finitely many polyhedral regions,
  hence integrable.
* `inducedLaw v ε α a = π^(ε)(α)(a)`, the probability that `a` is the allocation chosen under
  `b̃(α)` (p. 11).
* `IsSmoothedEq v c A M ε α` (Theorem 2, pp. 9–10): `α ∈ [1, A]^n` and for every bidder `i`,
  `V^ε_i(α) ≥ P^{M,ε}_i(α) − εm` and `V^ε_i(α) > P^{M,ε}_i(α) ⇒ α_i = A`.
-/

open MeasureTheory

/-- The noise box `[0, ε]^{nm}`. -/
def noiseBox (n m : ℕ) (ε : ℝ) : Set (Item n m → ℝ) :=
  Set.univ.pi fun _ => Set.Icc 0 ε

/-- Perturbed bids `b̃_ij(α_i) = α_i v_ij + ξ_ij` (p. 9). -/
def perturbedBids {n m : ℕ} (α : Fin n → ℝ) (v : Item n m → ℝ) (ξ : Item n m → ℝ) :
    Item n m → ℝ :=
  fun x => α x.1 * v x + ξ x

/-- A fixed deterministic valid allocation under bids `b`: items sorted by bid, non-increasing,
ties broken by the canonical (row-major) order of the items. -/
noncomputable def sortedAlloc {n m : ℕ} (b : Item n m → ℝ) : Alloc n m :=
  (Tuple.sort fun t => OrderDual.toDual (b (canonAlloc n m t))).trans (canonAlloc n m)

/-- Smoothed expected value `V^ε_i(α) = E_ξ[V_i(b̃(α))]`, `ξ ∼ U[0, ε]^{nm}` (p. 9). -/
noncomputable def smoothedValue {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (ε : ℝ)
    (α : Fin n → ℝ) (i : Fin n) : ℝ :=
  (ε ^ (n * m))⁻¹ * ∫ ξ in noiseBox n m ε, bidderValue v c (sortedAlloc (perturbedBids α v ξ)) i

/-- Smoothed expected payment `P^{M,ε}_i(α) = E_ξ[P^M_i(b̃(α))]`, `ξ ∼ U[0, ε]^{nm}` (p. 9). -/
noncomputable def smoothedPayment {n m K : ℕ} (M : Mechanism) (v : Item n m → ℝ)
    (c : Fin K → ℝ) (ε : ℝ) (α : Fin n → ℝ) (i : Fin n) : ℝ :=
  (ε ^ (n * m))⁻¹ * ∫ ξ in noiseBox n m ε,
    payment M c (perturbedBids α v ξ) (sortedAlloc (perturbedBids α v ξ)) i

/-- The induced allocation law `π^(ε)(α)(a) = P_ξ[a is the allocation chosen under b̃(α)]`
(p. 11). -/
noncomputable def inducedLaw {n m : ℕ} (v : Item n m → ℝ) (ε : ℝ) (α : Fin n → ℝ)
    (a : Alloc n m) : ℝ :=
  (ε ^ (n * m))⁻¹ *
    volume.real (noiseBox n m ε ∩ {ξ | sortedAlloc (perturbedBids α v ξ) = a})

/-- Smoothed autobidding equilibrium (Theorem 2, pp. 9–10): `α ∈ [1, A]^n` and, for every
bidder `i`, `V^ε_i(α) ≥ P^{M,ε}_i(α) − εm` and `V^ε_i(α) > P^{M,ε}_i(α) ⇒ α_i = A`. -/
def IsSmoothedEq {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (A : ℝ) (M : Mechanism)
    (ε : ℝ) (α : Fin n → ℝ) : Prop :=
  (∀ i, α i ∈ Set.Icc 1 A) ∧
    ∀ i, smoothedPayment M v c ε α i - ε * m ≤ smoothedValue v c ε α i ∧
      (smoothedPayment M v c ε α i < smoothedValue v c ε α i → α i = A)

end AutobidShopping


