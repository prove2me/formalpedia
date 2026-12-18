-- Prove2me | Definitions.hex_17.hex_70.Def_AuctionDualityCert_Discrete
-- name    : AuctionDualityCert_Discrete
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:04.092715+00:00
-- url     : https://prove2.me/theorems/1770d221-9e13-564b-9ade-2042dc16be2e
-- title:
--   Discrete LP optimum $\mathrm{Rev}(D^{\mathcal G})$, dual objective, and the inflow ratio $\alpha_i(t)$
-- statement:
--   A dual solution of the discrete LP (2) assigns a multiplier $\lambda_i^{v_{-i}}(v_i,v_i')$ to each DSIC constraint (report $v_i'\in\mathrm{supp}(D^{\mathcal G}_i)\cup\{\varnothing\}$). $\mathrm{Rev}(D^{\mathcal G})$ is the optimum of LP (2): the supremum of $\sum_v f^{\mathcal G}(v)\sum_i p_i(v)$ over $P_+(D^{\mathcal G})$. The dual objective of $\lambda$ is $\mathbb E_{v\sim D^{\mathcal G}}\big[\sum_j\max\{0,\max_i\Phi^\lambda_{ij}(v)\}\big]$ with the virtual values (4) (this is $\mathrm{UB}_{\text{coarse}}$ in Theorem 14). The normalized incoming-flow ratio is $\alpha_i(t)=\frac1{f^{\mathcal G}(t)}\sum_{t_i'}\lambda_i^{\mathcal G,t_{-i}}(t_i',t_i)$.
--
--   **Formalization Note** Built on the published `DSICCompComp.Supplement` LP definitions (`LPSolution`, `InPPlus`, `lpRevenue`, `virtualValue`, `jointPMF`). $\mathrm{Rev}(D^{\mathcal G})$ is a real `sSup` of a nonempty set bounded above (IR), i.e. the LP optimum. $\max_i$ over the finite set of bidders is `⨆ i`.
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Section 2, Eqs. (2), (4)-(6), pp. 5-6; Lemma 13 and Theorem 14, p. 14

import Mathlib
import Definitions.hex_5f.hex_37.Def_DSICCompComp_Supplement_virtualValue
import Definitions.hex_72.hex_3d.Def_DSICCompComp_Supplement_InPPlus
import Definitions.hex_1a.hex_cc.Def_DSICCompComp_Supplement_lpRevenue

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- A dual solution of the discrete LP (2) (arXiv:2606.10112v1, Section 2, p. 5): `lam i v w` is the
multiplier `λ_i^{v_{-i}}(v_i, w)` of the DSIC constraint of bidder `i` with true type `v_i`, others'
profile `v_{-i}` and report `w ∈ supp(D^G_i) ∪ {∅}` (`none` = `∅`); the encoding of the published
`DSICCompComp.Supplement.FlowConservation`. -/
abbrev DualVar {n m : ℕ} (E : FiniteSetting n m) : Type :=
  (i : Fin n) → ((k : Fin n) → E.S k) → Option (E.S i) → ℝ

/-- `Rev(D^G)`, the optimal value of the DSIC/IR revenue LP (2) (arXiv:2606.10112v1, Section 2,
p. 5): the supremum of `∑_v f^G(v) ∑_i p_i(v)` over `P_+(D^G)`.

**Formalization Note** A real supremum: the LP is feasible (zero) and its revenue is bounded above
(by IR, `p_i(v) ≤ ∑_j x_ij(v) v_ij`), so `sSup` is the LP optimum. -/
noncomputable def discreteRev {n m : ℕ} (E : FiniteSetting n m) : ℝ :=
  sSup {r | ∃ sol : LPSolution E, InPPlus E sol ∧ lpRevenue E sol = r}

/-- `∑_j max{0, max_i Φ_ij} = ∑_j (max_i Φ_ij)_+` for a matrix of virtual values
(arXiv:2606.10112v1, Eq. (6), p. 6).

**Formalization Note** `⨆ i` over the finite type `Fin n` is the maximum (for `n = 0` it is `0`). -/
noncomputable def posMaxSum {n m : ℕ} (Φ : Fin n → Fin m → ℝ) : ℝ :=
  ∑ j, max 0 (⨆ i, Φ i j)

/-- The **dual objective** of a dual solution `λ` (arXiv:2606.10112v1, Eq. (5)–(6), p. 6; `UB_coarse`
of Theorem 14, p. 14): `E_{v∼D^G}[∑_j max{0, max_i Φ^λ_ij(v)}] = ∑_v f^G(v) ∑_j (max_i Φ^λ_ij(v))_+`. -/
noncomputable def dualObjective {n m : ℕ} (E : FiniteSetting n m) (lam : DualVar E) : ℝ :=
  ∑ v : (k : Fin n) → E.S k, jointPMF E v * posMaxSum (fun i j => virtualValue E lam v i j)

/-- The **normalized incoming-flow ratio** `α_i(t) = (1/f^G(t)) ∑_{t_i'} λ_i^{G,t_{-i}}(t_i', t_i)`
(arXiv:2606.10112v1, Lemma 13 and Theorem 14, p. 14). -/
noncomputable def inflowRatio {n m : ℕ} (E : FiniteSetting n m) (lam : DualVar E)
    (t : (k : Fin n) → E.S k) (i : Fin n) : ℝ :=
  (jointPMF E t)⁻¹ * ∑ u : E.S i, lam i (Function.update t i u) (some (t i))

end AuctionDualityCert


