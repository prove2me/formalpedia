-- Prove2me | Definitions.hex_68.hex_f5.Def_AuctionDualityCert_Chain
-- name    : AuctionDualityCert_Chain
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:14.263314+00:00
-- url     : https://prove2.me/theorems/68f50b18-693d-5db4-88c9-d69a19d83879
-- title:
--   Absorbing-chain parameterization of the dual (Section 3.1)
-- statement:
--   Fix bidder $i$ and $v_{-i}$. Given a routing matrix $\Pi=\Pi_i^{v_{-i}}$ on bidder $i$'s types and sink probabilities $\alpha=\alpha_i^{v_{-i}}$, let $\nu(u)=f^{\mathcal G}(u,v_{-i})$ (super-source inflows), $\mu=(I-\Pi^\top)^{-1}\nu$ (node outflows, Eq. (7)), and $\lambda_i^{v_{-i}}(u,w)=\mu(u)\Pi(u,w)$, $\lambda_i^{v_{-i}}(u,\varnothing)=\mu(u)\alpha(u)$.
--
--   **Formalization Note** The routing data are indexed by a full profile (which carries $v_{-i}$); the matrix inverse is Mathlib's (`0` for a singular matrix — invertibility is part of the Section 3.1 result).
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Section 3.1, Eq. (7), p. 7

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionDualityCert_Discrete

open Matrix

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- The super-source inflow vector `ν^{v_{-i}}` of the absorbing-chain parameterization
(arXiv:2606.10112v1, Section 3.1, p. 7): `ν(u) = f^G(u, v_{-i})` for each type `u` of bidder `i`.
The profile `v` supplies `v_{-i}` (its `i`-th entry is overwritten). -/
noncomputable def chainInflow {n m : ℕ} (E : FiniteSetting n m) (i : Fin n)
    (v : (k : Fin n) → E.S k) : E.S i → ℝ :=
  fun u => jointPMF E (Function.update v i u)

/-- The node outflow vector `μ^{v_{-i}} = (I − (Π_i^{v_{-i}})ᵀ)⁻¹ ν^{v_{-i}}` (arXiv:2606.10112v1,
Eq. (7), p. 7), for routing matrices `P i v = Π_i^{v_{-i}}` on bidder `i`'s types.

**Formalization Note** `⁻¹` is Mathlib's matrix inverse (`0` for a singular matrix); invertibility is
part of the Section 3.1 result. -/
noncomputable def chainOutflow {n m : ℕ} (E : FiniteSetting n m)
    (P : (i : Fin n) → ((k : Fin n) → E.S k) → Matrix (E.S i) (E.S i) ℝ) (i : Fin n)
    (v : (k : Fin n) → E.S k) : E.S i → ℝ :=
  (1 - (P i v)ᵀ)⁻¹ *ᵥ chainInflow E i v

/-- The dual solution recovered from the absorbing chain (arXiv:2606.10112v1, Section 3.1, p. 7):
`λ_i^{v_{-i}}(u, w) = μ^{v_{-i}}(u)·Π_i^{v_{-i}}(u, w)` for types `w` and
`λ_i^{v_{-i}}(u, ∅) = μ^{v_{-i}}(u)·α_i^{v_{-i}}(u)`, with sink probabilities `al i v = α_i^{v_{-i}}`. -/
noncomputable def chainDual {n m : ℕ} (E : FiniteSetting n m)
    (P : (i : Fin n) → ((k : Fin n) → E.S k) → Matrix (E.S i) (E.S i) ℝ)
    (al : (i : Fin n) → ((k : Fin n) → E.S k) → E.S i → ℝ) : DualVar E :=
  fun i v w =>
    match w with
    | none => chainOutflow E P i v (v i) * al i v (v i)
    | some w' => chainOutflow E P i v (v i) * P i v (v i) w'

end AuctionDualityCert


