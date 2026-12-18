-- Prove2me | Definitions.hex_85.hex_a9.Def_AuctionDualityCert_Lift
-- name    : AuctionDualityCert_Lift
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:02.390076+00:00
-- url     : https://prove2.me/theorems/85a9da2e-22ee-5c25-98f0-d5ae8f8bb100
-- title:
--   Lifting a coarse dual to the $K$-refined grid (Eqs. (10)-(11)) and the child average
-- statement:
--   Given a coarse dual $\lambda^C$, for every coarse edge $\lambda_i^{C,w_{-i}}(w_b,w_a)$ create the cousin edges $\lambda_i^{F,v_{-i}}(v_b^{(k)},v_a^{(k)}):=\lambda_i^{C,w_{-i}}(w_b,w_a)/K^{mn}$ with $R(v_a^{(k)})=w_a$, $R(v_b^{(k)})=w_b$, $w_{-i}=R(v_{-i})$ (Eq. (10)), and the sink edges $\lambda_i^{F,v_{-i}}(v_a^{(k)},\varnothing):=\lambda_i^{C,w_{-i}}(w_a,\varnothing)/K^{mn}$ (Eq. (11)); all other fine edges carry $0$. The child average of a function $g$ over $S(w)=\{v\in\mathcal G^F:R(v)=w\}$ is $\frac1{|S(w)|}\sum_{v\in S(w)}g(v)$ (the law $v\sim S(w)$ in the proof of Theorem 7).
--
--   **Formalization Note** Cousins are fine types with the same offset from their parents. The `else 0` branches of the Lean definition are reached only if a parent is not a coarse type, which cannot happen for the discretizations of a uniform model.
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Section 3.3.1, Eqs. (10)-(11), p. 9; Definitions 3-4, p. 8

import Mathlib
import Definitions.hex_74.hex_29.Def_AuctionDualityCert_Grid
import Definitions.hex_17.hex_70.Def_AuctionDualityCert_Discrete

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- The **lift** `λ^F` of a coarse dual solution `λ^C` to the `K`-refined grid (arXiv:2606.10112v1,
Section 3.3.1, Eqs. (10)–(11), p. 9), with coarse mesh `Δ`: for a fine profile `v` with coarse parent
profile `w = R(v)` (so `w_{-i} = R(v_{-i})`),
`λ_i^{F,v_{-i}}(v_i, b) := λ_i^{C,w_{-i}}(R(v_i), R(b)) / K^{mn}` if `b` is a cousin of `v_i`
(Definition 4: same offset from its parent), and `0` for every other fine edge;
`λ_i^{F,v_{-i}}(v_i, ∅) := λ_i^{C,w_{-i}}(R(v_i), ∅) / K^{mn}`.

**Formalization Note** Encoding of `DualVar` (`lam i v w = λ_i^{v_{-i}}(v_i, w)`, source `v_i`). The
parent of a fine grid point is `roundVec Δ` (Definition 3). The `else 0` branches are reached only if a
parent is not a coarse type, which cannot happen when `EC`, `EF` are the coarse and fine
discretizations of a uniform model. -/
noncomputable def liftDual {n m : ℕ} {EC EF : FiniteSetting n m} (Δ : ℝ) (K : ℕ)
    (lamC : DualVar EC) : DualVar EF :=
  fun i v w =>
    if h : ∀ k, roundVec Δ (v k : Fin m → ℝ) ∈ EC.S k then
      match w with
      | none => lamC i (fun k => ⟨roundVec Δ (v k : Fin m → ℝ), h k⟩) none / (K : ℝ) ^ (m * n)
      | some b =>
        if hb : roundVec Δ (b : Fin m → ℝ) ∈ EC.S i ∧
            offsetVec Δ (b : Fin m → ℝ) = offsetVec Δ (v i : Fin m → ℝ) then
          lamC i (fun k => ⟨roundVec Δ (v k : Fin m → ℝ), h k⟩) (some ⟨roundVec Δ (b : Fin m → ℝ), hb.1⟩) /
            (K : ℝ) ^ (m * n)
        else 0
    else 0

open Classical in
/-- The uniform average over the children `S(w) = {v ∈ G^F : R(v) = w}` of a coarse profile `w`
(arXiv:2606.10112v1, Definition 3, p. 8, and `E_{v∼S(w)}` in the proof of Theorem 7, p. 10):
`(1/|S(w)|) ∑_{v ∈ S(w)} g(v)`, with coarse mesh `Δ`. -/
noncomputable def childAvg {n m : ℕ} (EF : FiniteSetting n m) (Δ : ℝ) (w : Fin n → Fin m → ℝ)
    (g : ((k : Fin n) → EF.S k) → ℝ) : ℝ :=
  ((Finset.univ.filter fun v : (k : Fin n) → EF.S k => ∀ k, roundVec Δ (v k : Fin m → ℝ) = w k).card : ℝ)⁻¹ *
    ∑ v ∈ Finset.univ.filter (fun v : (k : Fin n) → EF.S k => ∀ k, roundVec Δ (v k : Fin m → ℝ) = w k), g v

end AuctionDualityCert


