-- Prove2me | Definitions.hex_c1.hex_33.Def_TimePriorityAuction_mwPayoff
-- name    : TimePriorityAuction_mwPayoff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:56.497685+00:00
-- url     : https://prove2.me/theorems/c1331da6-192d-5663-a9f8-563c7a97a636
-- title:
--   Section 5 multi-winner continuation game, type-symmetric equilibria and the type-symmetric SPNE
-- statement:
--   There are $n_w$ winners and $n_l$ losers, linear costs $Ck$. With $K_w$, $K_l$ the winners' and losers' total efforts and $K=K_w+K_l$: winner $i$ gets $V(k_w^{(i)}/K_w)(1-(K_l/K)e^{-\lambda TK_w})-Ck_w^{(i)}$ and loser $j$ gets $V(k_l^{(j)}/K)e^{-\lambda TK_w}-Ck_l^{(j)}$. $(k_l,k_w)$ is a type-symmetric equilibrium when 'every winner plays $k_w$, every loser $k_l$' is a Nash equilibrium (efforts in $[0,\infty)$); it is interior when $k_l,k_w>0$. `mwWinnerValue`, `mwLoserValue` are the continuation payoffs at that profile. $(b,k_l,k_w)$ is a type-symmetric subgame-perfect equilibrium when $(k_l,k_w)$ is a type-symmetric equilibrium and all bidding $b\ge0$ is a Nash equilibrium of the generalized second-price auction with $n_w$ slots and values $u_w-\text{price}$, $u_l$.
--
--   **Formalization Note.** Lean's $x/0=0$ is used when $K_w=0$ or $K=0$.
-- source:
--   arXiv:2512.10094v3, Section 5, pp. 16-17; Appendix A.6, p. 40

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff

set_option autoImplicit false

namespace TimePriorityAuction

/-- The multi-winner continuation game (arXiv:2512.10094v3, Section 5, p. 17; Appendix A.6,
p. 40). Players are `Sum.inl i` (the `nw` auction winners) and `Sum.inr j` (the `nl` losers);
costs are linear, `C · k`. With `K_w` the winners' and `K_l` the losers' total effort and
`K = K_w + K_l`:
* winner `i` gets `V · (x_i / K_w) · (1 − (K_l / K) · exp(−λ T K_w)) − C x_i`;
* loser `j` gets `V · (x_j / K) · exp(−λ T K_w) − C x_j`.
Lean's `x / 0 = 0` is used when `K_w = 0` or `K = 0`. -/
noncomputable def mwPayoff (nw nl : ℕ) (V C lam T : ℝ) (p : Fin nw ⊕ Fin nl)
    (x : Fin nw ⊕ Fin nl → ℝ) : ℝ :=
  match p with
  | Sum.inl i =>
      V * (x (Sum.inl i) / (∑ i', x (Sum.inl i')) *
        (1 - (∑ j, x (Sum.inr j)) / ((∑ i', x (Sum.inl i')) + ∑ j, x (Sum.inr j)) *
          Real.exp (-(lam * T * ∑ i', x (Sum.inl i'))))) - C * x (Sum.inl i)
  | Sum.inr j =>
      V * (x (Sum.inr j) / ((∑ i', x (Sum.inl i')) + ∑ j', x (Sum.inr j')) *
        Real.exp (-(lam * T * ∑ i', x (Sum.inl i')))) - C * x (Sum.inr j)

/-- The type-symmetric profile: every winner plays `kw`, every loser plays `kl`. -/
def tsProfile (nw nl : ℕ) (kl kw : ℝ) : Fin nw ⊕ Fin nl → ℝ :=
  Sum.elim (fun _ => kw) (fun _ => kl)

/-- `(kl, kw)` is a type-symmetric (pure-strategy Nash) equilibrium of the multi-winner
continuation game: no winner and no loser gains by a unilateral deviation to any effort `≥ 0`.
It is *interior* when `0 < kl` and `0 < kw`. -/
def IsTSNE (nw nl : ℕ) (V C lam T : ℝ) (kl kw : ℝ) : Prop :=
  IsPureNE (Set.Ici (0 : ℝ)) (mwPayoff nw nl V C lam T) (tsProfile nw nl kl kw)

/-- A winner's continuation payoff `u_w` at the type-symmetric profile `(kl, kw)`. -/
noncomputable def mwWinnerValue (nw nl : ℕ) (V C lam T : ℝ) (kl kw : ℝ) : ℝ :=
  V * (kw / ((nw : ℝ) * kw) * (1 - (nl : ℝ) * kl / ((nw : ℝ) * kw + (nl : ℝ) * kl) *
    Real.exp (-(lam * T * ((nw : ℝ) * kw))))) - C * kw

/-- A loser's continuation payoff `u_l` at the type-symmetric profile `(kl, kw)`. -/
noncomputable def mwLoserValue (nw nl : ℕ) (V C lam T : ℝ) (kl kw : ℝ) : ℝ :=
  V * (kl / ((nw : ℝ) * kw + (nl : ℝ) * kl) * Real.exp (-(lam * T * ((nw : ℝ) * kw)))) - C * kl

/-- Type-symmetric subgame-perfect equilibrium `(b, kl, kw)` of the multi-winner game in reduced
form (Section 5, p. 17): `(kl, kw)` is a type-symmetric equilibrium of the continuation game,
and all `nw + nl` bidders bidding `b ≥ 0` is a Nash equilibrium of the generalized second-price
auction with `nw` slots whose winner value is `u_w − price` and loser value `u_l`. -/
def IsTSSPNE (nw nl : ℕ) (V C lam T : ℝ) (b kl kw : ℝ) : Prop :=
  IsTSNE nw nl V C lam T kl kw ∧
  IsPureNE (Set.Ici (0 : ℝ))
    (gspPayoff (nw + nl) nw (mwWinnerValue nw nl V C lam T kl kw)
      (mwLoserValue nw nl V C lam T kl kw))
    (fun _ => b)

end TimePriorityAuction


