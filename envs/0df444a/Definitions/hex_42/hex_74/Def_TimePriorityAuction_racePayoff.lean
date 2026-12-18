-- Prove2me | Definitions.hex_42.hex_74.Def_TimePriorityAuction_racePayoff
-- name    : TimePriorityAuction_racePayoff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:58.917597+00:00
-- url     : https://prove2.me/theorems/427473ce-3830-5ea8-83a4-18d070813b21
-- title:
--   Section 3 latency race subgame after the time-priority auction, payoffs and symmetric equilibrium
-- statement:
--   Trader $w$ won the auction, the other $N-1$ traders lost. With $K_l$ the losers' total effort, a loser $j$ gets $V\,k_l^{(j)}/(k_w+K_l)\cdot e^{-k_w\lambda T}-C(k_l^{(j)})$ and the winner gets $V\,(1-K_l/(k_w+K_l)\cdot e^{-k_w\lambda T})-C(k_w)$. $(k_l,k_w)$ is a symmetric pure-strategy Nash equilibrium of the subgame when, for every winner identity $w$, the profile 'winner plays $k_w$, every loser plays $k_l$' is a Nash equilibrium with efforts in $[0,\infty)$. `raceLoserValue` and `raceWinnerValue` are the continuation payoffs $u_l,u_w$ at that profile.
--
--   **Formalization Note.** Lean's $x/0=0$ is used at the all-zero profile.
-- source:
--   arXiv:2512.10094v3, Section 3, p. 10

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE

set_option autoImplicit false

namespace TimePriorityAuction

/-- The latency race subgame after the time-priority auction (arXiv:2512.10094v3, Section 3,
p. 10). Trader `w` won the auction; the other `N − 1` traders lost. With `K_l = ∑_{j ≠ w} x j`
the losers' total effort and the tilt `exp(−x_w λ T)`:
* a loser `i ≠ w` gets `V · x i / (x w + K_l) · exp(−x_w λ T) − C (x i)`;
* the winner gets `V · (1 − K_l / (x w + K_l) · exp(−x_w λ T)) − C (x w)`.
Lean's `0 / 0 = 0` is used at the all-zero profile. -/
noncomputable def racePayoff (N : ℕ) (V lam T : ℝ) (C : ℝ → ℝ) (w : Fin N) (i : Fin N)
    (x : Fin N → ℝ) : ℝ :=
  if i = w then
    V * (1 - (∑ j ∈ Finset.univ.erase w, x j) / (x w + ∑ j ∈ Finset.univ.erase w, x j)
      * Real.exp (-(x w * lam * T))) - C (x w)
  else
    V * (x i / (x w + ∑ j ∈ Finset.univ.erase w, x j) * Real.exp (-(x w * lam * T))) - C (x i)

/-- The profile in which the auction winner `w` plays `kw` and every loser plays `kl`. -/
def raceProfile (N : ℕ) (w : Fin N) (kl kw : ℝ) : Fin N → ℝ :=
  fun i => if i = w then kw else kl

/-- `(kl, kw)` is a symmetric pure-strategy Nash equilibrium of the latency race subgame: for
every identity `w` of the auction winner, the profile "winner plays `kw`, every loser plays
`kl`" is a Nash equilibrium of the subgame (efforts in `[0, ∞)`, deviations to any effort
`≥ 0`). -/
def IsSymRaceNE (N : ℕ) (V lam T : ℝ) (C : ℝ → ℝ) (kl kw : ℝ) : Prop :=
  ∀ w : Fin N, IsPureNE (Set.Ici (0 : ℝ)) (racePayoff N V lam T C w) (raceProfile N w kl kw)

/-- A loser's continuation payoff `u_l` at the profile "winner `kw`, losers `kl`". -/
noncomputable def raceLoserValue (N : ℕ) (V lam T : ℝ) (C : ℝ → ℝ) (kl kw : ℝ) : ℝ :=
  V * (kl / (kw + ((N : ℝ) - 1) * kl) * Real.exp (-(kw * lam * T))) - C kl

/-- The winner's continuation payoff `u_w` at the profile "winner `kw`, losers `kl`". -/
noncomputable def raceWinnerValue (N : ℕ) (V lam T : ℝ) (C : ℝ → ℝ) (kl kw : ℝ) : ℝ :=
  V * (1 - ((N : ℝ) - 1) * kl / (kw + ((N : ℝ) - 1) * kl) * Real.exp (-(kw * lam * T))) - C kw

end TimePriorityAuction


