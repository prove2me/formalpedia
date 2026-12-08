-- Prove2me | Definitions.hex_61.hex_ee.Def_TCS500_Check_7319_Approx
-- name    : TCS500_Check_7319_Approx
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T16:19:06.199351+00:00
-- url     : https://prove2.me/theorems/61eef770-36ac-5a7c-8b3e-c4585bef7332
-- title:
--   Optimal exponent for sequential binary calibration (TCS-7319)
-- statement:
--   What is the optimal growth exponent $x_{\mathrm{cal}}$ of cumulative calibration error for sequential binary forecasts? At each of $T$ rounds the forecaster announces a probability $p_t$ and the adversary chooses $y_t\in\{0,1\}$. Both see the past and choose simultaneously. Define
--
--   $$
--
--   C(T)=\inf_{P,A}\ \sup_B\ \mathbb E\!\left[\sum_{p\in P}\left|\sum_{\{t:\,p_t=p\}}(y_t-p)\right|\right],
--   \qquad
--   x_{\mathrm{cal}}=\limsup_{T\to\infty}\frac{\log(1+C(T))}{\log T}.
--
--   $$
--
--   Here $P\subseteq[0,1]$ ranges over all nonempty finite forecast sets, $A$ over randomized forecasters on $P$, and $B$ over adaptive adversaries. Find a number $a$ satisfying $\lvert a-x_{\mathrm{cal}}\rvert\le 1/100$.
--
--   ### Definitions and conventions
--
--   Fix an integer $T\ge1$. Before play the forecaster selects a nonempty finite set $P\subseteq[0,1]$. It may depend on $T$, and there is no bound on its cardinality or restriction to rational values. Both players know $T$ and $P$. At each round $t$, the forecaster draws $p_t\in P$ and the adversary draws $y_t\in\{0,1\}$ simultaneously, after which both values are revealed. Each player's choice may depend on the entire common history $(p_1,y_1),\ldots,(p_{t-1},y_{t-1})$. Neither observes the other player's current draw. Strategies are arbitrary assignments of probability distributions to the finitely many histories of this game; private randomization is independent between the players. There is no computation, memory or bit-precision restriction.
--
--   For each fixed $P,A$, the supremum ranges over all these adaptive adversary strategies, including strategies selected with knowledge of $A$. The infimum ranges over all finite $P$ and all forecaster strategies for that set. The players may choose different strategies at different horizons; no one horizon-independent algorithm is required. This is a mathematical minimax value, not the runtime for solving a finite game.
--
--   For a realized play, all rounds with exactly the same numerical prediction $p$ form one group. That group's contribution is the absolute difference between its number of one outcomes and its size times $p$. An unused prediction contributes zero. Sum these absolute errors before taking expectation over both players' randomization. Thus the loss is the unnormalized $\ell_1$ calibration error, between zero and $T$; it is not an average per round, a squared error, or the absolute value of an expected signed error. There are no contexts or additional subgroup requirements. The supremum permits dependence on past forecasts; an adversary restricted to a fixed outcome sequence is a narrower model.
--
--   Equivalently, define the exponent
--   $$
--   x_{\mathrm{cal}}=\inf\{a\ge0:\exists K>0\ \exists T_0\ge1\ \forall T\ge T_0,\ C(T)+1\le KT^a\}.
--   $$
--    The bound $0\le C(T)\le T$ makes $0\le x_{\mathrm{cal}}\le1$. The infimum need not be attained and is equivalently the limit superior of $\log(C(T)+1)/\log T$. No ordinary limit is assumed. Adding one only handles small or zero values. The target does not ask for logarithmic factors in the calibration error.
--
--   ### Answer criterion
--
--   Give an independently specified real number $a$ and a Lean proof that $\lvert a-x_{\mathrm{cal}}\rvert\le 1/100$. Equivalently, give explicit endpoints $L,U$, prove $L\le x_{\mathrm{cal}}\le U$ and $U-L\le 1/50$, and take the midpoint. Since $0\le C(T)\le T$, the exponent already lies in $[0,1]$ and the tolerance is in exponent units.
--
--   ### Submitting an answer
--
--   Import `Definitions.Def_TCS500_Check_7319_Approx`, supply an independently specified real number, and prove that the resulting proposition holds.
-- source:
--   TCS-7319, Optimal exponent for sequential binary calibration. https://vaclavrozhon.github.io/atlas/#TCS-7319
--   Yuval Dagan; Constantinos Daskalakis; Maxwell Fishelson; Noah Golowich; Robert Kleinberg; Princewill Okoroafor Breaking the \(T^{2/3}\) Barrier for Sequential Calibration 2024 Section 2.1 and Theorems 1.3–1.4. https://arxiv.org/abs/2406.13668

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

def TCS500_Check_7319_Approx (answer : ℝ) : Prop := ∃ e : ℝ, Atlas500.GroupC.TCS7319 e ∧ |answer - e| ≤ 1 / 100


