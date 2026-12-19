-- Prove2me | Definitions.hex_79.hex_e1.Def_MultidimBFM_Section4_v2
-- name    : MultidimBFM_Section4_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T17:39:36.339742+00:00
-- url     : https://prove2.me/theorems/79e18e3e-2ce2-5491-badc-0661eacee2cf
-- title:
--   XOS-BFInExp as a split lottery: payments depending on the random partition and the outcome (Lemma 4.9)
-- statement:
--   Definitions for Algorithm XOS-BFInExp with the payments of Lemma 4.9, which depend on the random partition of the players. They add to `Def_MultidimBFM_Section4`, `Def_MultidimBFM_Mechanism` and `Def_MultidimBFM_OracleMechs`, which are unchanged.
--
--   1. **Conditional outcome distribution** (`bfInExpCondProb`). On the split $\omega$ (player $i$ is in $N_2$ iff $\omega_i$ is true) and the report $c$: if $V_1=LP^*_1>0$ the outcome is $T$ with probability $x^*_T$, and $\emptyset$ gets the remaining mass $1-\sum_Sx^*_S$, where $x^*$ is the selected optimal solution of LP (1) for that split; if $V_1=0$ the outcome is $\emptyset$. Averaging over the $2^k$ equally likely splits gives `bfInExpProb`.
--
--   2. **Split lottery** (`SplitLotteryMech`). A randomized mechanism that draws a uniformly random split $\omega$ and then, for the report $c$, the outcome $S$ with probability $\mathrm{prob}(\omega,c,S)$, paying player $i$ the amount $\mathrm{pay}(\omega,c,S)_i$. Its expected utility, expected value and expected total payment are the expectations over $\omega$ and $S$.
--
--   3. **Budget feasible in expectation** (`SplitLotteryMech.IsBFInExpectation`; p. 13 (b)). On every $c\in C$: each $\mathrm{prob}(\omega,c,\cdot)$ is a probability vector; no player gains in expected utility by misreporting; the expected total payment is at most $B$; and for every split $\omega$ and every outcome $S$ of positive probability on $\omega$, every player is paid at least her cost $c_i(S\cap G_i)$ (IR) and is paid $0$ if $S\cap G_i=\emptyset$ (NPT).
--
--   4. **Running a split lottery** (`RealizesSplitLottery`). The program $P$ with oracle $O$ runs the split lottery $M$ on the report $c$ within work $b$ if every run halts within work $b$ and the output list ($\mathbf 1_T$ followed by the $k$ payments) has the law of $(T,\mathrm{pay}(\omega,c,T))$ for $\omega$ uniform and $T\sim\mathrm{prob}(\omega,c,\cdot)$. The split is not part of the output.
--
--   **Formalization Note.** `LotteryMech` has one payment vector per outcome. For the existence of a budget-feasible-in-expectation mechanism this loses nothing (average the payments over the splits leading to the same outcome), but Lemma 4.9's payment $(\mu_i/E\,\mathrm{cost}_i)\,c_i(T\cap G_i)$ is computed from the LP solution of the realized partition, and its average over all $2^k$ partitions is not what the algorithm outputs.
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Algorithm XOS-BFInExp, p. 18 (PDF 19), and Lemma 4.9, pp. 18–19 (PDF 19–20)

import Mathlib
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

/-!
# XOS-BFInExp as a lottery whose payments depend on the random partition

Neogi, Pashkovich and Swamy, *Multidimensional Budget-Feasible Mechanism Design*,
arXiv:2508.09367v3: Algorithm XOS-BFInExp (p. 18, PDF 19) and Lemma 4.9 (pp. 18–19, PDF 19–20).

Lemma 4.9 fixes the random partition `(N₁, U₁), (N₂, U₂)` and defines the payment of player `i`
under the random outcome `T` as `(μ_i / E cost_i) · c_i(T ∩ G_i)`, where `μ_i` (the VCG expected
payment) and `E cost_i` are computed from the optimal solution `x*` of LP (1) for that partition.
The payment is thus a function of the partition and of the outcome, not of the outcome alone.

`LotteryMech` of `Def_MultidimBFM_Mechanism` has one payment vector per outcome. This loses
nothing for the existence of a budget-feasible-in-expectation mechanism (average the payments
over the partitions leading to the same outcome), but the averaged payment is a sum over all
`2^k` partitions and is not what the algorithm outputs. The definitions below keep the partition:
`SplitLotteryMech` has, for each split, an outcome distribution and a payment vector per outcome.
-/

open Finset SantaClausNSW.MaxMin

/-- The outcome distribution of XOS-BFInExp on report `c` conditional on the split `ω`:
`T ~ x*` (the remaining mass on `∅`); `∅` when `V₁ = 0`. Averaging over the uniformly random
split gives `bfInExpProb`. -/
noncomputable def bfInExpCondProb {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (B : ℝ) (xsel : Split k → Profile n k → Finset (Fin n) → ℝ) :
    Split k → Profile n k → Finset (Fin n) → ℝ :=
  fun ω c T =>
    if 0 < lpV1 owner v B c ω then
      xsel ω c T + (if T = ∅ then 1 - ∑ S, xsel ω c S else 0)
    else (if T = ∅ then 1 else 0)

/-- A randomized mechanism that first draws a uniformly random split `ω` of the players and
then runs a lottery: for every split and every reported profile, a probability of each outcome
`S ⊆ U` and the payment vector made when the split is `ω` and the outcome is `S`. -/
structure SplitLotteryMech (n k : ℕ) where
  prob : Split k → Profile n k → Finset (Fin n) → ℝ
  pay : Split k → Profile n k → Finset (Fin n) → Fin k → ℝ

/-- Expected utility of player `i` with true cost `ci` when `c` is reported (expectation over
the uniformly random split and the lottery). -/
noncomputable def SplitLotteryMech.expUtility {n k : ℕ} (M : SplitLotteryMech n k)
    (owner : Fin n → Fin k) (i : Fin k) (ci : CostFn n) (c : Profile n k) : ℝ :=
  (1 / 2 ^ k) * ∑ ω : Split k, ∑ S, M.prob ω c S * (M.pay ω c S i - ci (S ∩ G owner i))

/-- Expected value `E[v(f(c))]` on input `c`. -/
noncomputable def SplitLotteryMech.expValue {n k : ℕ} (M : SplitLotteryMech n k)
    (v : Finset (Fin n) → ℝ) (c : Profile n k) : ℝ :=
  (1 / 2 ^ k) * ∑ ω : Split k, ∑ S, M.prob ω c S * v S

/-- Expected total payment on input `c`. -/
noncomputable def SplitLotteryMech.expPayment {n k : ℕ} (M : SplitLotteryMech n k)
    (c : Profile n k) : ℝ :=
  (1 / 2 ^ k) * ∑ ω : Split k, ∑ S, M.prob ω c S * ∑ i, M.pay ω c S i

/-- Budget feasible in expectation (p. 13, PDF 14, (b)) for a split lottery: truthful in
expectation, expected total payment at most `B`, and IR and NPT with probability 1 (for every
split and every outcome of positive probability on that split), on every `c ∈ C`. -/
def SplitLotteryMech.IsBFInExpectation {n k : ℕ} (owner : Fin n → Fin k)
    (C : Fin k → Set (CostFn n)) (B : ℝ) (M : SplitLotteryMech n k) : Prop :=
  (∀ c, InClass C c → ∀ ω, IsDistribution (M.prob ω c)) ∧
  (∀ c, InClass C c → ∀ i, ∀ ci' ∈ C i,
      M.expUtility owner i (c i) (Function.update c i ci') ≤ M.expUtility owner i (c i) c) ∧
  (∀ c, InClass C c → M.expPayment c ≤ B) ∧
  (∀ c, InClass C c → ∀ ω S, 0 < M.prob ω c S → ∀ i, c i (S ∩ G owner i) ≤ M.pay ω c S i) ∧
  (∀ c, InClass C c → ∀ ω S, 0 < M.prob ω c S → ∀ i, S ∩ G owner i = ∅ → M.pay ω c S i = 0)

/-- `P` runs the split lottery `M` on the report `c`: every run halts within work `b`, and the
output list (`1_T` followed by the `k` payments) has the law of `(T, M.pay ω c T)` when `ω` is a
uniformly random split and `T` is drawn from `M.prob ω c`. The split is not part of the output. -/
def RealizesSplitLottery {n k : ℕ} (P : Program) (O : Oracle) (input : List ℚ) (b : ℕ)
    (M : SplitLotteryMech n k) (c : Profile n k) : Prop :=
  Realizes P O input b (fun x : Split k × Finset (Fin n) => (1 / 2 ^ k) * M.prob x.1 c x.2)
    (fun x => x.2) (fun x => M.pay x.1 c x.2)

end MultidimBFM


