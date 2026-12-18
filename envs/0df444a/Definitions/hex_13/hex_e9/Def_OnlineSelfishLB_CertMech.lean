-- Prove2me | Definitions.hex_13.hex_e9.Def_OnlineSelfishLB_CertMech
-- name    : OnlineSelfishLB_CertMech
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T21:39:38.496824+00:00
-- url     : https://prove2.me/theorems/13e9e30d-b928-5469-bcd2-0c31df3e3e7b
-- title:
--   Level-based proportional mechanism with a certified guess of OPT
-- statement:
--   A level-based proportional online allocation with a certified guess of the optimum, and the mechanism built on it.
--
--   **Setting.** Speeds are rounded down to powers of two, $\bar s_i = 2^{\lfloor \log_2 b_i\rfloor}$, with top rounded speed $\bar s_1$. There are $K=\lfloor\log_2 m\rfloor+1$ levels with $r_k=\bar s_1/2^{k-1}$. The level-$k$ feasible set is $M_{[k]}=\{i:\bar s_i\ge r_k\}$, and $S_k=\sum_{i\in M_{[k]}}\bar s_i$ is its total rounded speed.
--
--   **Certificate test.** For $T>0$, the earlier jobs $0,\dots,j-1$ pass the test $D_{<j}(T)$ when:
--   1. no earlier job is larger than $r_1T$, and
--   2. for every level $1\le k\le K-1$,
--   $$\sum_{l<j,\;p_l>r_{k+1}T} p_l\;\le\;T\,S_k .$$
--
--   **Guess.** The guess for job $j\ge1$ is
--   $$\Lambda_j=\min\{2^z : z\in\mathbb Z,\ D_{<j}(2^z)\},$$
--   and $\Lambda_0=0$.
--
--   **Allocation.** Job $j$ gets the level $k(j)=\max(\{k\in[K]:p_j\le r_k\Lambda_j\}\cup\{1\})$. It is split over $M_{[k(j)]}$ in proportion to the rounded speeds:
--   $$x_{ij}=\frac{\bar s_i}{S_{k(j)}}\quad\text{for } i\in M_{[k(j)]}.$$
--   The randomized online algorithm places job $j$ on machine $i$ with probability $x_{ij}$, independently of the earlier outcomes (independent rounding).
--
--   **Mechanism.** `certMech m` uses this algorithm together with the Myerson job fees and Archer–Tardos machine payments of `OnlineSelfishLB_Payments`.
--
--   This is a variant of Algorithm 1 of the source. The only change is the guess $\Lambda_j$: the doubling guess of Algorithm 1 is replaced by the least power of two that passes a test any schedule of makespan at most $T/2$ passes. As a result $\Lambda_j<4\,\mathrm{OPT}$, $\Lambda_j$ is antitone in the rounded speeds, and doubling every speed halves it.
--
--   **Formalization Note.** `certZ` is the infimum in $\mathbb Z$ of the passing exponents. Sizes are read through `extendSeq`. All objects depend on the speeds only through the rounded speeds.
-- source:
--   Variant of Algorithm 1 (pp. 7-9) of Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3 (levels, feasible sets and proportional shares as in lines 1-13; the guess Lambda_j replaced by a certified power of two); fees and payments from Lemma 18 (p. 34) and Lemma 1 (p. 5)

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg
import Definitions.hex_87.hex_03.Def_OnlineSelfishLB_Payments

namespace OnlineSelfishLB

/-!
# A level-based proportional mechanism with a certified guess of OPT

A variant of Algorithm 1 of Wang, Xu and Zhang, *Online Selfish Load Balancing*,
arXiv:2412.20711v3 (pp. 7–9): the speeds are rounded down to powers of two, machines are grouped
into `K = ⌊log₂ m⌋ + 1` levels `r_k = s̄₁/2^{k−1}`, job `j` gets the level
`k(j) = max({k ∈ [K] : p_j ≤ r_k Λ_j} ∪ {1})` and is split over `M_[k(j)]` in proportion to the
rounded speeds (the captain's `jobLevel`, `feasibleSet`, `propShare`). Only the guess `Λ_j` differs:
instead of the doubling guess of Algorithm 1, `Λ_j` is the least power of two `T = 2^z` for which
the earlier jobs `0, …, j−1` pass the certificate test `certOK`:

1. no earlier job is larger than `r_1 T`, and
2. for every level `1 ≤ k ≤ K − 1`, the earlier jobs larger than `r_{k+1} T` have total size at
   most `T · S_k`, where `S_k = ∑_{i ∈ M_[k]} s̄_i` (`levelCap`).

Every schedule of makespan at most `T/2` passes the test, so `Λ_j ≤ 4 OPT`; the test only
involves the rounded speeds through `r_k` and `S_k`, so `Λ_j` does not increase when a rounded
speed increases, and doubling every speed halves it. `Λ_0 = 0` (the first job goes to `M_1`,
as in line 6 of Algorithm 1).

The mechanism `certMech` runs this fractional allocation with independent rounding (job `j` goes
to machine `i` with probability `x_ij`, whatever the earlier outcomes), charges the Myerson fees
of Lemma 18 (`myersonFee`) and pays the Archer–Tardos payments of Lemma 1 (`atPay`).

**Formalization Note.** `certZ` is the infimum in `ℤ` of the exponents that pass the test; for
`j ≥ 1` and positive sizes the set is nonempty and bounded below, so it is the least passing
exponent. Sizes are read from `extendSeq pre` (only entries `0, …, j` are used).
-/

open Finset

/-- `S_k = ∑_{i ∈ M_[k]} s̄_i`, the total rounded speed of the level-`k` feasible set. -/
noncomputable def levelCap {m : ℕ} (b : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ feasibleSet b k, roundSpeed (b i)

open Classical in
/-- The certificate test `D_{<j}(T)` on the sizes `p 0, …, p (j−1)` of the earlier jobs. -/
def certOK {m : ℕ} (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (T : ℝ) : Prop :=
  (∀ l < j, p l ≤ groupSpeed b 1 * T) ∧
    ∀ k, 1 ≤ k → k + 1 ≤ numGroups m →
      ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l ≤ T * levelCap b k

/-- The least exponent `z` with `certOK b p j (2^z)` (as an infimum in `ℤ`). -/
noncomputable def certZ {m : ℕ} (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : ℤ :=
  sInf {z : ℤ | certOK b p j ((2 : ℝ) ^ z)}

/-- The certified guess `Λ_j` (`0` for the first job). -/
noncomputable def certLam {m : ℕ} (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else (2 : ℝ) ^ certZ b p j

/-- The fraction `x_ij` of job `j` on machine `i`. -/
noncomputable def certFrac {m : ℕ} (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (i : Fin m) : ℝ :=
  propShare (fun x => x) b (feasibleSet b (jobLevel b (certLam b p j) (p j))) i

/-- The fractional allocation on a finite size sequence. -/
noncomputable def certX {m n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun i j => certFrac b (extendSeq p) j.val i

/-- The randomized online algorithm: independent rounding of `certFrac`. -/
noncomputable def certAlg {m : ℕ} : OnlineAlg m :=
  ⟨fun b j pre _ => certFrac b (extendSeq pre) j⟩

/-- The mechanism: `certAlg` with Myerson fees and Archer–Tardos payments. -/
noncomputable def certMech (m : ℕ) : Mechanism m :=
  ⟨certAlg, myersonFee certAlg, atPay certAlg⟩

end OnlineSelfishLB


