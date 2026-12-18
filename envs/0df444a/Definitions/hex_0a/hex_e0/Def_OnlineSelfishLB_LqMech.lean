-- Prove2me | Definitions.hex_0a.hex_e0.Def_OnlineSelfishLB_LqMech
-- name    : OnlineSelfishLB_LqMech
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T00:57:45.33811+00:00
-- url     : https://prove2.me/theorems/0ae00dd1-aac8-5b7c-8381-ff88f6c8e449
-- title:
--   A certified-guess level mechanism for the $\ell_q$ norm (variant of Algorithm 3)
-- statement:
--   A randomized online mechanism for $\ell_q$-norm load balancing on related machines. It is a variant of Algorithm 3 of the source, with a certified guess of $\mathrm{OPT}$ and speeds rounded to powers of $2^d$.
--
--   Let $\gamma>0$ (for $q>1$ the intended value is $\gamma=q/(q-1)$), let $d\ge1$ be an integer, and let $\mathrm{top}\in\{\mathrm{true},\mathrm{false}\}$.
--
--   1. **Rounding.** Every reported speed $b_i$ is first rounded down to a power of $2^d$:
--   $$\tilde b_i=2^{\,d\lfloor \lfloor\log_2 b_i\rfloor/d\rfloor}.$$
--   Write $\bar s_i=\tilde b_i$ for the rounded speeds, $\bar s_1=\max_i\bar s_i$, $K=\lfloor\log_2 m\rfloor+1$, $r_k=\bar s_1/2^{k-1}$, and $M_{[k]}=\{i:\bar s_i\ge r_k\}$, as in the source.
--
--   2. **Certificate test.** For a candidate $T>0$, the earlier jobs $0,\dots,j-1$ *pass* the test if:
--      - every earlier job satisfies $p_l\le r_1T$; and
--      - for every level $1\le k\le K-1$, the earlier jobs with $p_l>r_{k+1}T$ have total size $A_k(T)$ satisfying
--   $$A_k(T)^{\gamma}\le T^{\gamma}\sum_{i\in M_{[k]}}\bar s_i^{\gamma},$$
--   equivalently $A_k(T)\le T\,\|\bar s_{M_{[k]}}\|_\gamma$.
--
--   3. **Guess.** The guess $\Lambda_j$ is the least power of two $T=2^z$ that passes the test, and $\Lambda_0=0$. With the flag $\mathrm{top}=\mathrm{true}$ the guess is ignored ($\Lambda=0$).
--
--   4. **Allocation.** Job $j$ gets the level $k(j)=\max(\{k\in[K]: p_j\le r_k\Lambda_j\}\cup\{1\})$ and is split over $M_{[k(j)]}$ in proportion to $\bar s_i^{\gamma}$:
--   $$x_{ij}=\frac{\bar s_i^{\gamma}}{\sum_{t\in M_{[k(j)]}}\bar s_t^{\gamma}}\qquad(i\in M_{[k(j)]}).$$
--
--   The mechanism $\mathrm{lqMech}(\gamma,d,\mathrm{top})$ assigns each job independently according to $x$. It charges the Myerson fees of Lemma 18 and pays the Archer–Tardos payments of Lemma 1.
--
--   The two changes with respect to Algorithm 3 are the following. First, rounding to powers of $2^d$ with $d\gamma\in\mathbb Z$ makes every weight $\bar s_i^{\gamma}$ rational, so the mechanism can be implemented exactly on a rational RAM. Second, the doubling rule $\|C_{k}\|_q>\Lambda$ (line 18) is replaced by the least certified guess, which keeps the guess exactly scale-covariant and monotone in the speeds. The flag $\mathrm{top}=\mathrm{true}$ gives the $q=1$ mechanism, which splits every job equally over the fastest group (p. 17: "scheduling all the jobs to the fastest machine").
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Section 5 (p. 17) and Appendix B, Algorithm 3 (p. 23); variant with a certified guess and speeds rounded to powers of 2^d.

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg
import Definitions.hex_87.hex_03.Def_OnlineSelfishLB_Payments

namespace OnlineSelfishLB

/-!
# A level-based `ℓq` mechanism with a certified guess of OPT

A variant of Algorithm 3 of Wang, Xu and Zhang, *Online Selfish Load Balancing*,
arXiv:2412.20711v3 (p. 17 and Appendix B, p. 23). As in Algorithm 3, machines are grouped into
`K = ⌊log₂ m⌋ + 1` levels `r_k = s̄₁ / 2^{k−1}`, job `j` gets the level
`k(j) = max({k ∈ [K] : p_j ≤ r_k Λ_j} ∪ {1})`, and is split over `M_[k(j)]` in proportion to
`s̄_i^γ`, `γ = q/(q−1)` (the captain's `jobLevel`, `feasibleSet`, `propShare`). Two things differ:

1. The reported speeds are first rounded down to powers of `R = 2^d` (`dRound d`), so that for
   rational `γ` with `dγ ∈ ℤ` every weight `s̄_i^γ` is a rational number.
2. The guess `Λ_j` is the least power of two `T = 2^z` for which the earlier jobs pass the
   certificate test `lqOK` (the `ℓq` analogue of the doubling test `‖C_k‖_q > Λ` of line 18):
   no earlier job exceeds `r_1 T`, and for every level `1 ≤ k ≤ K − 1` the earlier jobs larger
   than `r_{k+1} T` have total size `A` with `A^γ ≤ T^γ · ∑_{i ∈ M_[k]} s̄_i^γ`
   (equivalently `A ≤ T ‖s̄_{M_[k]}‖_γ`). `Λ_0 = 0`.

With the flag `top = true` the guess is ignored (`Λ = 0`): every job is split equally over the
fastest group `M_1`, which is the `q = 1` case ("scheduling all the jobs to the fastest machine",
p. 17).

The mechanism runs the fractional allocation with independent rounding and charges the Myerson
fees of Lemma 18 (`myersonFee`) and the Archer–Tardos payments of Lemma 1 (`atPay`).
-/

open Finset

/-- Speed rounded down to a power of `2^d`: `2^{d ⌊⌊log₂ s⌋ / d⌋}`. -/
noncomputable def dRound (d : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ ((d : ℤ) * (Int.log 2 s / (d : ℤ)))

/-- `∑_{i ∈ M_[k]} s̄_i^γ`, the `γ`-capacity of the level-`k` feasible set. -/
noncomputable def lqCap {m : ℕ} (γ : ℝ) (b : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ feasibleSet b k, roundSpeed (b i) ^ γ

open Classical in
/-- The `ℓq` certificate test on the sizes `p 0, …, p (j−1)` of the earlier jobs. -/
def lqOK {m : ℕ} (γ : ℝ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (T : ℝ) : Prop :=
  (∀ l < j, p l ≤ groupSpeed b 1 * T) ∧
    ∀ k, 1 ≤ k → k + 1 ≤ numGroups m →
      (∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l) ^ γ ≤
        T ^ γ * lqCap γ b k

/-- The least exponent `z` with `lqOK γ b p j (2^z)` (as an infimum in `ℤ`). -/
noncomputable def lqZ {m : ℕ} (γ : ℝ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : ℤ :=
  sInf {z : ℤ | lqOK γ b p j ((2 : ℝ) ^ z)}

/-- The certified guess `Λ_j` (`0` for the first job). -/
noncomputable def lqLam {m : ℕ} (γ : ℝ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else (2 : ℝ) ^ lqZ γ b p j

/-- The fraction `x_ij` of job `j` on machine `i` (speeds `b` already rounded). -/
noncomputable def lqFrac {m : ℕ} (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (i : Fin m) : ℝ :=
  propShare (fun x => x ^ γ) b
    (feasibleSet b (jobLevel b (if top then 0 else lqLam γ b p j) (p j))) i

/-- The randomized online algorithm: round the reported speeds to powers of `2^d`, then run
`lqFrac` with independent rounding. -/
noncomputable def lqAlg {m : ℕ} (γ : ℝ) (d : ℕ) (top : Bool) : OnlineAlg m :=
  ⟨fun b j pre _ => lqFrac γ top (fun i => dRound d (b i)) (extendSeq pre) j⟩

/-- The mechanism: `lqAlg` with Myerson fees and Archer–Tardos payments. -/
noncomputable def lqMech (γ : ℝ) (d : ℕ) (top : Bool) (m : ℕ) : Mechanism m :=
  ⟨lqAlg γ d top, myersonFee (lqAlg γ d top), atPay (lqAlg γ d top)⟩

end OnlineSelfishLB


