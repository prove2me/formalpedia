-- Prove2me | Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg
-- name    : OnlineSelfishLB_LevelAlg
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:13.210572+00:00
-- url     : https://prove2.me/theorems/dc8a5b0f-4af0-5bcc-a0ed-d64ec8cb4412
-- title:
--   Algorithm 1 and Algorithm 3 (level-based proportional allocation), Λ_j, independent rounding and the speed-up world
-- statement:
--   One procedure with a weight $w$ and a level test $\nu$.
--
--   1. $\bar s_i=2^{\lfloor\log_2 s_i\rfloor}$; $\bar s_1$ the rounded highest speed; $K=\lfloor\log_2 m\rfloor+1$; $r_k=\bar s_1/2^{k-1}$; $M_{[k]}=\{i:\bar s_i\ge r_k\}=M_1\cup\dots\cup M_k$ (machines with $\bar s_i<\bar s_1/m$ are in none).
--   2. Job 1: $x_{i1}=1/|M_1|$ on $M_1$; $\Lambda\leftarrow p_1/r_1$; all $C_{i,k}\leftarrow0$.
--   3. Job $j\ge2$: $k(j)=\max(\{k\in[K]:p_j\le r_k\Lambda\}\cup\{1\})$; **allocate first**: $x_{ij}=w(\bar s_i)/\sum_{t\in M_{[k(j)]}}w(\bar s_t)$ on $M_{[k(j)]}$ and $C_{i,k(j)}\mathrel{+}=x_{ij}p_j/\bar s_i$; then, only if $k(j)\le K-1$: if $p_j/r_1>\Lambda$, double $\Lambda$ until $\Lambda\ge p_j/r_1$ and reset all $C$; else if $\nu(C_{\cdot,k(j)})>\Lambda$, double $\Lambda$ once and reset all $C$.
--   4. $\Lambda_j$ is $\Lambda$ at job $j$'s arrival, before it is allocated.
--   5. **Algorithm 1**: $w(x)=x$, $\nu=C_{1,k}$ (the common value of $C_{i,k}$ on $M_{[k]}$). **Algorithm 3**: $w(x)=x^{\gamma}$, $\gamma=q/(q-1)$, $\nu=\|C_k\|_q=(\sum_{i\in M_{[k]}}C_{i,k}^q)^{1/q}$, for $1<q<\infty$.
--   6. The randomized online algorithm places job $j$ on machine $i$ with probability $x_{ij}$, independently (p. 14).
--   7. **Speed-up world** (p. 9): machine $i^\star$'s speed doubled, hence $\bar s'_{i^\star}=2\bar s_{i^\star}$, all else unchanged.
--
--   **Formalization Note** No sorting: $\bar s_1$ is the rounded maximum (rounding is monotone). "Keep doubling" is $\Lambda\cdot2^z$ for the least $z\in\mathbb N$ reaching $p_j/r_1$; it is only reached with $\Lambda>0$ on positive sizes. Jobs are 0-based in Lean.
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Algorithm 1, pp. 7–9; Algorithm 3, pp. 17, 23; two worlds, p. 9; rounding, p. 14

import Mathlib
import Definitions.hex_07.hex_25.Def_OnlineSelfishLB_Mechanism

namespace OnlineSelfishLB

/-!
# Level-based proportional allocation: Algorithm 1 (makespan) and Algorithm 3 (ℓq norm)

Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3: description of
Algorithm 1 (pp. 7–8), Algorithm 1 (p. 9), the two worlds (p. 9), the final mechanism with
independent rounding (p. 14), Algorithm 3 (p. 23) and its differences from Algorithm 1 (p. 17).

Both algorithms are one procedure with two parameters: a weight `w` (the share of machine `i`
in the feasible set is proportional to `w(s̄_i)`) and a level norm `nrm` (the saturated-level
test is `nrm(M_[k(j)], C_{·,k(j)}) > Λ`). Algorithm 1 uses `w(x) = x` and the common value
`C_{1,k}` of the level; Algorithm 3 uses `w(x) = x^γ`, `γ = q/(q−1)`, and `‖C_k‖_q`.

**Formalization Note.**
* `roundSpeed s = 2^⌊log₂ s⌋`, the largest power of 2 at most `s` (`s > 0`; line 2).
* The paper sorts the speeds (line 1) so that machine 1 is the fastest; here no sorting is done:
  `topSpeed b = s̄₁` is the rounded maximum reported speed (rounding is monotone, so this is the
  rounded speed of a fastest machine).
* `numGroups m = K = ⌊log₂ m⌋ + 1` (line 3) and `groupSpeed b k = r_k = s̄₁ / 2^{k−1}`,
  `1 ≤ k ≤ K`. `feasibleSet b k = M_[k] = M_1 ∪ … ∪ M_k = {i : s̄_i ≥ r_k}`: rounded speeds are
  powers of 2 at most `s̄₁`, so `s̄_i ≥ r_k` iff `s̄_i ∈ {r_1, …, r_k}`; machines with
  `s̄_i < s̄₁/m` are in no `M_[k]` (`r_K ≥ s̄₁/m > s̄₁/2^K`), which is "ignore" of line 3.
* `jobLevel b Λ p = k(j) = max({k ∈ [K] : p ≤ r_k Λ} ∪ {1})` (line 10); `Nat.findGreatest`
  returns the largest `k ≤ K` with the property, or `0`, and the outer `max 1` adds `{1}`.
* The state before a job is `Λ` and the level loads `C k i = C_{i,k}`. Job `0` (the paper's job 1)
  gets `x_i = 1/|M_1|` on `M_1`, then `Λ := p_1/r_1` and every `C_{i,k} := 0` (lines 5–8). Every
  later job is allocated first (lines 10–13: `x_ij = w(s̄_i)/∑_{t ∈ M_[k(j)]} w(s̄_t)` on
  `M_[k(j)]`, `C_{i,k(j)} += x_ij p_j / s̄_i`) and only then, if `k(j) ≤ K − 1`, `Λ` may double
  (lines 14–20): if `p_j/r_1 > Λ`, `Λ` is doubled until it is at least `p_j/r_1`
  (`doubleUntil`) and all `C` reset; else if the level test exceeds `Λ`, `Λ` doubles once and all
  `C` reset. Resetting every `C k i` (not only `i ∈ M_[k]`) is the same, since values outside
  `M_[k]` are never read.
* `doubleUntil Λ v = Λ·2^z` for the least `z ∈ ℕ` with `v ≤ Λ·2^z`; it is only reached with
  `Λ > 0` on positive sizes (with `p_1 = 0` the loop of line 16 would not terminate; that input is
  outside the model, whose sizes are positive) and returns `Λ` if no such `z` exists.
* `levelLam … j` is `Λ_j`, the value of `Λ` at the arrival of job `j` (0-based `j ≥ 1`, the
  paper's `j ≥ 2`), before job `j` is allocated.
* `levelX w nrm b p` is the returned fractional allocation `X` (a matrix on `Fin m × Fin n`), and
  `levelAlg w nrm` the randomized online algorithm "run the algorithm, then round independently"
  (p. 14): the probability that job `j` goes to machine `i` is `x_ij`, whatever the earlier
  outcomes, which is exactly independent rounding. Job `j`'s fraction depends only on the reported
  speeds and on the sizes of jobs `0, …, j` (online).
* The speed-up world (p. 9): `speedUp b i⋆` doubles machine `i⋆`'s reported speed, hence doubles
  its rounded speed `s̄'_{i⋆} = 2 s̄_{i⋆}` and changes nothing else; the algorithm depends on the
  speeds only through the rounded speeds.
-/

open Finset

/-- `s̄ = 2^⌊log₂ s⌋`, the largest power of 2 at most `s` (Algorithm 1, line 2). -/
noncomputable def roundSpeed (s : ℝ) : ℝ :=
  (2 : ℝ) ^ Int.log 2 s

/-- `s̄₁`, the rounded highest reported speed (Algorithm 1, lines 1–2). -/
noncomputable def topSpeed {m : ℕ} (b : Fin m → ℝ) : ℝ :=
  roundSpeed (⨆ i, b i)

/-- The number of groups `K = ⌊log₂ m⌋ + 1` (Algorithm 1, line 3). -/
def numGroups (m : ℕ) : ℕ :=
  Nat.log 2 m + 1

/-- The group speed `r_k = s̄₁ / 2^{k−1}` (Algorithm 1, line 3). -/
noncomputable def groupSpeed {m : ℕ} (b : Fin m → ℝ) (k : ℕ) : ℝ :=
  topSpeed b / 2 ^ (k - 1)

open Classical in
/-- The feasible machine set `M_[k] = M_1 ∪ … ∪ M_k = {i : s̄_i ≥ r_k}` (Algorithm 1, line 3). -/
noncomputable def feasibleSet {m : ℕ} (b : Fin m → ℝ) (k : ℕ) : Finset (Fin m) :=
  univ.filter (fun i => groupSpeed b k ≤ roundSpeed (b i))

open Classical in
/-- The level `k(j) = max({k ∈ [K] : p ≤ r_k Λ} ∪ {1})` of a job of size `p` when the guess is `Λ`
(Algorithm 1, line 10). -/
noncomputable def jobLevel {m : ℕ} (b : Fin m → ℝ) (lam p : ℝ) : ℕ :=
  max 1 (Nat.findGreatest (fun k => p ≤ groupSpeed b k * lam) (numGroups m))

open Classical in
/-- The proportional share `w(s̄_i) / ∑_{t ∈ S} w(s̄_t)` of machine `i ∈ S` (`0` off `S`)
(Algorithm 1, line 12; Algorithm 3, line 12). -/
noncomputable def propShare {m : ℕ} (w : ℝ → ℝ) (b : Fin m → ℝ) (S : Finset (Fin m))
    (i : Fin m) : ℝ :=
  if i ∈ S then w (roundSpeed (b i)) / ∑ t ∈ S, w (roundSpeed (b t)) else 0

/-- "Keep doubling `Λ` until it is at least `v`" (line 16): `Λ · 2^z` for the least `z ∈ ℕ` with
`v ≤ Λ · 2^z` (`Λ` itself if there is none, which needs `Λ ≤ 0`). -/
noncomputable def doubleUntil (lam v : ℝ) : ℝ := by
  classical
  exact if h : ∃ z : ℕ, v ≤ lam * 2 ^ z then lam * 2 ^ (Nat.find h) else lam

/-- The state of the algorithm between jobs: the guess `Λ` and the level loads
`C k i = C_{i,k}`. -/
structure LevelState (m : ℕ) where
  /-- The guessed optimum `Λ`. -/
  lam : ℝ
  /-- `C k i` is the processing time on machine `i` of the level-`k` jobs of the current phase. -/
  C : ℕ → Fin m → ℝ

open Classical in
/-- Processing one job of size `p` after the first (Algorithm 1 / 3, lines 10–20):
allocate first, then double `Λ` (never for a last-level job). -/
noncomputable def levelStep {m : ℕ} (w : ℝ → ℝ) (nrm : Finset (Fin m) → (Fin m → ℝ) → ℝ)
    (b : Fin m → ℝ) (st : LevelState m) (p : ℝ) : LevelState m :=
  let k := jobLevel b st.lam p
  let S := feasibleSet b k
  let C' : ℕ → Fin m → ℝ := fun k' i =>
    if k' = k ∧ i ∈ S then st.C k' i + propShare w b S i * p / roundSpeed (b i) else st.C k' i
  if k ≤ numGroups m - 1 then
    if st.lam < p / groupSpeed b 1 then
      ⟨doubleUntil st.lam (p / groupSpeed b 1), fun _ _ => 0⟩
    else if st.lam < nrm S (C' k) then
      ⟨2 * st.lam, fun _ _ => 0⟩
    else ⟨st.lam, C'⟩
  else ⟨st.lam, C'⟩

/-- The state at the arrival of job `j` (0-based, `j ≥ 1`) on the size sequence `p`: after job `0`,
`Λ = p_0 / r_1` and all `C = 0` (lines 7–8); afterwards one `levelStep` per job. (The value at
`j = 0` is not used.) -/
noncomputable def levelStateBefore {m : ℕ} (w : ℝ → ℝ) (nrm : Finset (Fin m) → (Fin m → ℝ) → ℝ)
    (b : Fin m → ℝ) (p : ℕ → ℝ) : ℕ → LevelState m
  | 0 => ⟨0, fun _ _ => 0⟩
  | 1 => ⟨p 0 / groupSpeed b 1, fun _ _ => 0⟩
  | (j + 2) => levelStep w nrm b (levelStateBefore w nrm b p (j + 1)) (p (j + 1))

/-- `Λ_j`: the guess at the arrival of job `j` (0-based `j ≥ 1`, the paper's `j ≥ 2`), before
job `j` is allocated. -/
noncomputable def levelLam {m : ℕ} (w : ℝ → ℝ) (nrm : Finset (Fin m) → (Fin m → ℝ) → ℝ)
    (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  (levelStateBefore w nrm b p j).lam

open Classical in
/-- The fraction `x_ij` of job `j` on machine `i`: `1/|M_1|` on `M_1` for the first job (line 6),
the proportional share on `M_[k(j)]` for later jobs (line 12). -/
noncomputable def levelFrac {m : ℕ} (w : ℝ → ℝ) (nrm : Finset (Fin m) → (Fin m → ℝ) → ℝ)
    (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (i : Fin m) : ℝ :=
  if j = 0 then (if i ∈ feasibleSet b 1 then 1 / ((feasibleSet b 1).card : ℝ) else 0)
  else propShare w b (feasibleSet b (jobLevel b (levelLam w nrm b p j) (p j))) i

/-- A finite size sequence extended by `0` (only its first entries are ever read). -/
def extendSeq {n : ℕ} (p : Fin n → ℝ) : ℕ → ℝ :=
  fun k => if h : k < n then p ⟨k, h⟩ else 0

/-- The fractional allocation `X = (x_ij)` returned on reported speeds `b` and sizes `p`. -/
noncomputable def levelX {m n : ℕ} (w : ℝ → ℝ) (nrm : Finset (Fin m) → (Fin m → ℝ) → ℝ)
    (b : Fin m → ℝ) (p : Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun i j => levelFrac w nrm b (extendSeq p) j.val i

/-- The randomized online algorithm: run the level algorithm and place each job `j` on machine `i`
with probability `x_ij`, independently (p. 14). It reads only the reports of jobs `0, …, j`. -/
noncomputable def levelAlg {m : ℕ} (w : ℝ → ℝ) (nrm : Finset (Fin m) → (Fin m → ℝ) → ℝ) :
    OnlineAlg m :=
  ⟨fun b j pre _ => levelFrac w nrm b (extendSeq pre) j⟩

/-- Algorithm 1's level test value `C_{1,k}`: the common value of `C_{i,k}` over `i ∈ M_[k]`
(its maximum there; machine 1, a fastest machine, is in every nonempty `M_[k]`). -/
noncomputable def alg1Norm {m : ℕ} (S : Finset (Fin m)) (v : Fin m → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h v else 0

/-- Algorithm 3's level test value `‖C_k‖_q = (∑_{i ∈ M_[k]} C_{i,k}^q)^{1/q}` (p. 17, line 18). -/
noncomputable def alg3Norm {m : ℕ} (q : ℝ) (S : Finset (Fin m)) (v : Fin m → ℝ) : ℝ :=
  (∑ i ∈ S, |v i| ^ q) ^ (1 / q)

/-- Algorithm 3's weight `s̄^γ`, `γ = q/(q−1)` (p. 17, line 12). -/
noncomputable def alg3Weight (q : ℝ) (x : ℝ) : ℝ :=
  x ^ (q / (q - 1))

/-- Algorithm 1 (Level-Based Proportional Allocation for Makespan, p. 9): the fractional
allocation `X`. -/
noncomputable def alg1X {m n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ) : Fin m → Fin n → ℝ :=
  levelX (fun x => x) alg1Norm b p

/-- Algorithm 1 followed by independent rounding (p. 14), as a randomized online algorithm. -/
noncomputable def alg1 {m : ℕ} : OnlineAlg m :=
  levelAlg (fun x => x) alg1Norm

/-- `Λ_j` of Algorithm 1 on reported speeds `b` and sizes `p` (0-based job `j`). -/
noncomputable def alg1Lam {m n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  levelLam (fun x => x) alg1Norm b (extendSeq p) j.val

/-- Algorithm 3 (Level-Based Proportional Allocation for ℓq Norm, p. 23): the fractional
allocation `X`, for `1 < q < ∞`. -/
noncomputable def alg3X {m n : ℕ} (q : ℝ) (b : Fin m → ℝ) (p : Fin n → ℝ) : Fin m → Fin n → ℝ :=
  levelX (alg3Weight q) (alg3Norm q) b p

/-- Algorithm 3 followed by independent rounding (p. 26), as a randomized online algorithm. -/
noncomputable def alg3 {m : ℕ} (q : ℝ) : OnlineAlg m :=
  levelAlg (alg3Weight q) (alg3Norm q)

/-- `Λ_j` of Algorithm 3 on reported speeds `b` and sizes `p` (0-based job `j`). -/
noncomputable def alg3Lam {m n : ℕ} (q : ℝ) (b : Fin m → ℝ) (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  levelLam (alg3Weight q) (alg3Norm q) b (extendSeq p) j.val

/-- The speed-up world (p. 9): machine `i⋆`'s speed is doubled, so `s̄'_{i⋆} = 2 s̄_{i⋆}` and
every other speed is unchanged. -/
noncomputable def speedUp {m : ℕ} (b : Fin m → ℝ) (istar : Fin m) : Fin m → ℝ :=
  Function.update b istar (2 * b istar)

end OnlineSelfishLB


