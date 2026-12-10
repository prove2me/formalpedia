-- Prove2me | Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
-- name    : Zhang2026SptLpt_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T09:28:57.960302+00:00
-- url     : https://prove2.me/theorems/1f8f47eb-9b10-5686-9bcd-f5aff7ee69e4
-- title:
--   Mixed SPT-LPT scheduling game on uniform machines: equilibria, optima, PoA, U_T, L_F, D_q
-- statement:
--   Jobs Fin n with sizes p_j > 0 and machines Fin m with speeds s_i > 0; machines with index < h are SPT (shortest first), the others LPT (longest first); ties go to the smaller job index on every machine. prec p h i k j: k has priority over j on machine i. before p h σ i j: total size of the jobs other than j on machine i that have priority over j there. compl: completion time (p_j + before on its own machine)/speed. IsNE: no job finishes earlier by moving alone to another machine (inserted by that machine's policy). makespan = max_j C_j, totalCT = sum_j C_j. optMakespan, optTotal: centralized optimum over all allocations and all sequences (a global permutation orders each machine). UpperCmax s h c / LowerCmax s h c (and the F versions): c is an upper / lower bound for the PoA, the supremum over all finite job sets with positive sizes and all equilibria of Z(σ)/Z(σ*); PoACmaxEq, PoAFEq: both. G r q = sum_{t=1}^q ceil(t/r). poaTwo v: 2(v+1)/(v+2) if v <= sqrt 2, else (v+2)/(v+1). posPart, gfun, capE, UT: the threshold-capacity problem of Theorem 3 and its supremum. LF: the value of the fluid linear program of Theorem 4. posCost s k = sum_i k_i(k_i+1)/(2 s_i) and Dq s q = its minimum over counts with sum q (the sum of the q smallest position coefficients).
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Sections 2 to 6

import Mathlib

/-!
# Definitions for L. Zhang, "The price of anarchy in scheduling games under mixed SPT-LPT
coordination mechanisms: Exact and speed-dependent bounds" (arXiv:2612.13182, 2026)

There are `n` jobs (`Fin n`) with processing requirements `p j > 0` and `m` machines (`Fin m`)
with speeds `s i > 0`. Machines are indexed `0, ..., m - 1` (the paper's `M_1, ..., M_m`). The
first `h` machines (`i.val < h`, the paper's `H = {1, ..., h}`) sequence their jobs by SPT
(shortest first), the others (the paper's `L`) by LPT (longest first). Ties are broken in favour
of the smaller job index on every machine.

* `prec p h i k j` : job `k` has priority over job `j` under the local policy of machine `i`.
* `before p h σ i j` : the total requirement of the jobs other than `j` that machine `i` holds in
  profile `σ` and that have priority over `j` there.
* `compl p s h σ j = (p j + before p h σ (σ j) j) / s (σ j)` : the completion time `C_j(σ)`.
* `IsNE p s h σ` : the pure Nash equilibrium condition: no job can lower its completion time by
  moving alone to another machine, where it would be inserted according to that machine's policy.
* `makespan`, `totalCT` : the social objectives `C_max(σ)` and `F(σ) = Σ_j C_j(σ)`.
* `optMakespan p s`, `optTotal p s` : the centralized optimum, unrestricted in both allocation and
  sequencing. A centralized schedule is an allocation `σ` together with a global order `π`
  (a permutation of the jobs); on each machine the jobs are run in the order of `π`.
* `UpperCmax s h c` / `LowerCmax s h c` (and the `F` versions): `c` is an upper / lower bound for
  `PoA_Z(s, h) = sup_I sup_{σ ∈ NE(I)} Z(σ) / Z(σ*)`, the supremum over all finite job sets with
  positive requirements. `PoACmaxEq s h c` and `PoAFEq s h c` say the PoA equals `c`.
* `G r q = Σ_{t=1}^q ⌈t / r⌉` (Lemma 3), written with the natural-number ceiling division
  `(t + r - 1) / r`, equal to `⌈t / r⌉` for `r ≥ 1`.
* `poaTwo v` : the two-machine makespan PoA formula of Theorem 2.
* `posPart`, `gfun`, `capE`, `UT` : the threshold-capacity problem of Theorem 3, with `UT s h` the
  supremum of its objective `R`.
* `LF` : the optimal value of the fluid linear program of Theorem 4 (a supremum over its feasible
  set).
* `posCost s k = Σ_i k_i (k_i + 1) / (2 s_i)` and `Dq s q` : the sum of the `q` smallest position
  coefficients `k / s_i`, written as the minimum of `posCost s k` over job counts `k` with
  `Σ_i k_i = q` (the `q` smallest coefficients take a prefix `1/s_i, ..., k_i/s_i` on each machine,
  and any choice of counts uses `q` distinct coefficients).
-/

open Finset

namespace Zhang2026SptLpt

variable {n m : ℕ}

/-- Job `k` has priority over job `j` under the local policy of machine `i`: SPT on machines with
`i.val < h`, LPT on the others, ties broken in favour of the smaller job index. -/
def prec (p : Fin n → ℝ) (h : ℕ) (i : Fin m) (k j : Fin n) : Prop :=
  if (i : ℕ) < h then p k < p j ∨ (p k = p j ∧ k < j)
  else p j < p k ∨ (p k = p j ∧ k < j)

noncomputable instance (p : Fin n → ℝ) (h : ℕ) (i : Fin m) (k j : Fin n) :
    Decidable (prec p h i k j) := Classical.dec _

/-- Total requirement of the jobs (other than `j`) on machine `i` in profile `σ` that have
priority over `j` under machine `i`'s policy. -/
noncomputable def before (p : Fin n → ℝ) (h : ℕ) (σ : Fin n → Fin m) (i : Fin m) (j : Fin n) :
    ℝ :=
  ∑ k ∈ univ.filter (fun k => σ k = i ∧ k ≠ j ∧ prec p h i k j), p k

/-- Completion time `C_j(σ)` of job `j` in profile `σ`. -/
noncomputable def compl (p : Fin n → ℝ) (s : Fin m → ℝ) (h : ℕ) (σ : Fin n → Fin m)
    (j : Fin n) : ℝ :=
  (p j + before p h σ (σ j) j) / s (σ j)

/-- Pure Nash equilibrium: for every job `j` and machine `i`, the completion time of `j` is at
most the completion time it would get by moving alone to machine `i`. -/
def IsNE (p : Fin n → ℝ) (s : Fin m → ℝ) (h : ℕ) (σ : Fin n → Fin m) : Prop :=
  ∀ j i, compl p s h σ j ≤ (p j + before p h σ i j) / s i

/-- The makespan `C_max(σ)`. -/
noncomputable def makespan (p : Fin n → ℝ) (s : Fin m → ℝ) (h : ℕ) (σ : Fin n → Fin m) : ℝ :=
  ⨆ j, compl p s h σ j

/-- The total completion time `F(σ)`. -/
noncomputable def totalCT (p : Fin n → ℝ) (s : Fin m → ℝ) (h : ℕ) (σ : Fin n → Fin m) : ℝ :=
  ∑ j, compl p s h σ j

/-- Completion time of job `j` in the centralized schedule `x = (σ, π)`: machine `σ j`, jobs on
each machine processed in the order of `π`. -/
noncomputable def schedCompl (p : Fin n → ℝ) (s : Fin m → ℝ)
    (x : (Fin n → Fin m) × Equiv.Perm (Fin n)) (j : Fin n) : ℝ :=
  (∑ k ∈ univ.filter (fun k => x.1 k = x.1 j ∧ x.2 k ≤ x.2 j), p k) / s (x.1 j)

/-- The centralized optimal makespan. -/
noncomputable def optMakespan (p : Fin n → ℝ) (s : Fin m → ℝ) : ℝ :=
  ⨅ x : (Fin n → Fin m) × Equiv.Perm (Fin n), ⨆ j, schedCompl p s x j

/-- The centralized optimal total completion time. -/
noncomputable def optTotal (p : Fin n → ℝ) (s : Fin m → ℝ) : ℝ :=
  ⨅ x : (Fin n → Fin m) × Equiv.Perm (Fin n), ∑ j, schedCompl p s x j

/-- `c` bounds the makespan PoA from above: every equilibrium of every instance has
`C_max(σ) ≤ c · C_max(σ*)`. -/
def UpperCmax (s : Fin m → ℝ) (h : ℕ) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ), (∀ j, 0 < p j) → ∀ σ : Fin n → Fin m, IsNE p s h σ →
    makespan p s h σ ≤ c * optMakespan p s

/-- `c` bounds the makespan PoA from below: equilibrium ratios come arbitrarily close to `c`. -/
def LowerCmax (s : Fin m → ℝ) (h : ℕ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (p : Fin n → ℝ), (∀ j, 0 < p j) ∧ ∃ σ : Fin n → Fin m, IsNE p s h σ ∧
    (c - ε) * optMakespan p s < makespan p s h σ

/-- `c` bounds the total-completion-time PoA from above. -/
def UpperF (s : Fin m → ℝ) (h : ℕ) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ), (∀ j, 0 < p j) → ∀ σ : Fin n → Fin m, IsNE p s h σ →
    totalCT p s h σ ≤ c * optTotal p s

/-- `c` bounds the total-completion-time PoA from below. -/
def LowerF (s : Fin m → ℝ) (h : ℕ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (p : Fin n → ℝ), (∀ j, 0 < p j) ∧ ∃ σ : Fin n → Fin m, IsNE p s h σ ∧
    (c - ε) * optTotal p s < totalCT p s h σ

/-- The makespan PoA equals `c`. -/
def PoACmaxEq (s : Fin m → ℝ) (h : ℕ) (c : ℝ) : Prop := UpperCmax s h c ∧ LowerCmax s h c

/-- The total-completion-time PoA equals `c`. -/
def PoAFEq (s : Fin m → ℝ) (h : ℕ) (c : ℝ) : Prop := UpperF s h c ∧ LowerF s h c

/-- `G_r(q) = Σ_{t=1}^q ⌈t / r⌉` (Lemma 3). -/
def G (r q : ℕ) : ℕ := ∑ t ∈ Icc 1 q, (t + r - 1) / r

/-- The exact two-machine makespan PoA of Theorem 2 as a function of `v = s_2 / s_1`. -/
noncomputable def poaTwo (v : ℝ) : ℝ :=
  if v ≤ Real.sqrt 2 then 2 * (v + 1) / (v + 2) else (v + 2) / (v + 1)

/-- `[x]^+ = max {x, 0}`. -/
noncomputable def posPart (x : ℝ) : ℝ := max x 0

/-- `g_i(R, p)` of Theorem 3. -/
noncomputable def gfun (s : Fin m → ℝ) (i : Fin m) (R p : ℝ) : ℝ :=
  if s i * R ≤ p then 0 else max p (s i * R - p)

/-- The capacity `E(p) = Σ_{i : s_i ≥ p} s_i`. -/
noncomputable def capE (s : Fin m → ℝ) (p : ℝ) : ℝ := ∑ i ∈ univ.filter (fun i => p ≤ s i), s i

/-- `U_T(s, h)`: the supremum of `R` over the threshold-capacity problem (Theorem 3). -/
noncomputable def UT (s : Fin m → ℝ) (h : ℕ) (hm : 0 < m) : ℝ :=
  sSup {R : ℝ | ∃ p : ℝ,
    p + ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), posPart (s i * R - p)
        + ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), gfun s i R p ≤ ∑ i, s i ∧
    p + ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), gfun s i R p ≤ capE s p ∧
    0 ≤ p ∧ p ≤ s ⟨m - 1, by omega⟩ ∧ 1 ≤ R}

/-- `L_F(s, h)`: the optimal value of the fluid linear program of Theorem 4. Here `s_h` is the
speed of the last SPT machine, `s ⟨h - 1, _⟩`. -/
noncomputable def LF (s : Fin m → ℝ) (h : ℕ) (hh : 1 ≤ h) (hhm : h < m) : ℝ :=
  sSup {R : ℝ | ∃ (p : ℝ) (b : Fin m → ℝ),
    (∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i) * (R - p / s ⟨h - 1, by omega⟩) + p
        + ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), b i ≤ ∑ i, s i ∧
    (∀ i : Fin m, h ≤ (i : ℕ) → p ≤ b i ∧ s i * R - p ≤ b i ∧ b i ≤ s i) ∧
    0 ≤ p ∧ p ≤ s ⟨h - 1, by omega⟩ ∧ 1 ≤ R}

/-- `Σ_i k_i (k_i + 1) / (2 s_i)`: the sum of the position coefficients used when machine `i`
holds `k_i` jobs. -/
noncomputable def posCost (s : Fin m → ℝ) (k : Fin m → ℕ) : ℝ :=
  ∑ i, (k i : ℝ) * (k i + 1) / (2 * s i)

/-- `D_q`: the sum of the `q` smallest position coefficients `k / s_i`. -/
noncomputable def Dq (s : Fin m → ℝ) (q : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ k : Fin m → ℕ, ∑ i, k i = q ∧ x = posCost s k}

end Zhang2026SptLpt


