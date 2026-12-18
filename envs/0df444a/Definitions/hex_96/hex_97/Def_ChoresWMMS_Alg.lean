-- Prove2me | Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg
-- name    : ChoresWMMS_Alg
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:49.082527+00:00
-- url     : https://prove2.me/theorems/96975b96-750b-5972-914e-455745598fba
-- title:
--   Algorithm 1, groups, life windows, delegating agents, proxy costs and the increments Y
-- statement:
--   For an instance on agents $\mathrm{Fin}\,n$ and items $e_1,\dots,e_m$ processed in order: a *run* of Algorithm 1 assigns each item $e_h$ either to an agent of $N_h$ (agents whose bundle cost after the previous rounds is below $3w_a$ and with $v_a(e_h)\le w_a$) having the smallest cost for $e_h$ and, among those, the smallest weight, or leaves it unallocated when $N_h=\emptyset$. Groups $G_1,\dots,G_k$ are the equal-weight classes in decreasing weight, with $n_r$, $W_r=n_rw_r$, $L_1=0$, $L_r=\sum_{j<r}W_j/w_r$. $A^h_a$ is agent $a$'s bundle after round $h$ and $sc^h(S)=\sum_{a\in S}v_a(A^h_a)$. An agent becomes inactive in the first round $h$ with $v_a(A^h_a)\ge 3w_a$ (round $m$ if never). For a choice $a_r$ of a last-to-exit agent of each group: $d_r$ is the largest $h$ with $v_{a_r}(e_h)>w_r$ ($0$ if none), $f_r$ the round $a_r$ becomes inactive, $\Phi_r=[d_r+1,f_r]$. $N^*$ starts at $\{1\}$ and for $i=2,\dots,K$ adds $i$ if $f_i$ exceeds all current $f_j$, then removes every $x$ having a later $y$ with $d_x\ge d_y$. The proxy cost $v^*_r(e_h)$ is $w_r$ for $h\le L_r+n_r$, then $w_{r+1}$ on the next $n_{r+1}$ indices, …, $w_k$, then $0$; $v(S)_u=\sum_{e\in S}\max\{v(e),u\}$; $Y=3(W_r+\dots+W_{r'-1})-sc^{d_{r'}}(G_r\cup\dots\cup G_{r'-1})$ for consecutive delegating groups; inequality (2) of Claim 8; and the situation of Lemma 1's proof ($e_h$ the first unallocated item, $p$ the largest group with $L_p\le h-1$).
-- source:
--   Bo Li, Fangxiao Wang and Shiji Xing, Constant Weighted Maximin Share Approximations for Chores, arXiv:2510.06581v2, Section 4, Algorithm 1 and pp. 8-15

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

/-!
# Algorithm 1 and the objects of its analysis (Section 4, pp. 8–15; Appendix B, pp. 30–31)

arXiv:2510.06581v2. Throughout, `I : Instance (Fin n) (Fin m)`; items are processed in index
order, and the paper's 1-based item index `h` of `e : Fin m` is `e.val + 1`. Groups and rounds
are 1-based as in the paper.

* **Runs.** `own e = some a` means item `e` was given to agent `a`, `own e = none` that `e` stayed
  unallocated because the set `N_h` of active agents was empty (the paper proves this never
  happens on canonical instances). `IsAlgorithm1Run` says that `own` obeys lines 3–7 of
  Algorithm 1 in every round: the item goes to an active agent with the smallest cost for it,
  among those to one with the smallest weight, remaining ties arbitrary. Every theorem
  quantifies over all runs, i.e. over all tie-breaking choices.
* **Groups** (p. 8): the agents with equal weight; group `r` (`1 ≤ r ≤ k`) has the `r`-th largest
  weight `w_r`, `n_r` agents and total weight `W_r = n_r w_r`. `L_1 = 0`,
  `L_r = (∑_{j<r} W_j)/w_r` (p. 9).
* **Delegates** (p. 10): `a_r` is an agent of group `r` that becomes inactive last; the choice
  among ties is a parameter `del` (any choice satisfying `IsLastToExit`). `d_r` is the largest
  index `h` with `v_{a_r}(e_h) > w_r` (`0` if there is none); `f_r` is the round in which `a_r`
  becomes inactive (`m`, the last round, if she never does). `Φ_r = [d_r + 1, f_r]`.
-/

noncomputable section

namespace ChoresWMMS

open Finset

variable {n m : ℕ}

/-- The set `[h₁, h₂] = {e_{h₁},…,e_{h₂}}` of items (1-based indices). -/
def itemInterval (h₁ h₂ : ℕ) : Finset (Fin m) :=
  univ.filter fun e => h₁ ≤ e.val + 1 ∧ e.val + 1 ≤ h₂

/-- `A^h_a`: the items given to agent `a` in rounds `1,…,h` (1-based; `h = 0` gives `∅`). -/
def bundleAfter (own : Fin m → Option (Fin n)) (h : ℕ) (a : Fin n) : Finset (Fin m) :=
  univ.filter fun e => e.val + 1 ≤ h ∧ own e = some a

/-- `N_h` at the round of item `e` (line 3 of Algorithm 1): the agents that have not exited
(their cost after the previous rounds is below `3 w_a`, line 6) and whose cost for `e` is at
most their weight. -/
def activeSet (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n)) (e : Fin m) :
    Finset (Fin n) :=
  univ.filter fun a => I.cost a (bundleAfter own e.val a) < 3 * I.w a ∧ I.v a e ≤ I.w a

/-- `own` is a run of Algorithm 1 (p. 9) with some tie-breaking: in the round of every item `e`,
either `N_h = ∅` and `e` stays unallocated, or `e` goes to an agent of `N_h` with the smallest
cost for `e` and, among those, the smallest weight. -/
def IsAlgorithm1Run (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n)) : Prop :=
  ∀ e : Fin m,
    (activeSet I own e = ∅ ∧ own e = none) ∨
    ∃ a ∈ activeSet I own e, own e = some a ∧
      (∀ b ∈ activeSet I own e, I.v a e ≤ I.v b e) ∧
      (∀ b ∈ activeSet I own e, I.v b e = I.v a e → I.w a ≤ I.w b)

/-! ### Groups -/

/-- The distinct agent weights. -/
def weightValues (I : Instance (Fin n) (Fin m)) : Finset ℝ :=
  univ.image I.w

/-- `k`, the number of groups. -/
def numGroups (I : Instance (Fin n) (Fin m)) : ℕ :=
  (weightValues I).card

/-- The (1-based) group of agent `a`: one plus the number of distinct weights above `w_a`. -/
def groupOf (I : Instance (Fin n) (Fin m)) (a : Fin n) : ℕ :=
  1 + ((weightValues I).filter fun u => I.w a < u).card

/-- `w_r`, the weight of group `r` (the `r`-th largest weight) for `1 ≤ r ≤ k`; `0` otherwise. -/
def groupWeight (I : Instance (Fin n) (Fin m)) (r : ℕ) : ℝ :=
  if h : 1 ≤ r ∧ r ≤ numGroups I then
    (weightValues I).orderEmbOfFin rfl ⟨numGroups I - r, by have := h.1; have := h.2; simp only [numGroups] at *; omega⟩
  else 0

/-- `n_r`, the number of agents in group `r` (`0` outside `1 ≤ r ≤ k`). -/
def groupSize (I : Instance (Fin n) (Fin m)) (r : ℕ) : ℕ :=
  (univ.filter fun a => groupOf I a = r).card

/-- `W_r = n_r w_r`. -/
def groupTotal (I : Instance (Fin n) (Fin m)) (r : ℕ) : ℝ :=
  groupSize I r * groupWeight I r

/-- `L_r = (∑_{j<r} W_j)/w_r` (p. 9); `L_1 = 0`. On canonical instances it is an integer. -/
def threshold (I : Instance (Fin n) (Fin m)) (r : ℕ) : ℝ :=
  (∑ j ∈ Ico 1 r, groupTotal I j) / groupWeight I r

/-- The agents of groups `r₁, r₁+1, …, r₂ − 1`. -/
def agentsInGroups (I : Instance (Fin n) (Fin m)) (r₁ r₂ : ℕ) : Finset (Fin n) :=
  univ.filter fun a => r₁ ≤ groupOf I a ∧ groupOf I a < r₂

/-- `sc^h(S) = ∑_{a ∈ S} v_a(A^h_a)` (p. 9). -/
def socialCost (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n)) (h : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  ∑ a ∈ S, I.cost a (bundleAfter own h a)

/-! ### Delegates, life windows and the delegating agents `N*` -/

/-- The round in which agent `a` becomes inactive: the first `h` with `v_a(A^h_a) ≥ 3 w_a`, and
`m` (the last round) if there is none. -/
def exitRound (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n)) (a : Fin n) : ℕ :=
  let S := (range (m + 1)).filter fun h => 3 * I.w a ≤ I.cost a (bundleAfter own h a)
  if hS : S.Nonempty then S.min' hS else m

/-- `del r = a_r` is an agent of group `r` who becomes inactive last in her group (p. 10), for
every group `1 ≤ r ≤ k`. -/
def IsLastToExit (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (del : ℕ → Fin n) : Prop :=
  ∀ r, 1 ≤ r → r ≤ numGroups I →
    groupOf I (del r) = r ∧ ∀ b, groupOf I b = r → exitRound I own b ≤ exitRound I own (del r)

/-- The largest 1-based index `h` with `v_a(e_h) > u` (`0` if there is none). -/
def lastAbove (I : Instance (Fin n) (Fin m)) (a : Fin n) (u : ℝ) : ℕ :=
  (univ.filter fun e : Fin m => u < I.v a e).sup fun e => e.val + 1

/-- `d_r = max {h : v_{a_r}(e_h) > w_r}` (p. 10), `0` if no such item exists. -/
def lastExpensive (I : Instance (Fin n) (Fin m)) (del : ℕ → Fin n) (r : ℕ) : ℕ :=
  lastAbove I (del r) (groupWeight I r)

/-- `f_r`, the round in which `a_r` becomes inactive (`m` if she never does). -/
def exitOfGroup (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (del : ℕ → Fin n) (r : ℕ) : ℕ :=
  exitRound I own (del r)

/-- The life window `Φ_r = [d_r + 1, f_r]` of `a_r` (p. 10). -/
def lifeWindow (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (del : ℕ → Fin n) (r : ℕ) : Finset (Fin m) :=
  itemInterval (lastExpensive I del r + 1) (exitOfGroup I own del r)

/-- One iteration of the construction of `N*` (p. 10) for group `i`, given `d` and `f`:
step 2 adds `i` if `f_i > max_{j ∈ N*} f_j`; step 3 removes every `x ∈ N*` for which some
`y ∈ N*` with `x < y` has `d_x ≥ d_y`. -/
def delegStep (d f : ℕ → ℕ) (S : List ℕ) (i : ℕ) : List ℕ :=
  let S₁ := if ∀ j ∈ S, f j < f i then S ++ [i] else S
  S₁.filter fun x => !(S₁.any fun y => decide (x < y ∧ d y ≤ d x))

/-- `N*` built from groups `1,…,K` (p. 10): start with `[1]` and run `delegStep` for
`i = 2,…,K`. The result is the ascending list `[r_1,…,r_t]`. -/
def delegatingGroups (d f : ℕ → ℕ) (K : ℕ) : List ℕ :=
  (List.range' 2 (K - 1)).foldl (delegStep d f) [1]

/-- `r_j` (1-based) in the list `[r_1,…,r_t]`. -/
def delegAt (D : List ℕ) (j : ℕ) : ℕ :=
  D.getD (j - 1) 0

/-! ### Proxy costs, capped valuations and the increments `Y` -/

/-- The proxy cost `v*_r(e_h)` (p. 12): `w_r` for `h ≤ L_r + n_r`, `w_{r+1}` for
`L_r + n_r < h ≤ L_r + n_r + n_{r+1}`, …, `w_k` on the last block, and `0` for
`h > L_r + n_r + ⋯ + n_k`. It depends only on the index `h ≥ 1`. -/
def proxyCost (I : Instance (Fin n) (Fin m)) (r h : ℕ) : ℝ :=
  let S := (Icc r (numGroups I)).filter fun q =>
    (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)
  if hS : S.Nonempty then groupWeight I (S.min' hS) else 0

/-- `v*_r([a, b]) = ∑_{h=a}^{b} v*_r(e_h)`. -/
def proxySum (I : Instance (Fin n) (Fin m)) (r a b : ℕ) : ℝ :=
  ∑ h ∈ Icc a b, proxyCost I r h

/-- The capped proxy cost `v*_r([a, b])_u = ∑_{h=a}^{b} max {v*_r(e_h), u}` (p. 13). -/
def cappedProxySum (I : Instance (Fin n) (Fin m)) (r a b : ℕ) (u : ℝ) : ℝ :=
  ∑ h ∈ Icc a b, max (proxyCost I r h) u

/-- `Y = 3(W_r + ⋯ + W_{r'−1}) − sc^{d_{r'}}(G_r ∪ ⋯ ∪ G_{r'−1})` (p. 11) for consecutive
delegating groups `r = r_i`, `r' = r_{i+1}`. -/
def costIncrement (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (del : ℕ → Fin n) (r r' : ℕ) : ℝ :=
  3 * ∑ s ∈ Ico r r', groupTotal I s -
    socialCost I own (lastExpensive I del r') (agentsInGroups I r r')

/-- Inequality (2) of Claim 8 (p. 15) at the 1-based position `i` of the delegating list
`D = [r_1,…,r_t]`, with `d = lastExpensive` and the indices `[d_{r_i} + 1, L_{r_{i+1}}]`:
```
∑_{j<i} v*_{r_j}([d_{r_j}+1, d_{r_{j+1}}]) + v*_{r_i}([d_{r_i}+1, L_{r_{i+1}}]) − ∑_{j<i} Y_j
  ≤ (the same with every proxy sum capped at w_{r_{i+1}})
  < 3W_1 + ⋯ + 3W_{r_{i+1}−1}.
```
`L_{r_{i+1}}` is an integer on canonical instances and is read through `⌊·⌋₊`. -/
def delegInequality (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (del : ℕ → Fin n) (D : List ℕ) (i : ℕ) : Prop :=
  let r := delegAt D
  let d := lastExpensive I del
  let u := groupWeight I (r (i + 1))
  let Lb := ⌊threshold I (r (i + 1))⌋₊
  let Ysum := ∑ j ∈ Ico 1 i, costIncrement I own del (r j) (r (j + 1))
  let plain := ∑ j ∈ Ico 1 i, proxySum I (r j) (d (r j) + 1) (d (r (j + 1))) +
    proxySum I (r i) (d (r i) + 1) Lb - Ysum
  let capped := ∑ j ∈ Ico 1 i, cappedProxySum I (r j) (d (r j) + 1) (d (r (j + 1))) u +
    cappedProxySum I (r i) (d (r i) + 1) Lb u - Ysum
  plain ≤ capped ∧ capped < 3 * ∑ s ∈ Ico 1 (r (i + 1)), groupTotal I s

/-! ### The situation inside the proof by contradiction of Lemma 1 (p. 10) -/

/-- `e_h` is the first unallocated item of the run `own` (1-based `h`). -/
def IsFirstUnallocated (own : Fin m → Option (Fin n)) (h : ℕ) : Prop :=
  1 ≤ h ∧ h ≤ m ∧ (∀ e : Fin m, e.val + 1 = h → own e = none) ∧
    ∀ e : Fin m, e.val + 1 < h → own e ≠ none

/-- `p` is the largest group index with `L_p ≤ h − 1` (p. 10). -/
def IsLastGroupBefore (I : Instance (Fin n) (Fin m)) (h p : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ numGroups I ∧ threshold I p ≤ (h : ℝ) - 1 ∧
    ∀ q, p < q → q ≤ numGroups I → (h : ℝ) - 1 < threshold I q

end ChoresWMMS


