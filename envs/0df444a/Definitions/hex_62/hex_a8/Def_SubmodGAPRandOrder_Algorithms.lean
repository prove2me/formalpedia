-- Prove2me | Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms
-- name    : SubmodGAPRandOrder_Algorithms
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:54:01.982012+00:00
-- url     : https://prove2.me/theorems/62a838a7-c3e6-5253-a0cc-b9be042046d8
-- title:
--   Algorithm 1 (InfeasibleSubGAP), Algorithm 2 (FeasibleSubGAP), the large-markets variant and the tentative assignments
-- statement:
--   Fix a run $(\pi,X,j)$ and a sampling length $t$ (the paper's algorithms use $t=\lfloor n/\sqrt e\rfloor$).
--   - The **tentative assignment** of round $\ell>t$ is $y^{(\ell)}=\{(\pi(\ell),j(\ell))\}$ if $j(\ell)\ne0$ and $\emptyset$ otherwise (and $\emptyset$ for $\ell\le t$); $y^{(\ell+)}$ is the union of the tentative assignments of rounds $\ell+1,\dots,n$; the tentative load of agent $j$ in rounds $1,\dots,L$ is $\sum_{k\le L}c_{\pi(k),j}y^{(k)}_{\pi(k),j}$.
--   - **Algorithm 1** keeps $x$: in round $\ell$, if $j(\ell)\neq0$ and the load of $x$ on agent $j(\ell)$ *before* round $\ell$ is at most $B_{j(\ell)}$, it adds $y^{(\ell)}$ to $x$. Its output can exceed a budget by its last item.
--   - **Algorithm 2** keeps $x$ and $y$: if $j(\ell)\ne0$ and the load of $x+y$ on $j=j(\ell)$ is at most $B_j$, then with $X=1$ it adds the item to $x$ if $c_{\pi(\ell),j}$ plus the load of $x$ fits in $B_j$ and to $y$ otherwise, and with $X=0$ it adds it to $y$ if $c_{\pi(\ell),j}$ plus the load of $y$ fits and to $x$ otherwise. It returns $x$.
--   - The **large-markets algorithm** returns the $x$ of Algorithm 2 with the coin fixed to $X=1$: it keeps exactly the tentative assignments that fit the agent's remaining budget and assigns nothing further to an agent after its first violation.
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Algorithm 1 and notation, pp. 7–8; Algorithm 2, p. 13; large markets, p. 14

import Mathlib
import Definitions.hex_34.hex_2b.Def_SubmodGAPRandOrder_Instance
import Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder

namespace SubmodGAPRandOrder

/-!
# Algorithm 1 (InfeasibleSubGAP), Algorithm 2 (FeasibleSubGAP) and the large-markets variant

Klimm and Knaack, *Submodular Welfare Maximization with Budget Constraints in the Random-Order
Model*, arXiv:2606.22520v1: Algorithm 1 and the analysis notation (pp. 7–8), Algorithm 2
(p. 13), the large-markets algorithm (p. 14, before Corollary 3.6).

**Formalization Note.**
* A run `(π, X, o)` (see `runDist`) fixes the arrival order, the coin and the drawn agents
  `o k = j(k+1)` (`none` is the paper's `j(ℓ) = 0`). Given the run, every algorithm below is
  deterministic. Round `ℓ` of the paper is the 0-based index `k = ℓ − 1`.
* The sampling length `t` is a parameter: rounds `ℓ ≤ t` never assign anything
  (`tentAgent` returns `none` there, whatever `o` says). Algorithms 1 and 2 of the paper use
  `t = ⌊n/√e⌋` (`gapThreshold n`); Lemmas 3.3 and 3.4 are proved for a general `t` (p. 7: "We
  denote the last round of the sampling phase by `t ∈ [n]`").
* `tentSet … k` is the tentative assignment `y(ℓ) = 1_{π(ℓ), j(ℓ)}` (as a set: `{(π(ℓ), j(ℓ))}`,
  or `∅` if `j(ℓ) = 0` or `ℓ ≤ t`). 1-based wrappers: `yAt … ℓ = y(ℓ)` for `ℓ ∈ [n]` (`∅`
  otherwise) and `yAfter … ℓ = y(ℓ+) = ∑_{k > ℓ} y(k)` (a disjoint union, since every round
  concerns a different item). `tentLoad I t π o j L = ∑_{k ≤ L} c_{π(k),j} y(k)_{π(k),j}` is the
  tentative load of agent `j` in the first `L` rounds.
* Algorithm 1: if `j(ℓ) ∈ [m]` and the load `∑_{k<ℓ} c_{π(k),j(ℓ)} x_{π(k),j(ℓ)}` of the realized
  assignment `x` *before* round `ℓ` is at most `B_{j(ℓ)}`, then `x ← x + y(ℓ)`.
* Algorithm 2 keeps `x` and `y` (both sets of pairs, disjoint); the test
  `∑_{k<ℓ} c (x + y) ≤ B` is `load x + load y ≤ B`. With `X = true` (the paper's `X = 1`) the
  item goes to `x` if `c_{π(ℓ),j(ℓ)} + load x ≤ B`, else to `y`; with `X = false` it goes to `y`
  if `c + load y ≤ B`, else to `x`. The output is `x`.
* Large markets (p. 14: "run only the part of the algorithm that assigns all items as long as the
  budget constraints of each agent are not violated"): `lmOut` is the `x` of Algorithm 2 with the
  coin fixed to `X = 1`; it keeps exactly the tentative assignments of Algorithm 1 that fit the
  agent's remaining budget and assigns nothing more to an agent after its first violation.
* `gapThreshold n = ⌊n/√e⌋` with `√e = Real.sqrt (Real.exp 1)`.
-/

variable {n m : ℕ}

/-- The sampling length `⌊n/√e⌋` of Algorithms 1 and 2. -/
noncomputable def gapThreshold (n : ℕ) : ℕ :=
  ⌊(n : ℝ) / Real.sqrt (Real.exp 1)⌋₊

/-- The agent `j(ℓ)` of round `ℓ = k + 1`, `none` in the sampling phase `ℓ ≤ t`. -/
def tentAgent {D : Type} (t : ℕ) (o : Fin n → Option D) (k : Fin n) : Option D :=
  if t ≤ k.val then o k else none

/-- The tentative assignment `y(ℓ)` of round `ℓ = k + 1`, as a set of item–agent pairs. -/
def tentSet (t : ℕ) (π : Equiv.Perm (Fin n)) (o : Fin n → Option (Fin m)) (k : Fin n) :
    Finset (Fin n × Fin m) :=
  match tentAgent t o k with
  | some j => {(π k, j)}
  | none => ∅

/-- `y(ℓ)` for the 1-based round `ℓ ∈ [n]` (`∅` for other `ℓ`). -/
def yAt (t : ℕ) (π : Equiv.Perm (Fin n)) (o : Fin n → Option (Fin m)) (ℓ : ℕ) :
    Finset (Fin n × Fin m) :=
  if h : 1 ≤ ℓ ∧ ℓ ≤ n then tentSet t π o ⟨ℓ - 1, by omega⟩ else ∅

/-- `y(ℓ+) = ∑_{k = ℓ+1}^{n} y(k)`: all tentative assignments of the rounds after `ℓ`. -/
def yAfter (t : ℕ) (π : Equiv.Perm (Fin n)) (o : Fin n → Option (Fin m)) (ℓ : ℕ) :
    Finset (Fin n × Fin m) :=
  (Finset.univ.filter (fun k : Fin n => ℓ ≤ k.val)).biUnion (tentSet t π o)

/-- `∑_{k=1}^{L} c_{π(k),j} y(k)_{π(k),j}`: the tentative load of agent `j` in rounds `1, …, L`
(rounds of the sampling phase contribute `0`). -/
def tentLoad (I : Instance n m) (t : ℕ) (π : Equiv.Perm (Fin n)) (o : Fin n → Option (Fin m))
    (j : Fin m) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < L),
    if tentAgent t o k = some j then I.c (π k) j else 0

/-- One round of Algorithm 1 (InfeasibleSubGAP, p. 8) on the realized assignment `x`. -/
noncomputable def alg1Step (I : Instance n m) (t : ℕ) (π : Equiv.Perm (Fin n)) (o : Fin n → Option (Fin m))
    (x : Finset (Fin n × Fin m)) (k : Fin n) : Finset (Fin n × Fin m) :=
  match tentAgent t o k with
  | some j => if I.load x j ≤ I.B j then insert (π k, j) x else x
  | none => x

/-- The realized assignment `x` of Algorithm 1 after the first `s` rounds. -/
noncomputable def alg1State (I : Instance n m) (t : ℕ) (π : Equiv.Perm (Fin n))
    (o : Fin n → Option (Fin m)) : ℕ → Finset (Fin n × Fin m)
  | 0 => ∅
  | s + 1 =>
    if h : s < n then alg1Step I t π o (alg1State I t π o s) ⟨s, h⟩
    else alg1State I t π o s

/-- The (possibly infeasible) output `x` of Algorithm 1 on the run `r = (π, X, o)`. -/
noncomputable def alg1Out (I : Instance n m) (t : ℕ) (r : Run n (Fin m)) : Finset (Fin n × Fin m) :=
  alg1State I t r.1 r.2.2 n

/-- One round of Algorithm 2 (FeasibleSubGAP, p. 13) on the pair `(x, y)`, with coin `X`. -/
noncomputable def alg2Step (I : Instance n m) (t : ℕ) (π : Equiv.Perm (Fin n)) (X : Bool)
    (o : Fin n → Option (Fin m)) (xy : Finset (Fin n × Fin m) × Finset (Fin n × Fin m))
    (k : Fin n) : Finset (Fin n × Fin m) × Finset (Fin n × Fin m) :=
  match tentAgent t o k with
  | none => xy
  | some j =>
    if I.load xy.1 j + I.load xy.2 j ≤ I.B j then
      if X then
        (if I.c (π k) j + I.load xy.1 j ≤ I.B j then (insert (π k, j) xy.1, xy.2)
          else (xy.1, insert (π k, j) xy.2))
      else
        (if I.c (π k) j + I.load xy.2 j ≤ I.B j then (xy.1, insert (π k, j) xy.2)
          else (insert (π k, j) xy.1, xy.2))
    else xy

/-- The pair `(x, y)` of Algorithm 2 after the first `s` rounds. -/
noncomputable def alg2State (I : Instance n m) (t : ℕ) (π : Equiv.Perm (Fin n)) (X : Bool)
    (o : Fin n → Option (Fin m)) : ℕ → Finset (Fin n × Fin m) × Finset (Fin n × Fin m)
  | 0 => (∅, ∅)
  | s + 1 =>
    if h : s < n then alg2Step I t π X o (alg2State I t π X o s) ⟨s, h⟩
    else alg2State I t π X o s

/-- The output `x` of Algorithm 2 (FeasibleSubGAP) on the run `r = (π, X, o)`. -/
noncomputable def alg2Out (I : Instance n m) (t : ℕ) (r : Run n (Fin m)) : Finset (Fin n × Fin m) :=
  (alg2State I t r.1 r.2.1 r.2.2 n).1

/-- The large-markets algorithm (p. 14): the budget-respecting part `x` of Algorithm 2 with the
coin fixed to `X = 1`; the run's coin is ignored. -/
noncomputable def lmOut (I : Instance n m) (t : ℕ) (r : Run n (Fin m)) : Finset (Fin n × Fin m) :=
  (alg2State I t r.1 true r.2.2 n).1

end SubmodGAPRandOrder


