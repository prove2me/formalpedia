-- Prove2me | Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1
-- name    : LaborFisherCE_Algorithm1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:18.936771+00:00
-- url     : https://prove2.me/theorems/e71d2652-26f6-59ab-b844-303d1cf304b5
-- title:
--   Algorithm 1 (Walrasian algorithm) as a transition system with an arithmetic-operation count
-- statement:
--   Algorithm 1 is modelled as a nondeterministic transition system. A **state** holds prices $p$, spending $b$, earning $e$, the current large-surplus set $S$, the surplus $\bar\Delta$ recorded at the start of the iteration, a control point (Step-1 test, spending loop, earning loop, price update, returned), the number of Step-1 tests so far (`iter`), and the number of arithmetic operations so far (`ops`). The surplus is $\Delta_\ell=\sum_ib_{i\ell}-\sum_je_{j\ell}$.
--
--   * **Initialization**: $p=\mathbf 1_k$; user $i$ spends $B_i$ on the least index maximizing $v_{i\ell}$; worker $j$ earns $E_j$ on the least index minimizing $c_{j\ell}$; `iter = 1`.
--   * **Step 1**: if $|\Delta_\ell|\le\varepsilon$ for all $\ell$, return. Otherwise choose $S$: start with $\arg\max_\ell\Delta_\ell$ and, while a task $\ell\notin S$ maximizing $\Delta$ outside $S$ has $\Delta_\ell\ge(1-1/k)\min_{S}\Delta$, add it; record $\bar\Delta:=\Delta$.
--   * **Spending update**: for $i$, $\ell\in S$, $\ell'\notin S$ with $b_{i\ell}>0$ and MBB edge $i\to\ell'$, move $\hat b=\min\{b_{i\ell},\Delta_\ell-\lambda\bar\Delta_\ell\}$ from $b_{i\ell}$ to $b_{i\ell'}$; if then $\Delta_\ell=\lambda\bar\Delta_\ell$, go to Step 1 (`iter` + 1). When no such move exists, go to the earning update.
--   * **Earning update**: for $j$, $\ell\in S$, $\ell'\notin S$ with $e_{j\ell'}>0$ and MPB edge $\ell\to j$, move $\hat e=\min\{e_{j\ell'},\Delta_\ell-\lambda\bar\Delta_\ell\}$ from $e_{j\ell'}$ to $e_{j\ell}$; Step 1 if $\Delta_\ell=\lambda\bar\Delta_\ell$. When no such move exists, go to the price update.
--   * **Price update**: multiply the prices of $S$ by the least factor $a>1$ at which a new MBB/MPB edge appears; return to the spending update.
--
--   A run is any sequence of transitions from the initial state; `Reachable` collects its states. The potential is $\sum_\ell\Delta_\ell^2$, which at the $t$-th Step-1 test is $\phi_t=\sum_\ell(\bar\Delta^t_\ell)^2$. Also defined: $\lambda^*=1-0.09k^{-4}$, the iteration bound $100k^7(\log\phi_1+4\log k)$, and the market with all endowments set to $1$.
--
--   **Cost model.** Unit-cost exact real arithmetic. Every transition is charged $(n+m+1)(k+1)^3$ operations, which bounds a direct implementation of any single transition. These are: recomputing surpluses; building $S$; scanning all $(i,\ell,\ell')$ with an MBB/MPB test; computing the price-update factor from the best ratios inside and outside $S$ (proof of Lemma 3, p. 31). The theorems bound the total by an unspecified polynomial, so any polynomial per-transition charge gives equivalent statements.
--
--   **Formalization Note** The paper's surplus bookkeeping $\Delta_\ell\leftarrow\Delta_\ell-\hat b$ is the recomputed surplus. The condition $\max_{\ell\notin S}\Delta_\ell\ge(1-1/k)\min_S\Delta$ is written as $\exists\ell_0\in S$, $(1-1/k)\Delta_{\ell_0}\le\Delta_\ell$, which is equivalent because $1-1/k\ge0$.
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, p. 12, Algorithm 1; pp. 12–13 (description, potential); pp. 13, 31 (Lemma 3 and its proof)

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_50.hex_b3.Def_LaborFisherCE_MBBGraph

/-!
# Algorithm 1 (the Walrasian algorithm) as a transition system, with an operation count

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Section 4: Algorithm 1 (p. 12),
its description (pp. 12–13), the potential `ϕ_t` (p. 13), Lemma 3 and its proof (pp. 13, 31).

The algorithm makes nondeterministic choices ("there exists `i ∈ [n], ℓ ∈ S, ℓ' ∉ S` …", and the
tie in "`ℓ ∈ argmax_{ℓ∉S} Δ_ℓ`"), so it is modelled as a transition relation `Step M ε lam` on
states `AlgState`; every statement about Algorithm 1 quantifies over every run, i.e. every state
reachable from `AlgState.init M` (`Reachable`).

State: prices `p`, spending `b`, earning `e`, the large-surplus set `S`, the recorded surplus
`Δbar` (Step 6), the control point `phase`, the number `iter` of times Step 1 (the outer `while`
test) has been entered (so `iter = t` while the run is in its `t`-th iteration and at the `t`-th
Step-1 test), and the number `ops` of arithmetic operations performed so far.

Control points (`Phase`): `check` = Step 1 (the outer `while` test); `spend` = the spending
update loop; `earn` = the earning update loop; `price` = the price update; `done` = returned.

Transitions (one per constructor of `Step`):
* `stop`: at Step 1 with `|Δ_ℓ| ≤ ε` for every `ℓ`, return.
* `start`: at Step 1 with some `|Δ_ℓ| > ε`, choose a large-surplus set `S` (Steps 2–5, including
  the tie choice), record `Δbar := Δ` (Step 6), go to the spending loop.
* `spend`: some `i, ℓ ∈ S, ℓ' ∉ S` with `b_iℓ > 0` and MBB edge `i → ℓ'`; move
  `b̂ = min{b_iℓ, Δ_ℓ − λΔbar_ℓ}` from `b_iℓ` to `b_iℓ'`; if now `Δ_ℓ = λΔbar_ℓ`, go to Step 1
  (a new iteration starts, `iter + 1`), otherwise stay in the spending loop.
* `spendEnd`: no spending move applies; go to the earning loop.
* `earn`: some `j, ℓ ∈ S, ℓ' ∉ S` with `e_jℓ' > 0` and MPB edge `ℓ → j`; move
  `ê = min{e_jℓ', Δ_ℓ − λΔbar_ℓ}` from `e_jℓ'` to `e_jℓ`; Step 1 if `Δ_ℓ = λΔbar_ℓ`.
* `earnEnd`: no earning move applies; go to the price update.
* `price`: multiply the prices of the tasks of `S` by the least factor `a > 1` at which a new
  MBB/MPB edge appears (no new edge for any factor in `(1, a)`), then return to the spending loop.

Surplus `Δ_ℓ = Σ_i b_iℓ − Σ_j e_jℓ` is always recomputed from `(b, e)`, which is what the
algorithm's bookkeeping `Δ_ℓ ← Δ_ℓ − b̂`, `Δ_ℓ' ← Δ_ℓ' + b̂` maintains.

Initialization (p. 12): `p = 1_k`; user `i` spends `B_i` on the least index maximizing `v_iℓ`;
worker `j` earns `E_j` on the least index minimizing `c_jℓ`.

Cost model (Theorems 2, 3: "arithmetic operations"): unit-cost exact real arithmetic, every
arithmetic operation and comparison counting `1`. Each transition is charged
`opsPerStep n m k = (n + m + 1) * (k + 1) ^ 3`, an upper bound on a direct implementation of
any single transition: recomputing all surpluses (`(n + m) k`), building `S` (`≤ k²`
comparisons), scanning all `(i, ℓ, ℓ')` or `(j, ℓ, ℓ')` with an MBB/MPB test of `k` ratios
(`≤ (n + m) k³`), or computing the price-update factor from the users' and workers' best ratios
inside and outside `S` (`O((n + m) k)`, proof of Lemma 3, p. 31). The initialization is charged
the same. Since Theorems 2 and 3 bound the total by an unspecified polynomial, any per-transition
charge polynomial in `(n, m, k)` gives an equivalent statement; the content is the polynomial
number of transitions.
-/

namespace LaborFisherCE

open Finset

/-- Control points of Algorithm 1. -/
inductive Phase where
  /-- Step 1, the outer `while` test -/
  | check
  /-- the spending update loop -/
  | spend
  /-- the earning update loop -/
  | earn
  /-- the price update -/
  | price
  /-- returned -/
  | done
  deriving DecidableEq

/-- A state of Algorithm 1. -/
structure AlgState (n m k : ℕ) where
  /-- prices -/
  p : Fin k → ℝ
  /-- spending `b_iℓ` -/
  b : Fin n → Fin k → ℝ
  /-- earning `e_jℓ` -/
  e : Fin m → Fin k → ℝ
  /-- the large-surplus set of the current iteration -/
  S : Finset (Fin k)
  /-- the surplus recorded at the start of the current iteration (Step 6) -/
  Δbar : Fin k → ℝ
  /-- control point -/
  phase : Phase
  /-- number of times Step 1 has been entered -/
  iter : ℕ
  /-- arithmetic operations performed so far -/
  ops : ℕ

/-- The surplus `Δ_ℓ = Σ_i b_iℓ − Σ_j e_jℓ` of task `ℓ`. -/
def surplus {n m k : ℕ} (b : Fin n → Fin k → ℝ) (e : Fin m → Fin k → ℝ) (ℓ : Fin k) : ℝ :=
  ∑ i, b i ℓ - ∑ j, e j ℓ

/-- Arithmetic operations charged to one transition (see the cost model above). -/
def opsPerStep (n m k : ℕ) : ℕ := (n + m + 1) * (k + 1) ^ 3

/-- `S` is `argmax_ℓ Δ_ℓ`, the set of all maximizers (Step 2). -/
def IsArgmaxSet {k : ℕ} (Δ : Fin k → ℝ) (S : Finset (Fin k)) : Prop :=
  ∀ ℓ, ℓ ∈ S ↔ ∀ ℓ', Δ ℓ' ≤ Δ ℓ

/-- One pass of the inner `while` of Steps 3–5: some `ℓ ∉ S` maximizing `Δ` outside `S`
satisfies `Δ_ℓ ≥ (1 − 1/k) min_{ℓ₀ ∈ S} Δ_ℓ₀`, and `S' = S ∪ {ℓ}`. (`Δ_ℓ ≥ (1 − 1/k) min_S Δ`
is written `∃ ℓ₀ ∈ S, (1 − 1/k) Δ_ℓ₀ ≤ Δ_ℓ`, equivalent since `1 − 1/k ≥ 0`.) -/
def GrowStep (k : ℕ) (Δ : Fin k → ℝ) (S S' : Finset (Fin k)) : Prop :=
  ∃ ℓ, ℓ ∉ S ∧ (∀ ℓ', ℓ' ∉ S → Δ ℓ' ≤ Δ ℓ) ∧
    (∃ ℓ₀ ∈ S, (1 - 1 / (k : ℝ)) * Δ ℓ₀ ≤ Δ ℓ) ∧ S' = insert ℓ S

/-- `S` is a possible outcome of Steps 2–5: start from `argmax Δ`, grow while the test of
`GrowStep` passes, stop when it fails (or when no task is left outside `S`). -/
def IsLargeSurplusSet (k : ℕ) (Δ : Fin k → ℝ) (S : Finset (Fin k)) : Prop :=
  ∃ S₀, IsArgmaxSet Δ S₀ ∧ Relation.ReflTransGen (GrowStep k Δ) S₀ S ∧ ¬ ∃ S', GrowStep k Δ S S'

/-- `ℓ` is the least index maximizing `f`. -/
def IsFirstArgmax {k : ℕ} (f : Fin k → ℝ) (ℓ : Fin k) : Prop :=
  (∀ ℓ', f ℓ' ≤ f ℓ) ∧ ∀ ℓ', (∀ ℓ'', f ℓ'' ≤ f ℓ') → ℓ ≤ ℓ'

/-- `ℓ` is the least index minimizing `f`. -/
def IsFirstArgmin {k : ℕ} (f : Fin k → ℝ) (ℓ : Fin k) : Prop :=
  (∀ ℓ', f ℓ ≤ f ℓ') ∧ ∀ ℓ', (∀ ℓ'', f ℓ' ≤ f ℓ'') → ℓ ≤ ℓ'

open Classical in
/-- The initial state (p. 12): `p = 1_k`, `b_iℓ = B_i · 1{ℓ = min(argmax_ℓ v_iℓ)}`,
`e_jℓ = E_j · 1{ℓ = min(argmin_ℓ c_jℓ)}`, at Step 1 of the first iteration. -/
noncomputable def AlgState.init {n m k : ℕ} (M : LinearMarket n m k) : AlgState n m k where
  p _ := 1
  b i ℓ := if IsFirstArgmax (M.v i) ℓ then M.B i else 0
  e j ℓ := if IsFirstArgmin (M.c j) ℓ then M.E j else 0
  S := ∅
  Δbar _ := 0
  phase := Phase.check
  iter := 1
  ops := opsPerStep n m k

/-- Multiply the prices of the tasks in `S` by `a`. -/
def scaleOn {k : ℕ} (S : Finset (Fin k)) (a : ℝ) (p : Fin k → ℝ) : Fin k → ℝ :=
  fun ℓ => if ℓ ∈ S then a * p ℓ else p ℓ

/-- Some MBB or MPB edge present at prices `p'` is absent at prices `p`. -/
def NewEdge {n m k : ℕ} (M : LinearMarket n m k) (p p' : Fin k → ℝ) : Prop :=
  (∃ i ℓ, IsMBB M.v p' i ℓ ∧ ¬ IsMBB M.v p i ℓ) ∨ ∃ ℓ j, IsMPB M.c p' ℓ j ∧ ¬ IsMPB M.c p ℓ j

/-- A spending move applies to `(i, ℓ, ℓ')`: `ℓ ∈ S`, `ℓ' ∉ S`, `b_iℓ > 0`, MBB edge `i → ℓ'`. -/
def SpendMoveAvail {n m k : ℕ} (M : LinearMarket n m k) (s : AlgState n m k) (i : Fin n)
    (ℓ ℓ' : Fin k) : Prop :=
  ℓ ∈ s.S ∧ ℓ' ∉ s.S ∧ 0 < s.b i ℓ ∧ IsMBB M.v s.p i ℓ'

/-- An earning move applies to `(j, ℓ, ℓ')`: `ℓ ∈ S`, `ℓ' ∉ S`, `e_jℓ' > 0`, MPB edge `ℓ → j`. -/
def EarnMoveAvail {n m k : ℕ} (M : LinearMarket n m k) (s : AlgState n m k) (j : Fin m)
    (ℓ ℓ' : Fin k) : Prop :=
  ℓ ∈ s.S ∧ ℓ' ∉ s.S ∧ 0 < s.e j ℓ' ∧ IsMPB M.c s.p ℓ j

open Classical in
/-- The state after the spending move on `(i, ℓ, ℓ')`: `b̂ = min{b_iℓ, Δ_ℓ − λΔbar_ℓ}` moves from
`b_iℓ` to `b_iℓ'`; if `Δ_ℓ = λΔbar_ℓ` afterwards the run goes to Step 1 (`iter + 1`). -/
noncomputable def spendMove {n m k : ℕ} (lam : ℝ) (s : AlgState n m k) (i : Fin n)
    (ℓ ℓ' : Fin k) : AlgState n m k :=
  let a := min (s.b i ℓ) (surplus s.b s.e ℓ - lam * s.Δbar ℓ)
  let b' : Fin n → Fin k → ℝ := fun i₀ ℓ₀ =>
    if i₀ = i ∧ ℓ₀ = ℓ then s.b i ℓ - a
    else if i₀ = i ∧ ℓ₀ = ℓ' then s.b i ℓ' + a else s.b i₀ ℓ₀
  { s with
    b := b'
    phase := if surplus b' s.e ℓ = lam * s.Δbar ℓ then Phase.check else Phase.spend
    iter := if surplus b' s.e ℓ = lam * s.Δbar ℓ then s.iter + 1 else s.iter
    ops := s.ops + opsPerStep n m k }

open Classical in
/-- The state after the earning move on `(j, ℓ, ℓ')`: `ê = min{e_jℓ', Δ_ℓ − λΔbar_ℓ}` moves from
`e_jℓ'` to `e_jℓ`; if `Δ_ℓ = λΔbar_ℓ` afterwards the run goes to Step 1 (`iter + 1`). -/
noncomputable def earnMove {n m k : ℕ} (lam : ℝ) (s : AlgState n m k) (j : Fin m)
    (ℓ ℓ' : Fin k) : AlgState n m k :=
  let a := min (s.e j ℓ') (surplus s.b s.e ℓ - lam * s.Δbar ℓ)
  let e' : Fin m → Fin k → ℝ := fun j₀ ℓ₀ =>
    if j₀ = j ∧ ℓ₀ = ℓ' then s.e j ℓ' - a
    else if j₀ = j ∧ ℓ₀ = ℓ then s.e j ℓ + a else s.e j₀ ℓ₀
  { s with
    e := e'
    phase := if surplus s.b e' ℓ = lam * s.Δbar ℓ then Phase.check else Phase.earn
    iter := if surplus s.b e' ℓ = lam * s.Δbar ℓ then s.iter + 1 else s.iter
    ops := s.ops + opsPerStep n m k }

/-- One transition of Algorithm 1 with threshold `ε` and lower-bound parameter `lam` (= λ). -/
inductive Step {n m k : ℕ} (M : LinearMarket n m k) (ε lam : ℝ) :
    AlgState n m k → AlgState n m k → Prop
  /-- Step 1: every `|Δ_ℓ| ≤ ε`; return `(p, b, e)`. -/
  | stop (s : AlgState n m k) :
      s.phase = Phase.check → (∀ ℓ, |surplus s.b s.e ℓ| ≤ ε) →
      Step M ε lam s { s with phase := Phase.done, ops := s.ops + opsPerStep n m k }
  /-- Steps 1–6: some `|Δ_ℓ| > ε`; choose the large-surplus set `S` and record `Δbar := Δ`. -/
  | start (s : AlgState n m k) (S : Finset (Fin k)) :
      s.phase = Phase.check → (∃ ℓ, ε < |surplus s.b s.e ℓ|) →
      IsLargeSurplusSet k (surplus s.b s.e) S →
      Step M ε lam s { s with S := S, Δbar := surplus s.b s.e, phase := Phase.spend,
                              ops := s.ops + opsPerStep n m k }
  /-- A spending move. -/
  | spend (s : AlgState n m k) (i : Fin n) (ℓ ℓ' : Fin k) :
      s.phase = Phase.spend → SpendMoveAvail M s i ℓ ℓ' → Step M ε lam s (spendMove lam s i ℓ ℓ')
  /-- No spending move applies: go to the earning loop. -/
  | spendEnd (s : AlgState n m k) :
      s.phase = Phase.spend → (¬ ∃ i ℓ ℓ', SpendMoveAvail M s i ℓ ℓ') →
      Step M ε lam s { s with phase := Phase.earn, ops := s.ops + opsPerStep n m k }
  /-- An earning move. -/
  | earn (s : AlgState n m k) (j : Fin m) (ℓ ℓ' : Fin k) :
      s.phase = Phase.earn → EarnMoveAvail M s j ℓ ℓ' → Step M ε lam s (earnMove lam s j ℓ ℓ')
  /-- No earning move applies: go to the price update. -/
  | earnEnd (s : AlgState n m k) :
      s.phase = Phase.earn → (¬ ∃ j ℓ ℓ', EarnMoveAvail M s j ℓ ℓ') →
      Step M ε lam s { s with phase := Phase.price, ops := s.ops + opsPerStep n m k }
  /-- Price update: scale the prices of `S` by the least `a > 1` at which a new MBB/MPB edge
  appears, then return to the spending loop. -/
  | price (s : AlgState n m k) (a : ℝ) :
      s.phase = Phase.price → 1 < a → NewEdge M s.p (scaleOn s.S a s.p) →
      (∀ a', 1 < a' → a' < a → ¬ NewEdge M s.p (scaleOn s.S a' s.p)) →
      Step M ε lam s { s with p := scaleOn s.S a s.p, phase := Phase.spend,
                              ops := s.ops + opsPerStep n m k }

/-- `s` is reached by some run of Algorithm 1 (threshold `ε`, parameter `lam`) on `M`. -/
def Reachable {n m k : ℕ} (M : LinearMarket n m k) (ε lam : ℝ) (s : AlgState n m k) : Prop :=
  Relation.ReflTransGen (Step M ε lam) (AlgState.init M) s

/-- The potential `Σ_ℓ Δ_ℓ²` of a state; at the `t`-th Step-1 test (`phase = check`,
`iter = t`) this is `ϕ_t = Σ_ℓ (Δbar^t_ℓ)²` (p. 13), since Step 6 records `Δbar := Δ`. -/
def potential {n m k : ℕ} (s : AlgState n m k) : ℝ :=
  ∑ ℓ, (surplus s.b s.e ℓ) ^ 2

/-- The parameter `λ = 1 − 0.09 k⁻⁴` of Lemma 4 and Theorems 2–3. -/
noncomputable def lamStar (k : ℕ) : ℝ := 1 - 0.09 / (k : ℝ) ^ 4

/-- The iteration bound `100 k⁷ (log ϕ_1 + 4 log k)` of Theorem 2 (natural logarithm). -/
noncomputable def iterBound {n m k : ℕ} (M : LinearMarket n m k) : ℝ :=
  100 * (k : ℝ) ^ 7 * (Real.log (potential (AlgState.init M)) + 4 * Real.log k)

/-- The market with every budget and earning requirement set to `1` (proof of Theorem 3). -/
def LinearMarket.unitEndowments {n m k : ℕ} (M : LinearMarket n m k) : LinearMarket n m k where
  v := M.v
  c := M.c
  B _ := 1
  E _ := 1

end LaborFisherCE


