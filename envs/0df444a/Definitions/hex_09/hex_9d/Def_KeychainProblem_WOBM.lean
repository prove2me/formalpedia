-- Prove2me | Definitions.hex_09.hex_9d.Def_KeychainProblem_WOBM
-- name    : KeychainProblem_WOBM
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:44:21.019453+00:00
-- url     : https://prove2.me/theorems/099df7c9-da4f-568d-abc5-bddb1c21e36c
-- title:
--   Stochastic weighted online bipartite (b-)matching against the Bayes optimal online policy
-- statement:
--   There are $n$ offline nodes with capacities $b_i$ and $m$ online nodes arriving in order. The prior $p$ over finitely many weight matrices in $\mathbb Q_{\ge0}^{n\times m}$ is listed with positive rational probabilities summing to $1$. On arrival of online node $j$ its column of weights is revealed, and the matcher irrevocably matches it to an offline node with remaining capacity, or to nothing.
--
--   1. A (randomized, history-dependent) online policy is valid if it respects capacities. `wobmReward` is its expected weight and `wobmOPT` the supremum over valid policies (the Philosopher's benchmark).
--   2. An information-set policy (Appendix G.2) maps prefixes of revealed columns to an offline node or none. It is executed by choosing the node while it has capacity (Protocol 3), and algorithms output finite tables of such pairs.
--   3. Approximation notions: deterministic polynomial-time $(\alpha,\epsilon)$-approximation on a class of instances, and randomized polynomial-time $\alpha$-approximation in expectation over fair coins. Unit capacities give edge-weighted online bipartite matching.
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Section 3.3.1 (p. 15), Appendix G.1–G.2 and Protocol 3 (pp. 45–46)

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity

namespace KeychainProblem

/-!
# Stochastic weighted online bipartite (one-sided b-)matching against the Bayes optimal policy

Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, *The Keychain Problem*, arXiv:2509.06187v2,
Section 3.3.1 (p. 15), Appendix G.1–G.2 and Protocol 3 (pp. 45–46).

There are `n` offline nodes with capacities `b_i` and `m` online nodes arriving in the order
`1, …, m`. A prior `p` over finitely many weight matrices `w ∈ R≥0^{n×m}` is given by its
support. On arrival of online node `j` the weights `w_{1,j}, …, w_{n,j}` are revealed and the
matcher irrevocably matches `j` to an offline node `i` with remaining capacity, or to nothing,
collecting `w_{i,j}`. The benchmark (the "Philosopher Inequality") is the Bayes optimal online
policy. Edge-weighted online bipartite matching (Section 3.3.1) is the case `b ≡ 1`.

**Formalization Note.**
* Offline nodes `Fin n`, online nodes `Fin m`; an instance (`WOBMInst`) lists the support of `p`
  as (weight matrix, probability) pairs with rational entries: probabilities positive and summing
  to `1`, weights nonnegative (`Valid`). Capacities are written in unary.
* A (possibly randomized, history-dependent) online policy maps the history (revealed columns
  and past choices) and the current column to a distribution over `Option (Fin n)` (`none`:
  match nothing); it is valid if it only chooses offline nodes with remaining capacity.
  `wobmReward` is its expected weight, `wobmOPT` the supremum over valid policies (nonempty:
  never match; bounded by the largest total weight).
* Information sets (Appendix G.2) are the prefixes `w_{:,1:j}` of revealed columns; an
  information-set policy `σ` is executed (`wobmExec`) by choosing `σ(o_j)` when it has
  remaining capacity and nothing otherwise (Protocol 3). An algorithm outputs a finite table
  (`wobmTablePolicy`, `⊥` off the table).
* `WOBMApproxAlgOn P α ϵ A`: deterministic polynomial-time `(α, ϵ)`-approximation on the
  instances satisfying `P`. `WOBMRandApproxAlgOn P α A k`: randomized (fair coins,
  `|x|^k + k` of them) polynomial-time algorithm whose expected reward (over its coins) is at
  least `α · OPT` on the instances satisfying `P`.
-/

/-- An explicitly given WOBM instance. -/
structure WOBMInst where
  n : ℕ
  m : ℕ
  cap : Fin n → ℕ
  S : List ((Fin n → Fin m → ℚ) × ℚ)

namespace WOBMInst

/-- Validity: positive probabilities summing to `1`, nonnegative weights. -/
def Valid (I : WOBMInst) : Prop :=
  (∀ e ∈ I.S, 0 < e.2) ∧ (I.S.map Prod.snd).sum = 1 ∧ ∀ e ∈ I.S, ∀ i j, 0 ≤ e.1 i j

/-- Edge-weighted online bipartite matching: every capacity is `1`. -/
def UnitCap (I : WOBMInst) : Prop :=
  ∀ i, I.cap i = 1

/-- The columns `w_{:,1}, …, w_{:,m}` of a weight matrix, in arrival order. -/
def columns (I : WOBMInst) (w : Fin I.n → Fin I.m → ℚ) : List (Fin I.n → ℚ) :=
  List.ofFn (fun j => fun i => w i j)

/-- Code of the instance. -/
def code (I : WOBMInst) : Code :=
  .list [unary I.n, unary I.m, .list (List.ofFn (fun i => unary (I.cap i))),
    .list (I.S.map (fun e => .list [ratMatCode e.1, .rat e.2]))]

end WOBMInst

/-- A WOBM history: revealed columns and the choices made. -/
abbrev WHist (n : ℕ) : Type := List ((Fin n → ℚ) × Option (Fin n))

/-- A (possibly randomized, history-dependent) online matching policy. -/
abbrev WPolicy (n : ℕ) : Type := WHist n → (Fin n → ℚ) → PMF (Option (Fin n))

/-- Number of online nodes matched to `i` in the history. -/
def usedCap {n : ℕ} (h : WHist n) (i : Fin n) : ℕ :=
  (h.filter (fun e => e.2 = some i)).length

/-- A policy is valid if it only chooses offline nodes with remaining capacity. -/
def WPolicy.Valid {n : ℕ} (cap : Fin n → ℕ) (π : WPolicy n) : Prop :=
  ∀ (h : WHist n) (col : Fin n → ℚ) (i : Fin n), π h col (some i) ≠ 0 → usedCap h i < cap i

/-- Weight collected by a choice on the column `col`. -/
def gain {n : ℕ} (col : Fin n → ℚ) : Option (Fin n) → ℝ
  | none => 0
  | some i => (col i : ℝ)

/-- Expected weight collected by `π` on the remaining columns `cs` from history `h`. -/
noncomputable def wobmRun {n : ℕ} (π : WPolicy n) : List (Fin n → ℚ) → WHist n → ℝ
  | [], _ => 0
  | col :: cs, h =>
      ∑ a : Option (Fin n), (π h col a).toReal * (gain col a + wobmRun π cs (h ++ [(col, a)]))

/-- Expected reward `E_{w ∼ p, π}[Σ_j w_{π_j, j}]` of an online policy. -/
noncomputable def wobmReward (I : WOBMInst) (π : WPolicy I.n) : ℝ :=
  (I.S.map (fun e => (e.2 : ℝ) * wobmRun π (I.columns e.1) [])).sum

/-- The Bayes optimal online reward (the Philosopher's benchmark). -/
noncomputable def wobmOPT (I : WOBMInst) : ℝ :=
  sSup {r : ℝ | ∃ π : WPolicy I.n, π.Valid I.cap ∧ wobmReward I π = r}

/-- Execution of an information-set policy `σ` (Protocol 3): choose `σ(o_j)` if it has
remaining capacity, otherwise nothing. -/
noncomputable def wobmExec {n : ℕ} (cap : Fin n → ℕ) (σ : List (Fin n → ℚ) → Option (Fin n)) :
    WPolicy n :=
  fun h col =>
    match σ (h.map (fun e => e.1) ++ [col]) with
    | some i => if usedCap h i < cap i then PMF.pure (some i) else PMF.pure none
    | none => PMF.pure none

/-- The information-set policy of a finite table (first entry; `none` off the table). -/
def wobmTablePolicy {n : ℕ} (L : List (List (Fin n → ℚ) × Option (Fin n)))
    (o : List (Fin n → ℚ)) : Option (Fin n) :=
  match L.find? (fun e => decide (e.1 = o)) with
  | some e => e.2
  | none => none

/-- Code of a WOBM policy table. -/
def wobmTableCode {n : ℕ} (L : List (List (Fin n → ℚ) × Option (Fin n))) : Code :=
  .list (L.map (fun e => .list [.list (e.1.map ratVecCode), optCode e.2]))

/-- Deterministic polynomial-time `(α, ϵ)`-approximation for WOBM on the instances with `P`. -/
def WOBMApproxAlgOn (P : WOBMInst → Prop) (α ϵ : ℝ) (A : List Bool → List Bool) : Prop :=
  PolyTime A ∧ ∀ I : WOBMInst, I.Valid → P I →
    ∃ L : List (List (Fin I.n → ℚ) × Option (Fin I.n)),
      A I.code.enc = (wobmTableCode L).enc ∧
        α * wobmOPT I - ϵ ≤ wobmReward I (wobmExec I.cap (wobmTablePolicy L))

/-- Randomized polynomial-time `α`-approximation (in expectation over its fair coins) for WOBM on
the instances with `P`. -/
def WOBMRandApproxAlgOn (P : WOBMInst → Prop) (α : ℝ) (A : List Bool → List Bool) (k : ℕ) :
    Prop :=
  PolyTime A ∧ ∀ I : WOBMInst, I.Valid → P I →
    ∃ Λ : (Fin (coinLen k I.code.enc) → Bool) → List (List (Fin I.n → ℚ) × Option (Fin I.n)),
      (∀ r, randRun A I.code.enc r = (wobmTableCode (Λ r)).enc) ∧
        α * wobmOPT I ≤ coinAvg (coinLen k I.code.enc)
          (fun r => wobmReward I (wobmExec I.cap (wobmTablePolicy (Λ r))))

end KeychainProblem


