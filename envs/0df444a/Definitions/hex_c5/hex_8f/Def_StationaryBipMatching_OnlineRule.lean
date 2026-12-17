-- Prove2me | Definitions.hex_c5.hex_8f.Def_StationaryBipMatching_OnlineRule
-- name    : StationaryBipMatching_OnlineRule
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:02.247891+00:00
-- url     : https://prove2.me/theorems/c58ff204-4da1-585a-aa46-e238d0216a2f
-- title:
--   Online matching rules, their policies, queue lengths and polynomial-time algorithms
-- statement:
--   An online rule receives, at the arrival of an online node, its type, the available (present and unmatched) offline nodes as (identity, type) pairs in arrival order, and uniform numbers on $[0,1]$; it names the node to match or none. The first uniforms are one persistent coin per listed offline node (the same coin at every decision that lists the node, so a rule can label each offline node at random on its arrival, as Step 2 of Instance Transformation does, p. 12), the rest are fresh coins of the current arrival. Its policy runs the rule chronologically on the published seed space, matching at the online node's arrival time; all uniforms are the policy's private coins. $Q_i(t)$ is the number of type-$i$ offline nodes present and unmatched at time $t$.
--
--   An algorithm is a real-RAM program computing each decision from the instance data ($\lambda,\mu,\gamma,r$), optional real parameters, the arriving type, the types of the available nodes and the uniforms (per-node coins, then fresh coins). It is polynomial-time if there are $C,d$ with every decision halting within $C(m+k+\#\text{available}+1)^d$ steps, for every oracle, instance and parameter list. LP solutions are read from and written to memory in a fixed layout.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, pp. 2–3, 5–6 (online decisions, Q(t)); polynomial time: Theorem 1.1 p. 3, Claim 2.2 p. 5, Proposition 3.7 p. 12, Theorem 4.1 p. 25

import Definitions.hex_13.hex_cf.Def_StationaryBipMatching_LP
import Definitions.hex_e7.hex_d9.Def_StationaryBipMatching_RealRAM

/-!
# Online matching rules, the policies they induce, queue lengths, polynomial-time algorithms

AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, pp. 2–3 (online decisions: an
arriving online node is matched immediately and irrevocably to a present, unmatched offline node,
or left unmatched), p. 6 (`Q(t)`, the queue lengths of available offline nodes), and the
"polynomial-time algorithm" of Theorem 1.1 (p. 3), Claim 2.2 (p. 5), Proposition 3.7 (p. 12) and
Theorem 4.1 (p. 25), in the real-RAM model of `Def_StationaryBipMatching_RealRAM`.

A *rule* sees, at the arrival of an online node, its type, the list of available (present and
unmatched) offline nodes as (identity, type) pairs in arrival order, and a stream of uniform random
numbers in `[0,1]`; it names the offline node to match or none. Its policy runs it chronologically
on the published seed space. The first `|L|` uniforms are the *per-node coins* of the listed
offline nodes, in list order: node `l` always shows the same coin `exp(−ω(l, 3))`, so a rule can
attach a persistent random label to each offline node at its arrival (Instance Transformation,
Step 2, p. 12: a fair coin flipped "upon the arrival of any offline type", which the paper uses
algorithmically, p. 13). The remaining uniforms `exp(−ω(q, l+3))` are fresh coins of the current
online arrival `q`. All are private coins (the seeds are i.i.d. `Exp(1)`), which the published
observation filtration already reveals; an offline arrival's coin block is otherwise unused.
-/

open MeasureTheory
open scoped ENNReal Classical

namespace StationaryBipMatching

open DynStochMatching.Reward

variable {m k : ℕ}

namespace Market

variable (M : Market m k)

/-- The offline type of the `q`-th arrival, if it is offline. -/
noncomputable def offlineTypeOf (ω : RandomSeeds) (q : ℕ) : Option (Fin m) :=
  match arrivalType M.toInstance.toMarkedPoissonData ω q with
  | some a => if h : a.val < m then some ⟨a.val, h⟩ else none
  | none => none

/-- The online type of the `q`-th arrival, if it is online. -/
noncomputable def onlineTypeOf (ω : RandomSeeds) (q : ℕ) : Option (Fin k) :=
  match arrivalType M.toInstance.toMarkedPoissonData ω q with
  | some a => if h : m ≤ a.val then some ⟨a.val - m, by have := a.isLt; omega⟩ else none
  | none => none

end Market

/-- An online matching rule (see the module docstring): arriving online type, available nodes
`L` (identity, type) in arrival order, uniforms (the per-node coins of `L` first, then fresh
coins). -/
abbrev Rule (m k : ℕ) := Fin k → List (ℕ × Fin m) → (ℕ → ℝ) → Option ℕ

/-- The matches made by rule `R` among the first `q` arrivals, as pairs
(offline identity, online identity). -/
noncomputable def ruleHistory (M : Market m k) (R : Rule m k) (ω : RandomSeeds) :
    ℕ → Finset (ℕ × ℕ)
  | 0 => ∅
  | q + 1 =>
    let old := ruleHistory M R ω q
    let used := old.image Prod.fst ∪ old.image Prod.snd
    match M.onlineTypeOf ω q with
    | none => old
    | some j =>
      let avail : List (ℕ × Fin m) := (List.range q).filterMap fun l =>
        match M.offlineTypeOf ω l with
        | some i =>
          if l ∉ used ∧
              present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω q) l then
            some (l, i) else none
        | none => none
      let coins : ℕ → ℝ := fun r =>
        if h : r < avail.length then Real.exp (-ω ((avail[r]'h).1, 3))
        else Real.exp (-ω (q, r - avail.length + 3))
      match R j avail coins with
      | some l => if l ∈ avail.map Prod.fst then insert (l, q) old else old
      | none => old

/-- The matching policy of rule `R`: each match happens at the online node's arrival time. -/
noncomputable def rulePolicy (M : Market m k) (R : Rule m k) : MatchingPolicy :=
  fun e ω => if e ∈ ruleHistory M R ω (e.2 + 1) then
    ENNReal.ofReal (arrivalTime M.toInstance.toMarkedPoissonData ω e.2) else ⊤

/-- `Q_i(t)` (p. 6): the number of offline nodes of type `i` that are present and not yet
matched at time `t` under policy `π`. (`Set.ncard` is `0` on an infinite set; that happens only
on the null set of paths with infinitely many arrivals before `t`.) -/
noncomputable def queueLength (M : Market m k) (π : MatchingPolicy) (t : ℝ) (ω : RandomSeeds) :
    Fin m → ℕ :=
  fun i => Set.ncard {l : ℕ | M.offlineTypeOf ω l = some i ∧ present M.toInstance ω t l ∧
    unmatchedAt π ω l t}

/-- The instance data as reals: `λ`, `μ`, `γ`, then `r` row by row. -/
noncomputable def marketReals (M : Market m k) : List ℝ :=
  (List.finRange m).map M.offRate ++ (List.finRange m).map M.patience ++
    (List.finRange k).map M.onRate ++
    (List.finRange m).flatMap (fun i => (List.finRange k).map (M.reward i))

/-- Input of one online decision: natural registers `m, k, j, |L|` and the types in `L`; real
memory holds the instance data, then the parameters, then the uniforms (the per-node coins of the
listed nodes first, then the fresh coins of the arrival). -/
noncomputable def decisionInput (M : Market m k) (params : List ℝ) (j : Fin k)
    (L : List (ℕ × Fin m)) (u : ℕ → ℝ) : RAMState :=
  initState ([m, k, j.val, L.length] ++ L.map (fun p => p.2.val))
    (fun r => if h : r < (marketReals M ++ params).length then (marketReals M ++ params)[r]
      else u (r - (marketReals M ++ params).length))

/-- The rule computed by program `P` (with oracle `O` and parameters `params`): output register
`nat[0] = 0` means "no match", `nat[0] = p + 1` means "match the `p`-th listed node". The run with
the least sufficient fuel is used (larger fuel gives the same output). -/
noncomputable def programRule (O : ConvexOracle) (P : Program) (params : List ℝ)
    (M : Market m k) : Rule m k :=
  fun j L u =>
    if h : ∃ f, (run O P f f (decisionInput M params j L u)).isSome then
      match run O P (Nat.find h) (Nat.find h) (decisionInput M params j L u) with
      | some (t, _) => if t.nat 0 = 0 then none else (L[t.nat 0 - 1]?).map Prod.fst
      | none => none
    else none

/-- The policy of program `P` on market `M`. -/
noncomputable def programPolicy (O : ConvexOracle) (P : Program) (params : List ℝ)
    (M : Market m k) : MatchingPolicy :=
  rulePolicy M (programRule O P params M)

/-- A polynomial-time online matching algorithm taking `nParams m k` real parameters: there are
`C, d` such that for every oracle, every market, every parameter list of that length, every
online arrival and every list of available nodes and uniforms in `[0,1]`, the decision halts
within `C·(m + k + |L| + 1)^d` main steps, each separation run also within that budget. -/
def IsPolyTimeMatching (P : Program) (nParams : ℕ → ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k) (params : List ℝ),
    params.length = nParams m k →
    ∀ (j : Fin k) (L : List (ℕ × Fin m)) (u : ℕ → ℝ), (∀ l, 0 ≤ u l ∧ u l ≤ 1) →
      ∃ t n, run O P (C * (m + k + L.length + 1) ^ d) (C * (m + k + L.length + 1) ^ d)
        (decisionInput M params j L u) = some (t, n)

/-- An LP solution as a parameter list: `x_{i,j}` row by row, then `x_{i,a}`. -/
noncomputable def lpReals (x : LPSol m k) : List ℝ :=
  (List.finRange m).flatMap (fun i => (List.finRange k).map (x.edge i)) ++
    (List.finRange m).map x.abandon

/-- Input of an LP-solving program: natural registers `m, k`, the instance data in real memory. -/
noncomputable def lpInput (M : Market m k) : RAMState :=
  initState [m, k] (fun r => (marketReals M)[r]?.getD 0)

/-- Read an LP solution from real memory: `x_{i,j}` at `i·k + j`, `x_{i,a}` at `m·k + i`. -/
def decodeLP (m k : ℕ) (s : RAMState) : LPSol m k where
  edge i j := s.real (i.val * k + j.val)
  abandon i := s.real (m * k + i.val)

end StationaryBipMatching


