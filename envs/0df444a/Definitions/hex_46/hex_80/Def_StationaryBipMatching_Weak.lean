-- Prove2me | Definitions.hex_46.hex_80.Def_StationaryBipMatching_Weak
-- name    : StationaryBipMatching_Weak
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:30:03.55922+00:00
-- url     : https://prove2.me/theorems/46806f02-b486-516a-9f7e-bc9f7d02f49b
-- title:
--   Modified instance, Balanced Greedy and the weakly correlated Markov chains
-- statement:
--   The instance after Instance Transformation and the binary-queue splitting (Section 3.2): an instance with LP solution $x$ feasible for (TLPon), offline types split into TOP and BOT twins with equal $\lambda,\mu,r,x$ (Step 2), $\varepsilon\in(0,0.1)$, $\varepsilon'>0$, and Properties (i) vertex-weighted edges ($r_{i,j}\in[r_j,(1+\varepsilon)r_j]$ on edges), (ii) $p_{i,j}\ge1-\varepsilon'$ on edges, (iii) $\sum_i x_{i,j}/\gamma_j\ge1-\varepsilon'$, (v) binary queues with $\lambda_i/\mu_i\le\varepsilon^2$ (property (iv) and (7)–(10) follow). $N_i$, $N_j$, $N^\uparrow_j$, $N^\downarrow_j$ are the neighbourhoods in the support of $x$ and $\Gamma_i=\sum_{k\in N_i}\gamma_k$.
--
--   Algorithm 2 (Balanced Greedy) matches an arriving $j$ to an available TOP neighbour if any, else to an available BOT neighbour, choosing by a tie-breaking rule; its queue chain under binary queues is a pure-jump chain. The weakly correlated chains $Q^{\rm weak}$ (Definition 3.9): TOP queues die at rate $Q_i(\mu_i+\Gamma_i)$; BOT queues abandon at rate $Q_i\mu_i$ and are depleted at rate $\sum_{k\in N_i}TE_k\gamma_k$ while non-empty, $TE_k=1[\text{all TOP neighbours of }k\text{ empty}]$. With presence indicators: a type-$i$ arrival replaces any waiting node ($Q_i:=1$, $A_i:=1$), the latest node leaves at rate $\mu_i$, and $t_i$ is the time since the latest type-$i$ arrival, $\theta_{i,k}=\int_{t-t_i}^tTE_k(s)\,ds$. Steady state is $t\to\infty$ from the empty state.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Instance Transformation and Algorithm 2, pp. 12–13; Properties (i)–(v), p. 14; Appendix D.3.1, pp. 35–36; Definition 3.9, p. 15; A_i, t_i, θ_{i,k}, pp. 16–17

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

/-!
# The transformed instance, Balanced Greedy and the weakly correlated Markov chains

AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1: Instance Transformation and
Algorithm 2 (Balanced Greedy), pp. 12–13; Properties (i)–(v) of the modified instance, p. 14
(binary queues: Appendix D.3.1, pp. 35–36); Definition 3.9 (weakly correlated Markov chains),
p. 15; presence indicators `A_i`, times since arrival `t_i` and `θ_{i,k}`, pp. 16–17.

Conventions (see the Formalization Notes of the theorems):
* `WeakSetting` is the instance *after* Instance Transformation and the binary-queue splitting,
  in the paper's renamed notation: offline types `Fin m`, each `TOP` or `BOT` (`top i`), with a
  twin of the other copy (`twin`, Step 2's fair-coin split with the LP solution split in half),
  and the LP solution `x` of the modified instance.
* Binary queues (Property (v), Appendix D.3.1: "if there is some offline vertex in the queue that
  is not matched yet, the queue cannot grow bigger"): a queue holds at most one waiting node. For
  the presence indicator and the time since arrival (pp. 16–17, proof of Lemma 3.13 p. 37–38), a
  new type-`i` arrival *replaces* the waiting node, so the queue is non-empty exactly when the
  latest type-`i` arrival is still present and has not been matched or depleted.
* Steady state (`t_∞`) is reached as `t → ∞` from the empty state at time `0`.
-/

open MeasureTheory Filter
open scoped ENNReal Classical

namespace StationaryBipMatching

open DynStochMatching.Reward

variable {m k : ℕ}

/-- The modified instance of Section 3.2 (p. 14), with fixed `ε ∈ (0, 0.1)` and `ε' > 0`. -/
structure WeakSetting (m k : ℕ) where
  M : Market m k
  /-- The (TLPon) solution after Instance Transformation (split in half by Step 2). -/
  x : LPSol m k
  /-- `true` for `TOP` copies `(i,1)`, `false` for `BOT` copies `(i,2)`. -/
  top : Fin m → Bool
  /-- The other copy of the same original offline type (Step 2). -/
  twin : Fin m → Fin m
  ε : ℝ
  ε' : ℝ
  ε_pos : 0 < ε
  ε_lt : ε < 1 / 10
  ε'_pos : 0 < ε'
  /-- The modified LP solution is feasible for (TLPon) of the modified instance (p. 13). -/
  feasible : M.onFeasible x
  twin_twin : ∀ i, twin (twin i) = i
  twin_top : ∀ i, top (twin i) = !top i
  twin_offRate : ∀ i, M.offRate (twin i) = M.offRate i
  twin_patience : ∀ i, M.patience (twin i) = M.patience i
  twin_reward : ∀ i j, M.reward (twin i) j = M.reward i j
  twin_edge : ∀ i j, x.edge (twin i) j = x.edge i j
  twin_abandon : ∀ i, x.abandon (twin i) = x.abandon i
  /-- Property (i): vertex-weighted edges. -/
  vertexWeighted : ∀ j, ∃ rj : ℝ, 0 ≤ rj ∧
    ∀ i, 0 < x.edge i j → rj ≤ M.reward i j ∧ M.reward i j ≤ (1 + ε) * rj
  /-- Property (ii): high proposal probability on every edge (`p_{i,j} ≤ 1` follows from (3)). -/
  highProposal : ∀ i j, 0 < x.edge i j → 1 - ε' ≤ M.pOn x i j
  /-- Property (iii): saturation of online types (`≤ 1` follows from (2)). -/
  saturated : ∀ j, 1 - ε' ≤ ∑ i, x.edge i j / M.onRate j
  /-- Property (v): binary queues, with `λ_i/μ_i ≤ ε²`. -/
  binary : ∀ i, M.offRate i / M.patience i ≤ ε ^ 2

namespace WeakSetting

variable (S : WeakSetting m k)

/-- `N_i = {j : x_{i,j} > 0}`. -/
noncomputable def nbrOn (i : Fin m) : Finset (Fin k) := Finset.univ.filter fun j => 0 < S.x.edge i j

/-- `N_j = {i : x_{i,j} > 0}`. -/
noncomputable def nbrOff (j : Fin k) : Finset (Fin m) := Finset.univ.filter fun i => 0 < S.x.edge i j

/-- `N↑_j`, the `TOP` neighbours of `j`. -/
noncomputable def topNbr (j : Fin k) : Finset (Fin m) := (S.nbrOff j).filter fun i => S.top i = true

/-- `N↓_j`, the `BOT` neighbours of `j`. -/
noncomputable def botNbr (j : Fin k) : Finset (Fin m) := (S.nbrOff j).filter fun i => S.top i = false

/-- `Γ_i = Σ_{k∈N_i} γ_k`. -/
noncomputable def bigGamma (i : Fin m) : ℝ := ∑ j ∈ S.nbrOn i, S.M.onRate j

/-- `TE_j = 1 − 1[Σ_{i∈N↑_j} Q_i > 0]` in queue state `q`. -/
noncomputable def te (q : Fin m → ℕ) (j : Fin k) : ℝ :=
  if ∑ i ∈ S.topNbr j, q i = 0 then 1 else 0

/-- Tie-breaking rules for Algorithm 2's "arbitrarily": a choice of a member of every nonempty
candidate set, possibly depending on the arriving type and the state. -/
def IsTieRule (tie : Fin k → (Fin m → ℕ) → Finset (Fin m) → Fin m) : Prop :=
  ∀ j q T, T.Nonempty → tie j q T ∈ T

/-- Algorithm 2 (Balanced Greedy, p. 13), lines 4–7, in queue state `q`: an available `TOP`
neighbour if there is one, else an available `BOT` neighbour, else none. -/
noncomputable def alg2Choice (tie : Fin k → (Fin m → ℕ) → Finset (Fin m) → Fin m) (j : Fin k)
    (q : Fin m → ℕ) : Option (Fin m) :=
  if (S.topNbr j).filter (fun i => 0 < q i) |>.Nonempty then
    some (tie j q ((S.topNbr j).filter fun i => 0 < q i))
  else if (S.botNbr j).filter (fun i => 0 < q i) |>.Nonempty then
    some (tie j q ((S.botNbr j).filter fun i => 0 < q i))
  else none

/-- The queue chain `Q(t)` of Algorithm 2 on the modified instance with binary queues
(Claim 3.10, p. 15): channel `(i,0)` an arrival of `i` (blocked while a node waits), `(i,1)` an
abandonment, and channel `m·2 + j` an arrival of online type `j`, matched by `alg2Choice`.
Started empty. -/
noncomputable def alg2System (tie : Fin k → (Fin m → ℕ) → Finset (Fin m) → Fin m) :
    JumpSystem (Fin m → ℕ) (m * 2 + k) where
  initial := fun _ => 0
  rate q c :=
    if h : c.val < m * 2 then
      (if (finProdFinEquiv.symm ⟨c.val, h⟩).2 = 0 then
        (if q (finProdFinEquiv.symm ⟨c.val, h⟩).1 = 0 then
          S.M.offRate (finProdFinEquiv.symm ⟨c.val, h⟩).1 else 0)
       else (q (finProdFinEquiv.symm ⟨c.val, h⟩).1 : ℝ) *
          S.M.patience (finProdFinEquiv.symm ⟨c.val, h⟩).1)
    else S.M.onRate ⟨c.val - m * 2, by have := c.isLt; omega⟩
  next q c :=
    if h : c.val < m * 2 then
      (if (finProdFinEquiv.symm ⟨c.val, h⟩).2 = 0 then
        Function.update q (finProdFinEquiv.symm ⟨c.val, h⟩).1 1
       else Function.update q (finProdFinEquiv.symm ⟨c.val, h⟩).1
          (q (finProdFinEquiv.symm ⟨c.val, h⟩).1 - 1))
    else match S.alg2Choice tie ⟨c.val - m * 2, by have := c.isLt; omega⟩ q with
      | some i => Function.update q i (q i - 1)
      | none => q

/-- The death rate of queue `i` in the weakly correlated chains (Definition 3.9, p. 15):
`Q_i(μ_i + Γ_i)` for `TOP`; for `BOT`, abandonment `Q_i μ_i` plus depletion
`Σ_{k∈N_i} TE_k γ_k` while non-empty. -/
noncomputable def weakDeath (q : Fin m → ℕ) (i : Fin m) : ℝ :=
  if S.top i = true then (q i : ℝ) * (S.M.patience i + S.bigGamma i)
  else (q i : ℝ) * S.M.patience i +
    (if 0 < q i then ∑ j ∈ S.nbrOn i, S.te q j * S.M.onRate j else 0)

/-- The weakly correlated Markov chains `Q^weak` (Definition 3.9, p. 15) with binary queues:
channel `(i,0)` an arrival (blocked while a node waits), `(i,1)` a departure at `weakDeath`.
Started empty. -/
noncomputable def weakSystem : JumpSystem (Fin m → ℕ) (m * 2) where
  initial := fun _ => 0
  rate q c :=
    if (finProdFinEquiv.symm c).2 = 0 then
      (if q (finProdFinEquiv.symm c).1 = 0 then S.M.offRate (finProdFinEquiv.symm c).1 else 0)
    else S.weakDeath q (finProdFinEquiv.symm c).1
  next q c :=
    if (finProdFinEquiv.symm c).2 = 0 then Function.update q (finProdFinEquiv.symm c).1 1
    else Function.update q (finProdFinEquiv.symm c).1 (q (finProdFinEquiv.symm c).1 - 1)

/-- State of the weakly correlated chains together with the presence indicators and arrival
counters: `(Q, A, N)`. -/
abbrev AugState (m : ℕ) := (Fin m → ℕ) × (Fin m → ℕ) × (Fin m → ℕ)

/-- `Q^weak` with presence indicators (p. 16): channel `(i,0)` is a type-`i` arrival (rate
`λ_i`; the new node replaces any waiting one: `Q_i := 1`, `A_i := 1`, counter `+1`);
channel `(i,1)` is the departure of the latest node (`TOP`: rate `Q_i(μ_i + Γ_i)`; `BOT`: rate
`A_i μ_i`; `Q_i := 0`, `A_i := 0`); channel `(i,2)` is the depletion of a non-empty `BOT` queue at
rate `Σ_{k∈N_i} TE_k γ_k` (`Q_i := 0`). Its `Q`-coordinate has the law of `weakSystem`. -/
noncomputable def weakAugSystem : JumpSystem (AugState m) (m * 3) where
  initial := (fun _ => 0, fun _ => 0, fun _ => 0)
  rate s c :=
    let i := (finProdFinEquiv.symm c).1
    let ch := (finProdFinEquiv.symm c).2
    if ch = 0 then S.M.offRate i
    else if ch = 1 then
      (if S.top i = true then (s.1 i : ℝ) * (S.M.patience i + S.bigGamma i)
       else (s.2.1 i : ℝ) * S.M.patience i)
    else
      (if S.top i = false ∧ 0 < s.1 i then ∑ j ∈ S.nbrOn i, S.te s.1 j * S.M.onRate j else 0)
  next s c :=
    let i := (finProdFinEquiv.symm c).1
    let ch := (finProdFinEquiv.symm c).2
    if ch = 0 then (Function.update s.1 i 1, Function.update s.2.1 i 1,
      Function.update s.2.2 i (s.2.2 i + 1))
    else if ch = 1 then (Function.update s.1 i 0, Function.update s.2.1 i 0, s.2.2)
    else (Function.update s.1 i 0, s.2.1, s.2.2)

/-- The augmented state at time `t`. -/
noncomputable def augAt (ω : RandomSeeds) (t : ℝ) : AugState m := jumpAt S.weakAugSystem ω t

/-- `Q^weak_i(t)`. -/
noncomputable def qWeak (t : ℝ) (ω : RandomSeeds) : Fin m → ℕ := (S.augAt ω t).1

/-- The event `A_i(t) = 1`: a type-`i` node (the latest arrival) is present at time `t`. -/
def presentAt (t : ℝ) (ω : RandomSeeds) (i : Fin m) : Prop := (S.augAt ω t).2.1 i = 1

/-- The time of the latest type-`i` arrival in `[0, t]` (`0` if there is none yet). -/
noncomputable def lastArrival (t : ℝ) (ω : RandomSeeds) (i : Fin m) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ s ≤ t ∧ ∃ n : ℕ,
    jumpEpoch S.weakAugSystem ω (n + 1) = ENNReal.ofReal s ∧
    (jumpState S.weakAugSystem ω (n + 1)).2.2 i ≠ (jumpState S.weakAugSystem ω n).2.2 i}

/-- `t_i`: the time elapsed since the latest type-`i` arrival, looking back from `t`. -/
noncomputable def sinceArrival (t : ℝ) (ω : RandomSeeds) (i : Fin m) : ℝ :=
  t - S.lastArrival t ω i

/-- `θ_{i,k} = ∫_{t − t_i}^{t} TE_k(s) ds`. -/
noncomputable def theta (t : ℝ) (ω : RandomSeeds) (i : Fin m) (j : Fin k) : ℝ :=
  ∫ s in (t - S.sinceArrival t ω i)..t, S.te (S.qWeak s ω) j

end WeakSetting

end StationaryBipMatching


