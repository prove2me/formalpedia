-- Prove2me | Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm
-- name    : FairCoreImputations_Algorithm
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:36:53.157793+00:00
-- url     : https://prove2.me/theorems/27d6407d-16ec-5cc3-9c1a-89e9f15ed893
-- title:
--   Algorithm 1 (leximin) and Algorithm 2 (leximax) as transition systems, epochs, W_t and the cost model
-- statement:
--   One transition system `Step d a stop` on states $(p,\Omega,T,\text{status},\text{root})$ models Algorithm 1 ($d=$ `up`, clock raised, $\min(C)$) and Algorithm 2 ($d=$ `down`, clock lowered, $\max(C)$, Definition 23).
--
--   * **Initialization (Step 1)**: any core imputation; $\Omega$ = minimum (maximum) essential profit; $T=T_0$; fundamental components of $H_0$ in Bin, unique imputation components in Frozen.
--   * **Definition 18/23**: $\min(C)$ ($\max(C)$) is the extreme profit of an essential vertex of a component $C$ of $(U\sqcup V,T)$; "min in left(C)" means attained in $\mathrm{left}(C)$ and not in $\mathrm{right}(C)$; "min on both sides" = fully repaired.
--   * **Repair (Definition 19)**: an Active component with its extreme on one side moves that side's essential profits with the clock and the other side's against it, at unit rate.
--   * **Events (Step 2)**: (a) a Bin component with $\min(C)=\Omega$ becomes Active (its own root); (b) a fully repaired Active $D$: Min-Sub1$(D)$ to Fully-Repaired, the rest of $D$ to Bin; (c) a legitimate tight edge (Definition 20: a tight subpar edge not in $T$ from the decreasing side of an Active $C$ to another component $C'$) is added to $T$ and, by the status of $C'$: Bin — merge and stay Active; Active — Min-Sub2 to Fully-Repaired; Frozen — Min-Sub3 to Frozen; Fully-Repaired — Min-Sub3 to Fully-Repaired; the rest to Bin. Each event is followed by the cleanup (d). Any enabled event may fire (Remark 1).
--   * **Min-Sub1/2/3 (Section 7.4)**: the smallest union of fundamental components inside the merged component that contains the root, the required components (the equal-min components on the opposite side; the components of the edge's endpoints and the other root; the Frozen/Fully-Repaired component) and is connected in $T$.
--   * **Clock**: an `advance` step moves $\Omega$ by exactly the gap $\delta>0$ to the next event (none strictly inside, one at the end), and only when no event is enabled (the Remark 2 cascade runs first) — the discrete implementation of the proof of Theorem 9.
--   * **Epochs (Definition 22)**: a step ends an epoch if it moves a vertex from Bin ∪ Active to Frozen ∪ Fully-Repaired; $W_t$ = vertices in Frozen ∪ Fully-Repaired.
--   * **Cost model**: `runCost a k` $=(2m+n_E)\,n^3 + k\,(m+n)$ — the classification of Section 7.1 as $2m+n_E$ calls to an $O(n^3)$ matching algorithm [Kuh55] plus $m+n$ operations per step; `bitSize` of a rational is the bit length of numerator plus denominator.
--
--   **Formalization Note** Step 2(d) is read as removing every subpar edge of $T$ with an endpoint in Bin (this keeps each Bin component a single fundamental component, as the pseudocode requires). Min-Sub1's "$C_i$ has min in right$(C_i)$" is read inclusively (a $C_i$ with min on both sides counts). Algorithm 2's printed Step 2(a) "$\min(C)=\Omega$" is read as $\max(C)=\Omega$ (Section 9 item 3). The edgeless game has no initial state (Step 1(e) is undefined there).
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Algorithm 1 (p. 20), Definitions 18-22 (pp. 17-25), Sections 7.3-7.4, Remarks 1-2 (pp. 22-25), proof of Theorem 9 (p. 30), Algorithm 2 and Definition 23 (pp. 30-32)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

/-!
# Algorithm 1 (leximin) and Algorithm 2 (leximax) as transition systems, and their cost model

Vazirani, *Fair Core Imputations for the Assignment Game*, arXiv:2402.11437v6:
Algorithm 1 (pseudocode p. 20, PDF 21), Definitions 18–21 (pp. 17–19, PDF 18–20), Section 7.3
and Remark 1 (p. 22, PDF 23), Section 7.4 (Min-Sub1/2/3, pp. 23–24, PDF 24–25), Step 2(d) and
Remark 2 (pp. 24–25, PDF 25–26), Definition 22 (epochs, p. 25, PDF 26), the discrete-event
implementation in the proof of Theorem 9 (p. 30, PDF 31), Algorithm 2 and Definition 23
(pp. 30–32, PDF 31–33).

**Formalization Note.**
* One transition system serves both algorithms, indexed by a direction `d`: `Dir.up` is
  Algorithm 1 (clock `Ω` raised, `min(C)` of Definition 18), `Dir.down` is Algorithm 2 (clock
  lowered, `max(C)` of Definition 23). `IsExtremeValue d a p C m` says `m` is `min(C)` (resp.
  `max(C)`), the extreme profit of an essential vertex of `C`; `ExtremeOn … σ` says a vertex of
  `left(C)` (`σ = left`) or `right(C)` (`σ = right`) attains it. "Min in left(C)" of Definition 18
  is the "otherwise" case, i.e. min in `left(C)` and not in `right(C)` (`ExtremeOnlyOn`);
  "min on both sides" is `IsFullyRepaired`.
* State: the payoff vector, the clock `Ω`, the edge set `T`, the status of each vertex (`Bin`,
  `Active`, `Frozen`, `Fully-Repaired`; the components are the connected components of
  `(U ⊕ V, T)` and the status is the status of the vertex's component) and `root`, the vertices of
  the root fundamental components `C₀` of the valid components in `Active` (Definition 21).
* Repair (Definition 19, Section 9 item 4): an `Active` component with extreme value only on one
  side moves that side's essential vertices with the clock (`+δ` for Algorithm 1, `−δ` for
  Algorithm 2) and the other side's essential vertices against it. The paper raises `Ω`
  continuously; as in the proof of Theorem 9 the run is discrete: an `advance` step moves the
  clock by exactly the gap `δ > 0` to the next event, i.e. no event is enabled strictly inside
  the gap and one is enabled at its end. It is allowed only when no event is enabled now, which
  implements Remark 2 (the cascade of events at one clock value runs before `Ω` moves).
* Events (Step 2): (a) a `Bin` component `C` with `min(C) = Ω` (`max(C) = Ω` for Algorithm 2;
  the pseudocode of Algorithm 2 prints `min(C)` in Step 2(a), a typo by Section 9 item 3) becomes
  `Active` and becomes its own root; (b) a fully repaired `Active` component `D`: `Min-Sub1(D)` to
  `Fully-Repaired`, the rest of `D` to `Bin`; (c) a legitimate tight edge (Definition 20): a
  tight subpar edge `(i, j) ∉ T` (subpar = not in `T₀`) with an endpoint `z` in an `Active`
  component `C` on the side of `C` whose profits decrease (Definition 20 for Algorithm 1; the
  analogous side for Algorithm 2, Section 9 item 5), the other endpoint `z'` in another component
  `C'`. Cases iii–vi follow the pseudocode by the status of `C'`. Any enabled event may fire, in
  any order (Remark 1), so a theorem about the algorithm quantifies over every run.
* `Min-Sub1/2/3` (Section 7.4): `minSubtree` is the smallest union of fundamental components
  inside `R` that contains the required vertices and is connected in `(U ⊕ V, T)`, defined as the
  intersection of all such unions; on the tree of Definition 21 it is the smallest subtree
  (Min-Sub1) or the union of the root-to-endpoint paths and `(i, j)` (Min-Sub2, Min-Sub3).
  Min-Sub1's set `S` contains the components `C_i` of `D` holding an essential vertex, on a side
  opposite to a side where `C₀` attains its extreme value, whose profit equals `min(C₀)`; this
  reads "C_i has min in right(C_i) and min(C₀) = min(C_i)" inclusively (a `C_i` with min on both
  sides counts). Min-Sub3 also contains the `Frozen`/`Fully-Repaired` component `C'` itself, which
  keeps its status.
* Step 2(d) (cleanup) is read as removing from `T` every subpar edge with an endpoint in `Bin`:
  this is what keeps every `Bin` component a single fundamental component, as the pseudocode
  requires; it also removes the edge from `Min-Sub(D)` to a child component sent back to `Bin`.
* The initial state (Step 1): any core imputation; `Ω` = the extreme (minimum for Algorithm 1,
  maximum for Algorithm 2) profit of an essential agent; `T = T₀`; fundamental components of
  `H₀` in `Bin`, unique imputation components in `Frozen`. An instance without essential agents
  (only the edgeless game) has no initial state: Step 1(e) is undefined there.
* Cost model (Theorems 9, 10): the paper fixes no machine model. `runCost a k` charges the
  classification of Section 7.1 as `2m + n_E` calls (one per edge with the edge removed, one per
  edge with its endpoints removed, one per non-isolated vertex; isolated vertices are subpar
  without a call), each at the `n³` operations of the Hungarian algorithm [Kuh55], and every
  one of the `k` steps of a run as `m + n` operations (a scan of all edges and vertices).
  Bit sizes of rationals are `bitSize q = size |num q| + size (den q)`.
-/

open Finset AssignmentGame.CoreLP

/-- The status of a component. -/
inductive Status
  | bin
  | active
  | frozen
  | fullyRepaired
  deriving DecidableEq

/-- The direction of the clock: `up` for Algorithm 1, `down` for Algorithm 2. -/
inductive Dir
  | up
  | down
  deriving DecidableEq

/-- `+1` for Algorithm 1, `−1` for Algorithm 2. -/
def Dir.sgn : Dir → ℝ
  | .up => 1
  | .down => -1

/-- The two sides of the bipartition. -/
inductive Side
  | left
  | right
  deriving DecidableEq

/-- The other side. -/
def Side.opp : Side → Side
  | .left => .right
  | .right => .left

/-- The side of a vertex: `left` for `U`, `right` for `V`. -/
def sideOf {U V : Type*} : U ⊕ V → Side := Sum.elim (fun _ => .left) (fun _ => .right)

/-- A state of Algorithm 1 or 2. -/
structure AlgState (U V : Type*) where
  /-- the current imputation `(u, v)` -/
  pay : Payoff U V
  /-- the clock `Ω` -/
  clock : ℝ
  /-- the tight edge set `T` -/
  T : Finset (U × V)
  /-- the status of each vertex's component -/
  status : U ⊕ V → Status
  /-- the vertices of the root fundamental components of the `Active` valid components -/
  root : Set (U ⊕ V)

variable {U V : Type*} [Fintype U] [Fintype V]

/-- The component of `x` in `(U ⊕ V, T)`. -/
def AlgState.comp (s : AlgState U V) (x : U ⊕ V) : Set (U ⊕ V) := compOf s.T x

/-- `m` is `min(C)` (Definition 18, `d = up`) or `max(C)` (Definition 23, `d = down`). -/
def IsExtremeValue (d : Dir) (a : U → V → ℝ) (p : Payoff U V) (C : Set (U ⊕ V)) (m : ℝ) :
    Prop :=
  (∃ x ∈ C, IsEssential a x ∧ profit p x = m) ∧
    ∀ y ∈ C, IsEssential a y → d.sgn * m ≤ d.sgn * profit p y

/-- Some essential vertex of `C` on side `σ` attains `min(C)` (resp. `max(C)`). -/
def ExtremeOn (d : Dir) (a : U → V → ℝ) (p : Payoff U V) (C : Set (U ⊕ V)) (σ : Side) : Prop :=
  ∃ m, IsExtremeValue d a p C m ∧ ∃ x ∈ C, sideOf x = σ ∧ IsEssential a x ∧ profit p x = m

/-- Definition 18: `C` has min (max) in side `σ` only. -/
def ExtremeOnlyOn (d : Dir) (a : U → V → ℝ) (p : Payoff U V) (C : Set (U ⊕ V)) (σ : Side) :
    Prop :=
  ExtremeOn d a p C σ ∧ ¬ ExtremeOn d a p C σ.opp

/-- Definition 18 / Section 9 item 3: `C` has min (max) on both sides: fully repaired. -/
def IsFullyRepaired (d : Dir) (a : U → V → ℝ) (p : Payoff U V) (C : Set (U ⊕ V)) : Prop :=
  ExtremeOn d a p C .left ∧ ExtremeOn d a p C .right

/-- The side whose profits decrease while a component with extreme value only on side `σ` is
repaired: the other side for Algorithm 1, side `σ` itself for Algorithm 2. -/
def decreasingSide : Dir → Side → Side
  | .up, σ => σ.opp
  | .down, σ => σ

/-- The rate at which the profit of `x` moves per unit of clock time (Definition 19). -/
noncomputable def rate (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (x : U ⊕ V) : ℝ :=
  open Classical in
  if s.status x = .active ∧ IsEssential a x then
    if ExtremeOnlyOn d a s.pay (s.comp x) (sideOf x) then d.sgn
    else if ExtremeOnlyOn d a s.pay (s.comp x) (sideOf x).opp then -d.sgn
    else 0
  else 0

/-- The state after moving the clock by `δ` and repairing every `Active` component. -/
noncomputable def advanceBy (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (δ : ℝ) :
    AlgState U V :=
  { s with
    pay := (fun i => s.pay.1 i + rate d a s (Sum.inl i) * δ,
            fun j => s.pay.2 j + rate d a s (Sum.inr j) * δ)
    clock := s.clock + d.sgn * δ }

/-- The while-condition `Bin ∪ Active ≠ ∅`. -/
def Running (s : AlgState U V) : Prop := ∃ x, s.status x = .bin ∨ s.status x = .active

/-- The algorithm has halted: `Bin ∪ Active = ∅`. -/
def Halted (s : AlgState U V) : Prop := ¬ Running s

/-- Event (a): a `Bin` component whose extreme value equals the clock. -/
def BinReady (d : Dir) (a : U → V → ℝ) (s : AlgState U V) : Prop :=
  ∃ x, s.status x = .bin ∧ IsExtremeValue d a s.pay (s.comp x) s.clock

/-- Event (b): an `Active` component that is fully repaired. -/
def SomeFullyRepaired (d : Dir) (a : U → V → ℝ) (s : AlgState U V) : Prop :=
  ∃ x, s.status x = .active ∧ IsFullyRepaired d a s.pay (s.comp x)

/-- Definition 20: the edge `e` with endpoints `z` (in an `Active` component `C`) and `z'` (in
another component) is a legitimate tight edge. -/
def IsLegitimate (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (e : U × V) (z z' : U ⊕ V) :
    Prop :=
  ((z = Sum.inl e.1 ∧ z' = Sum.inr e.2) ∨ (z = Sum.inr e.2 ∧ z' = Sum.inl e.1)) ∧
    e ∈ edges a ∧ e ∉ tightCore a ∧ e ∉ s.T ∧ IsFairlyPaid a s.pay e ∧
    s.status z = .active ∧ IsEssential a z ∧ z' ∉ s.comp z ∧
    ∃ σ, ExtremeOnlyOn d a s.pay (s.comp z) σ ∧ sideOf z = decreasingSide d σ

/-- Some event of Step 2(a)–(c) is enabled. -/
def AnyEvent (d : Dir) (a : U → V → ℝ) (s : AlgState U V) : Prop :=
  BinReady d a s ∨ SomeFullyRepaired d a s ∨ ∃ e z z', IsLegitimate d a s e z z'

/-- Give status `st` to every vertex of `X`. -/
noncomputable def setStatus (s : AlgState U V) (X : Set (U ⊕ V)) (st : Status) : AlgState U V :=
  open Classical in { s with status := fun x => if x ∈ X then st else s.status x }

/-- Step 2(d): remove from `T` every subpar edge with an endpoint in `Bin`; forget the roots of
components that are no longer `Active`. -/
noncomputable def cleanup (a : U → V → ℝ) (s : AlgState U V) : AlgState U V :=
  open Classical in
  { s with
    T := s.T.filter (fun e => e ∈ tightCore a ∨
      (s.status (Sum.inl e.1) ≠ .bin ∧ s.status (Sum.inr e.2) ≠ .bin))
    root := s.root ∩ {x | s.status x = .active} }

/-- The smallest union of fundamental components inside `R` that contains `req` and is
connected in `(U ⊕ V, T)` (Section 7.4). -/
def minSubtree (a : U → V → ℝ) (T : Finset (U × V)) (R req : Set (U ⊕ V)) : Set (U ⊕ V) :=
  ⋂₀ {X | req ⊆ X ∧ X ⊆ R ∧ (∀ x ∈ X, h0Component a x ⊆ X) ∧ ((graphOf T).induce X).Connected}

/-- `Min-Sub1(D)` (Section 7.4, Step 2(b)). -/
def minSub1 (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (D : Set (U ⊕ V)) : Set (U ⊕ V) :=
  minSubtree a s.T D ((D ∩ s.root) ∪
    {x | ∃ y ∈ D, x ∈ h0Component a y ∧ IsEssential a y ∧
      (∃ m, IsExtremeValue d a s.pay (D ∩ s.root) m ∧ profit s.pay y = m) ∧
      ∃ σ, ExtremeOn d a s.pay (D ∩ s.root) σ ∧ sideOf y = σ.opp})

/-- Step 2(a): the component of `x` moves from `Bin` to `Active` and becomes its own root. -/
noncomputable def activateComp (s : AlgState U V) (x : U ⊕ V) : AlgState U V :=
  { setStatus s (s.comp x) .active with root := s.root ∪ s.comp x }

/-- Step 2(b) for the fully repaired `Active` component of `x`, followed by Step 2(d). -/
noncomputable def finishRepaired (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (x : U ⊕ V) :
    AlgState U V :=
  cleanup a (setStatus (setStatus s (s.comp x \ minSub1 d a s (s.comp x)) .bin)
    (minSub1 d a s (s.comp x)) .fullyRepaired)

/-- Step 2(c) for the legitimate edge `e` from `z` (`Active`) to `z'`, followed by Step 2(d). -/
noncomputable def processEdge (a : U → V → ℝ) (s : AlgState U V) (e : U × V) (z z' : U ⊕ V) :
    AlgState U V :=
  open Classical in
  let T' := insert e s.T
  let s1 : AlgState U V := { s with T := T' }
  let R := compOf T' z
  let C0 := s.comp z ∩ s.root
  let C1 := h0Component a z
  match s.status z' with
  | .bin => cleanup a (setStatus s1 R .active)
  | .active =>
      let X := minSubtree a T' R (C0 ∪ C1 ∪ (s.comp z' ∩ s.root) ∪ h0Component a z')
      cleanup a (setStatus (setStatus s1 (R \ X) .bin) X .fullyRepaired)
  | .frozen =>
      let X := minSubtree a T' R (s.comp z' ∪ C0 ∪ C1)
      cleanup a (setStatus (setStatus s1 (R \ X) .bin) X .frozen)
  | .fullyRepaired =>
      let X := minSubtree a T' R (s.comp z' ∪ C0 ∪ C1)
      cleanup a (setStatus (setStatus s1 (R \ X) .bin) X .fullyRepaired)

/-- One step of Algorithm 1 (`d = up`) or 2 (`d = down`). `stop` is an extra condition at which
the clock must stop (used by the min-spread algorithm; `False` for Algorithms 1 and 2). -/
inductive Step (d : Dir) (a : U → V → ℝ) (stop : AlgState U V → Prop) :
    AlgState U V → AlgState U V → Prop
  | activate (s : AlgState U V) (x : U ⊕ V) (hx : s.status x = .bin)
      (hm : IsExtremeValue d a s.pay (s.comp x) s.clock) :
      Step d a stop s (activateComp s x)
  | repaired (s : AlgState U V) (x : U ⊕ V) (hx : s.status x = .active)
      (hf : IsFullyRepaired d a s.pay (s.comp x)) :
      Step d a stop s (finishRepaired d a s x)
  | legitimate (s : AlgState U V) (e : U × V) (z z' : U ⊕ V) (h : IsLegitimate d a s e z z') :
      Step d a stop s (processEdge a s e z z')
  | advance (s : AlgState U V) (δ : ℝ) (hrun : Running s) (hno : ¬ AnyEvent d a s)
      (hstop : ¬ stop s) (hδ : 0 < δ)
      (hmid : ∀ δ' ∈ Set.Ioo 0 δ,
        ¬ AnyEvent d a (advanceBy d a s δ') ∧ ¬ stop (advanceBy d a s δ'))
      (hend : AnyEvent d a (advanceBy d a s δ) ∨ stop (advanceBy d a s δ)) :
      Step d a stop s (advanceBy d a s δ)

/-- Step 1 (Initialization) of Algorithm 1 (`d = up`) or 2 (`d = down`). -/
def IsInitial (d : Dir) (a : U → V → ℝ) (s : AlgState U V) : Prop :=
  s.pay ∈ core a ∧ IsExtremeValue d a s.pay Set.univ s.clock ∧ s.T = tightCore a ∧
    s.root = ∅ ∧
    ∀ x, (IsFundamentalComponent a (h0Component a x) → s.status x = .bin) ∧
      (¬ IsFundamentalComponent a (h0Component a x) → s.status x = .frozen)

/-- A step of Algorithm 1. -/
def LeximinStep (a : U → V → ℝ) : AlgState U V → AlgState U V → Prop :=
  Step .up a (fun _ => False)

/-- A step of Algorithm 2. -/
def LeximaxStep (a : U → V → ℝ) : AlgState U V → AlgState U V → Prop :=
  Step .down a (fun _ => False)

/-- `W_t` (p. 29, PDF 30): the vertices of the components in `Frozen ∪ Fully-Repaired`. -/
abbrev settled (s : AlgState U V) : Set (U ⊕ V) :=
  {x | s.status x = .frozen ∨ s.status x = .fullyRepaired}

/-- Definition 22: the step from `s` to `s'` ends an epoch: it moves a component to
`Frozen ∪ Fully-Repaired`. -/
def EndsEpoch (s s' : AlgState U V) : Prop :=
  ∃ x, (s.status x = .bin ∨ s.status x = .active) ∧
    (s'.status x = .frozen ∨ s'.status x = .fullyRepaired)

/-- The cost of the classification of Section 7.1: `2m + n_E` matching computations of `n³`
operations each. -/
noncomputable def classificationCost (a : U → V → ℝ) : ℕ :=
  (2 * numEdges a + numCoveredVertices a) * numVertices U V ^ 3

/-- The cost of a run of `k` steps: the classification plus `m + n` operations per step. -/
noncomputable def runCost (a : U → V → ℝ) (k : ℕ) : ℕ :=
  classificationCost a + k * (numEdges a + numVertices U V)

/-- The bit size of a rational number. -/
def bitSize (q : ℚ) : ℕ := Nat.size q.num.natAbs + Nat.size q.den

/-- The bit size of a rational instance `(a, p₀)`: `n` plus the bit sizes of all weights and of
the initial imputation. -/
def inputBitSize (aq : U → V → ℚ) (p0 : (U → ℚ) × (V → ℚ)) : ℕ :=
  numVertices U V + ∑ i, ∑ j, bitSize (aq i j) + ∑ i, bitSize (p0.1 i) + ∑ j, bitSize (p0.2 j)

end FairCoreImputations


