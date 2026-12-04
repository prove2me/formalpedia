-- Prove2me | solution 1 for TemporalVoter.Supplement.regular_ring_survival
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T11:55:17.291143+00:00
-- url     : https://prove2.me/submissions/6184358d-56ce-4138-84a3-4d0bde783266

/- The clique-ring construction, conductance, and survival proof from §4,
ported from the paper authors’ Lean formalization (Apache License 2.0). -/

import Definitions.hex_49.hex_a9.Def_TemporalVoter_Supplement_windowAvgCond
import Definitions.hex_ab.hex_a1.Def_TemporalVoter_metaphaseIndex
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.CondVar
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Notation
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Positivity.Finset
import Theorems.hex_f0.hex_2f.Thm_TemporalVoter_theorem_1_3

noncomputable section

/-! ### SimpleGraph.Cut -/

section

/-! ## Basic combinatorial definitions for simple graphs

Edge cuts and restricted degrees for a simple graph `G`.

## Main results

- `edgesBetween G S N` — number of edges between vertex sets `S` and `N`.
- `degreeIn G v N` — number of neighbours of `v` inside `N`.
-/


open Finset

namespace SimpleGraph

/-- The number e(S,N) of edges between `S` and `N` (edges within `S ∩ N` are counted twice). -/
def edgesBetween {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (S N : Finset V) : ℕ :=
  #{e ∈ S ×ˢ N | G.Adj e.1 e.2}

/-- Number of neighbours of `v` inside `N`: `degreeIn G v N = |N(v) ∩ N|`. -/
def degreeIn {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (N : Finset V) : ℕ :=
  #{w ∈ N | G.Adj v w}

end SimpleGraph

end

/-! ### SimpleGraph.Volume -/

section

/-! ## Volume and relative volume for simple graphs

Defines `SimpleGraph.volume` and `SimpleGraph.relativeVolume` for a vertex
subset `S` of a finite simple graph `G`.

## Main results

- `volume G S` — `Vol(S) = ∑_{v ∈ S} deg(v)`.
- `relativeVolume G S` — `π(S) = Vol(S) / Vol(V)` as a rational number.
- `volume_pos_of_nonempty` — `S` nonempty and every vertex has positive degree implies
  `Vol(S) > 0`.
- `relativeVolume_le_one` — `π(S) ≤ 1`.
- `relativeVolume_univ` — `π(V) = 1` when every vertex has positive degree.
-/


open Finset
open scoped BigOperators

namespace SimpleGraph

/-- \label{eq:volume}

Volume of a vertex set: `Vol(S) = ∑_{v ∈ S} deg(v)`. -/
def volume {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, G.degree v

theorem volume_pos_of_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V}
    (hS : S.Nonempty) (hdeg : ∀ v : V, 0 < G.degree v) :
    0 < G.volume S := by
  obtain ⟨v, hv⟩ := hS
  unfold volume
  exact Nat.lt_of_lt_of_le (hdeg v)
    (Finset.single_le_sum (f := fun u => G.degree u) (fun u _ => Nat.zero_le _) hv)

theorem volume_univ_pos {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    0 < G.volume Finset.univ :=
  G.volume_pos_of_nonempty Finset.univ_nonempty hdeg

end SimpleGraph

end

/-! ### TemporalGraph.Defs -/

section

/-! ## Temporal graph: core definitions

A temporal graph on a fixed vertex set `V` is a sequence of simple graphs
indexed by `ℕ`. This file collects the structure and all basic definitions
(degree, edges, volume, potential, fixed-degrees). -/


open Finset
open scoped BigOperators

/-- \label{def:temporal-graph} -/
structure TemporalGraph (V : Type*) [Fintype V] [Nonempty V] [DecidableEq V] where
  /-- The graph snapshot at each time step; `G.snapshot t = G_t`. -/
  snapshot : ℕ → SimpleGraph V
  /-- Each snapshot has a decidable adjacency relation. -/
  decidableAdj : ∀ t, DecidableRel (snapshot t).Adj

attribute [instance] TemporalGraph.decidableAdj

namespace TemporalGraph

/-- Neighbours of `v` at time `t`. -/
abbrev neighborFinset {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraph V) (t : ℕ) (v : V) : Finset V :=
  (G.snapshot t).neighborFinset v

/-- Degree of `v` at time `t`. -/
abbrev degree {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraph V) (t : ℕ) (v : V) : ℕ :=
  (G.snapshot t).degree v

/-- \label{def:temporal-graph}

`G` has fixed positive degrees: every vertex has the same degree at all times, and that degree is
strictly positive (no isolated vertices). With `TemporalGraph`, this is the paper's *temporal graph
with fixed degrees*. -/
def FixedDegrees {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraph V) : Prop :=
  (∀ v : V, ∀ t₁ t₂ : ℕ, degree G t₁ v = degree G t₂ v) ∧
  (∀ v : V, ∀ t : ℕ, 0 < degree G t v)

/-- For a fixed-degree temporal graph, the time-independent degree of a vertex. -/
def deg {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : TemporalGraph V) (v : V) : ℕ :=
  degree G 0 v

/-- Edge count between `S` and `N` in the snapshot `G_t`. -/
abbrev edgesBetween {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraph V) (t : ℕ) (S N : Finset V) : ℕ :=
  (G.snapshot t).edgesBetween S N

/-- Number of neighbours of `v` inside `N` at time `t`. -/
abbrev degreeIn {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraph V) (t : ℕ) (v : V) (N : Finset V) : ℕ :=
  (G.snapshot t).degreeIn v N

/-- Volume `Vol(S) = ∑_{v ∈ S} deg(v)` in the snapshot at time `t`. -/
abbrev volume {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraph V) (t : ℕ) (S : Finset V) : ℕ :=
  (G.snapshot t).volume S

end TemporalGraph

/-- A temporal graph (a sequence of snapshots) in which every vertex keeps the same, strictly
positive degree at all times: the paper's *temporal graph with fixed degrees*. -/
structure TemporalGraphFixedDegree (V : Type*) [Fintype V] [Nonempty V] [DecidableEq V] where
  /-- The graph snapshot at each time step; `G.snapshot t = G_t`. -/
  snapshot : ℕ → SimpleGraph V
  /-- Each snapshot has a decidable adjacency relation. -/
  decidableAdj : ∀ t, DecidableRel (snapshot t).Adj
  /-- Every vertex has the same degree at all times. -/
  degrees_fixed : ∀ v t₁ t₂, (snapshot t₁).degree v = (snapshot t₂).degree v
  /-- Every vertex has strictly positive degree (no isolated vertices). -/
  degrees_pos : ∀ v t, 0 < (snapshot t).degree v

attribute [instance] TemporalGraphFixedDegree.decidableAdj

namespace TemporalGraphFixedDegree

/-- The underlying `TemporalGraph` of a fixed-degree temporal graph.
Reducible so that `G.toTemporalGraph.snapshot` and `G.snapshot` unify definitionally, keeping
`TemporalGraph`-level lemmas usable on fixed-degree graphs via dot notation. -/
@[reducible] def toTemporalGraph {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraphFixedDegree V) : TemporalGraph V where
  snapshot := G.snapshot
  decidableAdj := G.decidableAdj

/-- A fixed-degree temporal graph coerces to its underlying `TemporalGraph`. -/
instance {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] :
    Coe (TemporalGraphFixedDegree V) (TemporalGraph V) :=
  ⟨TemporalGraphFixedDegree.toTemporalGraph⟩

/-- Edge count between `S` and `N` in the snapshot `G_t`. -/
abbrev edgesBetween {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraphFixedDegree V) (t : ℕ) (S N : Finset V) : ℕ :=
  G.toTemporalGraph.edgesBetween t S N

end TemporalGraphFixedDegree

/-- Bundle a temporal graph with a fixed-degrees proof into a `TemporalGraphFixedDegree`.
Reducible so that `(G.withFixed h).toTemporalGraph` unfolds to `G` for `rw`/defeq matching. -/
@[reducible] def TemporalGraph.withFixed {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraph V) (h : TemporalGraph.FixedDegrees G) : TemporalGraphFixedDegree V where
  snapshot := G.snapshot
  decidableAdj := G.decidableAdj
  degrees_fixed := h.1
  degrees_pos := h.2

end

/-! ### VoterProcess.CrossCut -/

section

open MeasureTheory ProbabilityTheory Finset
open scoped Classical


namespace VoterModel

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*}

/-- Distribution of the next opinion of a single vertex in the voter-model update. -/
def nextOpinionDist₂ [Nonempty V] (G : TemporalGraph V) (t : ℕ) (S : Finset V) (v : V) : PMF Bool :=
  if hN : (G.neighborFinset t v).Nonempty then
    (PMF.uniformOfFintype Bool).bind fun b =>
      cond b (PMF.pure (decide (v ∈ S))) ((PMF.uniformOfFinset (G.neighborFinset t v) hN).map fun w => decide (w ∈ S))
  else PMF.pure (decide (v ∈ S))

theorem nextOpinionDist₂_eq_bind_of_nonempty [Nonempty V]
    (G : TemporalGraph V) (t : ℕ) (S : Finset V) (v : V)
    (hN : (G.neighborFinset t v).Nonempty) :
    nextOpinionDist₂ G t S v =
      (PMF.uniformOfFintype Bool).bind fun b =>
        cond b (PMF.pure (decide (v ∈ S)))
          ((PMF.uniformOfFinset (G.neighborFinset t v) hN).map fun w => decide (w ∈ S)) := by
  simp [nextOpinionDist₂, hN]

@[simp] theorem nextOpinionDist₂_eq_pure_of_not_nonempty [Nonempty V]
    (G : TemporalGraph V) (t : ℕ) (S : Finset V) (v : V)
    (hN : ¬(G.neighborFinset t v).Nonempty) :
    nextOpinionDist₂ G t S v = PMF.pure (decide (v ∈ S)) := by
  simp [nextOpinionDist₂, hN]

/-- \label{stmt:voter-complement-single}

`nextOpinionDist₂ G t (Finset.univ \ S) v = (nextOpinionDist₂ G t S v).map (!)`
-/
theorem nextOpinionDist₂_complement [Nonempty V]
    (G : TemporalGraph V) (t : ℕ) (S : Finset V) (v : V) :
    nextOpinionDist₂ G t (Finset.univ \ S) v = (nextOpinionDist₂ G t S v).map (fun x => !x) := by
  simp only [nextOpinionDist₂]
  split_ifs with hN
  · rw [PMF.map_bind]
    congr 1
    ext b
    cases b
    · simp [PMF.map_comp, Finset.mem_sdiff, Finset.mem_univ]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    · simp [PMF.pure_map, Finset.mem_sdiff, Finset.mem_univ]
  · simp [PMF.pure_map, Finset.mem_sdiff, Finset.mem_univ]

/-- One step of the standard (lazy, synchronous) voter model
    with two opinions on a temporal graph. -/
def stepDist₂ [Nonempty V] (G : TemporalGraph V) (t : ℕ)
    (S : Finset V) : PMF (Finset V) :=
  Finset.univ.toList.foldr
    (fun v dist =>
      dist.bind fun T =>
        (nextOpinionDist₂ G t S v).map fun isZero => cond isZero (insert v T) T)
    (PMF.pure ∅)

private lemma PMF.bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  refine PMF.ext fun y => ?_
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [this]

/-- Combined induction: support invariant and complement identity for the stepDist₂ fold. -/
private lemma stepDist₂_fold_aux [Nonempty V] (G : TemporalGraph V) (t : ℕ) (S : Finset V)
    (l : List V) (hnd : l.Nodup) :
    (∀ T ∈ (l.foldr (fun v dist =>
        dist.bind fun T => (nextOpinionDist₂ G t S v).map fun b => cond b (insert v T) T)
      (PMF.pure ∅)).support, T ⊆ l.toFinset) ∧
    (l.foldr (fun v dist =>
        dist.bind fun T => (nextOpinionDist₂ G t (Finset.univ \ S) v).map fun b =>
          cond b (insert v T) T)
      (PMF.pure ∅) =
    (l.foldr (fun v dist =>
        dist.bind fun T => (nextOpinionDist₂ G t S v).map fun b => cond b (insert v T) T)
      (PMF.pure ∅)).map (fun T => l.toFinset \ T)) := by
  induction l with
  | nil =>
    constructor
    · intro T hT
      simp only [List.foldr_nil, PMF.support_pure, Set.mem_singleton_iff] at hT
      simp [hT]
    · simp only [List.foldr_nil, List.toFinset_nil, PMF.pure_map, Finset.empty_sdiff]
  | cons v tail ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hv_not_in_tail, hnd_tail⟩ := hnd
    obtain ⟨ih_supp, ih_comp⟩ := ih hnd_tail
    -- define the fold for S and for complement
    set fold_S : PMF (Finset V) := tail.foldr (fun v dist =>
        dist.bind fun T => (nextOpinionDist₂ G t S v).map fun b => cond b (insert v T) T)
      (PMF.pure ∅) with fold_S_def
    set fold_C : PMF (Finset V) := tail.foldr (fun v dist =>
        dist.bind fun T => (nextOpinionDist₂ G t (Finset.univ \ S) v).map fun b =>
          cond b (insert v T) T)
      (PMF.pure ∅) with fold_C_def
    constructor
    · -- Support invariant: T ⊆ (v :: tail).toFinset
      intro T hT
      simp only [List.foldr_cons, PMF.support_bind, Set.mem_iUnion, PMF.support_map,
        Set.mem_image] at hT
      obtain ⟨T_S, hT_S_supp, b, -, rfl⟩ := hT
      -- T_S ⊆ tail.toFinset by IH
      have hT_S_sub : T_S ⊆ tail.toFinset := ih_supp T_S hT_S_supp
      simp only [List.toFinset_cons]
      cases b with
      | false =>
        simp only [cond_false]
        exact hT_S_sub.trans (Finset.subset_insert v _)
      | true =>
        simp only [cond_true]
        intro x hx
        simp only [Finset.mem_insert]
        rcases Finset.mem_insert.mp hx with rfl | hx
        · left; rfl
        · right; exact hT_S_sub hx
    · -- Complement identity
      simp only [List.foldr_cons, List.toFinset_cons]
      -- refold the tail folds
      rw [← fold_C_def, ← fold_S_def]
      -- rewrite LHS using ih_comp
      rw [ih_comp]
      -- LHS = (fold_S.map (fun T_S => tail.toFinset \ T_S)).bind
      --       (fun T_C => (nextOpinionDist₂ G t (univ\S) v).map fun b => cond b (insert v T_C) T_C)
      -- Rewrite nextOpinionDist₂ for complement using L56
      rw [nextOpinionDist₂_complement]
      -- Apply PMF.bind_map: (p.map f).bind g = p.bind (g ∘ f)
      rw [PMF.bind_map]
      -- Apply PMF.map_bind on RHS: (p.bind f).map g = p.bind (fun x => (f x).map g)
      rw [PMF.map_bind]
      -- Now both sides are fold_S.bind (...), apply congr on support
      apply PMF.bind_congr_support
      intro T_S hT_S_supp
      have hT_S_sub : T_S ⊆ tail.toFinset := ih_supp T_S hT_S_supp
      have hv_not_in_T_S : v ∉ T_S := fun h => hv_not_in_tail (List.mem_toFinset.mp (hT_S_sub h))
      -- Beta-reduce the outer goal: LHS is (fun T => ...) applied to (tail.toFinset \ T_S)
      simp only [Function.comp]
      -- Now LHS = PMF.map (fun b => ...) (PMF.map (!) p), RHS = PMF.map (fun T => ...) (PMF.map (fun b => ...) p)
      -- Use map_comp on both to get a single PMF.map
      rw [PMF.map_comp]
      conv_rhs =>
        rw [PMF.map_comp (fun b => bif b then insert v T_S else T_S)
              (nextOpinionDist₂ G t S v) (fun T => insert v tail.toFinset \ T)]
      -- Now both sides: PMF.map f (nextOpinionDist₂ G t S v); show f = g
      congr 1
      funext b
      have hv_not_in_tailFinset : v ∉ tail.toFinset := by rwa [List.mem_toFinset]
      fin_cases b
      · -- b = true: goal is tail.toFinset \ T_S = insert v tail.toFinset \ insert v T_S
        simp only [Function.comp, Bool.not_true, cond_false, cond_true]
        rw [Finset.insert_sdiff_insert]
        -- Now: tail.toFinset \ T_S = tail.toFinset \ insert v T_S
        -- Since v ∉ tail.toFinset, the extra v in insert v T_S doesn't change the sdiff
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hx_in, hx_notin_T⟩
          exact ⟨hx_in, fun hx => hx.elim (fun hxv => hv_not_in_tailFinset (hxv ▸ hx_in)) hx_notin_T⟩
        · rintro ⟨hx_in, hx_notin_insT⟩
          exact ⟨hx_in, fun hx => hx_notin_insT (Or.inr hx)⟩
      · -- b = false: LHS = insert v (tail.toFinset \ T_S), RHS = insert v tail.toFinset \ T_S
        simp only [Function.comp, Bool.not_false, cond_true, cond_false]
        exact (Finset.insert_sdiff_of_notMem _ hv_not_in_T_S).symm

/-- \label{stmt:voter-complement-full}

`stepDist₂ G t (Finset.univ \ S) = (stepDist₂ G t S).map (fun T => Finset.univ \ T)`
-/
theorem stepDist₂_complement [Nonempty V] (G : TemporalGraph V) (t : ℕ) (S : Finset V) :
    stepDist₂ G t (Finset.univ \ S) = (stepDist₂ G t S).map (fun T => Finset.univ \ T) := by
  have h := (stepDist₂_fold_aux G t S Finset.univ.toList (Finset.nodup_toList _)).2
  simp only [stepDist₂]
  convert h using 2
  simp [Finset.toList_toFinset]

/-- The opinion-0 set process `(Aₜ : t ≥ 0)`: the distribution of the
opinion-0 set after `t` steps, starting from initial set `a` at time `t₀`.

Matches the paper's `(Aᵢ : i ≥ t₀)` with `A_{t₀} = a`. -/
def opinionProcess₂ [Nonempty V] (G : TemporalGraph V) (t₀ : ℕ) :
    ℕ → Finset V → PMF (Finset V)
  | 0, a => PMF.pure a
  | t + 1, a =>
      ((opinionProcess₂ G t₀ t a) : PMF (Finset V)).bind
        (fun S' : Finset V => stepDist₂ G (t₀ + t) S')

/-- The minority set: the smaller of `S` and `V \ S` by volume.
Matches the paper's `S_t = argmin{Vol(A_t), Vol(V \ A_t)}`. -/
def minoritySet [Nonempty V] (G : TemporalGraph V) (t : ℕ) (S : Finset V) : Finset V :=
  if TemporalGraph.volume G t S ≤ TemporalGraph.volume G t (Finset.univ \ S)
  then S else Finset.univ \ S

/-! ### Cross-cut neighbor count -/

/-! ### Per-vertex contribution PMFs (Berenbrink et al. ICALP 2016)

`XPMF G t s v` is the original voter per-vertex contribution to `Δ = Vol(A') - Vol(s)`.
`YPMF G t s v` is the replaced per-vertex contribution (replaceRV trick).

Let `d = degree G t v`, `λ = lambdaCut G t s v`:
- `u ∈ s` (minority): both X and Y are `-d` w.p. `λ/(2d)`, else `0`.
- `u ∉ s` (majority), X: `+d` w.p. `λ/(2d)`, else `0`.
- `u ∉ s` (majority), Y: `+λ` w.p. `1/2`, else `0` (the replaceRV replacement). -/

/-! ### Raw moment lemmas

All moments are real-valued integrals against the `PMF ℤ` viewed as a measure.
We bridge `ℤ` to `ℝ` via `Int.cast_neg` and `Int.cast_natCast`. -/

end VoterModel

end

/-! ### VoterProcess.Absorption.Basic -/

section

/-! ## Boundary persistence for the two-opinion voter process

`stepDist₂` fixes `∅` and `Finset.univ`: from either, the next state is a
`PMF.pure` of the same set. `opinionProcess₂` (iterated `stepDist₂`) inherits
this, and composes via Chapman-Kolmogorov (`opinionProcess₂_compose`).

## Main results
- `stepDist₂_empty` — `stepDist₂ G t ∅ = PMF.pure ∅`.
- `stepDist₂_univ` — `stepDist₂ G t Finset.univ = PMF.pure Finset.univ`.
-/

open MeasureTheory Finset Filter
open scoped Topology BigOperators


namespace VoterModel

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-! ## `Finset.univ` persistence -/

private theorem nextOpinionDist₂_univ
    (G : TemporalGraph V) (t : ℕ) (v : V) :
    nextOpinionDist₂ G t Finset.univ v = PMF.pure true := by
  ext b
  cases b
  · by_cases hN : (G.neighborFinset t v).Nonempty
    · rw [nextOpinionDist₂_eq_bind_of_nonempty (G := G) (t := t) (S := Finset.univ) (v := v) hN]
      simp
    · rw [nextOpinionDist₂_eq_pure_of_not_nonempty (G := G) (t := t) (S := Finset.univ) (v := v) hN]
      simp
  · have hsum : nextOpinionDist₂ G t Finset.univ v true + nextOpinionDist₂ G t Finset.univ v false = 1 := by
      simpa using (nextOpinionDist₂ G t Finset.univ v).tsum_coe
    have hfalse : nextOpinionDist₂ G t Finset.univ v false = 0 := by
      by_cases hN : (G.neighborFinset t v).Nonempty
      · rw [nextOpinionDist₂_eq_bind_of_nonempty (G := G) (t := t) (S := Finset.univ) (v := v) hN]
        simp
      · rw [nextOpinionDist₂_eq_pure_of_not_nonempty (G := G) (t := t) (S := Finset.univ) (v := v) hN]
        simp
    rw [hfalse, add_zero] at hsum
    simpa using hsum

theorem stepDist₂_univ
    (G : TemporalGraph V) (t : ℕ) :
    stepDist₂ G t Finset.univ = PMF.pure Finset.univ := by
  unfold stepDist₂
  let F := fun v (dist : PMF (Finset V)) =>
    dist.bind fun T =>
      (nextOpinionDist₂ G t Finset.univ v).map fun isZero => cond isZero (insert v T) T
  have haux : ∀ vs : List V,
      vs.foldr F (PMF.pure ∅) = PMF.pure vs.toFinset := by
    intro vs
    induction vs with
    | nil => simp [F]
    | cons v vs ih =>
        rw [List.foldr_cons, ih]
        dsimp [F]
        rw [nextOpinionDist₂_univ]
        ext s
        simp
  simpa using haux Finset.univ.toList

/-! ## `∅` persistence

Symmetric to `Finset.univ` persistence above (`∅` plays the role of `univ`). -/

private theorem nextOpinionDist₂_empty
    (G : TemporalGraph V) (t : ℕ) (v : V) :
    nextOpinionDist₂ G t ∅ v = PMF.pure false := by
  ext b
  cases b
  · -- b = false: show prob = 1 using tsum complement
    have hsum : nextOpinionDist₂ G t ∅ v true + nextOpinionDist₂ G t ∅ v false = 1 := by
      simpa using (nextOpinionDist₂ G t ∅ v).tsum_coe
    have htrue : nextOpinionDist₂ G t ∅ v true = 0 := by
      by_cases hN : (G.neighborFinset t v).Nonempty
      · rw [nextOpinionDist₂_eq_bind_of_nonempty (G := G) (t := t) (S := ∅) (v := v) hN]
        simp
      · rw [nextOpinionDist₂_eq_pure_of_not_nonempty (G := G) (t := t) (S := ∅) (v := v) hN]
        simp
    rw [htrue, zero_add] at hsum
    simpa using hsum
  · -- b = true: show prob = 0
    by_cases hN : (G.neighborFinset t v).Nonempty
    · rw [nextOpinionDist₂_eq_bind_of_nonempty (G := G) (t := t) (S := ∅) (v := v) hN]
      simp
    · rw [nextOpinionDist₂_eq_pure_of_not_nonempty (G := G) (t := t) (S := ∅) (v := v) hN]
      simp

theorem stepDist₂_empty
    (G : TemporalGraph V) (t : ℕ) :
    stepDist₂ G t ∅ = PMF.pure ∅ := by
  unfold stepDist₂
  let F := fun v (dist : PMF (Finset V)) =>
    dist.bind fun T =>
      (nextOpinionDist₂ G t ∅ v).map fun isZero => cond isZero (insert v T) T
  have haux : ∀ vs : List V,
      vs.foldr F (PMF.pure ∅) = PMF.pure ∅ := by
    intro vs
    induction vs with
    | nil => simp [F]
    | cons v vs ih =>
        rw [List.foldr_cons, ih]
        dsimp [F]
        rw [nextOpinionDist₂_empty]
        ext s
        simp
  simpa using haux Finset.univ.toList

/-! ## Chapman-Kolmogorov -/

-- opinionProcess₂ composes

/-! ## `opinionProcess₂` inherits persistence -/

-- ∅ is absorbing: opinionProcess₂ from ∅ stays at ∅

-- univ is absorbing: opinionProcess₂ from univ stays at univ

end VoterModel

end

/-! ### LowerBound.Absorbing -/

section

/-! ## Absorbing-state lemmas for the VoterModel structure

Structure-level (measure-theoretic) versions of the absorbing-boundary and
Chapman–Kolmogorov lemmas, stated in terms of the `VoterModelAbstract G 2 Ω` structure
rather than the raw `opinionProcess₂` PMF.

## Main results
- `opinionProcess₂_empty_eq_pure`: `opinionProcess₂ G t₀ Δ ∅ = PMF.pure ∅`.
- `opinionProcess₂_univ_eq_pure`: `opinionProcess₂ G t₀ Δ univ = PMF.pure univ`.
- `markov_deterministic_init`: under deterministic initial state,
  `vm.μ {ω | vm.opinionZeroSet Δ ω = S'} = opinionProcess₂ G 0 Δ A₀ S'`.
- `voterModel_chapmanKolmogorov`: total probability formula
  `vm.μ {A (t₀+Δ) = S'} = ∑_T vm.μ {A t₀ = T} * opinionProcess₂ G t₀ Δ T S'`.
- `voterModel_empty_absorbing`: deterministic init `vm.opinionZeroSet 0 = ∅` ⟹ `vm.μ {A t = ∅} = 1`.
- `voterModel_univ_absorbing`: deterministic init `vm.opinionZeroSet 0 = univ` ⟹ `vm.μ {A t = univ} = 1`.
-/



namespace TemporalGraph.VoterProcess.LowerBound

open MeasureTheory Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable {G : TemporalGraph V} {Ω : Type*} [MeasurableSpace Ω]

/-- The empty set is absorbing for `opinionProcess₂`:
    `opinionProcess₂ G t₀ Δ ∅ = PMF.pure ∅` for all `t₀`, `Δ`. -/
theorem opinionProcess₂_empty_eq_pure (G : TemporalGraph V) (t₀ Δ : ℕ) :
    VoterModel.opinionProcess₂ G t₀ Δ ∅ = PMF.pure ∅ := by
  induction Δ with
  | zero => rfl
  | succ Δ ih =>
    show (VoterModel.opinionProcess₂ G t₀ Δ ∅).bind
        (VoterModel.stepDist₂ G (t₀ + Δ)) = PMF.pure ∅
    rw [ih, PMF.pure_bind, VoterModel.stepDist₂_empty]

/-- The universal set is absorbing for `opinionProcess₂`:
    `opinionProcess₂ G t₀ Δ univ = PMF.pure univ` for all `t₀`, `Δ`. -/
theorem opinionProcess₂_univ_eq_pure (G : TemporalGraph V) (t₀ Δ : ℕ) :
    VoterModel.opinionProcess₂ G t₀ Δ Finset.univ = PMF.pure Finset.univ := by
  induction Δ with
  | zero => rfl
  | succ Δ ih =>
    show (VoterModel.opinionProcess₂ G t₀ Δ Finset.univ).bind
        (VoterModel.stepDist₂ G (t₀ + Δ)) = PMF.pure Finset.univ
    rw [ih, PMF.pure_bind, VoterModel.stepDist₂_univ]

end TemporalGraph.VoterProcess.LowerBound

end

/-! ### LowerBound.Construction -/

section

/-! ## Lower-bound temporal graph construction

Formalizes the temporal graph `𝒢^{T,k,z}` from §4 of the paper.

## Main results

- `Params` -- parameters `T`, `k`, `z` with `T, k, z ≥ 1` and `z` even.
 - `VertexSet` -- the vertex set `Fin z × Fin k`.
- `snapshot0`, `snapshot1` -- the two alternating unions of `2k`-vertex cliques.
- `lowerBoundGraph` -- the temporal graph `𝒢^{T,k,z}`. -/


open Finset


namespace TemporalGraph.VoterProcess.LowerBound

/-- Parameters for the temporal graph `𝒢^{T,k,z}` from §4. -/
structure Params where
  T : ℕ
  k : ℕ
  z : ℕ
  hT_pos : 0 < T
  hk_pos : 0 < k
  hz_pos : 0 < z
  hz_even : 2 ∣ z

theorem Params.hz_two_le (p : Params) : 2 ≤ p.z := by
  rcases p.hz_even with ⟨m, hm⟩
  have hm1 : 1 ≤ m := by
    by_contra hmlt
    have hm0 : m = 0 := by omega
    have : p.z = 0 := by simpa [hm0] using hm
    exact Nat.ne_of_gt p.hz_pos this
  have h2m : 2 * 1 ≤ 2 * m := Nat.mul_le_mul_left 2 hm1
  simpa [hm] using h2m

instance (p : Params) : NeZero p.z := ⟨Nat.ne_of_gt p.hz_pos⟩

/-- The vertex set of `𝒢^{T,k,z}`: `z` groups of `k` vertices each. -/
abbrev VertexSet (p : Params) := Fin p.z × Fin p.k

instance (p : Params) : Nonempty (VertexSet p) :=
  ⟨⟨⟨0, p.hz_pos⟩, ⟨0, p.hk_pos⟩⟩⟩

/-- The `i`-th block `V_i` of vertices. We use zero-based indexing, so this is
the paper's `V_{i+1}`. -/
def block (p : Params) (i : Fin p.z) : Finset (VertexSet p) :=
  Finset.univ.image fun j => (i, j)

@[simp] theorem mem_block (p : Params) (i : Fin p.z) (v : VertexSet p) :
    v ∈ block p i ↔ v.1 = i := by
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨j, -, hj⟩
    exact (Prod.mk.inj hj |>.1).symm
  · intro hv
    refine Finset.mem_image.mpr ?_
    refine ⟨v.2, mem_univ _, ?_⟩
    cases v
    cases hv
    rfl

@[simp] theorem card_block (p : Params) (i : Fin p.z) : (block p i).card = p.k := by
  unfold block
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b hab
  exact Prod.mk.inj hab |>.2

theorem block_disjoint (p : Params) {i j : Fin p.z} (hij : i ≠ j) :
    Disjoint (block p i) (block p j) := by
  refine Finset.disjoint_left.mpr ?_
  intro v hvi hvj
  exact hij <| (mem_block p i v).mp hvi ▸ (mem_block p j v).mp hvj

/-- The interval index `j` such that `t ∈ I_j`. Since `T > 0`, this is
`⌊t / T⌋ + 1`. -/
def intervalIndex (p : Params) (t : ℕ) : ℕ :=
  t / p.T + 1

/-- The parity class of active anchors in a snapshot. -/
def parityNat (odd : Bool) : ℕ := cond odd 1 0

/-- The cyclic anchor of the active `2k`-clique containing a given block. -/
def activeAnchor (p : Params) (odd : Bool) (i : Fin p.z) : Fin p.z :=
  if i.val % 2 = parityNat odd then i else i + (-1)

theorem parity_add_one_ne_parity_iff
    (p : Params) (odd : Bool) (a : Fin p.z) :
    ((a + 1).val % 2 ≠ parityNat odd) ↔ a.val % 2 = parityNat odd := by
  have hsucc : ((a + 1).val % 2) = ((a.val + 1) % 2) := by
    calc
      ((a + 1).val % 2) = (((a.val + 1) % p.z) % 2) := by
        simp [Fin.val_add]
      _ = ((a.val + 1) % 2) := by
        rw [Nat.mod_mod_of_dvd _ p.hz_even]
  rw [hsucc]
  cases odd <;> unfold parityNat
  · constructor
    · intro h
      rcases Nat.mod_two_eq_zero_or_one a.val with h0 | h1
      · exact h0
      · exfalso
        have hstep : (a.val + 1) % 2 = ((a.val % 2 + 1) % 2) := by
          calc
            (a.val + 1) % 2 = ((a.val % 2) + (1 % 2)) % 2 := by
              simp [Nat.add_mod]
            _ = ((a.val % 2 + 1) % 2) := by simp
        have : (a.val + 1) % 2 = 0 := by
          simpa [h1] using hstep
        exact h this
    · intro ha
      have hstep : (a.val + 1) % 2 = ((a.val % 2 + 1) % 2) := by
        calc
          (a.val + 1) % 2 = ((a.val % 2) + (1 % 2)) % 2 := by
            simp [Nat.add_mod]
          _ = ((a.val % 2 + 1) % 2) := by simp
      simpa [ha] using hstep
  · constructor
    · intro h
      rcases Nat.mod_two_eq_zero_or_one a.val with h0 | h1
      · exfalso
        have hstep : (a.val + 1) % 2 = ((a.val % 2 + 1) % 2) := by
          calc
            (a.val + 1) % 2 = ((a.val % 2) + (1 % 2)) % 2 := by
              simp [Nat.add_mod]
            _ = ((a.val % 2 + 1) % 2) := by simp
        have : (a.val + 1) % 2 = 1 := by
          simpa [h0] using hstep
        exact h this
      · exact h1
    · intro ha
      have hstep : (a.val + 1) % 2 = ((a.val % 2 + 1) % 2) := by
        calc
          (a.val + 1) % 2 = ((a.val % 2) + (1 % 2)) % 2 := by
            simp [Nat.add_mod]
          _ = ((a.val % 2 + 1) % 2) := by simp
      simpa [ha] using hstep

theorem activeAnchor_parity
    (p : Params) (odd : Bool) (i : Fin p.z) :
    (activeAnchor p odd i).val % 2 = parityNat odd := by
  unfold activeAnchor
  by_cases hi : i.val % 2 = parityNat odd
  · simp [hi]
  · have hsub : (i + (-1) + 1 : Fin p.z) = i := by
      simp [add_assoc]
    have hneq : ((i + (-1) + 1).val % 2 ≠ parityNat odd) := by
      simpa [hsub] using hi
    have hpred : (i + (-1)).val % 2 = parityNat odd :=
      (parity_add_one_ne_parity_iff p odd (i + (-1))).1 hneq
    simp [hi, hpred]

/-- Public parity lemma: when `odd = decide (j % 2 = 1)`,
    `activeAnchor p odd i` has the same parity as `j`. -/
theorem activeAnchor_parity_jmod2 (p : Params) (j : ℕ) (i : Fin p.z) :
    (activeAnchor p (decide (j % 2 = 1)) i).val % 2 = j % 2 := by
  have h := activeAnchor_parity p (decide (j % 2 = 1)) i
  simp only [parityNat] at h
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> simp_all

theorem activeAnchor_eq_iff_eq_or_succ
    (p : Params) (odd : Bool) (a i : Fin p.z)
    (ha : a.val % 2 = parityNat odd) :
    activeAnchor p odd i = a ↔ i = a ∨ i = a + 1 := by
  unfold activeAnchor
  by_cases hi : i.val % 2 = parityNat odd
  · constructor
    · intro h
      left
      simpa [hi] using h
    · rintro (rfl | hsucc)
      · simp [ha]
      · exfalso
        have hneq : ((a + 1).val % 2 ≠ parityNat odd) :=
          (parity_add_one_ne_parity_iff p odd a).2 ha
        exact hneq (hsucc ▸ hi)
  · constructor
    · intro h
      right
      have h' : i + (-1) = a := by
        simpa [hi] using h
      rw [← h']
      simp [add_assoc]
    · rintro (hEq | hEq)
      · exfalso
        subst hEq
        exact hi ha
      · subst hEq
        have hneq : ((a + 1).val % 2 ≠ parityNat odd) :=
          (parity_add_one_ne_parity_iff p odd a).2 ha
        simp [hneq, add_assoc]

/-- Adjacency in one snapshot: two distinct vertices are adjacent when they lie
in the same active pair of consecutive cyclic blocks. -/
def snapshotAdj (p : Params) (odd : Bool) (u v : VertexSet p) : Prop :=
  u ≠ v ∧ activeAnchor p odd u.1 = activeAnchor p odd v.1

instance snapshotAdjDecidable (p : Params) (odd : Bool) : DecidableRel (snapshotAdj p odd) := by
  classical
  infer_instance

/-- The snapshot `G₀` from the paper. In zero-based indexing this uses odd
anchors `a = 1, 3, ..., z - 1`, corresponding to paper indices
`i = 2, 4, ..., z`. -/
def snapshot0 (p : Params) : SimpleGraph (VertexSet p) where
  Adj := snapshotAdj p true
  symm := ⟨fun {_} {_} huv => ⟨huv.1.symm, huv.2.symm⟩⟩
  loopless := ⟨fun u (hu : snapshotAdj p true u u) => hu.1 rfl⟩

/-- The snapshot `G₁` from the paper. In zero-based indexing this uses even
anchors `a = 0, 2, ..., z - 2`, corresponding to paper indices
`i = 1, 3, ..., z - 1`. -/
def snapshot1 (p : Params) : SimpleGraph (VertexSet p) where
  Adj := snapshotAdj p false
  symm := ⟨fun {_} {_} huv => ⟨huv.1.symm, huv.2.symm⟩⟩
  loopless := ⟨fun u (hu : snapshotAdj p false u u) => hu.1 rfl⟩

/-- \label{def:lower-bound-construction}

Let `T, k, z ≥ 1` with `z` even. The temporal graph `𝒢^{T,k,z}` has vertex set
`Fin z × Fin k`, viewed as a disjoint union of `z` blocks of size `k`. For each
interval `I_j = {(j - 1)T, ..., jT - 1}`, the graph is constant on `I_j` and is
equal to `G_{j mod 2}`. -/
def lowerBoundGraph (p : Params) : TemporalGraph (VertexSet p) where
  snapshot t := if intervalIndex p t % 2 = 0 then snapshot0 p else snapshot1 p
  decidableAdj t := by
    classical
    infer_instance

private theorem snapshot_neighborFinset
    (p : Params) (odd : Bool) (v : VertexSet p) :
    Finset.univ.filter (fun w => snapshotAdj p odd v w) =
      (block p (activeAnchor p odd v.1) ∪ block p (activeAnchor p odd v.1 + 1)).erase v := by
  classical
  letI : DecidablePred (fun w => snapshotAdj p odd v w) := Classical.decPred _
  let a : Fin p.z := activeAnchor p odd v.1
  have ha : a.val % 2 = parityNat odd := activeAnchor_parity p odd v.1
  ext w
  constructor
  · intro hw
    rcases Finset.mem_filter.mp hw with ⟨_, hAdj⟩
    rcases hAdj with ⟨hne, hEq⟩
    have hwpair : w.1 = a ∨ w.1 = a + 1 :=
      (activeAnchor_eq_iff_eq_or_succ p odd a w.1 ha).1 (by simpa [a] using hEq.symm)
    rw [Finset.mem_erase, Finset.mem_union, mem_block, mem_block]
    exact ⟨hne.symm, hwpair⟩
  · intro hw
    rw [Finset.mem_erase, Finset.mem_union, mem_block, mem_block] at hw
    rcases hw with ⟨hne, hwpair⟩
    refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
    refine ⟨hne.symm, ?_⟩
    have : activeAnchor p odd w.1 = a :=
      (activeAnchor_eq_iff_eq_or_succ p odd a w.1 ha).2 hwpair
    simpa [a] using this.symm

private theorem snapshot_degree
    (p : Params) (odd : Bool) (v : VertexSet p) :
    (Finset.univ.filter fun w => snapshotAdj p odd v w).card = 2 * p.k - 1 := by
  classical
  letI : DecidablePred (fun w => snapshotAdj p odd v w) := Classical.decPred _
  let a : Fin p.z := activeAnchor p odd v.1
  have ha : a.val % 2 = parityNat odd := activeAnchor_parity p odd v.1
  rw [snapshot_neighborFinset]
  have hv_mem : v ∈ block p a ∪ block p (a + 1) := by
    have hvpair : v.1 = a ∨ v.1 = a + 1 :=
      (activeAnchor_eq_iff_eq_or_succ p odd a v.1 ha).1 rfl
    simp [mem_block, hvpair]
  rw [Finset.card_erase_of_mem hv_mem, Finset.card_union_of_disjoint]
  · simp [card_block]
    ring_nf
  · refine block_disjoint p ?_
    intro h
    have hz2 : 2 ≤ p.z := p.hz_two_le
    have hval : ((a.val + 1) % p.z) = a.val := by
      simpa [Fin.val_add] using congrArg Fin.val h.symm
    by_cases hlt : a.val + 1 < p.z
    · have : a.val + 1 = a.val := by
        simp [Nat.mod_eq_of_lt hlt] at hval
      omega
    · have hz_eq : a.val + 1 = p.z := by omega
      have hzero : (a.val + 1) % p.z = 0 := by
        simp [hz_eq]
      have ha0 : a.val = 0 := by
        rw [hzero] at hval
        exact hval.symm
      omega

theorem lowerBoundGraph_degree (p : Params) (t : ℕ) (v : VertexSet p) :
    TemporalGraph.degree (lowerBoundGraph p) t v = 2 * p.k - 1 := by
  simp only [TemporalGraph.degree]
  by_cases hpar : intervalIndex p t % 2 = 0
  · have hg : (lowerBoundGraph p).snapshot t = snapshot0 p := by simp [lowerBoundGraph, hpar]
    simp only [hg, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, snapshot0]
    exact snapshot_degree p true v
  · have hg : (lowerBoundGraph p).snapshot t = snapshot1 p := by simp [lowerBoundGraph, hpar]
    simp only [hg, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, snapshot1]
    exact snapshot_degree p false v

/-- In interval `[j·T, (j+1)·T)`, the neighbors of any vertex in the active
    K_{2k} clique `block p a ∪ block p (a+1)` are exactly the other clique vertices. -/
theorem lowerBoundGraph_neighborFinset_clique (p : Params) (a : Fin p.z)
    (j t : ℕ) (ht_lo : j * p.T ≤ t) (ht_hi : t < (j + 1) * p.T)
    (ha : a.val % 2 = j % 2)
    (v : VertexSet p) (hv : v ∈ block p a ∪ block p (a + 1)) :
    TemporalGraph.neighborFinset (lowerBoundGraph p) t v =
      (block p a ∪ block p (a + 1)).erase v := by
  simp only [Finset.mem_union, mem_block] at hv
  have htdiv : t / p.T = j := by
    have h1 : j ≤ t / p.T := (Nat.le_div_iff_mul_le p.hT_pos).mpr ht_lo
    have h2 : t / p.T < j + 1 := (Nat.div_lt_iff_lt_mul p.hT_pos).mpr ht_hi
    omega
  have hinterval : intervalIndex p t = j + 1 := by
    unfold intervalIndex; rw [htdiv]
  by_cases hj : j % 2 = 0
  · -- j even: graph = snapshot1 (false/even anchors)
    have hpar : intervalIndex p t % 2 ≠ 0 := by rw [hinterval]; omega
    have hgraph : (lowerBoundGraph p).snapshot t = snapshot1 p := by
      simp [lowerBoundGraph, hpar]
    have ha_parity : a.val % 2 = parityNat false := by
      show a.val % 2 = 0; rw [ha]; exact hj
    have hactive : activeAnchor p false v.1 = a :=
      (activeAnchor_eq_iff_eq_or_succ p false a v.1 ha_parity).mpr hv
    simp only [TemporalGraph.neighborFinset, hgraph, snapshot1, SimpleGraph.neighborFinset_eq_filter]
    rw [snapshot_neighborFinset p false v, hactive]
  · -- j odd: graph = snapshot0 (true/odd anchors)
    have hpar : intervalIndex p t % 2 = 0 := by rw [hinterval]; omega
    have hgraph : (lowerBoundGraph p).snapshot t = snapshot0 p := by
      simp [lowerBoundGraph, hpar]
    have ha_parity : a.val % 2 = parityNat true := by
      show a.val % 2 = 1; rw [ha]; omega
    have hactive : activeAnchor p true v.1 = a :=
      (activeAnchor_eq_iff_eq_or_succ p true a v.1 ha_parity).mpr hv
    simp only [TemporalGraph.neighborFinset, hgraph, snapshot0, SimpleGraph.neighborFinset_eq_filter]
    rw [snapshot_neighborFinset p true v, hactive]

theorem lowerBoundGraph_fixedDegrees (p : Params) : FixedDegrees (lowerBoundGraph p) := by
  refine ⟨?_, ?_⟩
  · intro v t₁ t₂
    rw [lowerBoundGraph_degree, lowerBoundGraph_degree]
  · intro v t
    rw [lowerBoundGraph_degree]
    have hk : 0 < p.k := p.hk_pos
    omega

theorem card_vertexSet (p : Params) : Fintype.card (VertexSet p) = p.k * p.z := by
  change Fintype.card (Fin p.z × Fin p.k) = p.k * p.z
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

/-- A set `S` is a *contiguous arc* if it is a consecutive run of `block`s:
`S = block b ∪ block (b+1) ∪ … ∪ block (b+m-1)` for some starting block `b` and length `m ≤ z`.
Used in the lower-bound absorption proof to track the shape of the minority set. -/
def IsContiguousArc (p : Params) (S : Finset (VertexSet p)) : Prop :=
  ∃ (b : Fin p.z) (m : ℕ), m ≤ p.z ∧
    S = (Finset.range m).biUnion fun i =>
      block p ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩

end TemporalGraph.VoterProcess.LowerBound

end

/-! ### TemporalGraph.Regular -/

section

/-! ## Regular-graph-specific conductance theorems

Theorems for temporal graphs where all vertices have the same degree
at all times (using the `hregular` hypothesis).

## Main results

- `volume_eq_card_mul_deg_of_regular` — Vol(S) = |S| · deg for regular graphs.
- `relativeVolume_eq_card_ratio_of_regular` — π(S) = |S| / |V| for regular graphs.
- `mem_admissibleCuts_of_nonempty_of_two_mul_card_le_of_regular` — Nonempty sets of size ≤ |V|/2 are admissible cuts in regular graphs.
-/


open Finset
open scoped BigOperators


namespace TemporalGraph

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

theorem volume_eq_card_mul_deg_of_regular
    (G : TemporalGraph V)
    (hregular : ∀ u v : V, deg G u = deg G v)
    (S : Finset V) :
    volume G 0 S = S.card * deg G (Classical.choice ‹Nonempty V›) := by
  let v0 : V := Classical.choice ‹Nonempty V›
  simp only [TemporalGraph.volume, SimpleGraph.volume]
  calc ∑ v ∈ S, (G.snapshot 0).degree v
        = ∑ v ∈ S, deg G v0 :=
          Finset.sum_congr rfl (fun v _ => hregular v v0)
    _ = S.card * deg G v0 := by simp

end TemporalGraph

end

/-! ### TemporalGraph.Basic -/

section

/-! ## Temporal graph: basic theorems

Lemmas about edges, volume, and the `FixedDegrees` property. -/


open Finset
open scoped BigOperators


namespace TemporalGraph

/-- For a fixed-degree temporal graph the volume is time-independent. -/
theorem volume_fixed {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraph V) (hfix : FixedDegrees G) (S : Finset V)
    (t₁ t₂ : ℕ) :
    volume G t₁ S = volume G t₂ S := by
  simp only [TemporalGraph.volume, SimpleGraph.volume]
  exact Finset.sum_congr rfl (fun v _ => hfix.1 v t₁ t₂)

end TemporalGraph

namespace TemporalGraphFixedDegree

end TemporalGraphFixedDegree

end

/-! ### SimpleGraph.Conductance -/

section

/-! ## Conductance of a vertex set in a simple graph

Defines `SimpleGraph.setConductance`, the conductance `φ(S) = e(S, S̄)/Vol(S)`
of a vertex subset `S` of a finite simple graph `G`.

## Main results

- `setConductance G S` — `φ(S) = e(S, S̄)/Vol(S)`.
- `admissibleCuts G` — sets `S` with `0 < Vol(S) ≤ Vol(V)/2`.
- `edgesBetween_univ_eq_volume` — `e(S, V) = Vol(S)`.
- `setConductance_nonneg`, `setConductance_le_one` — `0 ≤ φ(S) ≤ 1`.
-/


open Finset


namespace SimpleGraph

/-- \label{eq:set-conductance-at-time}

Conductance of `S` in `G`: `φ(S) = e(S, S̄)/Vol(S)`. And `φ(S) = 0` if `Vol(S) = 0`. -/
def setConductance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℝ :=
  (G.edgesBetween S (Finset.univ \ S) : ℝ) / (G.volume S : ℝ)

theorem setConductance_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : 0 ≤ G.setConductance S := by
  unfold setConductance
  positivity

end SimpleGraph

end

/-! ### LowerBound.ConductanceBound -/

section

/-! ## Lower bound on cumulative conductance for the clique construction

Formalizes {lem:clique-lower-bound-conductance} from §4.

## Main results

- `clique_lower_bound_conductance`: for any subset `S` with `|S| ≤ n/2`,
  the cumulative conductance over a window of length `3T` is at least `T/(4z)`.
-/


open Finset
open scoped BigOperators


namespace TemporalGraph.VoterProcess.LowerBound

/-! ### Case 1: every block has at most k/2 vertices in S -/

/-- The two consecutive blocks `block p a` and `block p (a+1)` are distinct.
This re-derives the cyclic argument from `snapshot_degree` for a public name. -/
private lemma block_succ_ne_aux (p : Params) (a : Fin p.z) : a ≠ a + 1 := by
  intro h
  have hz2 : 2 ≤ p.z := p.hz_two_le
  have hval : ((a.val + 1) % p.z) = a.val := by
    simpa [Fin.val_add] using congrArg Fin.val h.symm
  by_cases hlt : a.val + 1 < p.z
  · have : a.val + 1 = a.val := by
      simp [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have hz_eq : a.val + 1 = p.z := by omega
    have hzero : (a.val + 1) % p.z = 0 := by simp [hz_eq]
    have ha0 : a.val = 0 := by
      rw [hzero] at hval
      exact hval.symm
    omega

/-- Forward direction of `activeAnchor_eq_iff_eq_or_succ`, but stated without
relying on the private parity hypothesis: if `activeAnchor p odd i = a` then
either `i = a` or `i = a + 1` (in `Fin p.z`).

Re-derived locally because the original lemma is private to `Defs.lean`. -/
private lemma activeAnchor_imp_eq_or_succ
    (p : Params) (odd : Bool) (i a : Fin p.z)
    (h : activeAnchor p odd i = a) :
    i = a ∨ i = a + 1 := by
  unfold activeAnchor at h
  by_cases hi : i.val % 2 = (cond odd 1 0 : ℕ)
  · -- `parityNat odd = cond odd 1 0`; `activeAnchor` returns `i`, so `i = a`.
    left
    cases odd
    · -- odd = false
      simp at hi
      simpa [hi, parityNat] using h
    · -- odd = true
      simp at hi
      simpa [hi, parityNat] using h
  · right
    cases odd
    · -- odd = false
      simp at hi
      have h' : i + (-1) = a := by simpa [hi, parityNat] using h
      rw [← h']; simp [add_assoc]
    · -- odd = true
      simp at hi
      have h' : i + (-1) = a := by simpa [hi, parityNat] using h
      rw [← h']; simp [add_assoc]

/-- Generic snapshot bound: for each vertex `u ∈ S`, the number of `S`-neighbours
of `u` in a snapshot with parity `odd` is at most `p.k - 1`. The conclusion is
stated using `Classical.decPred` to be independent of the snapshot's particular
`DecidableRel`.

We state it as a bound on the cardinality of `{w ∈ S : ActiveAnchor agreement
between u and w}` because that is what we actually use. -/
private lemma snapshot_filter_card_le
    (p : Params) (odd : Bool)
    (S : Finset (VertexSet p))
    (hcase1 : ∀ x : Fin p.z, 2 * (S.filter (fun v => v.1 = x)).card ≤ p.k)
    {u : VertexSet p} (huS : u ∈ S) :
    (S.filter (fun w =>
        u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1)).card ≤
      p.k - 1 := by
  classical
  let a : Fin p.z := activeAnchor p odd u.1
  have ha_ne : a ≠ a + 1 := block_succ_ne_aux p a
  -- `activeAnchor p odd u.1 = a` is reflexive (definitional).
  have hu_self : activeAnchor p odd u.1 = a := rfl
  -- Step 1: `S.filter (...) ⊆ (S ∩ (block p a ∪ block p (a+1))).erase u`
  have hsubset :
      S.filter (fun w =>
          u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1) ⊆
        (S ∩ (block p a ∪ block p (a + 1))).erase u := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwS, h1, h2⟩
    have hwa : activeAnchor p odd w.1 = a := h2.symm
    have hw_or : w.1 = a ∨ w.1 = a + 1 :=
      activeAnchor_imp_eq_or_succ p odd w.1 a hwa
    refine Finset.mem_erase.mpr ⟨h1.symm, Finset.mem_inter.mpr ⟨hwS, ?_⟩⟩
    rw [Finset.mem_union, mem_block, mem_block]
    exact hw_or
  -- Step 2: bound the cardinality of `S ∩ (block p a ∪ block p (a+1))`
  have hdisj : Disjoint (S ∩ block p a) (S ∩ block p (a + 1)) := by
    apply Finset.disjoint_left.mpr
    intro w hw1 hw2
    have hwa : w.1 = a := (mem_block p a w).mp (Finset.mem_inter.mp hw1).2
    have hwa1 : w.1 = a + 1 := (mem_block p (a + 1) w).mp (Finset.mem_inter.mp hw2).2
    exact ha_ne (hwa.symm.trans hwa1)
  have hSa_eq : S ∩ block p a = S.filter (fun v => v.1 = a) := by
    ext w; simp [Finset.mem_inter, mem_block, Finset.mem_filter]
  have hSa1_eq : S ∩ block p (a + 1) = S.filter (fun v => v.1 = a + 1) := by
    ext w; simp [Finset.mem_inter, mem_block, Finset.mem_filter]
  have hSa_card : 2 * (S ∩ block p a).card ≤ p.k := by
    rw [hSa_eq]; exact hcase1 a
  have hSa1_card : 2 * (S ∩ block p (a + 1)).card ≤ p.k := by
    rw [hSa1_eq]; exact hcase1 (a + 1)
  have hcard_inter :
      (S ∩ (block p a ∪ block p (a + 1))).card =
        (S ∩ block p a).card + (S ∩ block p (a + 1)).card := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisj]
  have hcard_le : (S ∩ (block p a ∪ block p (a + 1))).card ≤ p.k := by
    rw [hcard_inter]; omega
  -- Step 3: `u ∈ S ∩ (block p a ∪ block p (a+1))`
  have hu_pair : u.1 = a ∨ u.1 = a + 1 :=
    activeAnchor_imp_eq_or_succ p odd u.1 a hu_self
  have hu_mem_union : u ∈ block p a ∪ block p (a + 1) := by
    rw [Finset.mem_union, mem_block, mem_block]; exact hu_pair
  have hu_mem_inter : u ∈ S ∩ (block p a ∪ block p (a + 1)) :=
    Finset.mem_inter.mpr ⟨huS, hu_mem_union⟩
  -- Step 4: combine
  have hcard_filter_le :
      (S.filter (fun w =>
          u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1)).card ≤
        ((S ∩ (block p a ∪ block p (a + 1))).erase u).card :=
    Finset.card_le_card hsubset
  rw [Finset.card_erase_of_mem hu_mem_inter] at hcard_filter_le
  have hpos : 1 ≤ (S ∩ (block p a ∪ block p (a + 1))).card :=
    Finset.card_pos.mpr ⟨u, hu_mem_inter⟩
  omega

/-- In Case 1, when every block has `|S ∩ V_x| ≤ k/2`, each snapshot partitions `V`
into `z/2` cliques of size `2k`, each with `|S ∩ clique| ≤ k`.
By `static_clique_conductance`, every clique contributes conductance `≥ 1/2`,
so the overall conductance at any time `t` is `≥ 1/2`. -/
lemma case1_conductance_ge_half
    (p : Params) (hk : 1 ≤ p.k) (t : ℕ)
    (S : Finset (VertexSet p))
    (hS_nonempty : S.Nonempty)
    (hcase1 : ∀ x : Fin p.z, 2 * (S.filter (fun v => v.1 = x)).card ≤ p.k) :
    (1 / 2 : ℝ) ≤ ((lowerBoundGraph p).snapshot t).setConductance S := by
  classical
  -- Step A: volume of `S` is `|S| * (2k - 1)`.
  have hvol_nat :
      TemporalGraph.volume (lowerBoundGraph p) t S = S.card * (2 * p.k - 1) := by
    have hreg :
        ∀ u v : VertexSet p,
          TemporalGraph.deg (lowerBoundGraph p) u =
            TemporalGraph.deg (lowerBoundGraph p) v := by
      intro u v
      simp [TemporalGraph.deg, lowerBoundGraph_degree]
    have hne : Nonempty (VertexSet p) := inferInstance
    calc TemporalGraph.volume (lowerBoundGraph p) t S
        = TemporalGraph.volume (lowerBoundGraph p) 0 S :=
            TemporalGraph.volume_fixed (lowerBoundGraph p)
              (lowerBoundGraph_fixedDegrees p) S t 0
      _ = S.card * TemporalGraph.deg (lowerBoundGraph p)
            (Classical.choice hne) :=
            TemporalGraph.volume_eq_card_mul_deg_of_regular
              (lowerBoundGraph p) hreg S
      _ = S.card * (2 * p.k - 1) := by
            congr 1
            simp [TemporalGraph.deg, lowerBoundGraph_degree]
  -- Auxiliary: characterize the adjacency at time `t` in terms of `activeAnchor` for some `odd`.
  obtain ⟨odd, hAdj⟩ : ∃ odd : Bool, ∀ u w : VertexSet p,
      ((lowerBoundGraph p).snapshot t).Adj u w ↔
        u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1 := by
    by_cases hpar : intervalIndex p t % 2 = 0
    · refine ⟨true, ?_⟩
      intro u w
      have hg : (lowerBoundGraph p).snapshot t = snapshot0 p := by
        simp [lowerBoundGraph, hpar]
      rw [hg]
      rfl
    · refine ⟨false, ?_⟩
      intro u w
      have hg : (lowerBoundGraph p).snapshot t = snapshot1 p := by
        simp [lowerBoundGraph, hpar]
      rw [hg]
      rfl
  -- Step B: per-vertex `degreeIn (univ \ S)` lower bound by `p.k`.
  -- Express `degreeIn u N` of `lowerBoundGraph` via classical decidability so we can
  -- rewrite using `hAdj`.
  classical
  have hdegIn_classical :
      ∀ (N : Finset (VertexSet p)) (u : VertexSet p),
        TemporalGraph.degreeIn (lowerBoundGraph p) t u N =
          (N.filter
            (fun w => u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1)).card := by
    intro N u
    -- Both sides equal `(N.filter (((lowerBoundGraph p).snapshot t).Adj u)).card` and
    -- the filter on RHS is just a re-expression of that under `hAdj`.
    show ((N).filter (fun w => ((lowerBoundGraph p).snapshot t).Adj u w)).card = _
    -- Use `Finset.card_congr` via filter equality (with classical decidability).
    have hfilter_eq :
        (N.filter (fun w => ((lowerBoundGraph p).snapshot t).Adj u w) : Finset _) =
          N.filter
            (fun w => u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1) := by
      apply Finset.filter_congr
      intro w _
      exact hAdj u w
    rw [hfilter_eq]
  have hper_vertex :
      ∀ u ∈ S,
        p.k ≤ TemporalGraph.degreeIn (lowerBoundGraph p) t u (Finset.univ \ S) := by
    intro u huS
    have hdeg : TemporalGraph.degree (lowerBoundGraph p) t u = 2 * p.k - 1 :=
      lowerBoundGraph_degree p t u
    have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
    -- Express `degree u = (Finset.univ.filter ...)` in classical form.
    have hdeg_classical :
        TemporalGraph.degree (lowerBoundGraph p) t u =
          (Finset.univ.filter
            (fun w => u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1)).card := by
      have h1 : TemporalGraph.degree (lowerBoundGraph p) t u =
                  (Finset.univ.filter
                    (fun w => ((lowerBoundGraph p).snapshot t).Adj u w)).card := by
        show ((lowerBoundGraph p).snapshot t).degree u = _
        rw [SimpleGraph.degree]
        congr 1
        ext w
        simp [SimpleGraph.mem_neighborFinset]
      rw [h1]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hAdj u w
    -- Now split `Finset.univ = S ∪ (univ \ S)` via cardinality.
    have hcard_univ_split :
        (Finset.univ.filter
          (fun w => u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1)).card =
          (S.filter
            (fun w => u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1)).card +
          ((Finset.univ \ S).filter
            (fun w => u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1)).card := by
      have hfilter_union :
          Finset.univ.filter
              (fun w => u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1) =
            S.filter
                (fun w => u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1) ∪
              (Finset.univ \ S).filter
                (fun w => u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, Finset.mem_sdiff,
          true_and]
        constructor
        · intro ⟨hne, heq⟩
          by_cases hwS : w ∈ S
          · exact Or.inl ⟨hwS, hne, heq⟩
          · exact Or.inr ⟨hwS, hne, heq⟩
        · rintro (⟨_, hne, heq⟩ | ⟨_, hne, heq⟩)
          · exact ⟨hne, heq⟩
          · exact ⟨hne, heq⟩
      rw [hfilter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    have hin_le :
        (S.filter (fun w =>
          u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1)).card ≤ p.k - 1 :=
      snapshot_filter_card_le p odd S hcase1 huS
    rw [hdegIn_classical (Finset.univ \ S) u]
    have htotal : 2 * p.k - 1 =
        (S.filter (fun w =>
          u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1)).card +
        ((Finset.univ \ S).filter (fun w =>
          u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1)).card := by
      rw [← hdeg, hdeg_classical, hcard_univ_split]
    omega
  -- Step C: edgesBetween decomposes as a sum of degreeIn over `S`.
  have hcut_sum :
      TemporalGraph.edgesBetween (lowerBoundGraph p) t S (Finset.univ \ S) =
        ∑ u ∈ S, TemporalGraph.degreeIn (lowerBoundGraph p) t u (Finset.univ \ S) := by
    show ((S ×ˢ (Finset.univ \ S)).filter
            (fun p' => ((lowerBoundGraph p).snapshot t).Adj p'.1 p'.2)).card =
          ∑ u ∈ S, ((Finset.univ \ S).filter
            (fun w => ((lowerBoundGraph p).snapshot t).Adj u w)).card
    simp only [Finset.card_filter]
    exact Finset.sum_product' S (Finset.univ \ S)
      (fun u v => if ((lowerBoundGraph p).snapshot t).Adj u v then 1 else 0)
  -- Step D: edgesBetween ≥ |S| * p.k.
  have hcut_ge : S.card * p.k ≤
      TemporalGraph.edgesBetween (lowerBoundGraph p) t S (Finset.univ \ S) := by
    rw [hcut_sum]
    calc S.card * p.k = ∑ _u ∈ S, p.k := by
            rw [Finset.sum_const]; ring
      _ ≤ ∑ u ∈ S, TemporalGraph.degreeIn (lowerBoundGraph p) t u (Finset.univ \ S) :=
            Finset.sum_le_sum hper_vertex
  -- Step E: assemble the final ratio.
  unfold SimpleGraph.setConductance
  rw [show ((lowerBoundGraph p).snapshot t).volume S = S.card * (2 * p.k - 1) from hvol_nat]
  have hScard_pos : 0 < S.card := Finset.card_pos.mpr hS_nonempty
  have h2k1_pos : 0 < 2 * p.k - 1 := by omega
  have hden_pos_nat : 0 < S.card * (2 * p.k - 1) := Nat.mul_pos hScard_pos h2k1_pos
  have hden_pos : (0 : ℝ) < ((S.card * (2 * p.k - 1) : ℕ) : ℝ) := by
    exact_mod_cast hden_pos_nat
  refine (le_div_iff₀ hden_pos).2 ?_
  -- We need: (S.card * (2 * p.k - 1)) * (1 / 2) ≤ edgesBetween
  -- It suffices to show: S.card * (2 * p.k - 1) ≤ 2 * edgesBetween.
  have hineq_nat :
      S.card * (2 * p.k - 1) ≤ 2 * (S.card * p.k) := by
    have hle : 2 * p.k - 1 ≤ 2 * p.k := by omega
    calc S.card * (2 * p.k - 1) ≤ S.card * (2 * p.k) := Nat.mul_le_mul_left _ hle
      _ = 2 * (S.card * p.k) := by ring
  have h1 : ((S.card * (2 * p.k - 1) : ℕ) : ℝ) ≤
            ((2 * (S.card * p.k) : ℕ) : ℝ) := by exact_mod_cast hineq_nat
  have h2 : ((S.card * p.k : ℕ) : ℝ) ≤
            ((TemporalGraph.edgesBetween (lowerBoundGraph p) t S (Finset.univ \ S) : ℕ) : ℝ) := by
    exact_mod_cast hcut_ge
  have hpush : ((2 * (S.card * p.k) : ℕ) : ℝ) = 2 * ((S.card * p.k : ℕ) : ℝ) := by
    push_cast; ring
  rw [hpush] at h1
  linarith

/-! ### Case 2: some block has more than k/2 vertices in S -/

/-- Partition identity: `S.card = ∑ i : Fin p.z, |S.filter (·.1 = i)|`.
The fibers of `Prod.fst` over a vertex set partition `S`. -/
private lemma sum_filter_fst_card_eq_card
    (p : Params) (S : Finset (VertexSet p)) :
    ∑ i : Fin p.z, (S.filter (fun v => v.1 = i)).card = S.card := by
  classical
  exact (Finset.card_eq_sum_card_fiberwise
      (f := fun v : VertexSet p => v.1) (s := S) (t := Finset.univ)
      (fun a _ => Finset.mem_univ _)).symm

/-- Pigeonhole + cyclic IVT: in Case 2, there exists ℓ : Fin p.z with
`2 * |S ∩ V_ℓ| ≤ p.k < 2 * |S ∩ V_{ℓ+1}|`. -/
lemma case2_pigeonhole
    (p : Params) (S : Finset (VertexSet p))
    (hS_card_le : 2 * S.card ≤ Fintype.card (VertexSet p))
    (hcase2 : ∃ x : Fin p.z, p.k < 2 * (S.filter (fun v => v.1 = x)).card) :
    ∃ ℓ : Fin p.z,
      2 * (S.filter (fun v => v.1 = ℓ)).card ≤ p.k ∧
      p.k < 2 * (S.filter (fun v => v.1 = ℓ + 1)).card := by
  classical
  -- Step 1: find a "light" block y₀ with 2 * |S ∩ V_{y₀}| ≤ p.k.
  have hcard_eq : ∑ i : Fin p.z, (S.filter (fun v => v.1 = i)).card = S.card :=
    sum_filter_fst_card_eq_card p S
  have hSV : Fintype.card (VertexSet p) = p.k * p.z := card_vertexSet p
  have hexists_light :
      ∃ y : Fin p.z, 2 * (S.filter (fun v => v.1 = y)).card ≤ p.k := by
    by_contra hall
    push Not at hall
    -- All blocks heavy: ∀ i, p.k < 2 * |S ∩ V_i|, so ∀ i, p.k + 1 ≤ 2 * |S ∩ V_i|.
    have hallk : ∀ i : Fin p.z, p.k + 1 ≤ 2 * (S.filter (fun v => v.1 = i)).card :=
      fun i => Nat.succ_le_of_lt (hall i)
    have hsum_lower :
        ∑ i : Fin p.z, (p.k + 1) ≤
          ∑ i : Fin p.z, 2 * (S.filter (fun v => v.1 = i)).card :=
      Finset.sum_le_sum (fun i _ => hallk i)
    have hsum_left : ∑ _i : Fin p.z, (p.k + 1) = (p.k + 1) * p.z := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    have hsum_right :
        ∑ i : Fin p.z, 2 * (S.filter (fun v => v.1 = i)).card =
          2 * S.card := by
      rw [← Finset.mul_sum, hcard_eq]
    rw [hsum_left, hsum_right] at hsum_lower
    -- (p.k + 1) * p.z ≤ 2 * S.card ≤ p.k * p.z, contradiction.
    have : (p.k + 1) * p.z ≤ p.k * p.z := by
      calc (p.k + 1) * p.z ≤ 2 * S.card := hsum_lower
        _ ≤ Fintype.card (VertexSet p) := hS_card_le
        _ = p.k * p.z := hSV
    have hz_pos : 0 < p.z := p.hz_pos
    nlinarith
  obtain ⟨y₀, hy₀⟩ := hexists_light
  obtain ⟨x₀, hx₀⟩ := hcase2
  -- Step 2: cyclic IVT.
  -- Define T_light : Finset (Fin p.z) and orbit-induct.
  let T_light : Finset (Fin p.z) :=
    Finset.univ.filter (fun i => 2 * (S.filter (fun v => v.1 = i)).card ≤ p.k)
  -- We need: ∃ ℓ ∈ T_light with (ℓ + 1) ∉ T_light.
  by_contra hno
  push Not at hno
  -- hno : ∀ ℓ, 2 * |S ∩ V_ℓ| ≤ p.k → ¬ (p.k < 2 * |S ∩ V_{ℓ+1}|)
  -- i.e., ∀ ℓ ∈ T_light, ℓ + 1 ∈ T_light.
  have hclosed : ∀ ℓ : Fin p.z,
      2 * (S.filter (fun v => v.1 = ℓ)).card ≤ p.k →
      2 * (S.filter (fun v => v.1 = ℓ + 1)).card ≤ p.k := by
    intro ℓ hℓ
    have := hno ℓ hℓ
    omega
  -- Orbit: define iteration via `Fin.ofNat p.z n`. T_light is closed under step,
  -- so iterating from y₀ gives all of Fin p.z, contradicting x₀ ∉ T_light.
  have horbit : ∀ n : ℕ,
      2 * (S.filter (fun v => v.1 = y₀ + Fin.ofNat p.z n)).card ≤ p.k := by
    intro n
    induction n with
    | zero =>
      have h0 : (Fin.ofNat p.z 0) = (0 : Fin p.z) := rfl
      rw [h0, add_zero]
      exact hy₀
    | succ n ih =>
      have hstep := hclosed (y₀ + Fin.ofNat p.z n) ih
      have hcast : (Fin.ofNat p.z (n + 1) : Fin p.z) = Fin.ofNat p.z n + 1 := by
        apply Fin.ext
        simp only [Fin.ofNat, Fin.val_add, Fin.val_one']
        rw [Nat.add_mod]
      rw [hcast, ← add_assoc]
      exact hstep
  -- Specialize at n = (x₀ - y₀).val to derive contradiction.
  have hcast_eq : Fin.ofNat p.z (x₀ - y₀).val = x₀ - y₀ := by
    apply Fin.ext
    simp only [Fin.ofNat]
    exact Nat.mod_eq_of_lt (x₀ - y₀).isLt
  have hx0_orbit : y₀ + Fin.ofNat p.z (x₀ - y₀).val = x₀ := by
    rw [hcast_eq]
    -- y₀ + (x₀ - y₀) = x₀ in Fin p.z (additive group)
    have : y₀ + (x₀ - y₀) = x₀ := by
      rw [add_comm]; exact sub_add_cancel x₀ y₀
    exact this
  have hxlight : 2 * (S.filter (fun v => v.1 = x₀)).card ≤ p.k := by
    have h := horbit (x₀ - y₀).val
    rw [hx0_orbit] at h
    exact h
  omega

/-- For `t` in the sub-interval `Icc ((m-1)*p.T) (m*p.T - 1)` (with `m ≥ 1`),
the interval index equals `m`. -/
private lemma intervalIndex_of_mem
    (p : Params) (m t : ℕ) (hm : 1 ≤ m)
    (h₁ : (m - 1) * p.T ≤ t) (h₂ : t ≤ m * p.T - 1) :
    intervalIndex p t = m := by
  unfold intervalIndex
  have hT_pos : 0 < p.T := p.hT_pos
  have hlt : t < m * p.T := by
    have hm1 : 1 ≤ m * p.T := Nat.one_le_iff_ne_zero.mpr (by
      intro h
      have hm0 : m = 0 ∨ p.T = 0 := by
        rcases Nat.mul_eq_zero.mp h with h | h
        · exact Or.inl h
        · exact Or.inr h
      rcases hm0 with h | h
      · omega
      · omega)
    omega
  have hge : (m - 1) * p.T ≤ t := h₁
  have hdiv : t / p.T = m - 1 := by
    apply Nat.div_eq_of_lt_le
    · -- (m - 1) * p.T ≤ t
      exact hge
    · -- t < (m - 1 + 1) * p.T = m * p.T
      have : (m - 1 + 1) * p.T = m * p.T := by
        congr 1; omega
      rw [this]
      exact hlt
  rw [hdiv]
  omega

/-- The main per-step bound for Case 2: at any time `t` in the chosen sub-interval
`Icc ((m-1)*p.T) (m*p.T - 1)` with `m % 2 ≠ ℓ.val % 2` and the cyclic boundary at ℓ,
the conductance is at least `1 / (4 * p.z)`. -/
lemma case2_per_step_bound
    (p : Params) (hk : 1 ≤ p.k) (m : ℕ) (hm : 1 ≤ m)
    (S : Finset (VertexSet p))
    (hS_card_le : 2 * S.card ≤ Fintype.card (VertexSet p))
    (ℓ : Fin p.z)
    (hℓ_light : 2 * (S.filter (fun v => v.1 = ℓ)).card ≤ p.k)
    (hℓ_heavy : p.k < 2 * (S.filter (fun v => v.1 = ℓ + 1)).card)
    (hpar : m % 2 ≠ ℓ.val % 2)
    (t : ℕ) (h₁ : (m - 1) * p.T ≤ t) (h₂ : t ≤ m * p.T - 1) :
    (1 : ℝ) / (4 * p.z) ≤ ((lowerBoundGraph p).snapshot t).setConductance S := by
  classical
  -- Derive interval index.
  have hidx : intervalIndex p t = m := intervalIndex_of_mem p m t hm h₁ h₂
  -- Compute parity of (ℓ + 1).val: we have ((ℓ + 1).val % 2 = (ℓ.val + 1) % 2),
  -- using p.z even.
  have hsucc_parity : ((ℓ + 1).val % 2) = ((ℓ.val + 1) % 2) := by
    calc ((ℓ + 1).val % 2)
        = (((ℓ.val + 1) % p.z) % 2) := by simp [Fin.val_add]
      _ = ((ℓ.val + 1) % 2) := by rw [Nat.mod_mod_of_dvd _ p.hz_even]
  -- Choose `odd : Bool` so adjacency is `snapshotAdj p odd`, and prove anchor
  -- equalities directly from the case.
  obtain ⟨odd, hAdj, ha_ℓ, ha_ℓ1⟩ : ∃ odd : Bool,
      (∀ u w : VertexSet p,
        ((lowerBoundGraph p).snapshot t).Adj u w ↔
          u ≠ w ∧ activeAnchor p odd u.1 = activeAnchor p odd w.1) ∧
      activeAnchor p odd ℓ = ℓ ∧ activeAnchor p odd (ℓ + 1) = ℓ := by
    by_cases hm2 : m % 2 = 0
    · -- m even: graph = snapshot0 (odd anchors); odd = true.
      -- m % 2 = 0 ≠ ℓ.val % 2 means ℓ.val % 2 = 1.
      have hℓ1 : ℓ.val % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one ℓ.val with h0 | h1
        · exfalso; apply hpar; rw [hm2, h0]
        · exact h1
      have hℓ1_succ : (ℓ + 1).val % 2 = 0 := by
        rw [hsucc_parity]; omega
      refine ⟨true, ?_, ?_, ?_⟩
      · intro u w
        have hpar' : intervalIndex p t % 2 = 0 := by rw [hidx]; exact hm2
        have hg : (lowerBoundGraph p).snapshot t = snapshot0 p := by
          simp [lowerBoundGraph, hpar']
        rw [hg]; rfl
      · -- activeAnchor p true ℓ = ℓ via `imp_eq_or_succ` reverse plus parity.
        -- Use that `activeAnchor` returns ℓ iff `ℓ.val % 2 = 1` (which we have).
        -- Compute via reduction: activeAnchor unfolds to if-then-else.
        have : activeAnchor p true ℓ = if ℓ.val % 2 = 1 then ℓ else ℓ + (-1) := rfl
        rw [this, if_pos hℓ1]
      · -- activeAnchor p true (ℓ + 1) = ℓ via similar computation.
        have : activeAnchor p true (ℓ + 1) =
            if (ℓ + 1).val % 2 = 1 then (ℓ + 1) else (ℓ + 1) + (-1) := rfl
        rw [this]
        have hne_one : (0 : ℕ) ≠ 1 := by decide
        rw [if_neg (by rw [hℓ1_succ]; exact hne_one)]
        -- Goal: (ℓ + 1) + (-1) = ℓ
        rw [add_assoc, add_neg_cancel, add_zero]
    · -- m odd: graph = snapshot1 (even anchors); odd = false.
      -- m % 2 = 1 ≠ ℓ.val % 2 means ℓ.val % 2 = 0.
      have hm1 : m % 2 = 1 := by omega
      have hℓ0 : ℓ.val % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one ℓ.val with h0 | h1
        · exact h0
        · exfalso; apply hpar; rw [hm1, h1]
      have hℓ0_succ : (ℓ + 1).val % 2 = 1 := by
        rw [hsucc_parity]; omega
      refine ⟨false, ?_, ?_, ?_⟩
      · intro u w
        have hpar' : intervalIndex p t % 2 ≠ 0 := by rw [hidx]; exact hm2
        have hg : (lowerBoundGraph p).snapshot t = snapshot1 p := by
          simp [lowerBoundGraph, hpar']
        rw [hg]; rfl
      · -- activeAnchor p false ℓ = ℓ.
        have : activeAnchor p false ℓ = if ℓ.val % 2 = 0 then ℓ else ℓ + (-1) := rfl
        rw [this, if_pos hℓ0]
      · -- activeAnchor p false (ℓ + 1) = ℓ.
        have : activeAnchor p false (ℓ + 1) =
            if (ℓ + 1).val % 2 = 0 then (ℓ + 1) else (ℓ + 1) + (-1) := rfl
        rw [this]
        have hne_zero : (1 : ℕ) ≠ 0 := by decide
        rw [if_neg (by rw [hℓ0_succ]; exact hne_zero)]
        rw [add_assoc, add_neg_cancel, add_zero]
  -- Define C = block p ℓ ∪ block p (ℓ+1); |C| = 2 * p.k.
  set C : Finset (VertexSet p) := block p ℓ ∪ block p (ℓ + 1) with hC_def
  have hCdisj : Disjoint (block p ℓ) (block p (ℓ + 1)) :=
    block_disjoint p (block_succ_ne_aux p ℓ)
  have hCcard : C.card = 2 * p.k := by
    rw [hC_def, Finset.card_union_of_disjoint hCdisj, card_block, card_block, two_mul]
  -- Clique fact: any two distinct vertices of C are adjacent at time t.
  have hclique : ∀ u ∈ C, ∀ w ∈ C, u ≠ w → ((lowerBoundGraph p).snapshot t).Adj u w := by
    intro u hu w hw hne
    rw [hAdj]
    refine ⟨hne, ?_⟩
    -- u.1 = ℓ ∨ u.1 = ℓ+1, similarly for w. In all cases, anchors agree.
    have hu_or : u.1 = ℓ ∨ u.1 = ℓ + 1 := by
      rcases Finset.mem_union.mp hu with h | h
      · exact Or.inl ((mem_block p ℓ u).mp h)
      · exact Or.inr ((mem_block p (ℓ + 1) u).mp h)
    have hw_or : w.1 = ℓ ∨ w.1 = ℓ + 1 := by
      rcases Finset.mem_union.mp hw with h | h
      · exact Or.inl ((mem_block p ℓ w).mp h)
      · exact Or.inr ((mem_block p (ℓ + 1) w).mp h)
    have ha_u : activeAnchor p odd u.1 = ℓ := by
      rcases hu_or with h | h
      · rw [h]; exact ha_ℓ
      · rw [h]; exact ha_ℓ1
    have ha_w : activeAnchor p odd w.1 = ℓ := by
      rcases hw_or with h | h
      · rw [h]; exact ha_ℓ
      · rw [h]; exact ha_ℓ1
    rw [ha_u, ha_w]
  -- Set up X_S = S ∩ C, X_comp = C \ S.
  set X_S : Finset (VertexSet p) := S ∩ C with hX_S_def
  set X_comp : Finset (VertexSet p) := C \ S with hX_comp_def
  -- Translate filter-by-first-coord cards.
  have hSℓ_eq : S.filter (fun v => v.1 = ℓ) = S ∩ block p ℓ := by
    ext w; simp [Finset.mem_inter, mem_block, Finset.mem_filter]
  have hSℓ1_eq : S.filter (fun v => v.1 = ℓ + 1) = S ∩ block p (ℓ + 1) := by
    ext w; simp [Finset.mem_inter, mem_block, Finset.mem_filter]
  have hSℓ_card : 2 * (S ∩ block p ℓ).card ≤ p.k := by
    rw [← hSℓ_eq]; exact hℓ_light
  have hSℓ1_card : p.k < 2 * (S ∩ block p (ℓ + 1)).card := by
    rw [← hSℓ1_eq]; exact hℓ_heavy
  -- X_S = (S ∩ block ℓ) ∪ (S ∩ block (ℓ+1)).
  have hX_S_eq : X_S = (S ∩ block p ℓ) ∪ (S ∩ block p (ℓ + 1)) := by
    rw [hX_S_def, hC_def, Finset.inter_union_distrib_left]
  have hX_S_card_low : p.k + 1 ≤ 2 * X_S.card := by
    have hdisj' : Disjoint (S ∩ block p ℓ) (S ∩ block p (ℓ + 1)) :=
      hCdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [hX_S_eq, Finset.card_union_of_disjoint hdisj']
    have h2 : 2 * ((S ∩ block p ℓ).card + (S ∩ block p (ℓ + 1)).card) =
        2 * (S ∩ block p ℓ).card + 2 * (S ∩ block p (ℓ + 1)).card := by ring
    rw [h2]
    have hineq : p.k < 2 * (S ∩ block p (ℓ + 1)).card := hSℓ1_card
    omega
  -- X_comp.card ≥ p.k / 2 (specifically 2 * X_comp.card ≥ p.k).
  -- Use that V_ℓ \ S ⊆ X_comp, and 2 * |V_ℓ \ S| = 2*p.k - 2*|S ∩ V_ℓ| ≥ p.k.
  have hVℓ_S_sub : block p ℓ \ S ⊆ X_comp := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    obtain ⟨hvℓ, hvS⟩ := hv
    rw [hX_comp_def, Finset.mem_sdiff]
    exact ⟨Finset.mem_union_left _ hvℓ, hvS⟩
  have hVℓ_S_card : (block p ℓ \ S).card = p.k - (S ∩ block p ℓ).card := by
    have hcard : (block p ℓ \ S).card = (block p ℓ).card - (S ∩ block p ℓ).card :=
      Finset.card_sdiff
    rw [hcard, card_block]
  have hX_comp_card_low : p.k ≤ 2 * X_comp.card := by
    have h1 : (block p ℓ \ S).card ≤ X_comp.card := Finset.card_le_card hVℓ_S_sub
    have h2 : 2 * (block p ℓ \ S).card ≤ 2 * X_comp.card := by omega
    rw [hVℓ_S_card] at h2
    have h3 : (S ∩ block p ℓ).card ≤ p.k := by
      calc (S ∩ block p ℓ).card ≤ (block p ℓ).card := Finset.card_le_card Finset.inter_subset_right
        _ = p.k := card_block p ℓ
    have h4 : 2 * (p.k - (S ∩ block p ℓ).card) ≥ p.k := by
      have : 2 * (S ∩ block p ℓ).card ≤ p.k := hSℓ_card
      omega
    omega
  -- edgesBetween S (univ \ S) ≥ X_S.card * X_comp.card via the clique.
  have hcut_ge : X_S.card * X_comp.card ≤
      TemporalGraph.edgesBetween (lowerBoundGraph p) t S (Finset.univ \ S) := by
    -- The product X_S ×ˢ X_comp embeds into the filter (S ×ˢ (univ\S)).filter Adj.
    -- All pairs are adjacent (clique), and X_S ⊆ S, X_comp ⊆ univ \ S.
    show X_S.card * X_comp.card ≤
      ((S ×ˢ (Finset.univ \ S)).filter
        (fun pr => ((lowerBoundGraph p).snapshot t).Adj pr.1 pr.2)).card
    rw [← Finset.card_product]
    apply Finset.card_le_card
    intro pr hpr
    rcases Finset.mem_product.mp hpr with ⟨huXS, hwXcomp⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact (Finset.mem_inter.mp (by rw [hX_S_def] at huXS; exact huXS)).1
      · -- pr.2 ∈ univ \ S: from X_comp = C \ S, so pr.2 ∉ S.
        have : pr.2 ∈ C ∧ pr.2 ∉ S := by
          rw [hX_comp_def, Finset.mem_sdiff] at hwXcomp; exact hwXcomp
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, this.2⟩
    · -- Adjacency: pr.1 ∈ X_S ⊆ C, pr.2 ∈ X_comp ⊆ C, pr.1 ≠ pr.2.
      have hu_C : pr.1 ∈ C := by
        rw [hX_S_def, Finset.mem_inter] at huXS; exact huXS.2
      have hw_C : pr.2 ∈ C := by
        rw [hX_comp_def, Finset.mem_sdiff] at hwXcomp; exact hwXcomp.1
      have hne : pr.1 ≠ pr.2 := by
        intro hEq
        have : pr.1 ∈ S := (Finset.mem_inter.mp (by rw [hX_S_def] at huXS; exact huXS)).1
        have : pr.2 ∉ S := by
          rw [hX_comp_def, Finset.mem_sdiff] at hwXcomp; exact hwXcomp.2
        rw [hX_comp_def, Finset.mem_sdiff] at hwXcomp
        rw [hEq] at huXS
        rw [hX_S_def, Finset.mem_inter] at huXS
        exact hwXcomp.2 huXS.1
      exact hclique pr.1 hu_C pr.2 hw_C hne
  -- Volume of S = |S| * (2 * p.k - 1).
  have hvol_eq : TemporalGraph.volume (lowerBoundGraph p) t S = S.card * (2 * p.k - 1) := by
    have hreg :
        ∀ u v : VertexSet p,
          TemporalGraph.deg (lowerBoundGraph p) u =
            TemporalGraph.deg (lowerBoundGraph p) v := by
      intro u v
      simp [TemporalGraph.deg, lowerBoundGraph_degree]
    have hne : Nonempty (VertexSet p) := inferInstance
    calc TemporalGraph.volume (lowerBoundGraph p) t S
        = TemporalGraph.volume (lowerBoundGraph p) 0 S :=
            TemporalGraph.volume_fixed (lowerBoundGraph p)
              (lowerBoundGraph_fixedDegrees p) S t 0
      _ = S.card * TemporalGraph.deg (lowerBoundGraph p)
            (Classical.choice hne) :=
            TemporalGraph.volume_eq_card_mul_deg_of_regular
              (lowerBoundGraph p) hreg S
      _ = S.card * (2 * p.k - 1) := by
            congr 1
            simp [TemporalGraph.deg, lowerBoundGraph_degree]
  -- Final arithmetic.
  unfold SimpleGraph.setConductance
  rw [show ((lowerBoundGraph p).snapshot t).volume S = S.card * (2 * p.k - 1) from hvol_eq]
  -- Goal: 1/(4z) ≤ edgesBetween / (|S| * (2k-1))
  -- Equivalently: |S| * (2k-1) ≤ 4z * edgesBetween.
  have hScard_pos : 0 < S.card := by
    -- S.card > 0 since some block has 2|S∩V_x| > p.k ≥ 1.
    have hpos : 0 < (S.filter (fun v => v.1 = ℓ + 1)).card := by
      have : 0 < 2 * (S.filter (fun v => v.1 = ℓ + 1)).card := by omega
      omega
    have hsub : (S.filter (fun v => v.1 = ℓ + 1)).card ≤ S.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have h2k1_pos : 0 < 2 * p.k - 1 := by omega
  have hden_pos_nat : 0 < S.card * (2 * p.k - 1) := Nat.mul_pos hScard_pos h2k1_pos
  have hden_pos : (0 : ℝ) < ((S.card * (2 * p.k - 1) : ℕ) : ℝ) := by
    exact_mod_cast hden_pos_nat
  have hpz_pos_R : (0 : ℝ) < 4 * (p.z : ℝ) := by
    have : (0 : ℝ) < (p.z : ℝ) := by exact_mod_cast p.hz_pos
    linarith
  rw [div_le_div_iff₀ hpz_pos_R hden_pos]
  -- Goal: 1 * (|S| * (2k-1)) ≤ edgesBetween * (4 * z)
  -- Move to ℕ via key inequality.
  have hSV : Fintype.card (VertexSet p) = p.k * p.z := card_vertexSet p
  -- Key ℕ inequality: S.card * (2*p.k - 1) ≤ 4 * p.z * (X_S.card * X_comp.card).
  have hkey_nat :
      S.card * (2 * p.k - 1) ≤ 4 * p.z * (X_S.card * X_comp.card) := by
    -- Step a: 2 * S.card ≤ p.k * p.z (from hS_card_le and hSV).
    have h2S : 2 * S.card ≤ p.k * p.z := by rw [← hSV]; exact hS_card_le
    -- Step b: 4 * (X_S.card * X_comp.card) ≥ (p.k + 1) * p.k from 2*X_S ≥ p.k+1, 2*X_comp ≥ p.k.
    have hprod_low : (p.k + 1) * p.k ≤ 4 * (X_S.card * X_comp.card) := by
      have h1 : (p.k + 1) * p.k ≤ (2 * X_S.card) * (2 * X_comp.card) :=
        Nat.mul_le_mul hX_S_card_low hX_comp_card_low
      have h2 : (2 * X_S.card) * (2 * X_comp.card) = 4 * (X_S.card * X_comp.card) := by ring
      linarith
    -- Step c: 2 * p.k * (2 * p.k - 1) ≤ 8 * (X_S.card * X_comp.card).
    -- We use: p.k * (2*p.k - 1) ≤ 2 * (p.k + 1) * p.k (since 2*p.k - 1 ≤ 2*(p.k+1) = 2*p.k+2).
    have hpk2 : p.k * (2 * p.k - 1) ≤ 2 * ((p.k + 1) * p.k) := by
      have hh : 2 * p.k - 1 ≤ 2 * (p.k + 1) := by omega
      have := Nat.mul_le_mul_left p.k hh
      -- p.k * (2*p.k - 1) ≤ p.k * (2 * (p.k + 1)) = 2 * ((p.k + 1) * p.k)
      have heq : p.k * (2 * (p.k + 1)) = 2 * ((p.k + 1) * p.k) := by ring
      linarith
    have hmul1 : p.k * (2 * p.k - 1) ≤ 8 * (X_S.card * X_comp.card) := by
      have h2 : 2 * ((p.k + 1) * p.k) ≤ 2 * (4 * (X_S.card * X_comp.card)) :=
        Nat.mul_le_mul_left _ hprod_low
      have heq : 2 * (4 * (X_S.card * X_comp.card)) = 8 * (X_S.card * X_comp.card) := by ring
      linarith
    -- Step d: 2 * S.card * (2k-1) ≤ p.z * (p.k * (2*p.k - 1)) ≤ p.z * (8 * (X_S * X_comp)).
    have hSk : 2 * (S.card * (2 * p.k - 1)) ≤ p.k * p.z * (2 * p.k - 1) := by
      have h := Nat.mul_le_mul_right (2 * p.k - 1) h2S
      linarith
    have hpz_mul : p.z * (p.k * (2 * p.k - 1)) ≤ p.z * (8 * (X_S.card * X_comp.card)) :=
      Nat.mul_le_mul_left _ hmul1
    have heq : p.k * p.z * (2 * p.k - 1) = p.z * (p.k * (2 * p.k - 1)) := by ring
    have hbig : 2 * (S.card * (2 * p.k - 1)) ≤ p.z * (8 * (X_S.card * X_comp.card)) := by
      calc 2 * (S.card * (2 * p.k - 1)) ≤ p.k * p.z * (2 * p.k - 1) := hSk
        _ = p.z * (p.k * (2 * p.k - 1)) := heq
        _ ≤ p.z * (8 * (X_S.card * X_comp.card)) := hpz_mul
    -- p.z * (8 * X) = 2 * (4 * p.z * X), so divide by 2.
    have heq3 : p.z * (8 * (X_S.card * X_comp.card)) =
        2 * (4 * p.z * (X_S.card * X_comp.card)) := by ring
    rw [heq3] at hbig
    linarith
  -- Cast to ℝ.
  have hcut_ℕ_le_ℝ :
      ((X_S.card * X_comp.card : ℕ) : ℝ) ≤
        ((TemporalGraph.edgesBetween (lowerBoundGraph p) t S (Finset.univ \ S) : ℕ) : ℝ) := by
    exact_mod_cast hcut_ge
  have hkey_ℝ :
      ((S.card * (2 * p.k - 1) : ℕ) : ℝ) ≤
        4 * p.z * ((X_S.card * X_comp.card : ℕ) : ℝ) := by
    have := hkey_nat
    have h1 : ((S.card * (2 * p.k - 1) : ℕ) : ℝ) ≤
        ((4 * p.z * (X_S.card * X_comp.card) : ℕ) : ℝ) := by exact_mod_cast this
    have hpush : ((4 * p.z * (X_S.card * X_comp.card) : ℕ) : ℝ) =
        4 * p.z * ((X_S.card * X_comp.card : ℕ) : ℝ) := by push_cast; ring
    rw [hpush] at h1
    exact h1
  -- Combine: |S| * (2k-1) ≤ 4z * |X_S| * |X_comp| ≤ 4z * edgesBetween.
  have hpz_pos : (0 : ℝ) ≤ 4 * (p.z : ℝ) := by positivity
  nlinarith [hcut_ℕ_le_ℝ, hkey_ℝ]

/-- \label{lem:clique-lower-bound-conductance}

General-window strengthening of `clique_lower_bound_conductance`: for any
starting time `t_start ≥ 0` and any `S` with `1 ≤ |S| ≤ n/2`, the cumulative
conductance over the window `Icc t_start (t_start + 3T - 1)` is at least
`T/(4z)`.

The proof picks `j = t_start / T + 1` (so `j ≥ 1`); the two consecutive
`T`-intervals `Icc (j*T) ((j+1)*T - 1)` and `Icc ((j+1)*T) ((j+2)*T - 1)` are
both fully contained in `Icc t_start (t_start + 3T - 1)`. By the per-step
Case 1 / Case 2 bounds, one of them already contributes at least `T/(4z)`. -/
theorem clique_lower_bound_conductance_general
    (p : Params) (hk : 1 ≤ p.k)
    (t_start : ℕ)
    (S : Finset (VertexSet p))
    (hS_nonempty : S.Nonempty)
    (hS_card_le : 2 * S.card ≤ Fintype.card (VertexSet p)) :
    (p.T : ℝ) / (4 * p.z) ≤
      ∑ t ∈ Finset.Icc t_start (t_start + 3 * p.T - 1),
        ((lowerBoundGraph p).snapshot t).setConductance S := by
  classical
  set j : ℕ := t_start / p.T + 1 with hj_def
  have hj_pos : 0 < j := by simp [hj_def]
  have hT_pos : 0 < p.T := p.hT_pos
  have hT_pos_R : (0 : ℝ) < p.T := Nat.cast_pos.mpr hT_pos
  have hz_pos_R : (0 : ℝ) < p.z := Nat.cast_pos.mpr p.hz_pos
  have hz2 : 2 ≤ p.z := p.hz_two_le
  have hz2_R : (2 : ℝ) ≤ (p.z : ℝ) := by exact_mod_cast hz2
  -- j * p.T = (t_start / p.T) * p.T + p.T
  have hjT_eq : j * p.T = t_start / p.T * p.T + p.T := by
    simp [hj_def]; ring
  -- (j + 2) * p.T = (t_start / p.T) * p.T + 3 * p.T
  have hjp2T_eq : (j + 2) * p.T = t_start / p.T * p.T + 3 * p.T := by
    simp [hj_def]; ring
  -- t_start ≤ j * p.T
  have h_lo : t_start ≤ j * p.T := by
    have h2 : t_start < t_start / p.T * p.T + p.T := Nat.lt_div_mul_add hT_pos
    omega
  -- (j+2) * p.T ≤ t_start + 3 * p.T
  have h_hi : (j + 2) * p.T ≤ t_start + 3 * p.T := by
    have h1 : t_start / p.T * p.T ≤ t_start := Nat.div_mul_le_self _ _
    omega
  -- For both m = j + 1 and m = j + 2, the T-interval Icc ((m-1)*T) (m*T - 1)
  -- is contained in Icc t_start (t_start + 3T - 1).
  have hcontain : ∀ m, j + 1 ≤ m → m ≤ j + 2 →
      Finset.Icc ((m - 1) * p.T) (m * p.T - 1) ⊆
        Finset.Icc t_start (t_start + 3 * p.T - 1) := by
    intro m hm_lo hm_hi t ht
    rw [Finset.mem_Icc] at ht ⊢
    have hmT_lo : j * p.T ≤ (m - 1) * p.T :=
      Nat.mul_le_mul_right _ (by omega)
    have hmT_hi : m * p.T ≤ (j + 2) * p.T := Nat.mul_le_mul_right _ hm_hi
    have h_jp1_T_pos : 1 ≤ (j + 1) * p.T := Nat.mul_pos (by omega) hT_pos
    have h_mT_pos : 1 ≤ m * p.T := by
      have h2 : (j + 1) * p.T ≤ m * p.T := Nat.mul_le_mul_right _ hm_lo
      omega
    refine ⟨?_, ?_⟩
    · omega
    · omega
  -- Card of T-interval is exactly p.T.
  have hcard_T : ∀ m, 1 ≤ m → (Finset.Icc ((m - 1) * p.T) (m * p.T - 1)).card = p.T := by
    intro m hm
    rw [Nat.card_Icc]
    have hT1 : 1 ≤ m * p.T := Nat.one_le_iff_ne_zero.mpr (by
      intro h
      rcases Nat.mul_eq_zero.mp h with h | h
      · omega
      · omega)
    have hh : m * p.T - 1 + 1 = m * p.T := Nat.sub_add_cancel hT1
    rw [hh]
    have heq : (m - 1) * p.T = m * p.T - p.T := by
      rw [Nat.sub_mul, Nat.one_mul]
    rw [heq]
    have hT2 : p.T ≤ m * p.T := by
      have : 1 * p.T ≤ m * p.T := Nat.mul_le_mul_right _ hm
      linarith
    omega
  by_cases hcase1 : ∀ x : Fin p.z, 2 * (S.filter (fun v => v.1 = x)).card ≤ p.k
  · -- Case 1: pick m = j + 1, every step gives ≥ 1/2.
    have hjp1_pos : 1 ≤ j + 1 := by omega
    have hsubset := hcontain (j + 1) (le_refl _) (by omega)
    have hstep : ∀ t ∈ Finset.Icc ((j + 1 - 1) * p.T) ((j + 1) * p.T - 1),
        (1 / 2 : ℝ) ≤ ((lowerBoundGraph p).snapshot t).setConductance S :=
      fun t _ => case1_conductance_ge_half p hk t S hS_nonempty hcase1
    have hcard := hcard_T (j + 1) hjp1_pos
    have hsub_ge : (p.T : ℝ) * (1 / 2) ≤
        ∑ t ∈ Finset.Icc ((j + 1 - 1) * p.T) ((j + 1) * p.T - 1),
          ((lowerBoundGraph p).snapshot t).setConductance S := by
      have hge := Finset.card_nsmul_le_sum
          (Finset.Icc ((j + 1 - 1) * p.T) ((j + 1) * p.T - 1))
          (fun t => ((lowerBoundGraph p).snapshot t).setConductance S)
          (1 / 2 : ℝ) hstep
      rw [hcard, nsmul_eq_mul] at hge
      exact hge
    have hbig_ge :
        ∑ t ∈ Finset.Icc ((j + 1 - 1) * p.T) ((j + 1) * p.T - 1),
          ((lowerBoundGraph p).snapshot t).setConductance S ≤
        ∑ t ∈ Finset.Icc t_start (t_start + 3 * p.T - 1),
          ((lowerBoundGraph p).snapshot t).setConductance S := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro t _ _
      exact ((lowerBoundGraph p).snapshot t).setConductance_nonneg S
    -- T/2 ≥ T/(4z) (since z ≥ 2 so 4z ≥ 8 > 2).
    have hT_4z_le_T_2 : (p.T : ℝ) / (4 * p.z) ≤ (p.T : ℝ) / 2 := by
      have h4z_pos : (0 : ℝ) < 4 * p.z := by linarith
      rw [div_le_div_iff₀ h4z_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hT_eq : (p.T : ℝ) / 2 = (p.T : ℝ) * (1 / 2) := by rw [mul_one_div]
    linarith
  · -- Case 2: pigeonhole gives ℓ. Pick m ∈ {j+1, j+2} with m % 2 ≠ ℓ.val % 2.
    push Not at hcase1
    obtain ⟨ℓ, hℓ_light, hℓ_heavy⟩ := case2_pigeonhole p S hS_card_le hcase1
    -- Choose m ∈ {j+1, j+2} with right parity.
    obtain ⟨m, hm_lo, hm_hi, hpar_m⟩ : ∃ m : ℕ,
        j + 1 ≤ m ∧ m ≤ j + 2 ∧ m % 2 ≠ ℓ.val % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (j + 1) with hjp1_e | hjp1_o
      · -- j + 1 even, so j + 2 odd.
        rcases Nat.mod_two_eq_zero_or_one ℓ.val with hℓ_e | hℓ_o
        · -- both even: pick m = j + 2 (odd)
          refine ⟨j + 2, by omega, by omega, ?_⟩
          have hjp2_o : (j + 2) % 2 = 1 := by omega
          rw [hjp2_o, hℓ_e]; decide
        · -- ℓ odd: pick m = j + 1 (even)
          refine ⟨j + 1, by omega, by omega, ?_⟩
          rw [hjp1_e, hℓ_o]; decide
      · -- j + 1 odd, so j + 2 even.
        rcases Nat.mod_two_eq_zero_or_one ℓ.val with hℓ_e | hℓ_o
        · -- ℓ even: pick m = j + 1 (odd)
          refine ⟨j + 1, by omega, by omega, ?_⟩
          rw [hjp1_o, hℓ_e]; decide
        · -- both odd: pick m = j + 2 (even)
          refine ⟨j + 2, by omega, by omega, ?_⟩
          have hjp2_e : (j + 2) % 2 = 0 := by omega
          rw [hjp2_e, hℓ_o]; decide
    have hm_pos : 1 ≤ m := by omega
    have hsubset := hcontain m hm_lo hm_hi
    have hstep : ∀ t ∈ Finset.Icc ((m - 1) * p.T) (m * p.T - 1),
        (1 : ℝ) / (4 * p.z) ≤ ((lowerBoundGraph p).snapshot t).setConductance S := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      exact case2_per_step_bound p hk m hm_pos S hS_card_le ℓ hℓ_light hℓ_heavy hpar_m
        t ht.1 ht.2
    have hcard := hcard_T m hm_pos
    have hsub_ge : (p.T : ℝ) * (1 / (4 * p.z)) ≤
        ∑ t ∈ Finset.Icc ((m - 1) * p.T) (m * p.T - 1),
          ((lowerBoundGraph p).snapshot t).setConductance S := by
      have hge := Finset.card_nsmul_le_sum
          (Finset.Icc ((m - 1) * p.T) (m * p.T - 1))
          (fun t => ((lowerBoundGraph p).snapshot t).setConductance S)
          (1 / (4 * p.z) : ℝ) hstep
      rw [hcard, nsmul_eq_mul] at hge
      exact hge
    have hbig_ge :
        ∑ t ∈ Finset.Icc ((m - 1) * p.T) (m * p.T - 1),
          ((lowerBoundGraph p).snapshot t).setConductance S ≤
        ∑ t ∈ Finset.Icc t_start (t_start + 3 * p.T - 1),
          ((lowerBoundGraph p).snapshot t).setConductance S := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro t _ _
      exact ((lowerBoundGraph p).snapshot t).setConductance_nonneg S
    have heq_ratio : (p.T : ℝ) / (4 * p.z) = (p.T : ℝ) * (1 / (4 * p.z)) := by
      rw [mul_one_div]
    rw [heq_ratio]
    linarith

end TemporalGraph.VoterProcess.LowerBound

end

/-! ### VoterProcess.Instances -/

section

/-! ## Voter model kernel on a temporal graph

Provides the one-step voter transition as a Mathlib `Kernel` (`voterKernel₂`),
the discrete σ-algebra instances on `Finset V`, and the edge-cut symmetry helper
`edgesBetween_comm'`. The voter model bundle itself is the κ-opinion
`TemporalGraph.VoterModelAbstract` (in `Spec/VoterModelGeneral.lean`). -/


open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators


namespace TemporalGraph

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

variable {Ω : Type*} [MeasurableSpace Ω] {G : TemporalGraph V}

instance (priority := high) instMeasurableSpaceFinsetV :
    MeasurableSpace (Finset V) := ⊤

instance instTopologicalSpaceFinsetV : TopologicalSpace (Finset V) :=
  ⊥

instance instDiscreteTopologyFinsetV : DiscreteTopology (Finset V) :=
  ⟨rfl⟩

end TemporalGraph

end

/-! ### VoterProcess.Step -/

section

/-! ## The standard κ-opinion voter model on a temporal graph

This file formalizes the paper's general voter model (`\label{def:voter-model}`):
a κ-opinion process `ξ : ℕ → Ω → (V → Fin κ)` on a temporal graph, where at
each step every vertex independently and synchronously picks a uniform random
neighbour and, with probability `1/2`, adopts that neighbour's opinion.

For the two-opinion (`κ = 2`) case, the opinion-0 set process `A` is recovered
here as a **def** `vm.opinionZeroSet t ω = {v | ξ t ω v = 0}` (not a field); the derived
two-opinion API (`A_markovMarginal`, `A_markovProperty`, `volS`, `psiS`, `cutS`, …) lives in
`Spec/VoterModelTwoOpinion.lean`.

## Main definitions

- `VoterModel.nextOpinionDist` / `VoterModel.stepDist` — per-vertex / joint one-step
  κ-opinion transition.
- `VoterModel.opinionProcess` — the multi-step κ-opinion process.
- `VoterModel.IsConsensus` — all vertices hold the same opinion.
- `TemporalGraph.VoterModelAbstract` — the standard κ-opinion voter model bundle.
- `vm.opinionZeroSet`, `vm.S`, `vm.ℱ` — opinion-0 set, minority set, natural filtration (defs).
-/


open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Classical ENNReal


namespace VoterModel

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {κ : ℕ} [NeZero κ]

/-- Monadic/`bind` formulation of the per-vertex next-opinion distribution: vertex
`v` keeps its opinion `ξ v` with probability `1/2`, otherwise adopts the opinion
`ξ w` of a uniformly random neighbour `w` (or keeps `ξ v` if isolated). Kept as an
alternative formulation, bridged to the primary `nextOpinionDist` by `nextOpinionDist_eq_bind`. -/
def nextOpinionDistBind (G : TemporalGraph V) (t : ℕ) (ξ : V → Fin κ) (v : V) : PMF (Fin κ) :=
  if hN : (G.neighborFinset t v).Nonempty then
    (PMF.uniformOfFintype Bool).bind fun b =>
      cond b (PMF.pure (ξ v)) ((PMF.uniformOfFinset (G.neighborFinset t v) hN).map fun w => ξ w)
  else PMF.pure (ξ v)

end VoterModel

namespace TemporalGraph.VoterModel

/-- Per-vertex one-step mass function of the standard voter model:
the probability that vertex `v`'s next opinion is `o` equals `½·[o = ξ v] + ½·#{w ∈ N(v) : ξ w = o}/deg(v)`. -/
def nextOpinionMass {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {κ : ℕ}
    (G : TemporalGraph V) (t : ℕ) (ξ : V → Fin κ) (v : V) : Fin κ → ℝ≥0∞ :=
  let N := (G.snapshot t).neighborFinset v
  fun o =>
    if N.Nonempty then
      2⁻¹ * (if o = ξ v then 1 else 0)                               -- keep ξ v  (prob 1/2)
      + 2⁻¹ * ((N.filter (fun w => ξ w = o)).card / (N.card : ℝ≥0∞)) -- copy uniform neighbour
    else
      if o = ξ v then 1 else 0

/-- The total mass equals 1. -/
theorem nextOpinionMass_sum_eq_one {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {κ : ℕ}
    (G : TemporalGraph V) (t : ℕ) (ξ : V → Fin κ) (v : V) :
    ∑ o : Fin κ, nextOpinionMass G t ξ v o = 1 := by
  simp only [nextOpinionMass]
  by_cases hN : (G.neighborFinset t v).Nonempty
  · simp only [if_pos hN]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : (∑ o : Fin κ, (if o = ξ v then (1:ℝ≥0∞) else 0)) = 1 := by
      rw [Finset.sum_ite_eq' Finset.univ (ξ v) (fun _ => (1:ℝ≥0∞)), if_pos (Finset.mem_univ _)]
    have hcard : (∑ o : Fin κ, ((G.neighborFinset t v).filter (fun w => ξ w = o)).card)
        = (G.neighborFinset t v).card :=
      (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (ξ x))).symm
    have h2 : (∑ o : Fin κ, (((G.neighborFinset t v).filter (fun w => ξ w = o)).card : ℝ≥0∞)
        / ((G.neighborFinset t v).card : ℝ≥0∞)) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, hcard, ← div_eq_mul_inv,
        ENNReal.div_self (by exact_mod_cast (Finset.card_pos.mpr hN).ne')
          (ENNReal.natCast_ne_top _)]
    rw [h1, h2]; simp only [mul_one]; exact ENNReal.inv_two_add_inv_two
  · simp only [if_neg hN]
    rw [Finset.sum_ite_eq' Finset.univ (ξ v) (fun _ => (1:ℝ≥0∞)), if_pos (Finset.mem_univ _)]

/-- Probability mass function of one step of the standard voter model. -/
def nextOpinionDist {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {κ : ℕ}
    (G : TemporalGraph V) (t : ℕ) (ξ : V → Fin κ) (v : V) : PMF (Fin κ) :=
  PMF.ofFintype (nextOpinionMass G t ξ v) (nextOpinionMass_sum_eq_one G t ξ v)

end TemporalGraph.VoterModel

namespace VoterModel

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {κ : ℕ} [NeZero κ]

/-- Monadic/`foldr` formulation of one synchronous voter step as a joint law over
`V → Fin κ`: the alternative bridged to the primary `stepDist` by `stepDist_eq_fold`. -/
def stepDistFold (G : TemporalGraph V) (t : ℕ) (ξ : V → Fin κ) : PMF (V → Fin κ) :=
  Finset.univ.toList.foldr
    (fun v dist => dist.bind fun f =>
      (TemporalGraph.VoterModel.nextOpinionDist G t ξ v).map fun o => Function.update f v o)
    (PMF.pure (fun _ => 0))

/-- One synchronous step of the lazy voter model as a joint law over opinion functions `V → Fin κ`:
the independent product of the per-vertex updates `nextOpinionDist` across all vertices. -/
def stepDist (G : TemporalGraph V) (t : ℕ) (ξ : V → Fin κ) : PMF (V → Fin κ) :=
  PMF.ofFintype (fun g => ∏ v : V, TemporalGraph.VoterModel.nextOpinionDist G t ξ v (g v))
    (by
      have h : (∑ g : V → Fin κ, ∏ v : V, TemporalGraph.VoterModel.nextOpinionDist G t ξ v (g v))
          = ∏ v : V, ∑ x : Fin κ, TemporalGraph.VoterModel.nextOpinionDist G t ξ v x := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      rw [h]
      refine Finset.prod_eq_one fun v _ => ?_
      have h1 := (TemporalGraph.VoterModel.nextOpinionDist G t ξ v).tsum_coe
      rwa [tsum_fintype] at h1)

/-- The κ-opinion process `(ξ_i : i ≥ t₀)`: the distribution of the opinion
function after `t` steps, starting from `ξ` at time `t₀`. -/
def opinionProcess (G : TemporalGraph V) (t₀ : ℕ) :
    ℕ → (V → Fin κ) → PMF (V → Fin κ)
  | 0, ξ => PMF.pure ξ
  | t + 1, ξ => (opinionProcess G t₀ t ξ).bind (fun ζ => stepDist G (t₀ + t) ζ)

/-- Consensus: all vertices hold the same opinion. -/
def IsConsensus {V : Type*} {κ : ℕ} (ξ : V → Fin κ) : Prop := ∀ u w : V, ξ u = ξ w

/-! ### Independent-product characterization of `stepDist`

The joint update `stepDist` is defined as a `foldr` of per-vertex `Function.update`s.
The product formula `stepDist_apply` certifies it is the independent product of the
per-vertex updates `nextOpinionDist`; this is the bridge between the explicit per-vertex
form used in the `VoterModel` structure below and the `foldr` used by callsites. -/

omit [NeZero κ] in
/-- Bridge: the primary `nextOpinionDist` (explicit mass function) coincides with the
monadic formulation `nextOpinionDistBind`. -/
theorem nextOpinionDist_eq_bind (G : TemporalGraph V) (t : ℕ) (ξ : V → Fin κ) (v : V) :
    TemporalGraph.VoterModel.nextOpinionDist G t ξ v = nextOpinionDistBind G t ξ v := by
  ext o
  show (if (G.neighborFinset t v).Nonempty then
          2⁻¹ * (if o = ξ v then 1 else 0)
            + 2⁻¹ * (((G.neighborFinset t v).filter (fun w => ξ w = o)).card
                      / ((G.neighborFinset t v).card : ℝ≥0∞))
        else (if o = ξ v then 1 else 0)) = nextOpinionDistBind G t ξ v o
  symm
  unfold nextOpinionDistBind
  by_cases hN : (G.neighborFinset t v).Nonempty
  · rw [dif_pos hN, if_pos hN, PMF.bind_apply, tsum_bool]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, cond_false,
      cond_true]
    have hnb : (((PMF.uniformOfFinset (G.neighborFinset t v) hN).map fun w => ξ w) o)
        = (((G.neighborFinset t v).filter (fun w => ξ w = o)).card : ℝ≥0∞)
            / ((G.neighborFinset t v).card : ℝ≥0∞) := by
      rw [PMF.map_apply, tsum_fintype]
      simp only [PMF.uniformOfFinset_apply]
      calc
        _ = ∑ b : V,
              if b ∈ (G.neighborFinset t v).filter (fun w => ξ w = o) then
                ((G.neighborFinset t v).card : ℝ≥0∞)⁻¹ else 0 := by
            apply Finset.sum_congr rfl
            intro b _
            by_cases hb : b ∈ G.neighborFinset t v <;>
              by_cases ho : o = ξ b <;> simp [hb, ho, eq_comm]
        _ = ∑ b ∈ (G.neighborFinset t v).filter (fun w => ξ w = o),
              ((G.neighborFinset t v).card : ℝ≥0∞)⁻¹ := by
            simp only [Finset.sum_ite_mem, Finset.univ_inter]
        _ = _ := by
            rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hpure : (PMF.pure (ξ v)) o = if o = ξ v then (1 : ℝ≥0∞) else 0 := by
      by_cases h : o = ξ v
      · rw [if_pos h, PMF.pure_apply, if_pos h]
      · rw [if_neg h, PMF.pure_apply, if_neg h]
    rw [hnb, hpure, add_comm]
  · rw [dif_neg hN, if_neg hN]
    by_cases h : o = ξ v
    · rw [if_pos h, PMF.pure_apply, if_pos h]
    · rw [if_neg h, PMF.pure_apply, if_neg h]

omit [NeZero κ] in
/-- Evaluation of one `foldr` factor: mapping `nextOpinionDist` along the coordinate
update `f ↦ update f a o` and evaluating at `g` keeps `f` off `a` and contributes
`nextOpinionDist a (g a)`. -/
private theorem map_nextOpinion_update_apply (G : TemporalGraph V) (t : ℕ) (ξ : V → Fin κ)
    (a : V) (f g : V → Fin κ) :
    ((TemporalGraph.VoterModel.nextOpinionDist G t ξ a).map fun o => Function.update f a o) g
      = if (∀ w, w ≠ a → f w = g w)
        then (TemporalGraph.VoterModel.nextOpinionDist G t ξ a) (g a) else 0 := by
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (g a)]
  · by_cases h : ∀ w, w ≠ a → f w = g w
    · rw [if_pos h, if_pos (show g = Function.update f a (g a) from ?_)]
      funext w
      by_cases hw : w = a
      · rw [hw, Function.update_self]
      · rw [Function.update_of_ne hw]; exact (h w hw).symm
    · rw [if_neg h, if_neg (show ¬ g = Function.update f a (g a) from ?_)]
      intro hg
      apply h
      intro w hw
      have hh := congrFun hg w
      rw [Function.update_of_ne hw] at hh
      exact hh.symm
  · intro o _ ho
    rw [if_neg]
    intro hg
    have h1 : g a = o := by have := congrFun hg a; rwa [Function.update_self] at this
    exact ho h1.symm
  · intro hni; exact absurd (Finset.mem_univ _) hni

omit [NeZero κ] in
/-- Closed form for the `foldr` defining `stepDist`, over an arbitrary `Nodup`
list `l` and base value `f₀`: the value at `g` is the product of the per-vertex
masses over the processed vertices `l`, provided `g` agrees with the base `f₀` on
the unprocessed coordinates. -/
private theorem foldr_nextOpinionDist_apply (G : TemporalGraph V) (t : ℕ) (ξ : V → Fin κ) :
    ∀ (l : List V), l.Nodup → ∀ (f₀ g : V → Fin κ),
      (l.foldr (fun v dist => dist.bind fun f =>
          (TemporalGraph.VoterModel.nextOpinionDist G t ξ v).map fun o => Function.update f v o)
        (PMF.pure f₀)) g
        = if (∀ w, w ∉ l → g w = f₀ w)
          then ∏ v ∈ l.toFinset, TemporalGraph.VoterModel.nextOpinionDist G t ξ v (g v) else 0
  | [], _, f₀, g => by
      rw [List.foldr_nil, PMF.pure_apply, List.toFinset_nil, Finset.prod_empty]
      by_cases h : ∀ w, w ∉ ([] : List V) → g w = f₀ w
      · rw [if_pos h, if_pos (funext fun w => h w (by simp))]
      · rw [if_neg h, if_neg (fun hg => h (fun w _ => by rw [hg]))]
  | a :: l, hnd, f₀, g => by
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
      have ih := foldr_nextOpinionDist_apply G t ξ l hl
      rw [List.foldr_cons, PMF.bind_apply, tsum_fintype]
      simp_rw [map_nextOpinion_update_apply G t ξ a]
      set fs := Function.update g a (f₀ a) with hfs
      rw [Finset.sum_eq_single fs]
      · rw [ih f₀ fs]
        have hsec : (∀ w, w ≠ a → fs w = g w) := by
          intro w hw; rw [hfs, Function.update_of_ne hw]
        rw [if_pos hsec]
        have hcond_iff : (∀ w, w ∉ l → fs w = f₀ w) ↔ (∀ w, w ∉ (a :: l) → g w = f₀ w) := by
          constructor
          · intro h w hw
            rw [List.mem_cons, not_or] at hw
            obtain ⟨hwa, hwl⟩ := hw
            have := h w hwl
            rwa [hfs, Function.update_of_ne hwa] at this
          · intro h w hwl
            by_cases hwa : w = a
            · rw [hwa, hfs, Function.update_self]
            · rw [hfs, Function.update_of_ne hwa]
              exact h w (by rw [List.mem_cons, not_or]; exact ⟨hwa, hwl⟩)
        by_cases hcond : (∀ w, w ∉ l → fs w = f₀ w)
        · rw [if_pos hcond, if_pos (hcond_iff.mp hcond)]
          have hprod_eq : ∏ v ∈ l.toFinset, TemporalGraph.VoterModel.nextOpinionDist G t ξ v (fs v)
              = ∏ v ∈ l.toFinset, TemporalGraph.VoterModel.nextOpinionDist G t ξ v (g v) := by
            refine Finset.prod_congr rfl fun v hv => ?_
            have hva : v ≠ a := by rintro rfl; exact ha (List.mem_toFinset.mp hv)
            rw [hfs, Function.update_of_ne hva]
          rw [hprod_eq, List.toFinset_cons, Finset.prod_insert (by simpa using ha)]
          exact mul_comm _ _
        · rw [if_neg hcond, if_neg (fun h => hcond (hcond_iff.mpr h)), zero_mul]
      · intro b _ hb
        by_cases hc : ∀ w, w ≠ a → b w = g w
        · rw [ih f₀ b, if_neg, zero_mul]
          intro hcond
          apply hb
          funext w
          by_cases hw : w = a
          · rw [hw, hfs, Function.update_self]; exact hcond a ha
          · rw [hfs, Function.update_of_ne hw]; exact hc w hw
        · rw [if_neg hc, mul_zero]
      · intro hni; exact absurd (Finset.mem_univ _) hni

omit [NeZero κ] in
/-- **Product formula for `stepDist`.** The one-step joint update factors as the
independent product of the per-vertex updates:
`stepDist G t ξ g = ∏ v, nextOpinionDist G t ξ v (g v)`. This is the bridge between the
explicit per-vertex form (used in `VoterModel.markovProperty`) and the `foldr`. -/
theorem stepDist_apply (G : TemporalGraph V) (t : ℕ) (ξ g : V → Fin κ) :
    stepDist G t ξ g = ∏ v : V, TemporalGraph.VoterModel.nextOpinionDist G t ξ v (g v) := by
  rw [stepDist, PMF.ofFintype_apply]

/-- Bridge: the primary `stepDist` (explicit independent product) coincides with the
monadic/`foldr` formulation `stepDistFold`. -/
theorem stepDist_eq_fold (G : TemporalGraph V) (t : ℕ) (ξ : V → Fin κ) :
    stepDist G t ξ = stepDistFold G t ξ := by
  ext g
  rw [stepDist_apply]
  have h := foldr_nextOpinionDist_apply G t ξ Finset.univ.toList (Finset.nodup_toList _) (fun _ => 0) g
  rw [if_pos (fun w hw => absurd (Finset.mem_toList.mpr (Finset.mem_univ w)) hw),
    Finset.toList_toFinset] at h
  unfold stepDistFold; exact h.symm

end VoterModel

namespace TemporalGraph

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- The abstract `κ`-opinion voter model on a temporal graph `G` over an arbitrary sample space
`Ω`: a probability space `(Ω, μ)` carrying
the opinion process `ξ`, where `ξ t ω v ∈ Fin κ` is vertex `v`'s opinion at time `t` in outcome `ω`.
The dynamics are the lazy synchronous update (field `markovProperty`): at each step every vertex
independently copies a uniformly random neighbour's opinion with probability `1/2`, else keeps its
own. The opinion-0 set process is the derived def `vm.opinionZeroSet`. -/
structure VoterModelAbstract (G : TemporalGraph V) (κ : ℕ) [NeZero κ] (Ω : Type*)
    [mΩ : MeasurableSpace Ω] where
  /-- The underlying probability measure on `Ω`. -/
  μ : ProbabilityMeasure Ω
  /-- The opinion process: `ξ t ω v` is vertex `v`'s opinion at time `t`. -/
  ξ : ℕ → Ω → (V → Fin κ)
  /-- Each `ξ t` is measurable into `V → Fin κ` (carrying the discrete σ-algebra). -/
  hξ_meas : ∀ t, MeasurableSpace.comap (ξ t) ⊤ ≤ mΩ
  /-- **Conditional Markov property.** For every set `B` in the natural filtration
  `ℱ_t = σ(ξ_0, …, ξ_t)` and every target state `g`, the probability that the next
  configuration is `g`, conditioned on the history up to time `t`, factors as the
  **independent product of the per-vertex updates**:
  `μ(B ∩ {ξ_{t+1} = g}) = ∫⁻ ω in B, ∏ v, nextOpinionDist(G, t, ξ_t(ω), v)(g v) dμ`. -/
  markovProperty (t : ℕ) (g : V → Fin κ) (B : Set Ω)
      (hB : MeasurableSet[⨆ j ∈ Finset.Iic t, MeasurableSpace.comap (ξ j) ⊤] B) :
      μ (B ∩ {ω | ξ (t + 1) ω = g})
        = ∫⁻ ω in B, ∏ v : V, VoterModel.nextOpinionDist G t (ξ t ω) v (g v) ∂ μ

variable {κ : ℕ} [NeZero κ] {Ω : Type*} [MeasurableSpace Ω] {G : TemporalGraph V}

/-- Fiber decomposition of a set-integral of a function of `ξ_s`: since `ξ_s`
takes finitely many values, `∫_B F(ξ_s ω) dμ = ∑_h F h · μ(B ∩ {ξ_s = h})`. -/
private theorem lintegral_xi_fiber_sum (vm : VoterModelAbstract G κ Ω) (s : ℕ) (B : Set Ω)
    (F : (V → Fin κ) → ℝ≥0∞) :
    ∫⁻ ω in B, F (vm.ξ s ω) ∂(vm.μ : Measure Ω)
      = ∑ h : V → Fin κ, F h * (vm.μ : Measure Ω) (B ∩ {ω | vm.ξ s ω = h}) := by
  classical
  have hmeas : ∀ h : V → Fin κ, MeasurableSet {ω | vm.ξ s ω = h} := fun h =>
    vm.hξ_meas s _ ⟨{h}, trivial, by ext ω; simp [Set.mem_preimage]⟩
  have hpt : (fun ω => F (vm.ξ s ω))
      = fun ω => ∑ h : V → Fin κ, ({ω | vm.ξ s ω = h}).indicator (fun _ => F h) ω := by
    funext ω
    rw [Finset.sum_eq_single (vm.ξ s ω)]
    · exact (Set.indicator_of_mem (by rfl) _).symm
    · intro h _ hne
      exact Set.indicator_of_notMem (fun heq => hne heq.symm) _
    · intro hni; exact absurd (Finset.mem_univ _) hni
  rw [hpt, lintegral_finsetSum _ fun h _ => measurable_const.indicator (hmeas h)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [lintegral_indicator (hmeas h), setLIntegral_const, Measure.restrict_apply (hmeas h),
    Set.inter_comm]

/-- Marginal Markov property: the joint probability of `ξ t = f` and
`ξ (t + Δ) = g` factors as `μ{ξ t = f} · opinionProcess G t Δ f g`. Derived from
the one-step conditional Markov property `markovProperty` by induction on `Δ`. -/
theorem VoterModelAbstract.markovMarginal (vm : VoterModelAbstract G κ Ω) (t Δ : ℕ) (f g : V → Fin κ) :
    (vm.μ : Measure Ω) ({ω | vm.ξ t ω = f} ∩ {ω | vm.ξ (t + Δ) ω = g})
      = (vm.μ : Measure Ω) {ω | vm.ξ t ω = f} * VoterModel.opinionProcess G t Δ f g := by
  classical
  induction Δ generalizing g with
  | zero =>
    show (vm.μ : Measure Ω) ({ω | vm.ξ t ω = f} ∩ {ω | vm.ξ t ω = g})
        = (vm.μ : Measure Ω) {ω | vm.ξ t ω = f} * (PMF.pure f) g
    by_cases hfg : g = f
    · subst hfg
      rw [Set.inter_self, PMF.pure_apply, if_pos rfl, mul_one]
    · have hempty : {ω | vm.ξ t ω = f} ∩ {ω | vm.ξ t ω = g} = (∅ : Set Ω) := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro ω ⟨h1, h2⟩
        exact hfg (h1.symm.trans h2).symm
      rw [hempty, measure_empty, PMF.pure_apply, if_neg hfg, mul_zero]
  | succ Δ ih =>
    have hBfilt : @MeasurableSet Ω (⨆ j ∈ Finset.Iic (t + Δ),
        MeasurableSpace.comap (vm.ξ j) ⊤) {ω | vm.ξ t ω = f} := by
      have hle : MeasurableSpace.comap (vm.ξ t) ⊤
          ≤ ⨆ j ∈ Finset.Iic (t + Δ), MeasurableSpace.comap (vm.ξ j) ⊤ :=
        le_iSup₂_of_le t (Finset.mem_Iic.mpr (Nat.le_add_right t Δ)) le_rfl
      apply hle
      exact ⟨{f}, trivial, by ext ω; simp [Set.mem_preimage]⟩
    have hstep := vm.markovProperty (t + Δ) g {ω | vm.ξ t ω = f} hBfilt
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hstep
    rw [show {ω | vm.ξ (t + (Δ + 1)) ω = g} = {ω | vm.ξ (t + Δ + 1) ω = g} from rfl, hstep]
    simp only [← VoterModel.stepDist_apply]
    rw [lintegral_xi_fiber_sum vm (t + Δ) {ω | vm.ξ t ω = f}
          (fun h => (VoterModel.stepDist G (t + Δ) h) g),
        show VoterModel.opinionProcess G t (Δ + 1) f
            = (VoterModel.opinionProcess G t Δ f).bind
                (fun ζ => VoterModel.stepDist G (t + Δ) ζ) from rfl,
        PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ih h]; ring

/-- The opinion-0 vertex set `A t ω = {v | ξ t ω v = 0}` (a def, not a structure field). -/
def VoterModelAbstract.opinionZeroSet {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {κ : ℕ}
    [NeZero κ] {Ω : Type*} [MeasurableSpace Ω] {G : TemporalGraph V}
    (vm : VoterModelAbstract G κ Ω) (t : ℕ) (ω : Ω) : Finset V :=
  Finset.univ.filter (fun v => vm.ξ t ω v = 0)

/-- \label{def:filtration}

The standard filtration of a κ-opinion voter model: `ℱ_t = σ(ξ_0, …, ξ_t)`,
the natural filtration of the opinion process `ξ`, using the discrete
σ-algebra on `V → Fin κ`. -/
def VoterModelAbstract.ℱ (vm : VoterModelAbstract G κ Ω) : Filtration ℕ (‹MeasurableSpace Ω›) where
  seq t := ⨆ j ∈ Finset.Iic t, MeasurableSpace.comap (vm.ξ j) ⊤
  mono' s t hst := by
    apply iSup₂_mono'
    intro j hj
    exact ⟨j, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hj) hst), le_rfl⟩
  le' t := by
    apply iSup₂_le
    intro j _
    exact vm.hξ_meas j

/-- The opinion-0 set process `A` is strongly adapted to the natural filtration `ℱ`.
Since `ℱ_t = σ(ξ_0, …, ξ_t)` measures `ξ_t`, and `A_t = {v | ξ_t v = 0}` factors
through `ξ_t`, the process `A` is `ℱ`-measurable. The codomain `Finset V` has the
discrete σ-algebra, so every measurable function into it is strongly measurable. -/
theorem VoterModelAbstract.A_stronglyAdapted (vm : VoterModelAbstract G κ Ω) :
    StronglyAdapted vm.ℱ vm.opinionZeroSet := by
  intro t
  have hle : MeasurableSpace.comap (vm.opinionZeroSet t) ⊤ ≤ vm.ℱ t := by
    rw [show (vm.opinionZeroSet t)
          = (fun ξ : V → Fin κ => Finset.univ.filter (fun v => ξ v = 0)) ∘ vm.ξ t from rfl,
        ← MeasurableSpace.comap_comp]
    exact le_trans (MeasurableSpace.comap_mono le_top)
      (le_iSup₂_of_le t (Finset.mem_Iic.mpr le_rfl) le_rfl)
  exact (Measurable.of_comap_le hle).stronglyMeasurable

end TemporalGraph

end

/-! ### VoterProcess.TwoOpinion -/

section

/-! ## Two-opinion (`κ = 2`) API for the voter model

This file realizes the paper's §1.3 reduction: for the κ=2 case of the general
`TemporalGraph.VoterModelAbstract` (`\label{def:voter-model}`), the opinion-0 set process
`A_t = {v | ξ_t v = 0} = phiZero (ξ_t)` evolves by the two-opinion kernel `stepDist₂`.
It provides the derived two-opinion API on `VoterModelAbstract G 2` (`A_meas`, `A_markovMarginal`,
`A_markovProperty`, the `phiZero`/`phiZeroInv` bijection, and the smart constructor
`ofOpinionZeroData`, `\label{def:voter-model-two-opinion}`).

The core is the **pushforward identity** `stepDist_map_phiZero`: pushing the
κ=2 joint update `stepDist` along `ξ ↦ {v | ξ v = 0}` gives exactly `stepDist₂`
on the opinion-0 set. It lifts the per-vertex correspondence
`nextOpinionDist_map_phiZero` through the independent-product fold.

## Main results

- `VoterModel.stepDist_map_phiZero` — one-step pushforward to `stepDist₂`.
- `VoterModel.opinionProcess_map_phiZero` — multi-step pushforward to `opinionProcess₂`.
-/


open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Classical


namespace VoterModel

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- The opinion-0 vertex set of a two-opinion function: `{v | ξ v = 0}`. -/
def phiZero (ξ : V → Fin 2) : Finset V := Finset.univ.filter (fun v => ξ v = 0)

/-- Per-vertex correspondence (κ=2): pushing the per-vertex update `nextOpinionDist`
along "is the new opinion `0`?" recovers the two-opinion `nextOpinionDist₂` on the
opinion-0 set. -/
theorem nextOpinionDist_map_phiZero (G : TemporalGraph V) (t : ℕ) (ξ : V → Fin 2) (v : V) :
    (TemporalGraph.VoterModel.nextOpinionDist G t ξ v).map (fun o => decide (o = 0))
      = nextOpinionDist₂ G t (phiZero ξ) v := by
  have hmem : ∀ w : V, decide (w ∈ phiZero ξ) = decide (ξ w = 0) := by intro w; simp [phiZero]
  rw [nextOpinionDist_eq_bind]
  unfold nextOpinionDistBind nextOpinionDist₂
  split_ifs with hN
  · rw [PMF.map_bind]; congr 1; ext b; cases b
    · simp [PMF.map_comp, Function.comp, hmem]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    · simp [PMF.pure_map, hmem]
  · simp [PMF.pure_map, hmem]

/-- Fold-lift auxiliary: along the independent-product fold over a `Nodup` list
`l`, the opinion-0 set **restricted to the processed vertices** `l` matches the
two-opinion `Finset`-valued fold. -/
theorem foldK_map_phiZero (G : TemporalGraph V) (t : ℕ) (ξ : V → Fin 2)
    (l : List V) (hnd : l.Nodup) :
    (l.foldr (fun v dist => dist.bind fun f =>
        (TemporalGraph.VoterModel.nextOpinionDist G t ξ v).map fun o => Function.update f v o)
      (PMF.pure (fun _ => 0))).map
      (fun f => l.toFinset.filter (fun u => f u = 0)) =
    l.foldr (fun v dist => dist.bind fun T =>
        (nextOpinionDist₂ G t (phiZero ξ) v).map fun b => cond b (insert v T) T) (PMF.pure ∅) := by
  induction l with
  | nil => simp [PMF.pure_map]
  | cons v tail ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hv, hnd'⟩ := hnd
    simp only [List.foldr_cons]
    rw [PMF.map_bind, ← nextOpinionDist_map_phiZero G t ξ v, ← ih hnd', PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext f
    simp only [Function.comp]
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext o
    simp only [Function.comp, List.toFinset_cons]
    have hvtail : v ∉ tail.toFinset := by simpa using hv
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases ho : o = 0
    · subst ho
      simp only [decide_true, cond_true, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hxo⟩
        rcases hx with rfl | hx
        · left; rfl
        · right; exact ⟨hx, by rwa [Function.update_of_ne (by rintro rfl; exact hvtail hx)] at hxo⟩
      · rintro (rfl | ⟨hx, hxo⟩)
        · exact ⟨Or.inl rfl, by simp⟩
        · exact ⟨Or.inr hx, by rwa [Function.update_of_ne (by rintro rfl; exact hvtail hx)]⟩
    · simp only [ho, decide_false, cond_false, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hxo⟩
        rcases hx with rfl | hx
        · exact absurd (by simpa using hxo) ho
        · exact ⟨hx, by rwa [Function.update_of_ne (by rintro rfl; exact hvtail hx)] at hxo⟩
      · rintro ⟨hx, hxo⟩
        exact ⟨Or.inr hx, by rwa [Function.update_of_ne (by rintro rfl; exact hvtail hx)]⟩

/-- **One-step pushforward (κ=2).** Pushing the joint update `stepDist` along the
opinion-0 map `phiZero` recovers the two-opinion step `stepDist₂` on the opinion-0 set. -/
theorem stepDist_map_phiZero (G : TemporalGraph V) (t : ℕ) (ξ : V → Fin 2) :
    (stepDist G t ξ).map phiZero = stepDist₂ G t (phiZero ξ) := by
  have h := foldK_map_phiZero G t ξ Finset.univ.toList (Finset.nodup_toList _)
  rw [stepDist_eq_fold]
  unfold stepDistFold stepDist₂
  rw [← h]
  congr 1
  funext f
  simp [phiZero, Finset.toList_toFinset]

/-- **Multi-step pushforward (κ=2).** Pushing the multi-step process
`opinionProcess` along `phiZero` recovers the two-opinion `opinionProcess₂`. -/
theorem opinionProcess_map_phiZero (G : TemporalGraph V) (t₀ : ℕ) (Δ : ℕ) (ξ : V → Fin 2) :
    (opinionProcess G t₀ Δ ξ).map phiZero = opinionProcess₂ G t₀ Δ (phiZero ξ) := by
  induction Δ with
  | zero => simp [opinionProcess, opinionProcess₂, PMF.pure_map]
  | succ Δ ih =>
    rw [opinionProcess, opinionProcess₂, PMF.map_bind]
    simp only [stepDist_map_phiZero]
    rw [← ih, PMF.bind_map]
    rfl

/-! ### Consensus ↔ minority-set helpers (κ=2)

A two-opinion configuration is at consensus iff its opinion-0 set is `∅` or
`univ`, and in either case the minority set is empty; conversely a non-consensus
configuration has a nonempty minority set. -/

omit [DecidableEq V] in
/-- At consensus (`κ=2`), the opinion-0 set is everything or nothing. -/
private theorem phiZero_eq_empty_or_univ {ξ : V → Fin 2} (h : IsConsensus ξ) :
    phiZero ξ = ∅ ∨ phiZero ξ = univ := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  by_cases h0 : ξ v0 = 0
  · right
    rw [phiZero, Finset.filter_true_of_mem]
    exact fun v _ => (h v v0).trans h0
  · left
    rw [phiZero, Finset.filter_false_of_mem]
    exact fun v _ hv => h0 ((h v0 v).trans hv)

/-- Every vertex has a neighbour ⟹ the total volume is positive. -/
private theorem volume_univ_pos_neighbors {G : TemporalGraph V} {s : ℕ}
    (hG : ∀ v, (G.neighborFinset s v).Nonempty) :
    0 < TemporalGraph.volume G s univ := by
  apply SimpleGraph.volume_univ_pos
  intro v
  exact (hG v).card_pos

/-- At consensus (`κ=2`), the minority set is empty. -/
theorem minoritySet_phiZero_eq_empty_of_isConsensus
    {G : TemporalGraph V} {s : ℕ}
    (hG : ∀ v, (G.neighborFinset s v).Nonempty)
    {ξ : V → Fin 2} (h : IsConsensus ξ) :
    minoritySet G s (phiZero ξ) = ∅ := by
  rcases phiZero_eq_empty_or_univ h with he | hu
  · rw [he]
    unfold minoritySet
    have hvol : TemporalGraph.volume G s (∅ : Finset V)
        ≤ TemporalGraph.volume G s (univ \ ∅) := by
      have h0 : TemporalGraph.volume G s (∅ : Finset V) = 0 := by
        simp [TemporalGraph.volume, SimpleGraph.volume]
      rw [h0]; exact Nat.zero_le _
    rw [if_pos hvol]
  · rw [hu]
    unfold minoritySet
    have hvol : ¬ (TemporalGraph.volume G s (univ : Finset V)
        ≤ TemporalGraph.volume G s (univ \ univ)) := by
      rw [Finset.sdiff_self]
      have h0 : TemporalGraph.volume G s (∅ : Finset V) = 0 := by
        simp [TemporalGraph.volume, SimpleGraph.volume]
      rw [h0]
      exact Nat.not_le.mpr (volume_univ_pos_neighbors hG)
    rw [if_neg hvol, Finset.sdiff_self]

omit [Fintype V] [Nonempty V] [DecidableEq V] in
/-- Away from consensus (`κ=2`), there is both a vertex with opinion `0` and a
vertex with a nonzero opinion. -/
private theorem exists_zero_and_nonzero_of_not_isConsensus {ξ : V → Fin 2}
    (h : ¬ IsConsensus ξ) :
    (∃ a, ξ a = 0) ∧ (∃ b, ξ b ≠ 0) := by
  unfold IsConsensus at h
  push Not at h
  obtain ⟨u, w, huw⟩ := h
  have hval : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  by_cases h0 : ξ u = 0
  · exact ⟨⟨u, h0⟩, ⟨w, fun hw => huw (h0.trans hw.symm)⟩⟩
  · have hu1 : ξ u = 1 := (hval (ξ u)).resolve_left h0
    refine ⟨⟨w, ?_⟩, ⟨u, h0⟩⟩
    rcases hval (ξ w) with hw0 | hw1
    · exact hw0
    · exact absurd (hu1.trans hw1.symm) huw

omit [Nonempty V] [DecidableEq V] in
/-- Away from consensus, the opinion-0 set is neither empty nor everything. -/
private theorem phiZero_ne_empty_ne_univ_of_not_isConsensus {ξ : V → Fin 2}
    (h : ¬ IsConsensus ξ) :
    phiZero ξ ≠ ∅ ∧ phiZero ξ ≠ univ := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_zero_and_nonzero_of_not_isConsensus h
  refine ⟨Finset.ne_empty_of_mem (a := a) (by simp [phiZero, ha]), ?_⟩
  intro hu
  have hbmem : b ∈ phiZero ξ := hu ▸ Finset.mem_univ b
  rw [phiZero, Finset.mem_filter] at hbmem
  exact hb hbmem.2

/-- Away from consensus, the minority set is nonempty. -/
theorem minoritySet_phiZero_ne_empty_of_not_isConsensus
    {G : TemporalGraph V} {s : ℕ} {ξ : V → Fin 2} (h : ¬ IsConsensus ξ) :
    minoritySet G s (phiZero ξ) ≠ ∅ := by
  obtain ⟨hne, hnu⟩ := phiZero_ne_empty_ne_univ_of_not_isConsensus h
  unfold minoritySet
  split_ifs with hc
  · exact hne
  · intro hc2
    rw [Finset.sdiff_eq_empty_iff_subset] at hc2
    exact hnu (Finset.univ_subset_iff.mp hc2)

/-- The configuration with opinion-0 set `T`: vertices in `T` hold opinion `0`,
all others hold opinion `1`. This is the inverse of `phiZero` (`κ = 2`). -/
def phiZeroInv (T : Finset V) : V → Fin 2 := fun v => if v ∈ T then 0 else 1

/-- Every `Fin 2` value is `0` or `1`. -/
theorem fin2_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide

omit [Nonempty V] in
/-- `phiZero ∘ phiZeroInv = id`: the opinion-0 set of `phiZeroInv T` is `T`. -/
theorem phiZero_phiZeroInv (T : Finset V) : phiZero (phiZeroInv T) = T := by
  ext v
  simp only [phiZero, phiZeroInv, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : v ∈ T
  · simp [h]
  · simp [h]

omit [Nonempty V] in
/-- `phiZeroInv ∘ phiZero = id`: reconstructing a configuration from its
opinion-0 set recovers it (uses that the non-zero value of `Fin 2` is `1`). -/
theorem phiZeroInv_phiZero (f : V → Fin 2) : phiZeroInv (phiZero f) = f := by
  funext v
  simp only [phiZeroInv, phiZero, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases fin2_cases (f v) with h | h
  · simp [h]
  · rw [if_neg (by rw [h]; decide), h]

end VoterModel

namespace TemporalGraph

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] {G : TemporalGraph V}

/-- The fiber of `phiZero` over `T`: opinion functions whose opinion-0 set is `T`. -/
private def fib (T : Finset V) : Finset (V → Fin 2) :=
  Finset.univ.filter (fun f => VoterModel.phiZero f = T)

omit [Nonempty V] in
private theorem mem_fib {f : V → Fin 2} {T : Finset V} :
    f ∈ fib T ↔ VoterModel.phiZero f = T := by
  simp [fib]

/-- Each fiber event `{ω | ξ_j ω = f}` is measurable. -/
private theorem xi_eq_measurable (vm : VoterModelAbstract G 2 Ω) (j : ℕ) (f : V → Fin 2) :
    MeasurableSet {ω | vm.ξ j ω = f} :=
  vm.hξ_meas j _ ⟨{f}, trivial, by ext ω; simp [Set.mem_preimage]⟩

/-- Decompose `{ω | phiZero (ξ_j ω) = T}` as the disjoint union of fiber events. -/
private theorem phiZero_event_eq (vm : VoterModelAbstract G 2 Ω) (j : ℕ) (T : Finset V) :
    {ω | VoterModel.phiZero (vm.ξ j ω) = T} = ⋃ f ∈ fib T, {ω | vm.ξ j ω = f} := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, mem_fib]
  exact ⟨fun h => ⟨vm.ξ j ω, h, rfl⟩, fun ⟨_, hf, hω⟩ => hω ▸ hf⟩

/-- The fiber events `{ω | ξ_j ω = f}` are pairwise disjoint. -/
private theorem xi_event_disjoint (vm : VoterModelAbstract G 2 Ω) (j : ℕ)
    (s : Finset (V → Fin 2)) :
    (↑s : Set (V → Fin 2)).PairwiseDisjoint (fun f => {ω | vm.ξ j ω = f}) := by
  intro f _ f' _ hff
  refine Set.disjoint_left.mpr fun ω hω hω' => hff ?_
  simp only [Set.mem_setOf_eq] at hω hω'
  exact hω ▸ hω'

omit [Nonempty V] in
/-- Summing a `PMF` over a fiber of `phiZero` equals its pushforward value. -/
private theorem fib_sum_eq_map (P : PMF (V → Fin 2)) (T : Finset V) :
    ∑ g ∈ fib T, P g = (P.map VoterModel.phiZero) T := by
  rw [PMF.map_apply, tsum_fintype]
  unfold fib
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : VoterModel.phiZero g = T
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun he => h he.symm]

/-- `ω ↦ stepDist G t (ξ_t ω) g` is measurable. -/
private theorem stepDist_apply_measurable (vm : VoterModelAbstract G 2 Ω) (t : ℕ) (g : V → Fin 2) :
    Measurable (fun ω => VoterModel.stepDist G t (vm.ξ t ω) g) := by
  have hξ : @Measurable Ω (V → Fin 2) _ ⊤ (vm.ξ t) :=
    measurable_iff_comap_le.mpr (vm.hξ_meas t)
  exact (measurable_from_top (f := fun f => VoterModel.stepDist G t f g)).comp hξ

/-- The opinion-0 set process `A` of a general κ-opinion voter model is
measurable w.r.t. the ambient σ-algebra (derived from `hξ_meas`). -/
theorem VoterModelAbstract.A_meas {κ : ℕ} [NeZero κ] (vm : VoterModelAbstract G κ Ω) (t : ℕ) :
    MeasurableSpace.comap (vm.opinionZeroSet t) ⊤ ≤ ‹MeasurableSpace Ω› := by
  have hle : MeasurableSpace.comap (vm.opinionZeroSet t) ⊤
      ≤ MeasurableSpace.comap (vm.ξ t) ⊤ := by
    rw [show (vm.opinionZeroSet t)
          = (fun ξ : V → Fin κ => Finset.univ.filter (fun v => ξ v = 0)) ∘ vm.ξ t from rfl,
        ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  exact le_trans hle (vm.hξ_meas t)

/-- **Marginal Markov property for the opinion-0 set process (κ=2).** The joint
probability of `A_t = T` and `A_{t+Δ} = S'` factors through the two-opinion
`opinionProcess₂`. Derived from the general `markovMarginal` by pushforward along `phiZero`. -/
theorem VoterModelAbstract.A_markovMarginal (vm : VoterModelAbstract G 2 Ω) (t Δ : ℕ) (T S' : Finset V) :
    (vm.μ : Measure Ω) ({ω | vm.opinionZeroSet t ω = T} ∩ {ω | vm.opinionZeroSet (t + Δ) ω = S'}) =
      (vm.μ : Measure Ω) {ω | vm.opinionZeroSet t ω = T} * VoterModel.opinionProcess₂ G t Δ T S' := by
  show (vm.μ : Measure _) ({ω | VoterModel.phiZero (vm.ξ t ω) = T}
        ∩ {ω | VoterModel.phiZero (vm.ξ (t + Δ) ω) = S'})
      = (vm.μ : Measure _) {ω | VoterModel.phiZero (vm.ξ t ω) = T}
        * VoterModel.opinionProcess₂ G t Δ T S'
  have hmeasF : MeasurableSet {ω | VoterModel.phiZero (vm.ξ (t + Δ) ω) = S'} := by
    rw [phiZero_event_eq vm (t + Δ) S']
    exact MeasurableSet.biUnion (fib S').countable_toSet
      (fun g _ => xi_eq_measurable vm (t + Δ) g)
  rw [phiZero_event_eq vm t T, Set.iUnion₂_inter]
  rw [measure_biUnion_finset
      (by
        intro f _ f' _ hff
        refine Set.disjoint_left.mpr fun ω hω hω' => hff ?_
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hω hω'
        exact hω.1 ▸ hω'.1)
      (fun f _ => (xi_eq_measurable vm t f).inter hmeasF)]
  rw [measure_biUnion_finset (xi_event_disjoint vm t (fib T))
        (fun f _ => xi_eq_measurable vm t f),
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [phiZero_event_eq vm (t + Δ) S', Set.inter_iUnion₂,
      measure_biUnion_finset
        (by
          intro g _ g' _ hgg
          refine Set.disjoint_left.mpr fun ω hω hω' => hgg ?_
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hω hω'
          exact hω.2 ▸ hω'.2)
        (fun g _ => (xi_eq_measurable vm t f).inter (xi_eq_measurable vm (t + Δ) g))]
  rw [Finset.sum_congr rfl (fun g _ => vm.markovMarginal t Δ f g), ← Finset.mul_sum,
      fib_sum_eq_map, VoterModel.opinionProcess_map_phiZero, mem_fib.mp hf]

/-- **Conditional Markov property for the opinion-0 set process (κ=2).** For any
`B` measurable w.r.t. `σ(A_0, …, A_t)`, `μ(B ∩ {A_{t+1} = S'}) = ∫_B stepDist₂(G,t,A_t)(S')`.
Derived from the general `markovProperty` by pushforward along `phiZero`. -/
theorem VoterModelAbstract.A_markovProperty (vm : VoterModelAbstract G 2 Ω) (t : ℕ) (S' : Finset V) (B : Set Ω)
    (hB : @MeasurableSet Ω (⨆ j ∈ Finset.Iic t,
      MeasurableSpace.comap (vm.opinionZeroSet j) ⊤) B) :
    (vm.μ : Measure Ω) (B ∩ {ω | vm.opinionZeroSet (t + 1) ω = S'}) =
      ∫⁻ ω in B, (VoterModel.stepDist₂ G t (vm.opinionZeroSet t ω)) S' ∂ vm.μ := by
  show (vm.μ : Measure _) (B ∩ {ω | VoterModel.phiZero (vm.ξ (t + 1) ω) = S'})
      = ∫⁻ ω in B, VoterModel.stepDist₂ G t (VoterModel.phiZero (vm.ξ t ω)) S' ∂ vm.μ
  have hle : (⨆ j ∈ Finset.Iic t,
        MeasurableSpace.comap (fun ω => VoterModel.phiZero (vm.ξ j ω)) ⊤)
      ≤ ⨆ j ∈ Finset.Iic t, MeasurableSpace.comap (vm.ξ j) ⊤ := by
    apply iSup₂_mono
    intro j _
    rw [show (fun ω => VoterModel.phiZero (vm.ξ j ω))
          = VoterModel.phiZero ∘ vm.ξ j from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  have hB' : MeasurableSet[⨆ j ∈ Finset.Iic t,
      MeasurableSpace.comap (vm.ξ j) ⊤] B := hle _ hB
  have hBmΩ : MeasurableSet B :=
    (iSup₂_le fun j _ => vm.hξ_meas j) _ hB'
  rw [phiZero_event_eq vm (t + 1) S', Set.inter_iUnion₂,
      measure_biUnion_finset
        (by
          intro g _ g' _ hgg
          refine Set.disjoint_left.mpr fun ω hω hω' => hgg ?_
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hω hω'
          exact hω.2 ▸ hω'.2)
        (fun g _ => hBmΩ.inter (xi_eq_measurable vm (t + 1) g))]
  rw [Finset.sum_congr rfl (fun g _ =>
    (ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure vm.μ _).symm.trans
      (vm.markovProperty t g B hB'))]
  simp only [← VoterModel.stepDist_apply]
  rw [← lintegral_finsetSum (fib S') (fun g _ => stepDist_apply_measurable vm t g)]
  refine lintegral_congr fun ω => ?_
  rw [fib_sum_eq_map, VoterModel.stepDist_map_phiZero]

/-- For `κ = 2`, the σ-algebra generated by `ξ_j` equals the one generated by the
opinion-0 set `A_j`, because `phiZero`/`phiZeroInv` are mutually inverse. -/
theorem VoterModelAbstract.comap_xi_eq_comap_A (vm : VoterModelAbstract G 2 Ω) (j : ℕ) :
    MeasurableSpace.comap (vm.ξ j) ⊤ = MeasurableSpace.comap (vm.opinionZeroSet j) ⊤ := by
  apply le_antisymm
  · rw [show vm.ξ j = VoterModel.phiZeroInv ∘ vm.opinionZeroSet j from
          funext fun ω => (VoterModel.phiZeroInv_phiZero (vm.ξ j ω)).symm,
        ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  · rw [show vm.opinionZeroSet j = VoterModel.phiZero ∘ vm.ξ j from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top

/-- For `κ = 2`, the natural filtration `ℱ_t = σ(ξ_0, …, ξ_t)` coincides with the
opinion-0 set filtration `σ(A_0, …, A_t)`. -/
theorem VoterModelAbstract.fseq_eq_A (vm : VoterModelAbstract G 2 Ω) (t : ℕ) :
    vm.ℱ t = ⨆ j ∈ Finset.Iic t, MeasurableSpace.comap (vm.opinionZeroSet j) ⊤ := by
  show (⨆ j ∈ Finset.Iic t, MeasurableSpace.comap (vm.ξ j) ⊤)
      = ⨆ j ∈ Finset.Iic t, MeasurableSpace.comap (vm.opinionZeroSet j) ⊤
  exact iSup_congr fun j => iSup_congr fun _ => VoterModelAbstract.comap_xi_eq_comap_A vm j

/-- Bridge measurability of `B` from the natural filtration `vm.ℱ t` (= `σ(ξ)`) to
the opinion-0 set history `⨆ j ∈ Iic t, σ(A_j)` (κ=2). The two σ-algebras are equal
via `fseq_eq_A`; this is the form consumed by `A_markovProperty`. -/
theorem VoterModelAbstract.fmeas_to_Asup (vm : VoterModelAbstract G 2 Ω) {t : ℕ} {B : Set Ω}
    (hB : MeasurableSet[vm.ℱ t] B) :
    @MeasurableSet Ω (⨆ j ∈ Finset.Iic t, MeasurableSpace.comap (vm.opinionZeroSet j) ⊤) B :=
  vm.fseq_eq_A t ▸ hB

end TemporalGraph

end

/-! ### VoterProcess.Construction -/

section

/-! ## Canonical construction of `TemporalGraph.VoterModelAbstract G κ Ω` (general `κ`)

This file provides a `TemporalGraph.VoterModelAbstract G κ Ω` for any temporal graph `G`
and any opinion count `κ`, where `Ω = ℕ → (V → Fin κ)` is the full trajectory space of
opinion functions, carrying the Ionescu–Tulcea trajectory measure built from the
`κ`-opinion step kernel `stepDist`. Unlike the two-opinion
`CanonicalConstruction.lean`, the opinion process is the coordinate evaluation
`ξ t ω = ω t` directly, so no `phiZero` bridge is needed.

The existence of this term certifies that the abstract `TemporalGraph.VoterModelAbstract`
structure is **non-vacuous** for every `κ`: the universally quantified headline
upper-bound theorems are not vacuously true.

## Main definitions

- `voterKernel G n` — the `κ`-opinion step kernel on path prefixes.
- `ofDeterministicAbstract G ξ₀` — the canonical `VoterModelAbstract G κ (ℕ → (V → Fin κ))` with
  deterministic initial law `ξ₀` and coordinate process `ξ t ω = ω t`.

## Main results

- `voterTrajectoryMeasureFrom_markovProperty` — conditional Markov property.
-/


open MeasureTheory ProbabilityTheory Finset Preorder Filter
open scoped BigOperators ENNReal Topology


namespace VoterModel

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {κ : ℕ} [NeZero κ]

/-- The state-space family for the `κ`-opinion trajectory-space realization. -/
abbrev OpinionStateFamily (V : Type*) (κ : ℕ) : ℕ → Type _ := fun _ => (V → Fin κ)

/-- The space of `κ`-opinion trajectories. -/
abbrev OpinionTrajectorySpace (V : Type*) (κ : ℕ) : Type _ := ℕ → (V → Fin κ)

/-- The prefix type recording opinion functions up to time `n`. -/
abbrev OpinionPrefixType (V : Type*) (κ : ℕ) (n : ℕ) : Type _ :=
  Π i : Finset.Iic n, OpinionStateFamily V κ i

/-- The `κ`-opinion voter step kernel on path prefixes. -/
def voterKernel (G : TemporalGraph V) (n : ℕ) :
    Kernel (OpinionPrefixType V κ n) (V → Fin κ) :=
  Kernel.ofFunOfCountable (fun x => (stepDist G n (x ⟨n, by simp⟩)).toMeasure)

instance (G : TemporalGraph V) (n : ℕ) : IsMarkovKernel (voterKernel G (κ := κ) n) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure ((stepDist G n (x ⟨n, by simp⟩)).toMeasure)
    infer_instance

/-- The `κ`-opinion path law obtained by iterating `voterKernel` from `μ0`. -/
abbrev voterTrajectoryMeasureFrom (G : TemporalGraph V) (μ0 : Measure (V → Fin κ)) :
    Measure (OpinionTrajectorySpace V κ) :=
  Kernel.trajMeasure (X := OpinionStateFamily V κ) μ0 (fun n => voterKernel G n)

omit [NeZero κ] in
/-- The conditional Markov property of the `κ`-opinion trajectory measure: for any
set `B` measurable w.r.t. the path filtration up to `n`,
`μ(B ∩ {ω (n+1) = g}) = ∫⁻ ω in B, stepDist G n (ω n) {g} ∂ μ`. -/
theorem voterTrajectoryMeasureFrom_markovProperty
    (G : TemporalGraph V) (μ₀ : Measure (V → Fin κ)) [IsProbabilityMeasure μ₀]
    (n : ℕ) (g : V → Fin κ) (B : Set (OpinionTrajectorySpace V κ))
    (hB : @MeasurableSet (OpinionTrajectorySpace V κ) (⨆ i ∈ Finset.Iic n,
      MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
        (inferInstance : MeasurableSpace (V → Fin κ))) B) :
    voterTrajectoryMeasureFrom G μ₀ (B ∩ {ω | ω (n + 1) = g}) =
      ∫⁻ ω in B, (stepDist G n (ω n)).toMeasure {g}
        ∂ voterTrajectoryMeasureFrom G μ₀ := by
  classical
  set μ := voterTrajectoryMeasureFrom G μ₀
  have hcompProd :
      μ.map (frestrictLe n) ⊗ₘ voterKernel G n =
        μ.map (fun x => (frestrictLe n x, x (n + 1))) :=
    ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hfilt_eq :
      (⨆ i ∈ Finset.Iic n,
        MeasurableSpace.comap (fun (ω : OpinionTrajectorySpace V κ) => ω i)
          (inferInstance : MeasurableSpace (V → Fin κ))) =
      MeasureTheory.Filtration.piLE (X := OpinionStateFamily V κ) n := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    change _ = MeasurableSpace.pi.comap (frestrictLe (π := OpinionStateFamily V κ) n)
    unfold MeasurableSpace.pi
    rw [MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    apply le_antisymm
    · apply iSup₂_le
      intro i hi
      rw [Finset.mem_Iic] at hi
      exact le_trans (le_of_eq (by congr 1))
        (le_iSup _ ⟨i, Finset.mem_Iic.mpr hi⟩)
    · apply iSup_le
      intro ⟨j, hj⟩
      rw [Finset.mem_Iic] at hj
      exact le_trans (le_of_eq (by congr 1))
        (le_iSup₂ j (Finset.mem_Iic.mpr hj))
  rw [hfilt_eq, Filtration.piLE_eq_comap_frestrictLe] at hB
  obtain ⟨A, hA, hAB⟩ := MeasurableSpace.measurableSet_comap.mp hB
  subst hAB
  have hinter :
      frestrictLe (π := OpinionStateFamily V κ) n ⁻¹' A ∩ {ω | ω (n + 1) = g} =
      (fun ω => (frestrictLe n ω, ω (n + 1))) ⁻¹' (A ×ˢ {g}) := by
    ext ω; simp [Set.mem_prod]
  rw [hinter,
    ← Measure.map_apply (by fun_prop) (hA.prod (MeasurableSet.singleton g)),
    ← hcompProd,
    Measure.compProd_apply_prod hA (MeasurableSet.singleton g)]
  have hκ_meas : Measurable (fun h => voterKernel G n h {g}) := by
    refine (Kernel.measurable_coe _ (MeasurableSet.singleton g)).comp ?_
    exact measurable_id
  rw [setLIntegral_map hA hκ_meas (measurable_frestrictLe n)]
  refine setLIntegral_congr_fun (measurable_frestrictLe n hA) (fun ω _ => ?_)
  show voterKernel G n (frestrictLe n ω) {g} = (stepDist G n (ω n)).toMeasure {g}
  simp only [voterKernel, Kernel.ofFunOfCountable]
  rfl

omit [NeZero κ] in
/-- The conditional Markov property iterated `Δ` steps:
`μ(B ∩ {ω (t+Δ) = S'}) = ∫⁻ ω in B, opinionProcess G t Δ (ω t) S' ∂ μ`
for `B` measurable in `⨆ i ∈ Iic t, comap (eval i) ⊤`. -/
theorem voterTrajectoryMeasureFrom_multistep_filtration
    (G : TemporalGraph V) (μ₀ : Measure (V → Fin κ)) [IsProbabilityMeasure μ₀]
    (t Δ : ℕ) (S' : V → Fin κ) (B : Set (OpinionTrajectorySpace V κ))
    (hB : @MeasurableSet (OpinionTrajectorySpace V κ) (⨆ i ∈ Finset.Iic t,
      MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
        (inferInstance : MeasurableSpace (V → Fin κ))) B) :
    voterTrajectoryMeasureFrom G μ₀ (B ∩ {ω | ω (t + Δ) = S'}) =
      ∫⁻ ω in B, (VoterModel.opinionProcess G t Δ (ω t)) S'
        ∂ voterTrajectoryMeasureFrom G μ₀ := by
  classical
  set μ := voterTrajectoryMeasureFrom G μ₀ with hμ_def
  -- Ambient measurability of B
  have hBm : MeasurableSet B := by
    have hle : (⨆ i ∈ Finset.Iic t,
        MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
          (inferInstance : MeasurableSpace (V → Fin κ))) ≤
      (inferInstance : MeasurableSpace (OpinionTrajectorySpace V κ)) := by
      apply iSup₂_le
      intro i _
      exact (measurable_pi_apply i).comap_le
    exact hle _ hB
  -- The function ω ↦ opinionProcess G t n (ω t) S' is measurable
  have hmeas_op : ∀ (n : ℕ) (T' : V → Fin κ),
      Measurable (fun ω : OpinionTrajectorySpace V κ =>
        (VoterModel.opinionProcess G t n (ω t)) T') := by
    intro n T'
    have hop_meas : Measurable
        (fun s : V → Fin κ => (VoterModel.opinionProcess G t n s) T') :=
      measurable_of_finite _
    exact hop_meas.comp (measurable_pi_apply t)
  have hAset_meas : ∀ (j : ℕ) (T : V → Fin κ),
      MeasurableSet {ω : OpinionTrajectorySpace V κ | ω j = T} := by
    intro j T
    have : Measurable (fun ω : OpinionTrajectorySpace V κ => ω j) := measurable_pi_apply j
    exact this (by exact MeasurableSet.singleton T : MeasurableSet ({T} : Set (V → Fin κ)))
  induction Δ generalizing S' with
  | zero =>
    -- opinionProcess G t 0 a = PMF.pure a
    simp only [VoterModel.opinionProcess, PMF.pure_apply, Nat.add_zero]
    have hbase : ∫⁻ (ω : OpinionTrajectorySpace V κ) in B,
          (if S' = ω t then (1:ENNReal) else 0) ∂ μ =
        μ (B ∩ {x | x t = S'}) := by
      have heq : ∀ ω : OpinionTrajectorySpace V κ,
          (if S' = ω t then (1:ENNReal) else 0) =
          Set.indicator {x : OpinionTrajectorySpace V κ | x t = S'} (fun _ => 1) ω :=
        fun ω => by simp [Set.indicator_apply, eq_comm]
      simp_rw [heq, setLIntegral_indicator (hAset_meas t S'), setLIntegral_one,
        Set.inter_comm]
    exact_mod_cast hbase.symm
  | succ Δ' ih =>
    show μ (B ∩ {ω | ω ((t + Δ') + 1) = S'}) =
      ∫⁻ ω in B, (VoterModel.opinionProcess G t (Δ' + 1) (ω t)) S' ∂ μ
    -- opinionProcess G t (Δ'+1) a = (opinionProcess G t Δ' a).bind (stepDist G (t+Δ'))
    simp only [VoterModel.opinionProcess, PMF.bind_apply]
    -- Partition B ∩ {ω (t+Δ'+1) = S'} over atoms {ω (t+Δ') = T'}
    have hB_eq : B ∩ {ω : OpinionTrajectorySpace V κ | ω ((t + Δ') + 1) = S'} =
        ⋃ T' : V → Fin κ,
          B ∩ {ω | ω (t + Δ') = T'} ∩ {ω | ω ((t + Δ') + 1) = S'} := by
      ext ω; simp [eq_comm]
    have hpw : Pairwise fun (T1 T2 : V → Fin κ) =>
        Disjoint
          (B ∩ {ω : OpinionTrajectorySpace V κ | ω (t + Δ') = T1} ∩
            {ω | ω ((t + Δ') + 1) = S'})
          (B ∩ {ω | ω (t + Δ') = T2} ∩ {ω | ω ((t + Δ') + 1) = S'}) :=
      fun T1 T2 hne =>
        Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.1.2 ▸ h2.1.2)
    have hmset : ∀ T' : V → Fin κ,
        MeasurableSet
          (B ∩ {ω : OpinionTrajectorySpace V κ | ω (t + Δ') = T'} ∩
            {ω | ω ((t + Δ') + 1) = S'}) :=
      fun T' =>
        (hBm.inter (hAset_meas (t + Δ') T')).inter (hAset_meas ((t + Δ') + 1) S')
    rw [hB_eq, measure_iUnion (fun T1 T2 hne => hpw hne) hmset]
    -- B ∈ ⨆ j ∈ Iic (t+Δ'), comap (eval j) ⊤, since t ≤ t+Δ'
    have hBt_meas : @MeasurableSet (OpinionTrajectorySpace V κ)
        (⨆ i ∈ Finset.Iic (t + Δ'),
          MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
            (inferInstance : MeasurableSpace (V → Fin κ))) B := by
      have hmono : (⨆ i ∈ Finset.Iic t,
          MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
            (inferInstance : MeasurableSpace (V → Fin κ))) ≤
        (⨆ i ∈ Finset.Iic (t + Δ'),
          MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
            (inferInstance : MeasurableSpace (V → Fin κ))) := by
        apply iSup₂_le
        intro i hi
        rw [Finset.mem_Iic] at hi
        exact le_iSup₂_of_le i
          (Finset.mem_Iic.mpr (le_trans hi (Nat.le_add_right t Δ'))) le_rfl
      exact hmono _ hB
    -- For each T', apply markovProperty at (t+Δ') with B' := B ∩ {ω (t+Δ') = T'}.
    have hcM : ∀ T' : V → Fin κ,
        μ (B ∩ {ω : OpinionTrajectorySpace V κ | ω (t + Δ') = T'} ∩
            {ω | ω ((t + Δ') + 1) = S'}) =
          (VoterModel.stepDist G (t + Δ') T').toMeasure {S'} *
            μ (B ∩ {ω | ω (t + Δ') = T'}) := by
      intro T'
      have hBT'_filt : @MeasurableSet (OpinionTrajectorySpace V κ)
          (⨆ i ∈ Finset.Iic (t + Δ'),
            MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
              (inferInstance : MeasurableSpace (V → Fin κ)))
          (B ∩ {ω | ω (t + Δ') = T'}) := by
        apply MeasurableSet.inter hBt_meas
        have hsub : MeasurableSpace.comap
            (fun ω : OpinionTrajectorySpace V κ => ω (t + Δ'))
            (inferInstance : MeasurableSpace (V → Fin κ)) ≤
          (⨆ i ∈ Finset.Iic (t + Δ'),
            MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
              (inferInstance : MeasurableSpace (V → Fin κ))) :=
          le_iSup₂_of_le (t + Δ') (Finset.mem_Iic.mpr le_rfl) le_rfl
        apply hsub
        exact ⟨{T'}, MeasurableSet.singleton T', by ext; simp⟩
      rw [voterTrajectoryMeasureFrom_markovProperty G μ₀ (t + Δ') S'
        (B ∩ {ω | ω (t + Δ') = T'}) hBT'_filt]
      rw [setLIntegral_congr_fun (hBm.inter (hAset_meas (t + Δ') T'))
        (g := fun _ => (VoterModel.stepDist G (t + Δ') T').toMeasure {S'})
        (fun ω hω => by
          show (VoterModel.stepDist G (t + Δ') (ω (t + Δ'))).toMeasure {S'} =
            (VoterModel.stepDist G (t + Δ') T').toMeasure {S'}
          rw [show ω (t + Δ') = T' from hω.2])]
      rw [setLIntegral_const, mul_comm]
    simp_rw [hcM]
    -- Apply IH
    simp_rw [ih]
    -- Pull constant stepDist out of integral, swap with tsum
    have hpull : ∀ T' : V → Fin κ,
        (VoterModel.stepDist G (t + Δ') T').toMeasure {S'} *
            ∫⁻ (ω : OpinionTrajectorySpace V κ) in B,
              (VoterModel.opinionProcess G t Δ' (ω t)) T' ∂ μ =
          ∫⁻ (ω : OpinionTrajectorySpace V κ) in B,
            (VoterModel.stepDist G (t + Δ') T').toMeasure {S'} *
              (VoterModel.opinionProcess G t Δ' (ω t)) T' ∂ μ :=
      fun T' => (lintegral_const_mul _ (hmeas_op Δ' T')).symm
    trans (∑' T' : V → Fin κ,
        ∫⁻ (ω : OpinionTrajectorySpace V κ) in B,
          (VoterModel.stepDist G (t + Δ') T').toMeasure {S'} *
            (VoterModel.opinionProcess G t Δ' (ω t)) T' ∂ μ)
    · congr 1; ext T'; exact hpull T'
    · rw [← lintegral_tsum
        (fun T' => ((hmeas_op Δ' T').const_mul _).aemeasurable.restrict)]
      congr 1; ext ω
      apply tsum_congr
      intro T'
      -- (stepDist G (t+Δ') T').toMeasure {S'} = (stepDist G (t+Δ') T') S'
      rw [show (VoterModel.stepDist G (t + Δ') T').toMeasure {S'} =
        (VoterModel.stepDist G (t + Δ') T') S' from by
        rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]]
      ring

omit [NeZero κ] in
/-- Multistep marginal Markov property: derived from the multistep filtered
form by taking `B = {ω | ω t = T}`. -/
theorem voterTrajectoryMeasureFrom_markovMarginal
    (G : TemporalGraph V) (μ₀ : Measure (V → Fin κ)) [IsProbabilityMeasure μ₀]
    (t Δ : ℕ) (T S' : V → Fin κ) :
    voterTrajectoryMeasureFrom G μ₀
        ({ω | ω t = T} ∩ {ω | ω (t + Δ) = S'}) =
      voterTrajectoryMeasureFrom G μ₀ {ω | ω t = T} *
        (VoterModel.opinionProcess G t Δ T) S' := by
  classical
  have hB_filt : @MeasurableSet (OpinionTrajectorySpace V κ)
      (⨆ i ∈ Finset.Iic t,
        MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
          (inferInstance : MeasurableSpace (V → Fin κ)))
      {ω | ω t = T} := by
    have hsub : MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω t)
        (inferInstance : MeasurableSpace (V → Fin κ)) ≤
      (⨆ i ∈ Finset.Iic t,
        MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
          (inferInstance : MeasurableSpace (V → Fin κ))) :=
      le_iSup₂_of_le t (Finset.mem_Iic.mpr le_rfl) le_rfl
    apply hsub
    exact ⟨{T}, MeasurableSet.singleton T, by ext; simp⟩
  rw [voterTrajectoryMeasureFrom_multistep_filtration G μ₀ t Δ S' _ hB_filt]
  have hmB : MeasurableSet {ω : OpinionTrajectorySpace V κ | ω t = T} := by
    have : Measurable (fun ω : OpinionTrajectorySpace V κ => ω t) := measurable_pi_apply t
    exact this (by exact MeasurableSet.singleton T : MeasurableSet ({T} : Set (V → Fin κ)))
  rw [setLIntegral_congr_fun hmB
    (g := fun _ => (VoterModel.opinionProcess G t Δ T) S')
    (fun ω hω => by
      show (VoterModel.opinionProcess G t Δ (ω t)) S' =
        (VoterModel.opinionProcess G t Δ T) S'
      rw [show ω t = T from hω])]
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    mul_comm]

omit [NeZero κ] in
/-- The initial marginal of `voterTrajectoryMeasureFrom G μ₀` equals `μ₀`. -/
theorem voterTrajectoryMeasureFrom_eval_zero
    (G : TemporalGraph V) (μ₀ : Measure (V → Fin κ)) [IsProbabilityMeasure μ₀] :
    (voterTrajectoryMeasureFrom G μ₀).map
      (fun ω : OpinionTrajectorySpace V κ => ω 0) = μ₀ := by
  classical
  set kern : (n : ℕ) → Kernel (OpinionPrefixType V κ n) (V → Fin κ) :=
    fun n => voterKernel G n
  set μA : Measure (OpinionTrajectorySpace V κ) := voterTrajectoryMeasureFrom G μ₀ with hμA_def
  have hcomp : (fun ω : OpinionTrajectorySpace V κ => ω 0) =
      (fun x : OpinionPrefixType V κ 0 => x ⟨0, by simp⟩) ∘
        Preorder.frestrictLe (π := OpinionStateFamily V κ) 0 := by
    funext ω; rfl
  rw [show μA.map (fun ω : OpinionTrajectorySpace V κ => ω 0) = _ from rfl, hcomp,
      ← Measure.map_map (by fun_prop) (by fun_prop)]
  rw [show μA = Kernel.trajMeasure μ₀ kern from rfl, Kernel.trajMeasure,
      Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hid : (fun x : OpinionPrefixType V κ 0 => x ⟨0, by simp⟩) ∘
      (MeasurableEquiv.piUnique
        ((fun i : Finset.Iic 0 ↦ OpinionStateFamily V κ i))).symm = id := by
    funext x; rfl
  rw [hid, Measure.map_id]

omit [NeZero κ] in
/-- Initial marginal: `μA {ω 0 = ξ₀} = μ₀ {ξ₀}`. -/
theorem voterTrajectoryMeasureFrom_marginal_zero
    (G : TemporalGraph V) (μ₀ : Measure (V → Fin κ)) [IsProbabilityMeasure μ₀]
    (ξ₀ : V → Fin κ) :
    voterTrajectoryMeasureFrom G μ₀ {ω | ω 0 = ξ₀} = μ₀ {ξ₀} := by
  have hpre : (fun ω : OpinionTrajectorySpace V κ => ω 0) ⁻¹' {ξ₀} = {ω | ω 0 = ξ₀} := by
    ext ω; simp [Set.mem_preimage, Set.mem_singleton_iff]
  rw [← hpre, ← Measure.map_apply (by fun_prop) (MeasurableSet.singleton ξ₀),
      voterTrajectoryMeasureFrom_eval_zero]

/-- Canonical `κ`-opinion voter model on `G` with deterministic initial state `ξ₀`,
built on the full trajectory space `ℕ → (V → Fin κ)` carrying the Ionescu–Tulcea
trajectory measure. The opinion process is the coordinate evaluation `ξ t ω = ω t`. -/
noncomputable def ofDeterministicAbstract (G : TemporalGraph V) (ξ₀ : V → Fin κ) :
    TemporalGraph.VoterModelAbstract G κ (OpinionTrajectorySpace V κ) where
  μ := ⟨voterTrajectoryMeasureFrom G (Measure.dirac ξ₀), by
    haveI : IsProbabilityMeasure (Measure.dirac ξ₀ : Measure (V → Fin κ)) :=
      Measure.dirac.isProbabilityMeasure
    infer_instance⟩
  ξ := fun t ω => ω t
  hξ_meas := fun t => by
    -- The structure hardcodes the codomain σ-algebra as `⊤`; bridge to the global
    -- `MeasurableSpace (V → Fin κ)` via `inferInstance = ⊤` (finite/discrete space).
    have htop : (inferInstance : MeasurableSpace (V → Fin κ)) = ⊤ :=
      le_antisymm le_top (fun _ _ => MeasurableSet.of_discrete)
    rw [← htop]
    exact (measurable_pi_apply (δ := ℕ) (X := fun _ => V → Fin κ) t).comap_le
  markovProperty := by
    intro t g B hB
    haveI : IsProbabilityMeasure (Measure.dirac ξ₀ : Measure (V → Fin κ)) :=
      Measure.dirac.isProbabilityMeasure
    let ν : ProbabilityMeasure (OpinionTrajectorySpace V κ) :=
      ⟨voterTrajectoryMeasureFrom G (Measure.dirac ξ₀), inferInstance⟩
    change (↑(ν (B ∩ {ω | ω (t + 1) = g})) : ℝ≥0∞) =
      ∫⁻ ω in B, ∏ v, (TemporalGraph.VoterModel.nextOpinionDist G t (ω t) v) (g v)
        ∂(ν : Measure (OpinionTrajectorySpace V κ))
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    have htop : (inferInstance : MeasurableSpace (V → Fin κ)) = ⊤ :=
      le_antisymm le_top (fun _ _ => MeasurableSet.of_discrete)
    -- Bridge the structure's `⊤`-filtration hypothesis to the global-instance one.
    have hB' : @MeasurableSet (OpinionTrajectorySpace V κ) (⨆ i ∈ Finset.Iic t,
        MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
          (inferInstance : MeasurableSpace (V → Fin κ))) B := by
      have hfeq : (⨆ i ∈ Finset.Iic t,
          MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
            (inferInstance : MeasurableSpace (V → Fin κ))) =
          (⨆ i ∈ Finset.Iic t,
            MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
              (⊤ : MeasurableSpace (V → Fin κ))) := by
        simp only [htop]
      rw [hfeq]; exact hB
    simp only [← stepDist_apply]
    show voterTrajectoryMeasureFrom G (Measure.dirac ξ₀) (B ∩ {ω | ω (t + 1) = g}) =
      ∫⁻ ω in B, (stepDist G t (ω t)) g
        ∂ voterTrajectoryMeasureFrom G (Measure.dirac ξ₀)
    rw [voterTrajectoryMeasureFrom_markovProperty G (Measure.dirac ξ₀) t g B hB']
    refine setLIntegral_congr_fun ?_ (fun ω _ => ?_)
    · have hle : (⨆ i ∈ Finset.Iic t,
          MeasurableSpace.comap (fun ω : OpinionTrajectorySpace V κ => ω i)
            (inferInstance : MeasurableSpace (V → Fin κ))) ≤
        (inferInstance : MeasurableSpace (OpinionTrajectorySpace V κ)) := by
        apply iSup₂_le
        intro i _
        exact (measurable_pi_apply i).comap_le
      exact hle _ hB'
    · exact PMF.toMeasure_apply_singleton (stepDist G t (ω t)) g (MeasurableSet.singleton g)

end VoterModel

namespace VoterModel

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- For the canonical κ=2 voter model `ofDeterministicAbstract G ξ₀` with `Measure.dirac ξ₀`
initial law, the marginal of the opinion-0 set process `A` at any time `Δ` equals the
PMF `opinionProcess₂ G 0 Δ (phiZero ξ₀)`. This bridges the coordinate process
`ξ t ω = ω t` (general `κ`) to the two-opinion set process via `phiZero`. -/
theorem ofDeterministicAbstract_markov_almostSure_init
    (G : TemporalGraph V) (ξ₀ : V → Fin 2) (Δ : ℕ) (S' : Finset V) :
    ((ofDeterministicAbstract G ξ₀).μ : Measure (OpinionTrajectorySpace V 2))
        {ω | (ofDeterministicAbstract G ξ₀).opinionZeroSet Δ ω = S'} =
      VoterModel.opinionProcess₂ G 0 Δ (phiZero ξ₀) S' := by
  classical
  haveI : IsProbabilityMeasure (Measure.dirac ξ₀ : Measure (V → Fin 2)) :=
    Measure.dirac.isProbabilityMeasure
  -- `A Δ ω = phiZero (ω Δ)` since `ξ t ω = ω t` and `A = {v | ξ v = 0} = phiZero`.
  have hA : ∀ ω : OpinionTrajectorySpace V 2,
      (ofDeterministicAbstract G ξ₀).opinionZeroSet Δ ω = phiZero (ω Δ) := fun ω => rfl
  simp only [hA]
  show voterTrajectoryMeasureFrom G (Measure.dirac ξ₀)
      {ω : OpinionTrajectorySpace V 2 | phiZero (ω Δ) = S'}
      = VoterModel.opinionProcess₂ G 0 Δ (phiZero ξ₀) S'
  set μ := voterTrajectoryMeasureFrom G (Measure.dirac ξ₀) with hμ
  haveI : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  -- The initial coordinate equals `ξ₀` almost surely.
  have hinit : μ {ω : OpinionTrajectorySpace V 2 | ω 0 = ξ₀} = 1 := by
    rw [hμ, voterTrajectoryMeasureFrom_marginal_zero]
    simp
  have hmeas0 : MeasurableSet {ω : OpinionTrajectorySpace V 2 | ω 0 = ξ₀} := by
    have hm : Measurable (fun ω : OpinionTrajectorySpace V 2 => ω 0) := measurable_pi_apply 0
    exact hm (MeasurableSet.singleton ξ₀)
  have hcompl : {ω : OpinionTrajectorySpace V 2 | ω 0 ≠ ξ₀} = {ω | ω 0 = ξ₀}ᶜ := by
    ext ω; simp [Set.mem_compl_iff]
  have hmeas_ne : MeasurableSet {ω : OpinionTrajectorySpace V 2 | ω 0 ≠ ξ₀} := by
    rw [hcompl]; exact hmeas0.compl
  have hzero : μ {ω : OpinionTrajectorySpace V 2 | ω 0 ≠ ξ₀} = 0 := by
    rw [hcompl, measure_compl hmeas0 (measure_ne_top _ _), measure_univ, hinit]
    simp
  -- Per-state marginal: `μ {ω Δ = g} = opinionProcess G 0 Δ ξ₀ g`.
  have hg : ∀ g : V → Fin 2,
      μ {ω : OpinionTrajectorySpace V 2 | ω Δ = g}
        = VoterModel.opinionProcess G 0 Δ ξ₀ g := by
    intro g
    have hmarkov := voterTrajectoryMeasureFrom_markovMarginal G (Measure.dirac ξ₀) 0 Δ ξ₀ g
    rw [show (0 + Δ) = Δ from by ring, ← hμ, hinit, one_mul] at hmarkov
    have hmeasΔ : MeasurableSet {ω : OpinionTrajectorySpace V 2 | ω Δ = g} := by
      have hm : Measurable (fun ω : OpinionTrajectorySpace V 2 => ω Δ) := measurable_pi_apply Δ
      exact hm (MeasurableSet.singleton g)
    have hzero_other :
        μ ({ω : OpinionTrajectorySpace V 2 | ω 0 ≠ ξ₀} ∩ {ω | ω Δ = g}) = 0 :=
      measure_mono_null Set.inter_subset_left hzero
    have hsplit : {ω : OpinionTrajectorySpace V 2 | ω Δ = g} =
        ({ω | ω 0 = ξ₀} ∩ {ω | ω Δ = g}) ∪ ({ω | ω 0 ≠ ξ₀} ∩ {ω | ω Δ = g}) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Ne]
      constructor
      · intro h
        by_cases h0 : ω 0 = ξ₀
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr ⟨h0, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hdisj : Disjoint ({ω : OpinionTrajectorySpace V 2 | ω 0 = ξ₀} ∩ {ω | ω Δ = g})
        ({ω | ω 0 ≠ ξ₀} ∩ {ω | ω Δ = g}) := by
      rw [Set.disjoint_left]
      intro ω ⟨h1, _⟩ ⟨h2, _⟩
      exact h2 h1
    rw [hsplit, measure_union hdisj (hmeas_ne.inter hmeasΔ), hzero_other, add_zero]
    exact hmarkov
  -- Decompose `{ω | phiZero (ω Δ) = S'}` over the `phiZero`-fiber of `S'`.
  have hunion : {ω : OpinionTrajectorySpace V 2 | phiZero (ω Δ) = S'} =
      ⋃ g : V → Fin 2,
        (if phiZero g = S' then {ω : OpinionTrajectorySpace V 2 | ω Δ = g} else ∅) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨ω Δ, by simp only [if_pos h, Set.mem_setOf_eq]⟩
    · rintro ⟨g, hg'⟩
      by_cases hpz : phiZero g = S'
      · rw [if_pos hpz] at hg'
        rw [show ω Δ = g from hg']; exact hpz
      · rw [if_neg hpz] at hg'; exact absurd hg' (by simp)
  have hmeas_fiber : ∀ g : V → Fin 2,
      MeasurableSet
        (if phiZero g = S' then {ω : OpinionTrajectorySpace V 2 | ω Δ = g} else ∅) := by
    intro g
    by_cases h : phiZero g = S'
    · rw [if_pos h]
      have hm : Measurable (fun ω : OpinionTrajectorySpace V 2 => ω Δ) := measurable_pi_apply Δ
      exact hm (MeasurableSet.singleton g)
    · rw [if_neg h]; exact MeasurableSet.empty
  have hdisj' : Pairwise (Function.onFun Disjoint
      (fun g : V → Fin 2 =>
        if phiZero g = S' then {ω : OpinionTrajectorySpace V 2 | ω Δ = g} else ∅)) := by
    intro g1 g2 hne
    simp only [Function.onFun]
    by_cases h1 : phiZero g1 = S' <;> by_cases h2 : phiZero g2 = S'
    · rw [if_pos h1, if_pos h2, Set.disjoint_left]
      intro ω ha hb; exact hne (ha ▸ hb)
    · rw [if_neg h2]; simp
    · rw [if_neg h1]; simp
    · rw [if_neg h1]; simp
  rw [hunion, measure_iUnion hdisj' hmeas_fiber,
      ← VoterModel.opinionProcess_map_phiZero, PMF.map_apply]
  apply tsum_congr
  intro g
  by_cases h : phiZero g = S'
  · rw [if_pos h, if_pos h.symm]; exact hg g
  · rw [if_neg h, if_neg (fun he => h he.symm), measure_empty]

end VoterModel

end

/-! ### Probability.Preliminaries -/

section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators


private theorem hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
  {X : Ω → ℝ} (hXm : Measurable[mΩ] X)
    {a b : ℝ}
    (hb : ∀ᵐ ω ∂ μ, X ω ∈ Set.Icc a b)
    (hc : μ[X | m] =ᵐ[μ] 0) :
    HasCondSubgaussianMGF m hm X ((‖b - a‖₊ / 2) ^ 2) μ := by
  rw [HasCondSubgaussianMGF]
  refine Kernel.HasSubgaussianMGF.of_rat ?_ ?_
  · intro t
    have h_int : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
      integrable_exp_mul_of_mem_Icc hXm.aemeasurable hb
    rw [condExpKernel_comp_trim (μ := μ) (m := m) (mΩ := mΩ) hm]
    exact h_int
  · let s : Set Ω := X ⁻¹' (Set.Icc a b)ᶜ
    have hs : @MeasurableSet Ω mΩ s := hXm (isClosed_Icc.measurableSet.compl)
    have hs_zero : μ s = 0 := by
      have hs_ae : sᶜ ∈ ae μ := by
        filter_upwards [hb] with ω hω
        simpa [s] using hω
      exact compl_mem_ae_iff.1 hs_ae
    have h_ind_zero : Set.indicator s (fun _ => (1 : ℝ)) =ᵐ[μ] 0 := by
      filter_upwards [compl_mem_ae_iff.2 hs_zero] with ω hω
      have hsω : ω ∉ s := by simpa using hω
      simp [hsω]
    have hcond_prob_zero : μ⟦s | m⟧ =ᵐ[μ] 0 := by
      change μ[Set.indicator s (fun _ => (1 : ℝ)) | m] =ᵐ[μ] 0
      exact (condExp_congr_ae h_ind_zero).trans <|
        Filter.EventuallyEq.of_eq (condExp_zero (μ := μ) (m := m))
    have hcond_prob_zero_trim : μ⟦s | m⟧ =ᵐ[μ.trim hm] 0 :=
      stronglyMeasurable_condExp.ae_eq_trim_of_stronglyMeasurable hm stronglyMeasurable_zero
        hcond_prob_zero
    have hkernel_zero : (fun ω ↦ (condExpKernel (mΩ := mΩ) μ m ω).real s) =ᵐ[μ.trim hm] 0 :=
      (condExpKernel_ae_eq_trim_condExp (μ := μ) (m := m) (mΩ := mΩ) hm hs).trans
        hcond_prob_zero_trim
    have hkernel_mem :
        ∀ᵐ ω ∂ μ.trim hm, ∀ᵐ y ∂ condExpKernel (mΩ := mΩ) μ m ω, X y ∈ Set.Icc a b := by
      filter_upwards [hkernel_zero] with ω hω
      have hω' : ((condExpKernel (mΩ := mΩ) μ m ω).real s) = 0 := by
        simpa using hω
      have hs_zero' : condExpKernel (mΩ := mΩ) μ m ω s = 0 := by
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hω'
        rcases hω' with hω' | hω'
        · exact hω'
        · exact (measure_ne_top _ _ hω').elim
      filter_upwards [compl_mem_ae_iff.2 hs_zero'] with y hy
      simpa [s] using hy
    have hX_int : Integrable X μ := Integrable.of_mem_Icc a b hXm.aemeasurable hb
    have hc_trim : μ[X | m] =ᵐ[μ.trim hm] 0 :=
      stronglyMeasurable_condExp.ae_eq_trim_of_stronglyMeasurable hm stronglyMeasurable_zero hc
    have hkernel_int_zero : ∀ᵐ ω ∂ μ.trim hm, ∫ y, X y ∂ condExpKernel (mΩ := mΩ) μ m ω = 0 := by
      filter_upwards [condExp_ae_eq_trim_integral_condExpKernel (μ := μ) (m := m) (mΩ := mΩ) hm hX_int,
        hc_trim] with ω hω_int hω_zero
      rw [hω_zero] at hω_int
      simpa using hω_int.symm
    intro q
    filter_upwards [hkernel_mem, hkernel_int_zero] with ω hω_mem hω_int
    have hsubG : HasSubgaussianMGF X ((‖b - a‖₊ / 2) ^ 2) (condExpKernel (mΩ := mΩ) μ m ω) :=
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (hXm.aemeasurable : AEMeasurable X (condExpKernel (mΩ := mΩ) μ m ω)) hω_mem hω_int
    simpa using hsubG.mgf_le q

/-- \label{lem:azuma-inequality}

One-sided Azuma's inequality — the paper's `lem:azuma-inequality` (one-sided form
`P(Yₙ − Y₀ ≥ T) ≤ exp(−T²/(2∑cᵢ²))`). Also the internal helper underlying the
two-sided variant.

Let `(Y_t)` be a martingale w.r.t. a filtration `(ℱ_t)`. Let `n ∈ ℕ` and
suppose there exist constants `c₁, …, cₙ ≥ 0` such that
`|Y_i − Y_{i−1}| ≤ cᵢ` a.s. for every `i ∈ {1, …, n}`. Then for every
`T ≥ 0`,
`P(Yₙ − Y₀ ≥ T) ≤ exp(−T² / (2 ∑_{i=1}^{n} cᵢ²))`.

The `StandardBorelSpace Ω` hypothesis is not in the paper but is required by the Mathlib
sub-Gaussian MGF machinery (`hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero` and
`measure_sum_ge_le_of_hasCondSubgaussianMGF` both require it for measure disintegration
via `condExpKernel`). In our application `Ω` is finite, so this is automatically satisfied. -/
theorem azuma_inequality
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ (‹MeasurableSpace Ω›)}
    (hmart : Martingale Y ℱ μ)
    -- Constants c₁, …, cₙ with |Y_i − Y_{i−1}| ≤ cᵢ for i ∈ {1, …, n}
    {n : ℕ} {c : ℕ → ℝ}
    (hc : ∀ i, 1 ≤ i → i ≤ n → ∀ᵐ ω ∂ μ, |Y i ω - Y (i - 1) ω| ≤ c i)
    -- T ≥ 0
    {T : ℝ} (hT : 0 ≤ T) :
    -- Conclusion: P(Yₙ − Y₀ ≥ T) ≤ exp(−T² / (2 ∑_{i=1}^{n} cᵢ²))
    (μ {ω | Y n ω - Y 0 ω ≥ T}).toReal ≤
      Real.exp (- T ^ 2 / (2 * Finset.sum (Finset.Icc 1 n) (fun i => c i ^ 2))) := by
  -- Reduce to 0-indexed internals
  have hc' : ∀ i, i < n → ∀ᵐ ω ∂ μ, |Y (i + 1) ω - Y i ω| ≤ c (i + 1) := by
    intro i hi
    have h := hc (i + 1) (by omega) (by omega)
    simpa using h
  let D : ℕ → Ω → ℝ
    | 0 => 0
    | i + 1 => Y (i + 1) - Y i
  let v : ℕ → NNReal
    | 0 => 0
    | i + 1 => ⟨c (i + 1) ^ 2, sq_nonneg _⟩
  have hD_adapted : StronglyAdapted ℱ D := by
    intro k
    cases k with
    | zero => simpa [D] using (stronglyMeasurable_zero : StronglyMeasurable[ℱ 0] (0 : Ω → ℝ))
    | succ i =>
      simpa [D] using ((hmart.stronglyMeasurable (i + 1)).sub
        (hmart.stronglyAdapted.stronglyMeasurable_le (i := i) (j := i + 1) (Nat.le_succ i)))
  have hD0 : HasSubgaussianMGF (D 0) 0 μ := by
    simp [D]
  have hD_subG :
      ∀ i < n,
        HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (D (i + 1)) (v (i + 1)) μ := by
    intro i hi
    have hci_nonneg : 0 ≤ c (i + 1) :=
      ((hc' i hi).mono (fun _ h => le_trans (abs_nonneg _) h)).exists.choose_spec
    have hD_meas : Measurable (D (i + 1)) := by
      simpa [D] using ((((hmart.stronglyMeasurable (i + 1)).mono (ℱ.le _)).sub
        ((hmart.stronglyAdapted.stronglyMeasurable_le (i := i) (j := i + 1) (Nat.le_succ i)).mono
          (ℱ.le _))).measurable)
    have hD_bdd : ∀ᵐ ω ∂ μ, D (i + 1) ω ∈ Set.Icc (-c (i + 1)) (c (i + 1)) := by
      simpa [D, abs_le, Set.mem_Icc] using hc' i hi
    have hD_zero : μ[D (i + 1) | ℱ i] =ᵐ[μ] 0 := by
      refine (condExp_sub (hmart.integrable (i + 1)) (hmart.integrable i) (ℱ i)).trans ?_
      filter_upwards [hmart.condExp_ae_eq (Nat.le_succ i), hmart.condExp_ae_eq (le_refl i)] with ω h1 h2
      simp [h1, h2]
    have hv_i : ((‖c (i + 1) - -c (i + 1)‖₊ / 2) ^ 2 : NNReal) = v (i + 1) := by
      apply Subtype.ext
      simp [v, hci_nonneg, pow_two, abs_of_nonneg]
    rw [← hv_i]
    exact
      hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero (μ := μ) (m := ℱ i) (hm := ℱ.le i)
        (a := -c (i + 1)) (b := c (i + 1)) hD_meas hD_bdd hD_zero
  have hsum : ∀ ω, ∑ i ∈ Finset.range (n + 1), D i ω = Y n ω - Y 0 ω := by
    suffices ∀ m ω, ∑ i ∈ Finset.range (m + 1), D i ω = Y m ω - Y 0 ω from this n
    intro m ω; induction m with
    | zero => simp [D]
    | succ m ih => rw [Finset.sum_range_succ, ih]; simp [D]
  have htail := measure_sum_ge_le_of_hasCondSubgaussianMGF (μ := μ) (ℱ := ℱ)
    (Y := D) (cY := v) hD_adapted hD0 (n + 1) hD_subG hT
  have hset : {ω | T ≤ ∑ i ∈ Finset.range (n + 1), D i ω} = {ω | Y n ω - Y 0 ω ≥ T} := by
    ext ω
    simp [hsum ω, ge_iff_le]
  have hvsum' : (((∑ i ∈ Finset.range (n + 1), v i : NNReal) : NNReal) : ℝ) =
      ∑ i ∈ Finset.Icc 1 n, c i ^ 2 := by
    have hvsum : ∀ m, ∑ i ∈ Finset.range (m + 1), (v i : ℝ) = ∑ i ∈ Finset.range m, c (i + 1) ^ 2 := by
      intro m; induction m with
      | zero => simp [v]
      | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; simp only [v]; rfl
    have hrange_eq_icc : ∑ i ∈ Finset.range n, c (i + 1) ^ 2 = ∑ i ∈ Finset.Icc 1 n, c i ^ 2 := by
      have : Finset.Icc 1 n = (Finset.range n).map ⟨(· + 1), Nat.succ_injective⟩ := by
        ext i; simp [Finset.mem_map, Finset.mem_range, Finset.mem_Icc]; constructor
        · intro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [this, Finset.sum_map]; rfl
    simpa using (hvsum n).trans hrange_eq_icc
  rw [measureReal_def, hset, hvsum'] at htail
  exact htail

end

/-! ### VoterProcess.Absorption.Boundary -/

section

/-! ## Boundary states are absorbing for the two-opinion voter process

A *boundary* (consensus) state of the two-opinion model is an opinion-0 set
`A ∈ {∅, Finset.univ}`: either every vertex holds opinion `1` (`A = ∅`) or every
vertex holds opinion `0` (`A = Finset.univ`). The one-step distribution
`stepDist₂` fixes both: `stepDist₂ G t ∅ = PMF.pure ∅` (`stepDist₂_empty`) and
`stepDist₂ G t univ = PMF.pure univ` (`stepDist₂_univ`). Hence, conditioned on the
history, once `A_t` is a boundary state it stays equal to it forever, almost
surely. This is the two-opinion replacement for the structure field
`hT_abs_permanent`.

The empty minority set `minoritySet G t A = ∅` is equivalent to `A` being a
boundary state **provided the volume is positive** (true under `FixedDegrees`,
which forbids isolated vertices): the volume tie-break in `minoritySet` only
sends `univ` to `∅` when `Vol(univ) > 0`. The forward implication
(`minoritySet = ∅ → A ∈ {∅, univ}`) holds unconditionally.

## Main results

- `VoterModel.minoritySet_empty` — `minoritySet G t ∅ = ∅`.
- `VoterModel.minoritySet_univ_of_degree_pos` — positive degrees give
  `minoritySet G t univ = ∅`.
- `VoterModel.boundary_of_minoritySet_empty` — `minoritySet G t S = ∅ →
  S = ∅ ∨ S = univ` (unconditional).
- `VoterModel.minoritySet_empty_iff_boundary` — under positive degrees,
  `minoritySet G t S = ∅ ↔ S = ∅ ∨ S = univ`.
- `VoterModelAbstract.ae_mem_boundary_permanent` — a.e., once `A` is a
  boundary state it stays constant (unconditional).
- `VoterModelAbstract.ae_minoritySet_empty_permanent` — a.e. permanence of the
  empty minority set, under `FixedDegrees`.
-/


open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Classical


namespace VoterModel

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {G : TemporalGraph V}

/-- The minority set of the empty opinion-0 set is empty: `Vol(∅) = 0 ≤ Vol(V)`,
so the `minoritySet` tie-break keeps `∅`. -/
theorem minoritySet_empty (t : ℕ) : minoritySet G t (∅ : Finset V) = ∅ := by
  unfold minoritySet
  rw [if_pos]
  simp [TemporalGraph.volume, SimpleGraph.volume]

/-- With positive degrees, the minority set of the full set is empty:
`Vol(V) > 0 = Vol(∅)`, so the `minoritySet` tie-break sends `univ` to
`univ \ univ = ∅`. -/
theorem minoritySet_univ_of_degree_pos (t : ℕ)
    (hpos : ∀ v : V, 0 < TemporalGraph.degree G t v) :
    minoritySet G t (Finset.univ : Finset V) = ∅ := by
  unfold minoritySet
  rw [if_neg]
  · simp
  · have hvol : 0 < TemporalGraph.volume G t (Finset.univ : Finset V) :=
      SimpleGraph.volume_univ_pos hpos
    simp only [Finset.sdiff_self]
    simp only [TemporalGraph.volume, SimpleGraph.volume, Finset.sum_empty] at *
    omega

/-- The forward implication of the boundary characterization, **unconditional**:
if the minority set is empty then the opinion-0 set is a boundary state. The
`minoritySet` is either `S` (forcing `S = ∅`) or `univ \ S` (forcing `S = univ`). -/
theorem boundary_of_minoritySet_empty (t : ℕ) (S : Finset V)
    (h : minoritySet G t S = ∅) : S = ∅ ∨ S = Finset.univ := by
  unfold minoritySet at h
  split_ifs at h with hcond
  · exact Or.inl h
  · right
    rw [Finset.sdiff_eq_empty_iff_subset] at h
    exact Finset.Subset.antisymm (Finset.subset_univ S) h

end VoterModel

namespace TemporalGraph.VoterModelAbstract

open _root_.VoterModel

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {G : TemporalGraph V}

/-- The set `{ω | A t ω = T}` is measurable w.r.t. the time-`t` history
σ-algebra `ℱ_t = ⨆ j ∈ Iic t, σ(A_j)`. -/
private theorem measurableSet_history_eq (vm : VoterModelAbstract G 2 Ω) (t : ℕ)
    (T : Finset V) :
    @MeasurableSet Ω (⨆ j ∈ Finset.Iic t, MeasurableSpace.comap (vm.opinionZeroSet j) ⊤)
      {ω | vm.opinionZeroSet t ω = T} := by
  have hle : MeasurableSpace.comap (vm.opinionZeroSet t) ⊤
      ≤ ⨆ j ∈ Finset.Iic t, MeasurableSpace.comap (vm.opinionZeroSet j) ⊤ :=
    le_iSup₂ (f := fun j (_ : j ∈ Finset.Iic t) => MeasurableSpace.comap (vm.opinionZeroSet j) ⊤)
      t (Finset.mem_Iic.mpr le_rfl)
  exact hle _ ⟨{T}, trivial, rfl⟩

/-- The set `{ω | A t ω = T}` is measurable in the ambient σ-algebra. -/
private theorem measurableSet_eq (vm : VoterModelAbstract G 2 Ω) (t : ℕ) (T : Finset V) :
    MeasurableSet {ω | vm.opinionZeroSet t ω = T} :=
  vm.A_meas t _ ⟨{T}, trivial, rfl⟩

/-- One-step permanence as a measure-zero statement: for a state `S` whose
one-step distribution is the point mass at `S` and any target `S' ≠ S`,
transitioning from `S` at time `t` to `S'` at time `t+1` is null. -/
private theorem measure_transition_pure_eq_zero (vm : VoterModelAbstract G 2 Ω) (t : ℕ)
    (S S' : Finset V) (hfix : VoterModel.stepDist₂ G t S = PMF.pure S) (hne : S' ≠ S) :
    (vm.μ : Measure Ω) ({ω | vm.opinionZeroSet t ω = S} ∩ {ω | vm.opinionZeroSet (t + 1) ω = S'}) = 0 := by
  rw [vm.A_markovProperty t S' {ω | vm.opinionZeroSet t ω = S} (measurableSet_history_eq vm t S)]
  rw [setLIntegral_congr_fun (measurableSet_eq vm t S)
    (g := fun _ => (0 : ENNReal)) (fun ω hω => ?_)]
  · simp
  · simp only [Set.mem_setOf_eq] at hω
    rw [hω, hfix, PMF.pure_apply]
    simp [hne]

/-- One-step a.e. permanence on the boundary: almost surely, if `A t ω` is a
boundary state (`∅` or `univ`) then `A (t+1) ω` equals it. -/
private theorem ae_mem_boundary_step (vm : VoterModelAbstract G 2 Ω) (t : ℕ) :
    ∀ᵐ ω ∂(vm.μ : Measure Ω),
      (vm.opinionZeroSet t ω = ∅ ∨ vm.opinionZeroSet t ω = Finset.univ) → vm.opinionZeroSet (t + 1) ω = vm.opinionZeroSet t ω := by
  rw [ae_iff]
  have hsub : {ω | ¬ ((vm.opinionZeroSet t ω = ∅ ∨ vm.opinionZeroSet t ω = Finset.univ) →
      vm.opinionZeroSet (t + 1) ω = vm.opinionZeroSet t ω)} ⊆
      ⋃ S : Finset V, ⋃ (_ : S = ∅ ∨ S = Finset.univ), ⋃ S' : Finset V, ⋃ (_ : S' ≠ S),
        ({ω | vm.opinionZeroSet t ω = S} ∩ {ω | vm.opinionZeroSet (t + 1) ω = S'}) := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Classical.not_imp] at hω
    obtain ⟨hbdy, hne⟩ := hω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨vm.opinionZeroSet t ω, hbdy, vm.opinionZeroSet (t + 1) ω, hne, rfl, rfl⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun S => measure_iUnion_null fun hS =>
    measure_iUnion_null fun S' => measure_iUnion_null fun hne => ?_
  have hfix : VoterModel.stepDist₂ G t S = PMF.pure S := by
    rcases hS with rfl | rfl
    · exact VoterModel.stepDist₂_empty G t
    · exact VoterModel.stepDist₂_univ G t
  exact measure_transition_pure_eq_zero vm t S S' hfix hne

/-- **A.e. permanence of boundary states** (unconditional): almost surely, once
the opinion-0 set `A` reaches a boundary state (`∅` or `univ`) it stays constant
forever. The boundary states are the fixed points of `stepDist₂`. -/
theorem ae_mem_boundary_permanent (vm : VoterModelAbstract G 2 Ω) :
    ∀ᵐ ω ∂(vm.μ : Measure Ω), ∀ t s : ℕ, t ≤ s →
      (vm.opinionZeroSet t ω = ∅ ∨ vm.opinionZeroSet t ω = Finset.univ) → vm.opinionZeroSet s ω = vm.opinionZeroSet t ω := by
  have hall : ∀ᵐ ω ∂(vm.μ : Measure Ω), ∀ t : ℕ,
      (vm.opinionZeroSet t ω = ∅ ∨ vm.opinionZeroSet t ω = Finset.univ) → vm.opinionZeroSet (t + 1) ω = vm.opinionZeroSet t ω :=
    ae_all_iff.mpr (ae_mem_boundary_step vm)
  filter_upwards [hall] with ω hω
  intro t s hts
  induction s, hts using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ s hts ih =>
      intro hbdy
      have hAs : vm.opinionZeroSet s ω = vm.opinionZeroSet t ω := ih hbdy
      have hbdy_s : vm.opinionZeroSet s ω = ∅ ∨ vm.opinionZeroSet s ω = Finset.univ := hAs ▸ hbdy
      rw [hω s hbdy_s, hAs]

/-- **A.e. permanence of consensus** for the two-opinion process, under
`FixedDegrees`: almost surely, once the minority set is empty it stays empty
forever. This is the law-only replacement for the structure field
`hT_abs_permanent`.

`FixedDegrees` (positive degrees) is needed only to convert the absorbing
boundary state `A = univ` back to `minoritySet = ∅`; the forward direction and
the boundary permanence are unconditional. -/
theorem ae_minoritySet_empty_permanent {G : TemporalGraphFixedDegree V}
    (vm : VoterModelAbstract G 2 Ω) :
    ∀ᵐ ω ∂(vm.μ : Measure Ω), ∀ t s : ℕ, t ≤ s →
      VoterModel.minoritySet G.toTemporalGraph t (vm.opinionZeroSet t ω) = ∅ →
      VoterModel.minoritySet G.toTemporalGraph s (vm.opinionZeroSet s ω) = ∅ := by
  filter_upwards [ae_mem_boundary_permanent vm] with ω hω
  intro t s hts hempty
  have hbdy : vm.opinionZeroSet t ω = ∅ ∨ vm.opinionZeroSet t ω = Finset.univ :=
    VoterModel.boundary_of_minoritySet_empty t (vm.opinionZeroSet t ω) hempty
  have hAs : vm.opinionZeroSet s ω = vm.opinionZeroSet t ω := hω t s hts hbdy
  rw [hAs]
  rcases hbdy with hb | hb
  · rw [hb]; exact VoterModel.minoritySet_empty s
  · rw [hb]; exact VoterModel.minoritySet_univ_of_degree_pos s (fun v => G.degrees_pos v s)

end TemporalGraph.VoterModelAbstract

end

/-! ### VoterProcess.Absorption.Time -/

section

/-! ## The absorption time as an `ℕ∞`-valued hitting time

This file defines the *absorption time* of a two-opinion voter model as an
`ℕ∞`-valued function, the first time the minority set becomes empty (or `⊤` if it
never does), and proves its basic API: characterization of finiteness, the
absorption spec at the (finite) hitting time, minimality, measurability, a.e.
permanence, and a.e. finiteness under positive conductance.

`absorptionTime` is the law-only replacement for the structure field `T_abs`
(it will be renamed to `T_abs` once the field is removed). The permanence,
finiteness, and measurability proofs use `ae_minoritySet_empty_permanent`,
`ae_exists_minoritySet_empty`, and the discrete σ-algebra on `Finset V` carried
by `hA_meas`.

## Main results

- `VoterModelAbstract.absorptionTime` — the `ℕ∞`-valued absorption time.
- `VoterModelAbstract.absorptionTime_lt_top_iff` — finiteness iff the minority
  set is empty at some time.
- `VoterModelAbstract.minoritySet_empty_absorptionTime` — empty minority set at
  the finite hitting time.
- `VoterModelAbstract.minoritySet_ne_empty_of_lt_absorptionTime` — minimality.
- `VoterModelAbstract.absorptionTime_le_coe_iff_exists` — `≤ n` iff the minority
  set is empty at some time `t ≤ n`.
- `VoterModelAbstract.coe_lt_absorptionTime_iff_forall` — `n <` iff the minority
  set is nonempty at every time `t ≤ n`.
- `VoterModelAbstract.absorptionTime_measurable` — measurability.
- `VoterModelAbstract.ae_minoritySet_empty_of_absorptionTime_le` — a.e.,
  empty minority set at every time `s` with `absorptionTime ω ≤ s`.
- `VoterModelAbstract.absorptionTime_finite_ae` — a.e. finiteness under
  fixed degrees and positive conductance.
-/


open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Classical


namespace TemporalGraph.VoterModelAbstract

open _root_.VoterModel

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {G : TemporalGraph V}

/-- The absorption time `absorptionTime ω ∈ ℕ∞`: the first time the minority set
is empty, or `⊤` if it is never empty. -/
def absorptionTime (vm : VoterModelAbstract G 2 Ω) (ω : Ω) : ℕ∞ :=
  if h : ∃ t, minoritySet G t (vm.opinionZeroSet t ω) = ∅ then (Nat.find h : ℕ∞) else ⊤

/-- The absorption time is finite iff the minority set is empty at some time. -/
theorem absorptionTime_lt_top_iff (vm : VoterModelAbstract G 2 Ω) (ω : Ω) :
    vm.absorptionTime ω < ⊤ ↔ ∃ t, minoritySet G t (vm.opinionZeroSet t ω) = ∅ := by
  unfold absorptionTime
  split_ifs with h
  · simp [h, ENat.coe_lt_top]
  · simp [h]

/-- `{ω | minoritySet G t (A t ω) = ∅}` is measurable in the ambient σ-algebra. -/
private theorem measurableSet_minoritySet_empty (vm : VoterModelAbstract G 2 Ω) (t : ℕ) :
    MeasurableSet {ω | minoritySet G t (vm.opinionZeroSet t ω) = ∅} :=
  vm.A_meas t _ ⟨{S | minoritySet G t S = ∅}, trivial, rfl⟩

/-- The absorption time is measurable. The preimage of each value `x : ℕ∞` is a
countable Boolean combination of the measurable absorption events
`{minoritySet G t (A t) = ∅}`. -/
theorem absorptionTime_measurable (vm : VoterModelAbstract G 2 Ω) :
    Measurable vm.absorptionTime := by
  apply measurable_to_countable'
  intro x
  induction x using ENat.recTopCoe with
  | top =>
      have heq : vm.absorptionTime ⁻¹' {(⊤ : ℕ∞)} =
          ⋂ t, {ω | minoritySet G t (vm.opinionZeroSet t ω) ≠ ∅} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
        rw [← not_lt_top_iff (a := vm.absorptionTime ω), absorptionTime_lt_top_iff]
        push Not
        rfl
      rw [heq]
      exact MeasurableSet.iInter fun t => (measurableSet_minoritySet_empty vm t).compl
  | coe n =>
      have heq : vm.absorptionTime ⁻¹' {(n : ℕ∞)} =
          {ω | minoritySet G n (vm.opinionZeroSet n ω) = ∅} ∩ ⋂ k ∈ Finset.range n,
            {ω | minoritySet G k (vm.opinionZeroSet k ω) ≠ ∅} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq]
        constructor
        · intro hx
          have hlt : vm.absorptionTime ω < ⊤ := by rw [hx]; exact ENat.coe_lt_top n
          have he : ∃ t, minoritySet G t (vm.opinionZeroSet t ω) = ∅ :=
            (absorptionTime_lt_top_iff vm ω).mp hlt
          have hval : vm.absorptionTime ω = (Nat.find he : ℕ∞) := by
            unfold absorptionTime; exact dif_pos he
          rw [hval] at hx
          have hfind : Nat.find he = n := by exact_mod_cast hx
          refine ⟨hfind ▸ Nat.find_spec he, fun k hk => ?_⟩
          exact Nat.find_min he (hfind ▸ hk)
        · rintro ⟨hempty, hmin⟩
          have he : ∃ t, minoritySet G t (vm.opinionZeroSet t ω) = ∅ := ⟨n, hempty⟩
          have hval : vm.absorptionTime ω = (Nat.find he : ℕ∞) := by
            unfold absorptionTime; exact dif_pos he
          rw [hval]
          have hfind : Nat.find he = n := by
            refine le_antisymm (Nat.find_le hempty) ?_
            by_contra hlt
            push Not at hlt
            exact hmin (Nat.find he) hlt (Nat.find_spec he)
          rw [hfind]
      rw [heq]
      refine (measurableSet_minoritySet_empty vm n).inter ?_
      exact MeasurableSet.biInter (Finset.range n).countable_toSet
        fun k _ => (measurableSet_minoritySet_empty vm k).compl

/-- Threshold characterization: `absorptionTime ω ≤ n` iff the minority set is
empty at some time `t ≤ n`. Law-only (field-free) replacement for `T_abs ≤ n`. -/
theorem absorptionTime_le_coe_iff_exists (vm : VoterModelAbstract G 2 Ω) (ω : Ω) (n : ℕ) :
    vm.absorptionTime ω ≤ (n : ℕ∞) ↔ ∃ t ≤ n, minoritySet G t (vm.opinionZeroSet t ω) = ∅ := by
  by_cases he : ∃ t, minoritySet G t (vm.opinionZeroSet t ω) = ∅
  · have hval : vm.absorptionTime ω = (Nat.find he : ℕ∞) := by
      unfold absorptionTime; exact dif_pos he
    rw [hval, Nat.cast_le, Nat.find_le_iff]
  · have hval : vm.absorptionTime ω = ⊤ := by unfold absorptionTime; exact dif_neg he
    rw [hval]
    simp only [top_le_iff, ENat.coe_ne_top n, false_iff]
    push Not at he
    rintro ⟨t, _, ht⟩
    exact (Finset.nonempty_iff_ne_empty.mp (he t)) ht

/-- A.e. permanence: almost surely, the minority set is empty at every time `s`
with `absorptionTime ω ≤ s`. Derived from `ae_minoritySet_empty_permanent` by
applying permanence from the finite hitting time `(absorptionTime ω).toNat ≤ s`. -/
theorem ae_minoritySet_empty_of_absorptionTime_le {G : TemporalGraphFixedDegree V}
    (vm : VoterModelAbstract G 2 Ω) :
    ∀ᵐ ω ∂(vm.μ : Measure Ω), ∀ s : ℕ, vm.absorptionTime ω ≤ (s : ℕ∞) →
      minoritySet G.toTemporalGraph s (vm.opinionZeroSet s ω) = ∅ := by
  filter_upwards [ae_minoritySet_empty_permanent vm] with ω hperm
  intro s hs
  have hlt : vm.absorptionTime ω < ⊤ := lt_of_le_of_lt hs (ENat.coe_lt_top s)
  have he : ∃ t, minoritySet G.toTemporalGraph t (vm.opinionZeroSet t ω) = ∅ :=
    (absorptionTime_lt_top_iff vm ω).mp hlt
  have hval : vm.absorptionTime ω = (Nat.find he : ℕ∞) := by
    unfold absorptionTime; exact dif_pos he
  rw [hval] at hs
  have hfs : Nat.find he ≤ s := by exact_mod_cast hs
  exact hperm (Nat.find he) s hfs (Nat.find_spec he)

end TemporalGraph.VoterModelAbstract

end

/-! ### VoterProcess.Expectation -/

section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators


namespace VoterModel

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

instance (priority := high) finsetMeasurableSpace : MeasurableSpace (Finset V) := ⊤

def stepDist₂Aux (G : TemporalGraph V) (t : ℕ) (S : Finset V) : List V → PMF (Finset V)
  | [] => PMF.pure ∅
  | v :: vs =>
      (stepDist₂Aux G t S vs).bind fun T =>
        (nextOpinionDist₂ G t S v).map fun isZero : Bool => bif isZero then insert v T else T

theorem stepDist₂Aux_eq_stepDist₂ (G : TemporalGraph V) (t : ℕ) (S : Finset V) :
    stepDist₂Aux G t S Finset.univ.toList = stepDist₂ G t S := by
  show stepDist₂Aux G t S Finset.univ.toList = _
  suffices ∀ (vs : List V), stepDist₂Aux G t S vs = vs.foldr
      (fun v dist => dist.bind fun T =>
        (nextOpinionDist₂ G t S v).map fun isZero : Bool => bif isZero then insert v T else T)
      (PMF.pure ∅) by exact this Finset.univ.toList
  intro vs; induction vs with
  | nil => rfl
  | cons v vs ih => simp [stepDist₂Aux, ih]

end VoterModel

end

/-! ### VoterProcess.Absorption.Consensus -/

section

/-! ## The consensus time as an `ℕ∞`-valued hitting time

This file defines the *consensus time* of a κ-opinion voter model as an
`ℕ∞`-valued function, the first time the opinion process reaches a consensus
state (or `⊤` if consensus is never reached), and proves its basic API:
characterization of finiteness, the consensus spec at the (finite) hitting time,
minimality, measurability, and a.e. permanence.

`consensusTime` is the law-only replacement for the structure field `T_abs`
(it will be renamed to `T_abs` once the field is removed). The permanence and
measurability proofs use `ae_isConsensus_permanent` and the discrete σ-algebra
on `V → Fin κ` carried by `hξ_meas`.

## Main results

- `VoterModelAbstract.consensusTime` — the `ℕ∞`-valued consensus time (`Nat.find` or `⊤`).
- `VoterModelAbstract.consensusTime_lt_top_iff` — finiteness iff consensus is reached.
- `VoterModelAbstract.isConsensus_consensusTime` — consensus holds at the finite hitting time.
- `VoterModelAbstract.not_isConsensus_of_lt_consensusTime` — minimality of the hitting time.
- `VoterModelAbstract.coe_lt_consensusTime_iff_forall` — `n <` iff consensus is not reached
  at any time `t ≤ n`.
- `VoterModelAbstract.consensusTime_measurable` — `consensusTime` is measurable.
- `VoterModelAbstract.ae_isConsensus_of_consensusTime_le` — a.e., consensus holds at every
  time `s` with `consensusTime ω ≤ s`.
-/


open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Classical


namespace TemporalGraph.VoterModelAbstract

open _root_.VoterModel

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {κ : ℕ} [NeZero κ]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {G : TemporalGraph V}

/-- Consensus time: the first time `t` at which all vertices share an opinion, or `⊤` if that never
happens (`ℕ∞`-valued). -/
def consensusTime {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {κ : ℕ} [NeZero κ] {Ω : Type*} [MeasurableSpace Ω] {G : TemporalGraph V} (vm : VoterModelAbstract G κ Ω) (ω : Ω) : ℕ∞ :=
  if h : ∃ t, IsConsensus (vm.ξ t ω) then (Nat.find h : ℕ∞) else ⊤

/-- Minimality: before the consensus time the process is not at consensus. -/
theorem not_isConsensus_of_lt_consensusTime (vm : VoterModelAbstract G κ Ω) (ω : Ω) (t : ℕ)
    (ht : (t : ℕ∞) < vm.consensusTime ω) :
    ¬ IsConsensus (vm.ξ t ω) := by
  by_cases he : ∃ s, IsConsensus (vm.ξ s ω)
  · have hval : vm.consensusTime ω = (Nat.find he : ℕ∞) := by
      unfold consensusTime; exact dif_pos he
    rw [hval] at ht
    have htlt : t < Nat.find he := by exact_mod_cast ht
    exact Nat.find_min he htlt
  · push Not at he; exact he t

end TemporalGraph.VoterModelAbstract

end

/-! ### LowerBound.General -/

section

/-! ## General-model lower bounds

This file lifts the §4 lower-bound theorems — proved for the κ=2 voter model
`TemporalGraph.VoterModelAbstract G 2 Ω` via its opinion-0 set `absorptionTime` — to the
`consensusTime`-phrased statements the paper attaches to *the standard voter
model* (`def:voter-model`). For `κ = 2`, `absorptionTime` (first empty minority
set) and `consensusTime` (first all-equal configuration) coincide whenever every
vertex always has a neighbour (`absorptionTime_eq_consensusTime`).

## Main results

- `lower_bound_odd_regular_averaged_abstract` — general-model version of the interval
  lower-bound theorem (`thm:lower-bound-intervals`).
- Shared helpers `fixedDegrees_neighbor_nonempty`, `absorptionTime_eq_consensusTime`,
  `floor_enat_lt_iff`, reused by the paper-facing statements in `MainTheorems.lean`.
-/


open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Classical NNReal ENNReal


/-! ## General-model lower bounds

The §1/§4 lower-bound theorems, restated over the general κ=2 voter model
`TemporalGraph.VoterModelAbstract G 2 Ω`. Each follows from its two-opinion counterpart
by sending a general model `vm` to `vm.toTwoOpinion` (every vertex of the
fixed-degree construction has a neighbour), under which `A`, `μ`, `T_abs` agree
definitionally. -/

namespace TemporalGraph.VoterProcess.LowerBound

open TemporalGraph

/-- Under fixed degrees every vertex has at least one neighbour at every time. -/
theorem fixedDegrees_neighbor_nonempty {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : TemporalGraph V} (hFix : G.FixedDegrees) :
    ∀ t v, (G.neighborFinset t v).Nonempty :=
  fun t v => Finset.card_pos.mp (hFix.2 v t)

/-- When every vertex always has a neighbour, the two-opinion `absorptionTime` (first time the
minority set empties) and `consensusTime` (first all-equal configuration) coincide pointwise. -/
theorem absorptionTime_eq_consensusTime
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {Ω : Type*} [MeasurableSpace Ω]
    {G : TemporalGraph V} (vm : TemporalGraph.VoterModelAbstract G 2 Ω)
    (hG : ∀ t v, (G.neighborFinset t v).Nonempty) (ω : Ω) :
    vm.absorptionTime ω = vm.consensusTime ω := by
  -- The two hitting-time predicates agree pointwise: the minority set of the
  -- opinion-0 set `phiZero (ξ_t)` is empty iff `ξ_t` is at consensus.
  have hpred : ∀ t, (_root_.VoterModel.minoritySet G t (vm.opinionZeroSet t ω) = ∅)
      ↔ _root_.VoterModel.IsConsensus (vm.ξ t ω) := by
    intro t
    show _root_.VoterModel.minoritySet G t (_root_.VoterModel.phiZero (vm.ξ t ω)) = ∅
      ↔ _root_.VoterModel.IsConsensus (vm.ξ t ω)
    constructor
    · intro hempty
      by_contra hcon
      exact _root_.VoterModel.minoritySet_phiZero_ne_empty_of_not_isConsensus hcon hempty
    · intro hcon
      exact _root_.VoterModel.minoritySet_phiZero_eq_empty_of_isConsensus (fun v => hG t v) hcon
  unfold TemporalGraph.VoterModelAbstract.absorptionTime TemporalGraph.VoterModelAbstract.consensusTime
  by_cases hc : ∃ t, _root_.VoterModel.IsConsensus (vm.ξ t ω)
  · have ha : ∃ t, _root_.VoterModel.minoritySet G t (vm.opinionZeroSet t ω) = ∅ := by
      obtain ⟨t, ht⟩ := hc; exact ⟨t, (hpred t).mpr ht⟩
    rw [dif_pos ha, dif_pos hc]
    have h1 : Nat.find ha ≤ Nat.find hc :=
      Nat.find_le ((hpred (Nat.find hc)).mpr (Nat.find_spec hc))
    have h2 : Nat.find hc ≤ Nat.find ha :=
      Nat.find_le ((hpred (Nat.find ha)).mp (Nat.find_spec ha))
    exact_mod_cast le_antisymm h1 h2
  · have ha : ¬ ∃ t, _root_.VoterModel.minoritySet G t (vm.opinionZeroSet t ω) = ∅ := by
      rintro ⟨t, ht⟩; exact hc ⟨t, (hpred t).mp ht⟩
    rw [dif_neg ha, dif_neg hc]

end TemporalGraph.VoterProcess.LowerBound

end

/-! ### LowerBound.StaticClique -/

section

/-! ## Voter model absorption on a static clique

Formalizes `\label{lem:static-clique-voter}` from §4. The paper's lemma is realized
on the used proof chain in two pieces: the constant `Γ` together with the per-round
`1/2` consensus bound (`berenbrink_step_bound_pmf`, here) and the `α`-amplification to
`1 - 2⁻ᵅ` (`geometric_boundary_bound_pmf_static`, in `SubProcess.lean`).

The self-contained measure-level packaging `static_clique_voter_absorption` (with its
exclusive dependencies) is archived in `attic/` — its pointwise-deterministic-init
hypothesis is not met by the available a.s.-init trajectory construction, so it cannot
be wired into the chain without weakening its statement.

## Main results

- `berenbrink_step_bound_pmf`: there exists a constant `Γ ≥ 1` such that on the
  `2k`-clique consensus is reached within `Γ * k` steps with probability at least `1/2`.
-/


open MeasureTheory Finset
open scoped BigOperators


namespace TemporalGraph.VoterProcess.LowerBound

/-- Vertex set of the static clique `K_{2k}`. -/
abbrev CliqueVertex (k : ℕ) [NeZero k] := Fin (2 * k)

/-- Temporal graph that is constantly the complete graph on `2k` vertices. -/
def staticCliqueGraph (k : ℕ) [NeZero k] : TemporalGraph (CliqueVertex k) where
  snapshot _ := ⊤
  decidableAdj _ := by intro; infer_instance

theorem neighbors_staticClique
    (k : ℕ) [NeZero k] (t : ℕ) (v : CliqueVertex k) :
    TemporalGraph.neighborFinset (staticCliqueGraph k) t v = Finset.univ.erase v := by
  ext w
  rw [TemporalGraph.neighborFinset, SimpleGraph.mem_neighborFinset]
  change (⊤ : SimpleGraph (CliqueVertex k)).Adj v w ↔ _
  simp [SimpleGraph.top_adj, ne_comm]

private theorem degree_staticClique
    (k : ℕ) [NeZero k] (t : ℕ) (v : CliqueVertex k) :
    TemporalGraph.degree (staticCliqueGraph k) t v = 2 * k - 1 := by
  show (TemporalGraph.neighborFinset (staticCliqueGraph k) t v).card = 2 * k - 1
  rw [neighbors_staticClique k t v]
  simp [Fintype.card_fin]

private theorem edgesBetween_staticClique
    (k : ℕ) [NeZero k] (t : ℕ) (S : Finset (CliqueVertex k)) :
    ((staticCliqueGraph k).snapshot t).edgesBetween S (Finset.univ \ S) =
      S.card * (2 * k - S.card) := by
  unfold SimpleGraph.edgesBetween staticCliqueGraph
  have hfilter :
      (S ×ˢ (Finset.univ \ S)).filter (fun p => ¬p.1 = p.2) =
        (S ×ˢ (Finset.univ \ S)) := by
    ext p
    constructor
    · intro hp
      exact (Finset.mem_filter.mp hp).1
    · intro hp
      refine Finset.mem_filter.mpr ⟨hp, ?_⟩
      rcases Finset.mem_product.mp hp with ⟨hpS, hpCompl⟩
      have hpNot : p.2 ∉ S := (Finset.mem_sdiff.mp hpCompl).2
      intro hEq
      exact hpNot (hEq ▸ hpS)
  simp only [SimpleGraph.top_adj]
  rw [hfilter, Finset.card_product, Finset.card_sdiff]
  simp [Finset.card_univ]

private theorem staticClique_fixedDegrees
    (k : ℕ) [NeZero k] : TemporalGraph.FixedDegrees (staticCliqueGraph k) := by
  refine ⟨?_, ?_⟩
  · intro v t₁ t₂
    rw [degree_staticClique, degree_staticClique]
  · intro v t
    rw [degree_staticClique]
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    omega

private theorem volume_staticClique
    (k : ℕ) [NeZero k] (t : ℕ) (S : Finset (CliqueVertex k)) :
    TemporalGraph.volume (staticCliqueGraph k) t S = S.card * (2 * k - 1) := by
  let hfix : TemporalGraph.FixedDegrees (staticCliqueGraph k) := staticClique_fixedDegrees k
  have hregular :
      ∀ u v : CliqueVertex k,
        TemporalGraph.deg (staticCliqueGraph k) u =
          TemporalGraph.deg (staticCliqueGraph k) v := by
    intro u v
    simp [TemporalGraph.deg, degree_staticClique]
  calc
    TemporalGraph.volume (staticCliqueGraph k) t S
      = TemporalGraph.volume (staticCliqueGraph k) 0 S :=
          TemporalGraph.volume_fixed (staticCliqueGraph k) hfix S t 0
    _ = S.card * TemporalGraph.deg (staticCliqueGraph k)
          (Classical.choice (show Nonempty (CliqueVertex k) from inferInstance)) :=
          TemporalGraph.volume_eq_card_mul_deg_of_regular (staticCliqueGraph k) hregular S
    _ = S.card * (2 * k - 1) := by
          congr 1
          simp [TemporalGraph.deg, degree_staticClique]

private theorem setConductanceAt_staticClique
    (k : ℕ) [NeZero k] (t : ℕ) (S : Finset (CliqueVertex k)) :
    ((staticCliqueGraph k).snapshot t).setConductance S =
      ((S.card * (2 * k - S.card) : ℕ) : ℝ) /
        ((S.card * (2 * k - 1) : ℕ) : ℝ) := by
  unfold SimpleGraph.setConductance
  have hvol : ((staticCliqueGraph k).snapshot t).volume S = S.card * (2 * k - 1) :=
    volume_staticClique k t S
  rw [edgesBetween_staticClique, hvol]

/-- \label{lem:static-clique-conductance}

Let `k ≥ 1`. In the complete graph on `2k` vertices, every nonempty set `S`
with `|S| ≤ k` has one-step conductance at least `1/2`.
-/
theorem static_clique_conductance
    (k : ℕ) [NeZero k] (hk : 1 ≤ k)
    (t : ℕ) (S : Finset (CliqueVertex k))
    (hS_nonempty : S.Nonempty)
    (hS_card_le : S.card ≤ k) :
    (1 / 2 : ℝ) ≤ ((staticCliqueGraph k).snapshot t).setConductance S := by
  rw [setConductanceAt_staticClique]
  have hS_pos_nat : 0 < S.card := Finset.card_pos.mpr hS_nonempty
  have hden_pos_nat : 0 < S.card * (2 * k - 1) := by
    have h2k1_pos : 0 < 2 * k - 1 := by omega
    exact Nat.mul_pos hS_pos_nat h2k1_pos
  have hden_pos :
      (0 : ℝ) < ((S.card * (2 * k - 1) : ℕ) : ℝ) := by
    exact_mod_cast hden_pos_nat
  refine (le_div_iff₀ hden_pos).2 ?_
  have hinner : 2 * k - 1 ≤ 2 * (2 * k - S.card) := by
    omega
  have hnat0 : S.card * (2 * k - 1) ≤ S.card * (2 * (2 * k - S.card)) :=
    Nat.mul_le_mul_left _ hinner
  have hnat : S.card * (2 * k - 1) ≤ 2 * (S.card * (2 * k - S.card)) := by
    calc
      S.card * (2 * k - 1) ≤ S.card * (2 * (2 * k - S.card)) := hnat0
      _ = 2 * (S.card * (2 * k - S.card)) := by
            calc
              S.card * (2 * (2 * k - S.card))
                  = (S.card * 2) * (2 * k - S.card) := by rw [Nat.mul_assoc]
              _ = (2 * S.card) * (2 * k - S.card) := by rw [Nat.mul_comm S.card 2]
              _ = 2 * (S.card * (2 * k - S.card)) := by rw [Nat.mul_assoc]
  have hcast :
      (((S.card * (2 * k - 1) : ℕ) : ℝ)) ≤
        (2 : ℝ) * (((S.card * (2 * k - S.card) : ℕ) : ℝ)) := by
    exact_mod_cast hnat
  nlinarith

/-  ---------------------------------------------------------------
    Private helper: time-shift invariance for the static clique.
    The general absorbing-state and Chapman-Kolmogorov lemmas are
    imported from VoterModel.Spec.LemmaAbsorption.
    --------------------------------------------------------------- -/

end TemporalGraph.VoterProcess.LowerBound

end

/-! ### Transfer between the two voter laws -/

section

open MeasureTheory ProbabilityTheory Preorder Finset
open scoped Classical ENNReal



namespace TemporalVoter

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]

def toFixedDegree (T : TemporalVoter.TemporalGraph V) : TemporalGraphFixedDegree V where
  snapshot := T.G
  decidableAdj := fun _ => Classical.decRel _
  degrees_fixed := fun v s t => (T.degree_eq s v).trans (T.degree_eq t v).symm
  degrees_pos := fun v t => (T.degree_eq t v).symm ▸ T.one_le_d v

@[simp] theorem toFixedDegree_volume (T : TemporalVoter.TemporalGraph V) (t : ℕ) (S : Finset V) :
    (((toFixedDegree T).snapshot t).volume S : ℝ) = T.vol S := by
  simp only [SimpleGraph.volume, TemporalVoter.TemporalGraph.vol, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact_mod_cast T.degree_eq t v

@[simp] theorem toFixedDegree_cut (T : TemporalVoter.TemporalGraph V) (t : ℕ) (S : Finset V) :
    ((toFixedDegree T).edgesBetween t S (univ \ S) : ℝ) = T.cut t S := by
  unfold TemporalGraphFixedDegree.edgesBetween _root_.TemporalGraph.edgesBetween
    TemporalVoter.TemporalGraph.cut SpectralSparsify.Decomp.cutEdges SimpleGraph.edgesBetween
  apply congrArg (fun U : Finset (V × V) => (U.card : ℝ))
  ext x
  constructor
  · intro hx
    obtain ⟨hsets, hadj⟩ := Finset.mem_filter.mp hx
    obtain ⟨hS, hSc⟩ := Finset.mem_product.mp hsets
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hS, (@Finset.mem_compl V S _ (Classical.decEq V) x.2).mpr (Finset.mem_sdiff.mp hSc).2⟩, hadj⟩
  · intro hx
    obtain ⟨hsets, hadj⟩ := Finset.mem_filter.mp hx
    obtain ⟨hS, hSc⟩ := Finset.mem_product.mp hsets
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hS, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (@Finset.mem_compl V S _ (Classical.decEq V) x.2).mp hSc⟩⟩, hadj⟩

theorem toFixedDegree_vertexLaw (T : TemporalVoter.TemporalGraph V) {k : ℕ} [NeZero k]
    (t : ℕ) (x : V → Fin k) (v : V) :
    TemporalGraph.VoterModel.nextOpinionDist (toFixedDegree T).toTemporalGraph t x v = vertexLaw T t x v := by
  rw [_root_.VoterModel.nextOpinionDist_eq_bind]
  let N := (T.G t).neighborFinset v
  have hNcard : N.card = T.d v := by simp [N, T.degree_eq]
  have hN : N.Nonempty := Finset.card_pos.mp (hNcard.symm ▸ T.one_le_d v)
  change (if h : N.Nonempty then (PMF.uniformOfFintype Bool).bind (fun b =>
    cond b (PMF.pure (x v)) ((PMF.uniformOfFinset N h).map x)) else PMF.pure (x v)) =
    (PMF.uniformOfFintype Bool).bind (fun b =>
      if b then (if h : N.Nonempty then (PMF.uniformOfFinset N h).map x else PMF.pure (x v))
      else PMF.pure (x v))
  simp only [dif_pos hN]
  ext q
  simp only [PMF.bind_apply, tsum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool,
    cond_false, cond_true, Bool.false_eq_true, if_false, if_true, Nat.cast_ofNat]
  exact add_comm _ _

theorem toFixedDegree_stepLaw (T : TemporalVoter.TemporalGraph V) {k : ℕ} [NeZero k]
    (t : ℕ) (x : V → Fin k) :
    (_root_.VoterModel.stepDist (toFixedDegree T).toTemporalGraph t x).toMeasure = stepLaw T t x := by
  apply Measure.ext_of_singleton
  intro y
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), _root_.VoterModel.stepDist_apply]
  unfold stepLaw
  simp_rw [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    toFixedDegree_vertexLaw]

theorem toFixedDegree_kernel (T : TemporalVoter.TemporalGraph V) {k : ℕ} [NeZero k] (t : ℕ) :
    _root_.VoterModel.voterKernel (κ := k) (toFixedDegree T).toTemporalGraph t = stepKernel T k t := by
  ext h : 1
  exact toFixedDegree_stepLaw T t _

theorem toFixedDegree_voterLaw (T : TemporalVoter.TemporalGraph V) {k : ℕ} [NeZero k]
    (x : V → Fin k) :
    _root_.VoterModel.voterTrajectoryMeasureFrom (toFixedDegree T).toTemporalGraph (Measure.dirac x) =
      voterLaw T k x := by
  unfold _root_.VoterModel.voterTrajectoryMeasureFrom Kernel.trajMeasure voterLaw
  simp_rw [toFixedDegree_kernel]
  let q : (V → Fin k) ≃ᵐ (↥(Finset.Iic (0 : ℕ)) → V → Fin k) :=
    (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => V → Fin k)).symm
  change Kernel.traj (X := fun _ => V → Fin k) (stepKernel T k) 0 ∘ₘ (Measure.dirac x).map q = _
  rw [Measure.map_dirac' q.measurable x, Measure.dirac_bind (Kernel.measurable _) (q x)]
  congr 1

end TemporalVoter

end

/-! ### Mixing on a complete graph from the upper bound -/

section

open MeasureTheory ProbabilityTheory Finset TemporalVoter
open scoped Classical ENNReal


namespace TemporalGraph.VoterProcess.LowerBound

private theorem opinionProcess₂_shift'
    (k : ℕ) [NeZero k] (t₁ t₂ n : ℕ) (S : Finset (CliqueVertex k)) :
    VoterModel.opinionProcess₂ (staticCliqueGraph k) t₁ n S =
      VoterModel.opinionProcess₂ (staticCliqueGraph k) t₂ n S := by
  have hstep : ∀ t S', VoterModel.stepDist₂ (staticCliqueGraph k) t S' =
      VoterModel.stepDist₂ (staticCliqueGraph k) 0 S' := by
    intro t S'
    unfold VoterModel.stepDist₂ VoterModel.nextOpinionDist₂
    simp only [neighbors_staticClique]
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    show (VoterModel.opinionProcess₂ (staticCliqueGraph k) t₁ n S).bind
        (VoterModel.stepDist₂ (staticCliqueGraph k) (t₁ + n)) =
      (VoterModel.opinionProcess₂ (staticCliqueGraph k) t₂ n S).bind
        (VoterModel.stepDist₂ (staticCliqueGraph k) (t₂ + n))
    rw [ih S]
    have hst : VoterModel.stepDist₂ (staticCliqueGraph k) (t₁ + n) =
               VoterModel.stepDist₂ (staticCliqueGraph k) (t₂ + n) :=
      funext fun T => (hstep (t₁ + n) T).trans (hstep (t₂ + n) T).symm
    rw [hst]

private def platformClique (k : ℕ) [NeZero k] : TemporalVoter.TemporalGraph (CliqueVertex k) where
  G := (staticCliqueGraph k).snapshot
  d _ := 2 * k - 1
  degree_eq t v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hcard : (Finset.univ.erase v).card = 2 * k - 1 := by simp
    refine (congrArg Finset.card ?_).trans hcard
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    change v ≠ w ↔ _
    simp [ne_comm]
  one_le_d _ := by have := NeZero.pos k; omega

private theorem fixed_platformClique (k : ℕ) [NeZero k] :
    (toFixedDegree (platformClique k)).toTemporalGraph = staticCliqueGraph k := by
  apply congrArg (_root_.TemporalGraph.mk (fun _ => (⊤ : SimpleGraph (CliqueVertex k))))
  exact Subsingleton.elim _ _

private theorem platformClique_vol (k : ℕ) [NeZero k] (S : Finset (CliqueVertex k)) :
    (platformClique k).vol S = (S.card : ℝ) * (↑(2 * k - 1 : ℕ) : ℝ) := by
  simp [platformClique, TemporalVoter.TemporalGraph.vol]

private theorem platformClique_m (k : ℕ) [NeZero k] :
    (platformClique k).m = (k : ℝ) * (↑(2 * k - 1 : ℕ) : ℝ) := by
  unfold TemporalVoter.TemporalGraph.m platformClique
  simp [Fintype.card_fin]
  ring

private theorem platformClique_dmin (k : ℕ) [NeZero k] :
    (platformClique k).dmin = (↑(2 * k - 1 : ℕ) : ℝ) := by
  have : Nonempty (CliqueVertex k) := ⟨⟨0, by have := NeZero.pos k; omega⟩⟩
  simp [platformClique, TemporalVoter.TemporalGraph.dmin]

private theorem platformClique_interval (k : ℕ) [NeZero k] (t : ℕ) :
    (1 / 2 : ℝ) ≤ intervalCond (platformClique k) t t := by
  let G := platformClique k
  let d : ℝ := (2 * k - 1 : ℕ)
  have hk : 0 < k := NeZero.pos k
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < d := by
    change (0 : ℝ) < (↑(2 * k - 1 : ℕ) : ℝ)
    exact_mod_cast (show 0 < 2 * k - 1 by omega)
  let v : CliqueVertex k := ⟨0, by omega⟩
  have hV : Nonempty {S : Finset (CliqueVertex k) // 0 < G.vol S ∧ G.vol S ≤ G.m} := by
    refine ⟨⟨{v}, ?_, ?_⟩⟩
    · change 0 < (platformClique k).vol {v}
      simpa only [platformClique_vol, Finset.card_singleton, Nat.cast_one, one_mul] using hd
    · change (platformClique k).vol {v} ≤ (platformClique k).m
      simpa only [platformClique_vol, platformClique_m, Finset.card_singleton, Nat.cast_one] using
        mul_le_mul_of_nonneg_right hkr hd.le
  unfold intervalCond
  refine le_ciInf fun S => ?_
  have hvol := S.2.1
  have hm := S.2.2
  change 0 < (platformClique k).vol S.1 at hvol
  change (platformClique k).vol S.1 ≤ (platformClique k).m at hm
  rw [platformClique_vol] at hvol hm
  have hm' : (S.1.card : ℝ) * d ≤ (k : ℝ) * d :=
    hm.trans_eq (platformClique_m k)
  have hnonempty : S.1.Nonempty := Finset.card_pos.mp (by
    by_contra! h
    have hc : S.1.card = 0 := by omega
    simp [hc] at hvol)
  have hsize : S.1.card ≤ k := by
    exact_mod_cast (le_of_mul_le_mul_right hm' hd)
  let i : ↥(Finset.Icc t t) := ⟨t, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
  have hfinite : BddAbove (Set.range fun j : ↥(Finset.Icc t t) => condAt G j S.1) :=
    (Set.finite_range _).bddAbove
  refine (le_trans ?_ (le_ciSup hfinite i))
  have hbase := static_clique_conductance k hk t S.1 hnonempty hsize
  change (1 / 2 : ℝ) ≤ condAt (platformClique k) t S.1
  have ho : (((toFixedDegree (platformClique k)).toTemporalGraph.snapshot t).setConductance S.1) =
      condAt (platformClique k) t S.1 := by
    unfold SimpleGraph.setConductance condAt
    rw [← toFixedDegree_cut (platformClique k) t S.1, ← toFixedDegree_volume (platformClique k) t S.1]
  rw [← ho]
  let F (G : _root_.TemporalGraph (CliqueVertex k)) : Prop :=
    (1 / 2 : ℝ) ≤ @SimpleGraph.setConductance _ _ _ (G.snapshot t) (G.decidableAdj t) S.1
  change F ((toFixedDegree (platformClique k)).toTemporalGraph)
  rw [fixed_platformClique]
  exact hbase

theorem berenbrink_step_bound_pmf :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) [NeZero k] (_ : 1 ≤ k)
      (t : ℕ) (S : Finset (CliqueVertex k)),
    (1 / 2 : ENNReal) ≤
      VoterModel.opinionProcess₂ (staticCliqueGraph k) t (C * k) S Finset.univ +
      VoterModel.opinionProcess₂ (staticCliqueGraph k) t (C * k) S ∅ := by
  obtain ⟨b, hb, hUpper⟩ := TemporalVoter.theorem_1_3
  let C := ⌈2 * b⌉₊ + 1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro k _ hk t S
  rw [opinionProcess₂_shift' k t 0]
  let T := platformClique k
  let N := C * k
  let σ := VoterModel.phiZeroInv S
  let vm := VoterModel.ofDeterministicAbstract (staticCliqueGraph k) σ
  have hN : 0 < N := by
    have hc : 0 < C := by dsimp [C]; omega
    exact Nat.mul_pos hc hk
  have hdeg : 0 < (↑(2 * k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * k - 1 by omega)
  have hbMass : b * T.m / T.dmin = b * k := by
    dsimp [T]
    rw [platformClique_m, platformClique_dmin]
    field_simp [hdeg.ne']
  have hbN : b * k ≤ (N : ℝ) / 2 := by
    have hceil : 2 * b ≤ (C : ℝ) := (Nat.le_ceil _).trans (by dsimp [C]; push_cast; linarith)
    dsimp [N]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ (k : ℝ))]
  let Δ : ℕ → ℕ := fun _ => 1
  let φ : ℕ → ℝ := fun _ => 1 / 2
  have hJN : b * T.m / T.dmin ≤ ∑ j ∈ Finset.range (N - 1 + 1), φ j := by
    rw [Nat.sub_add_cancel hN, hbMass]
    simpa [φ, nsmul_eq_mul, div_eq_mul_inv] using hbN
  let hJ : ∃ j, b * T.m / T.dmin ≤ ∑ i ∈ Finset.range (j + 1), φ i := ⟨N - 1, hJN⟩
  have hcond (j : ℕ) : φ j ≤ intervalCond T (Iminus Δ j) (Iplus Δ j) := by
    rw [show Iplus Δ j = Iminus Δ j by simp [Iplus, Δ]]
    exact platformClique_interval k _
  have hHit := hUpper (CliqueVertex k) T 2 σ Δ φ (by simp [Δ]) (by intro; norm_num [φ]) hcond hJ
  have hJle : Nat.find hJ + 1 ≤ N := by
    have := Nat.find_min' hJ hJN
    omega
  have hμ : (vm.μ : Measure _) = voterLaw T 2 σ := by
    have he := toFixedDegree_voterLaw T σ
    change VoterModel.voterTrajectoryMeasureFrom (toFixedDegree (platformClique k)).toTemporalGraph
      (Measure.dirac σ) = voterLaw T 2 σ at he
    rw [fixed_platformClique] at he
    exact he
  rw [← hμ] at hHit
  have hFix : (staticCliqueGraph k).FixedDegrees := by
    rw [← fixed_platformClique]
    exact ⟨(toFixedDegree (platformClique k)).degrees_fixed,
      (toFixedDegree (platformClique k)).degrees_pos⟩
  have hNbr := fixedDegrees_neighbor_nonempty hFix
  have hSubset : {ω | ∃ t, t ≤ ∑ j ∈ Finset.range (Nat.find hJ + 1), Δ j ∧
        TemporalVoter.IsConsensus (ω t)} ⊆ {ω | vm.absorptionTime ω ≤ (N : ℕ∞)} := by
    rintro ω ⟨t, ht, hcons⟩
    have ht' : t ≤ Nat.find hJ + 1 := by simpa [Δ] using ht
    have htN : t ≤ N := ht'.trans hJle
    have he : ∃ j, VoterModel.IsConsensus (vm.ξ j ω) := ⟨t, hcons⟩
    show vm.absorptionTime ω ≤ (N : ℕ∞)
    rw [absorptionTime_eq_consensusTime vm hNbr, TemporalGraph.VoterModelAbstract.consensusTime, dif_pos he]
    exact_mod_cast (Nat.find_min' he hcons).trans htN
  have hAbs := hHit.trans (measure_mono hSubset)
  let A : Set (ℕ → CliqueVertex k → Fin 2) := {ω | vm.opinionZeroSet N ω = Finset.univ}
  let B : Set (ℕ → CliqueVertex k → Fin 2) := {ω | vm.opinionZeroSet N ω = ∅}
  have hsub : ({ω | vm.absorptionTime ω ≤ (N : ℕ∞)} : Set (ℕ → CliqueVertex k → Fin 2))
      ≤ᵐ[(vm.μ : Measure _)] (A ∪ B : Set (ℕ → CliqueVertex k → Fin 2)) := by
    filter_upwards [TemporalGraph.VoterModelAbstract.ae_minoritySet_empty_of_absorptionTime_le
      (G := (staticCliqueGraph k).withFixed hFix) vm] with ω hw
    intro hω
    have hzero := hw N hω
    unfold VoterModel.minoritySet at hzero
    split_ifs at hzero
    · exact Or.inr hzero
    · apply Or.inl
      apply Finset.eq_univ_of_forall
      intro v
      by_contra hv
      have hmem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rw [hzero] at hmem
      exact Finset.notMem_empty _ hmem
  have hA : (vm.μ : Measure _) A = VoterModel.opinionProcess₂ (staticCliqueGraph k) 0 N S Finset.univ := by
    simpa only [vm, A, σ, VoterModel.phiZero_phiZeroInv] using
      VoterModel.ofDeterministicAbstract_markov_almostSure_init (staticCliqueGraph k) σ N Finset.univ
  have hB : (vm.μ : Measure _) B = VoterModel.opinionProcess₂ (staticCliqueGraph k) 0 N S ∅ := by
    simpa only [vm, B, σ, VoterModel.phiZero_phiZeroInv] using
      VoterModel.ofDeterministicAbstract_markov_almostSure_init (staticCliqueGraph k) σ N ∅
  rw [← hA, ← hB]
  exact hAbs.trans ((measure_mono_ae hsub).trans (measure_union_le A B))

end TemporalGraph.VoterProcess.LowerBound

end

/-! ### LowerBound.SubProcess -/

section

/-! ## Clique sub-process factorization for the lower-bound graph

PMF-level infrastructure for `perInterval_absorption_prob` (§4 lower bound).

The lower-bound graph `lowerBoundGraph p` alternates between two snapshot graphs each
of length `p.T`. In interval `I_{j+1}` (steps `j·T` to `(j+1)·T − 1`), the graph
equals `snapshot0 p` or `snapshot1 p` depending on the parity of `j`. The active
K_{2k} cliques for that interval are `block p a ∪ block p (a+1)` for each anchor
`a` with `a.val % 2 = j % 2`.

## Key results

- `cliqueFinset p a`, `toCliqueVtx p a`, `cliqueRestrict p a` — bijection between
  the K_{2k} clique and `CliqueVertex p.k = Fin (2*p.k)`.
- `opinionProcess₂_clique_marginal` — PMF-level factorization: the marginal of
  `opinionProcess₂ (lowerBoundGraph p) (j·T) n S` restricted to the clique equals
  `opinionProcess₂ (staticCliqueGraph p.k) 0 (cliqueRestrict p a S) n` for `n ≤ p.T`.
- `perInterval_prob_lower` — per-interval consensus probability ≥ `1 − 2⁻ᵅ`;
  used in `LemmaAbsorption.lean` to fill `perInterval_absorption_prob`.
-/



namespace TemporalGraph.VoterProcess.LowerBound

open MeasureTheory Finset
open scoped BigOperators

-- NeZero instance needed for staticCliqueGraph p.k
instance (p : Params) : NeZero p.k := ⟨p.hk_pos.ne'⟩

/-! ### Chapman–Kolmogorov (PMF level) -/

private theorem opinionProcess₂_compose
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraph V) (t n1 n2 : ℕ) (S : Finset V) :
    VoterModel.opinionProcess₂ G t (n1 + n2) S =
      (VoterModel.opinionProcess₂ G t n1 S).bind
        (fun T => VoterModel.opinionProcess₂ G (t + n1) n2 T) := by
  induction n2 with
  | zero =>
    simp only [add_zero]
    ext T
    simp [VoterModel.opinionProcess₂]
  | succ n2 ih =>
    show VoterModel.opinionProcess₂ G t (n1 + (n2 + 1)) S =
      (VoterModel.opinionProcess₂ G t n1 S).bind
        (fun T => VoterModel.opinionProcess₂ G (t + n1) (n2 + 1) T)
    have hlhs : VoterModel.opinionProcess₂ G t (n1 + (n2 + 1)) S =
        (VoterModel.opinionProcess₂ G t (n1 + n2) S).bind
          (VoterModel.stepDist₂ G (t + (n1 + n2))) := by
      rw [show n1 + (n2 + 1) = (n1 + n2) + 1 from by omega]; rfl
    rw [hlhs, ih, PMF.bind_bind]
    have : t + (n1 + n2) = (t + n1) + n2 := by omega
    simp_rw [this]
    rfl

/-! ### Clique vertex bijection -/

/-- The active K_{2k} clique for anchor `a`: union of blocks `a` and `a+1`. -/
def cliqueFinset (p : Params) (a : Fin p.z) : Finset (VertexSet p) :=
  block p a ∪ block p (a + 1)

/-- Map from `VertexSet p` to `CliqueVertex p.k`.
    Vertices in `block p a` map to indices `0..k-1`;
    vertices in `block p (a+1)` map to indices `k..2k-1`.
    The else-branch (non-clique vertices) is arbitrary; only use on `cliqueFinset p a`. -/
def toCliqueVtx (p : Params) (a : Fin p.z) (v : VertexSet p) : CliqueVertex p.k :=
  if v.1 = a then
    ⟨v.2.val, by have := v.2.isLt; omega⟩
  else
    -- arbitrary on non-clique; correct for v ∈ block p (a+1) since p.k + v.2.val < 2*p.k
    ⟨p.k + v.2.val, by have := v.2.isLt; omega⟩

/-- Restriction of state `S` to the clique `cliqueFinset p a`, transported to `CliqueVertex p.k`. -/
def cliqueRestrict (p : Params) (a : Fin p.z) (S : Finset (VertexSet p)) :
    Finset (CliqueVertex p.k) :=
  (S ∩ cliqueFinset p a).image (toCliqueVtx p a)

/-! ### Basic lemmas about `cliqueRestrict` -/

theorem toCliqueVtx_injOn (p : Params) (a : Fin p.z) :
    Set.InjOn (toCliqueVtx p a) (cliqueFinset p a) := by
  have hpz2 : 2 ≤ p.z := by obtain ⟨m, hm⟩ := p.hz_even; have := p.hz_pos; omega
  have ha1_ne_a : (a + 1 : Fin p.z) ≠ a := by
    intro h; have h1 := congr_arg Fin.val h; rw [Fin.val_add] at h1
    have halt := a.isLt
    have h1val : (1 : Fin p.z).val = 1 := by show 1 % p.z = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [h1val] at h1
    by_cases hlt : a.val + 1 < p.z
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · rw [show a.val + 1 = p.z from by omega, Nat.mod_self] at h1; omega
  intro v₁ hv₁ v₂ hv₂ heq
  simp only [cliqueFinset, Finset.coe_union, Set.mem_union, Finset.mem_coe, mem_block] at hv₁ hv₂
  rcases hv₁ with h1a | h1b <;> rcases hv₂ with h2a | h2b
  · -- both in block a: toCliqueVtx = ⟨v.2.val, _⟩
    have e1 : toCliqueVtx p a v₁ = ⟨v₁.2.val, by have := v₁.2.isLt; omega⟩ := by
      simp [toCliqueVtx, h1a]
    have e2 : toCliqueVtx p a v₂ = ⟨v₂.2.val, by have := v₂.2.isLt; omega⟩ := by
      simp [toCliqueVtx, h2a]
    rw [e1, e2] at heq; simp only [Fin.ext_iff] at heq
    exact Prod.ext (h1a.trans h2a.symm) (Fin.val_injective heq)
  · -- v₁ in block a, v₂ in block (a+1): arithmetic contradiction
    have hne2 : v₂.1 ≠ a := by rw [h2b]; exact ha1_ne_a
    have e1 : toCliqueVtx p a v₁ = ⟨v₁.2.val, by have := v₁.2.isLt; omega⟩ := by
      simp [toCliqueVtx, h1a]
    have e2 : toCliqueVtx p a v₂ = ⟨p.k + v₂.2.val, by have := v₂.2.isLt; omega⟩ := by
      simp [toCliqueVtx, if_neg hne2]
    rw [e1, e2] at heq; simp only [Fin.ext_iff] at heq
    exact absurd heq (by have := v₁.2.isLt; omega)
  · -- v₁ in block (a+1), v₂ in block a: arithmetic contradiction
    have hne1 : v₁.1 ≠ a := by rw [h1b]; exact ha1_ne_a
    have e1 : toCliqueVtx p a v₁ = ⟨p.k + v₁.2.val, by have := v₁.2.isLt; omega⟩ := by
      simp [toCliqueVtx, if_neg hne1]
    have e2 : toCliqueVtx p a v₂ = ⟨v₂.2.val, by have := v₂.2.isLt; omega⟩ := by
      simp [toCliqueVtx, h2a]
    rw [e1, e2] at heq; simp only [Fin.ext_iff] at heq
    exact absurd heq (by have := v₂.2.isLt; omega)
  · -- both in block (a+1): toCliqueVtx = ⟨p.k + v.2.val, _⟩
    have hne1 : v₁.1 ≠ a := by rw [h1b]; exact ha1_ne_a
    have hne2 : v₂.1 ≠ a := by rw [h2b]; exact ha1_ne_a
    have e1 : toCliqueVtx p a v₁ = ⟨p.k + v₁.2.val, by have := v₁.2.isLt; omega⟩ := by
      simp [toCliqueVtx, if_neg hne1]
    have e2 : toCliqueVtx p a v₂ = ⟨p.k + v₂.2.val, by have := v₂.2.isLt; omega⟩ := by
      simp [toCliqueVtx, if_neg hne2]
    rw [e1, e2] at heq; simp only [Fin.ext_iff] at heq
    exact Prod.ext (h1b.trans h2b.symm) (Fin.val_injective (by omega))

theorem mem_cliqueRestrict_iff (p : Params) (a : Fin p.z)
    (S : Finset (VertexSet p)) (v : VertexSet p) (hv : v ∈ cliqueFinset p a) :
    toCliqueVtx p a v ∈ cliqueRestrict p a S ↔ v ∈ S := by
  simp only [cliqueRestrict, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, heq⟩
    have hwC := (Finset.mem_inter.mp hw).2
    have hwS := (Finset.mem_inter.mp hw).1
    exact (toCliqueVtx_injOn p a hwC hv heq) ▸ hwS
  · intro hS
    exact ⟨v, Finset.mem_inter.mpr ⟨hS, hv⟩, rfl⟩

theorem cliqueRestrict_insert_mem (p : Params) (a : Fin p.z)
    (v : VertexSet p) (hv : v ∈ cliqueFinset p a) (S : Finset (VertexSet p)) :
    cliqueRestrict p a (insert v S) = insert (toCliqueVtx p a v) (cliqueRestrict p a S) := by
  simp only [cliqueRestrict, Finset.insert_inter_of_mem hv, Finset.image_insert]

theorem cliqueRestrict_insert_nmem (p : Params) (a : Fin p.z)
    (v : VertexSet p) (hv : v ∉ cliqueFinset p a) (S : Finset (VertexSet p)) :
    cliqueRestrict p a (insert v S) = cliqueRestrict p a S := by
  simp only [cliqueRestrict]; congr 1; ext w
  simp only [Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨h | h, hc⟩
    · exact absurd (h ▸ hc) hv
    · exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩; exact ⟨Or.inr h, hc⟩

theorem cliqueRestrict_empty (p : Params) (a : Fin p.z) :
    cliqueRestrict p a ∅ = ∅ := by
  simp [cliqueRestrict]

theorem ha1_ne_aux (p : Params) (a : Fin p.z) : (a + 1 : Fin p.z) ≠ a := by
  have hpz2 : 2 ≤ p.z := by obtain ⟨m, hm⟩ := p.hz_even; have := p.hz_pos; omega
  intro h; have h1 := congr_arg Fin.val h; rw [Fin.val_add] at h1; have halt := a.isLt
  have h1val : (1 : Fin p.z).val = 1 := by show 1 % p.z = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [h1val] at h1; by_cases hlt : a.val + 1 < p.z
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · rw [show a.val + 1 = p.z from by omega, Nat.mod_self] at h1; omega

theorem cliqueFinset_image_eq_univ (p : Params) (a : Fin p.z) :
    (cliqueFinset p a).image (toCliqueVtx p a) = Finset.univ := by
  have ha1_ne_a := ha1_ne_aux p a
  ext w; simp only [Finset.mem_image, Finset.mem_univ, iff_true, cliqueFinset]
  by_cases hw : w.val < p.k
  · exact ⟨(a, ⟨w.val, hw⟩), Finset.mem_union_left _ ((mem_block p a _).mpr rfl),
      by simp [toCliqueVtx]⟩
  · have hw2 : w.val - p.k < p.k := by have := w.isLt; omega
    exact ⟨(a + 1, ⟨w.val - p.k, hw2⟩),
      Finset.mem_union_right _ ((mem_block p (a + 1) _).mpr rfl),
      by simp only [toCliqueVtx, if_neg ha1_ne_a]; ext; simp; omega⟩

/-- The clique of `S` is `Finset.univ` iff the K_{2k} block is fully inside `S`,
    and `∅` iff the block is disjoint from `S`. -/
theorem cliqueFinset_consensus_iff (p : Params) (a : Fin p.z)
    (S : Finset (VertexSet p)) :
    (block p a ∪ block p (a + 1) ⊆ S ∨ Disjoint (block p a ∪ block p (a + 1)) S) ↔
    (cliqueRestrict p a S = Finset.univ ∨ cliqueRestrict p a S = ∅) := by
  constructor
  · intro h; rcases h with hfull | hempty
    · left
      show (S ∩ cliqueFinset p a).image (toCliqueVtx p a) = Finset.univ
      rw [show S ∩ cliqueFinset p a = cliqueFinset p a from Finset.inter_eq_right.mpr hfull]
      exact cliqueFinset_image_eq_univ p a
    · right
      show (S ∩ cliqueFinset p a).image (toCliqueVtx p a) = ∅
      rw [Finset.image_eq_empty]
      show S ∩ cliqueFinset p a = ∅
      rw [cliqueFinset, Finset.inter_comm]
      exact Finset.disjoint_iff_inter_eq_empty.mp hempty
  · intro h; rcases h with huniv | hempty
    · left
      intro v hv
      rw [← mem_cliqueRestrict_iff p a S v (by simp [cliqueFinset, hv]), huniv]
      exact Finset.mem_univ _
    · right
      rw [Finset.disjoint_left]; intro v hv hvS
      have hmem : toCliqueVtx p a v ∈ cliqueRestrict p a S :=
        (mem_cliqueRestrict_iff p a S v (by simp [cliqueFinset, hv])).mpr hvS
      simp [hempty] at hmem

/-- The sum over all `S' : Finset (VertexSet p)` satisfying the consensus condition
    equals the sum over `{∅, Finset.univ}` for the restricted PMF. -/
private theorem sum_consensus_eq_pmf_map_sum (p : Params) (a : Fin p.z)
    (μ : PMF (Finset (VertexSet p))) :
    ∑ S' ∈ Finset.univ.filter (fun S' : Finset (VertexSet p) =>
        block p a ∪ block p (a + 1) ⊆ S' ∨ Disjoint (block p a ∪ block p (a + 1)) S'),
      μ S' =
    (μ.map (cliqueRestrict p a)) Finset.univ + (μ.map (cliqueRestrict p a)) ∅ := by
  haveI : Nonempty (CliqueVertex p.k) := ⟨⟨0, by have := p.hk_pos; omega⟩⟩
  have hne : (Finset.univ : Finset (CliqueVertex p.k)) ≠ ∅ := Finset.univ_nonempty.ne_empty
  simp only [PMF.map_apply, tsum_fintype, ← Finset.sum_add_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro S' _
  simp only [cliqueFinset_consensus_iff p a S', eq_comm (a := Finset.univ),
    eq_comm (a := (∅ : Finset (CliqueVertex p.k)))]
  by_cases h1 : cliqueRestrict p a S' = Finset.univ <;> by_cases h2 : cliqueRestrict p a S' = ∅ <;>
    [exact absurd (h1.symm.trans h2) hne; simp [h1, if_neg hne];
     simp [h2, if_neg (Ne.symm hne)]; simp [h1, h2]]

/-! ### Neighbor matching -/

/-- When `t` lies in interval `I_{j+1}` (i.e., `j·T ≤ t < (j+1)·T`) and
    `a.val % 2 = j % 2`, the neighbors of any `v ∈ cliqueFinset p a` in
    `lowerBoundGraph p` are exactly `cliqueFinset p a \ {v}`. -/
private theorem lowerBoundGraph_clique_neighborFinset (p : Params) (a : Fin p.z)
    (j t : ℕ) (ht_lo : j * p.T ≤ t) (ht_hi : t < (j + 1) * p.T)
    (ha : a.val % 2 = j % 2)
    (v : VertexSet p) (hv : v ∈ cliqueFinset p a) :
    TemporalGraph.neighborFinset (lowerBoundGraph p) t v = cliqueFinset p a \ {v} := by
  show TemporalGraph.neighborFinset (lowerBoundGraph p) t v =
    (block p a ∪ block p (a + 1)) \ {v}
  rw [← Finset.erase_eq]
  exact lowerBoundGraph_neighborFinset_clique p a j t ht_lo ht_hi ha v hv

/-! ### Distribution equality -/

/-- For a clique vertex `v` in interval `I_{j+1}`, the one-step opinion distribution in
    `lowerBoundGraph p` equals that in `staticCliqueGraph p.k` after applying `cliqueRestrict`. -/
theorem nextOpinionDist₂_clique_eq (p : Params) (a : Fin p.z)
    (j t : ℕ) (ht_lo : j * p.T ≤ t) (ht_hi : t < (j + 1) * p.T)
    (ha : a.val % 2 = j % 2)
    (S : Finset (VertexSet p)) (v : VertexSet p) (hv : v ∈ cliqueFinset p a) :
    VoterModel.nextOpinionDist₂ (lowerBoundGraph p) t S v =
    VoterModel.nextOpinionDist₂ (staticCliqueGraph p.k) 0
      (cliqueRestrict p a S) (toCliqueVtx p a v) := by
  -- The lower-bound graph's neighborFinset of v is cliqueFinset p a \ {v}.
  set N_lbg := TemporalGraph.neighborFinset (lowerBoundGraph p) t v with hN_lbg_def
  set N_clq := TemporalGraph.neighborFinset (staticCliqueGraph p.k) 0 (toCliqueVtx p a v)
    with hN_clq_def
  have hN_lbg_eq : N_lbg = cliqueFinset p a \ {v} :=
    lowerBoundGraph_clique_neighborFinset p a j t ht_lo ht_hi ha v hv
  have hN_clq_eq : N_clq = Finset.univ.erase (toCliqueVtx p a v) :=
    neighbors_staticClique p.k 0 (toCliqueVtx p a v)
  -- Cardinalities
  have hcard_lbg : (cliqueFinset p a \ {v}).card = 2 * p.k - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv]
    have hdisj : Disjoint (block p a) (block p (a + 1)) :=
      block_disjoint p (Ne.symm (ha1_ne_aux p a))
    rw [show cliqueFinset p a = block p a ∪ block p (a + 1) from rfl,
        Finset.card_union_of_disjoint hdisj, card_block, card_block]
    have hk := p.hk_pos
    omega
  have hcard_clq : (Finset.univ.erase (toCliqueVtx p a v)).card = 2 * p.k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Fintype.card_fin]
  -- Nonemptiness
  have hk_pos := p.hk_pos
  have hN_lbg_ne : N_lbg.Nonempty := by
    rw [hN_lbg_eq]
    rw [← Finset.card_pos]; rw [hcard_lbg]; omega
  have hN_clq_ne : N_clq.Nonempty := by
    rw [hN_clq_eq]
    rw [← Finset.card_pos]; rw [hcard_clq]; omega
  -- Expand both sides
  rw [VoterModel.nextOpinionDist₂_eq_bind_of_nonempty (lowerBoundGraph p) t S v hN_lbg_ne]
  rw [VoterModel.nextOpinionDist₂_eq_bind_of_nonempty (staticCliqueGraph p.k) 0
      (cliqueRestrict p a S) (toCliqueVtx p a v) hN_clq_ne]
  congr 1
  funext b
  cases b
  · -- b = false: copy branch
    show (PMF.uniformOfFinset N_lbg hN_lbg_ne).map (fun w => decide (w ∈ S)) =
         (PMF.uniformOfFinset N_clq hN_clq_ne).map
          (fun w => decide (w ∈ cliqueRestrict p a S))
    classical
    -- Show the two map PMFs are equal
    apply PMF.ext
    intro b'
    rw [PMF.map_apply, PMF.map_apply]
    rw [tsum_fintype, tsum_fintype]
    -- Restrict each universal sum to the support of the uniform PMF
    have hLHS_sum :
        ∑ w : VertexSet p, (if b' = decide (w ∈ S)
          then (PMF.uniformOfFinset N_lbg hN_lbg_ne) w else 0) =
        ∑ w ∈ N_lbg, (if b' = decide (w ∈ S)
          then ((N_lbg.card : ENNReal))⁻¹ else 0) := by
      symm
      apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _)
      · intro w hw
        rw [Finset.mem_sdiff] at hw
        split_ifs with hb
        · simp [PMF.uniformOfFinset_apply, hw.2]
        · rfl
      · intro w hw
        congr 1
        rw [PMF.uniformOfFinset_apply]
        simp [hw]
    have hRHS_sum :
        ∑ w : CliqueVertex p.k, (if b' = decide (w ∈ cliqueRestrict p a S)
          then (PMF.uniformOfFinset N_clq hN_clq_ne) w else 0) =
        ∑ w ∈ N_clq, (if b' = decide (w ∈ cliqueRestrict p a S)
          then ((N_clq.card : ENNReal))⁻¹ else 0) := by
      symm
      apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _)
      · intro w hw
        rw [Finset.mem_sdiff] at hw
        split_ifs with hb
        · simp [PMF.uniformOfFinset_apply, hw.2]
        · rfl
      · intro w hw
        congr 1
        rw [PMF.uniformOfFinset_apply]
        simp [hw]
    -- Decidability instances differ between hLHS_sum and the goal.
    -- We bridge using convert with sufficient depth.
    convert hLHS_sum.trans (Eq.trans ?_ hRHS_sum.symm) using 5
    rw [show N_lbg.card = 2 * p.k - 1 from by rw [hN_lbg_eq]; exact hcard_lbg,
        show N_clq.card = 2 * p.k - 1 from by rw [hN_clq_eq]; exact hcard_clq]
    rw [hN_lbg_eq, hN_clq_eq]
    -- Now bijection via toCliqueVtx p a
    apply Finset.sum_bij (fun w _ => toCliqueVtx p a w)
    · -- maps_to
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro heq
      exact hw.2 (toCliqueVtx_injOn p a hw.1 hv heq)
    · -- inj_on
      intros w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_sdiff] at hw₁ hw₂
      exact toCliqueVtx_injOn p a hw₁.1 hw₂.1 heq
    · -- surj_on
      intro w' hw'
      rw [Finset.mem_erase] at hw'
      have himg : w' ∈ (cliqueFinset p a).image (toCliqueVtx p a) := by
        rw [cliqueFinset_image_eq_univ]; exact Finset.mem_univ _
      rw [Finset.mem_image] at himg
      obtain ⟨w, hw_mem, hw_eq⟩ := himg
      refine ⟨w, ?_, hw_eq⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨hw_mem, ?_⟩
      intro hwv
      subst hwv
      exact hw'.1 hw_eq.symm
    · -- value_eq
      intro w hw
      rw [Finset.mem_sdiff] at hw
      have : (w ∈ S) ↔ (toCliqueVtx p a w ∈ cliqueRestrict p a S) :=
        (mem_cliqueRestrict_iff p a S w hw.1).symm
      simp [this]
  · -- b = true: pure branch
    simp only [cond_true]
    congr 1
    -- decide (v ∈ S) = decide (toCliqueVtx p a v ∈ cliqueRestrict p a S)
    have := mem_cliqueRestrict_iff p a S v hv
    by_cases hvS : v ∈ S
    · simp [hvS, this.mpr hvS]
    · have hnot : toCliqueVtx p a v ∉ cliqueRestrict p a S := fun h => hvS (this.mp h)
      simp [hvS, hnot]

/-! ### PMF-level factorization -/

/-- `stepDist₂Aux` is invariant under list permutation.
    The swap case follows from PMF bind commutativity (independent samples). -/
private theorem stepDist₂Aux_perm
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraph V) (t : ℕ) (S : Finset V)
    {l₁ l₂ : List V} (h : List.Perm l₁ l₂) :
    VoterModel.stepDist₂Aux G t S l₁ = VoterModel.stepDist₂Aux G t S l₂ := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [VoterModel.stepDist₂Aux, ih]
  | swap u w l =>
    -- Two-step swap of independent updates: bind commutativity for PMF.
    simp only [VoterModel.stepDist₂Aux]
    rw [PMF.bind_bind, PMF.bind_bind]
    apply congr_arg ((VoterModel.stepDist₂Aux G t S l).bind)
    funext T
    -- Goal: ((next w).map cond_w_T).bind fun T1 => (next u).map cond_u_T1 =
    --       ((next u).map cond_u_T).bind fun T1 => (next w).map cond_w_T1
    rw [PMF.bind_map, PMF.bind_map]
    -- Both sides are bind-of-map; rewrite further to bind-of-bind:
    apply PMF.ext
    intro T'
    -- Compute LHS: ∑_b_w (next w b_w) * (∑_b_u (next u b_u) * indicator)
    -- Compute RHS: ∑_b_u (next u b_u) * (∑_b_w (next w b_w) * indicator')
    -- where indicator computes whether final T' matches the result
    have hLHS_form :
        ((VoterModel.nextOpinionDist₂ G t S w).bind
          (fun b_w : Bool =>
            (PMF.map (fun isZero : Bool => bif isZero then insert u (bif b_w then insert w T else T)
                                          else (bif b_w then insert w T else T))
              (VoterModel.nextOpinionDist₂ G t S u)))) T' =
        ∑ b_w : Bool, ∑ b_u : Bool,
          (VoterModel.nextOpinionDist₂ G t S w) b_w *
            (VoterModel.nextOpinionDist₂ G t S u) b_u *
            (if T' = (bif b_u then insert u (bif b_w then insert w T else T)
                              else (bif b_w then insert w T else T)) then 1 else 0) := by
      rw [PMF.bind_apply, tsum_fintype]
      apply Finset.sum_congr rfl; intro b_w _
      rw [PMF.map_apply, tsum_fintype]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b_u _
      split_ifs with hT
      · simp
      · simp
    have hRHS_form :
        ((VoterModel.nextOpinionDist₂ G t S u).bind
          (fun b_u : Bool =>
            (PMF.map (fun isZero : Bool => bif isZero then insert w (bif b_u then insert u T else T)
                                          else (bif b_u then insert u T else T))
              (VoterModel.nextOpinionDist₂ G t S w)))) T' =
        ∑ b_u : Bool, ∑ b_w : Bool,
          (VoterModel.nextOpinionDist₂ G t S u) b_u *
            (VoterModel.nextOpinionDist₂ G t S w) b_w *
            (if T' = (bif b_w then insert w (bif b_u then insert u T else T)
                              else (bif b_u then insert u T else T)) then 1 else 0) := by
      rw [PMF.bind_apply, tsum_fintype]
      apply Finset.sum_congr rfl; intro b_u _
      rw [PMF.map_apply, tsum_fintype]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b_w _
      split_ifs with hT
      · simp
      · simp
    simp only [Function.comp_def]
    -- The goal LHS is bind (next u) (insert w ...); the goal RHS is bind (next w) (insert u ...).
    -- hLHS_form expands bind (next w) (insert u ...), hRHS_form expands bind (next u) (insert w ...).
    -- So apply hRHS_form to goal's LHS, hLHS_form to goal's RHS.
    rw [hRHS_form, hLHS_form]
    -- After expansion, both sides are ∑_{b1, b2} ... with binders (b_u, b_w) and (b_w, b_u).
    -- swap one of them
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b_w _
    apply Finset.sum_congr rfl; intro b_u _
    have hinsert_eq :
        (bif b_u then insert u (bif b_w then insert w T else T)
          else (bif b_w then insert w T else T)) =
        (bif b_w then insert w (bif b_u then insert u T else T)
          else (bif b_u then insert u T else T)) := by
      cases b_u <;> cases b_w <;> simp [Finset.insert_comm]
    rw [hinsert_eq]
    ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Key auxiliary lemma: `stepDist₂Aux` factorization.
    For a list `vs` containing exactly the clique vertices (in some order) and possibly
    other (non-clique) vertices, the marginal `(stepDist₂Aux (lbg) t S vs).map cliqueRestrict`
    equals `stepDist₂Aux (clq) 0 (cliqueRestrict S) vs_clique_image`
    where `vs_clique_image = (vs.filter (·∈cliqueFinset)).map (toCliqueVtx)`.

    Strategy: induction on `vs`. For each prefix, the clique vertices contribute
    via a one-step bind through `nextOpinionDist₂_clique_eq`, while non-clique vertices
    leave `cliqueRestrict` unchanged.
-/
private theorem stepDist₂Aux_clique_marginal (p : Params) (a : Fin p.z)
    (j t : ℕ) (ht_lo : j * p.T ≤ t) (ht_hi : t < (j + 1) * p.T)
    (ha : a.val % 2 = j % 2)
    (S : Finset (VertexSet p)) (vs : List (VertexSet p)) :
    (VoterModel.stepDist₂Aux (lowerBoundGraph p) t S vs).map (cliqueRestrict p a) =
    VoterModel.stepDist₂Aux (staticCliqueGraph p.k) 0 (cliqueRestrict p a S)
      ((vs.filter (· ∈ cliqueFinset p a)).map (toCliqueVtx p a)) := by
  induction vs with
  | nil =>
    show PMF.map (cliqueRestrict p a) (PMF.pure ∅) = PMF.pure ∅
    rw [PMF.pure_map, cliqueRestrict_empty]
  | cons w ws ih =>
    by_cases hw : w ∈ cliqueFinset p a
    · -- w in clique
      have hfilter : ((w :: ws).filter (· ∈ cliqueFinset p a)) =
          w :: (ws.filter (· ∈ cliqueFinset p a)) := by
        simp [List.filter, hw]
      rw [hfilter]
      simp only [List.map_cons, VoterModel.stepDist₂Aux]
      -- LHS: ((stepDist₂Aux ws).bind fun T => (nextOpinionDist₂ w).map (cond b)).map cliqueRestrict
      -- = (stepDist₂Aux ws).bind fun T => ((nextOpinionDist₂ w).map (cond b)).map cliqueRestrict
      -- = (stepDist₂Aux ws).bind fun T => (nextOpinionDist₂ w).map (cliqueRestrict ∘ cond b)
      rw [PMF.map_bind]
      -- Goal: (stepDist₂Aux ws).bind (fun T => map cliqueRestrict (map (cond) (nextOpinionDist₂))) = ...
      simp only [PMF.map_comp]
      -- Now the RHS bind has cliqueRestrict ∘ cond
      -- Use ih to rewrite (stepDist₂Aux ws) in LHS via bind shape
      -- We want LHS to become: (stepDist₂Aux_static).bind (fun T' => map cliqueRestrict ...)
      -- Achieved by: rewriting (stepDist₂Aux ws).bind via PMF.bind_map combined with ih.
      rw [show (VoterModel.stepDist₂Aux (lowerBoundGraph p) t S ws).bind
            (fun T : Finset (VertexSet p) =>
              PMF.map ((cliqueRestrict p a) ∘ fun isZero : Bool => bif isZero then insert w T else T)
                (VoterModel.nextOpinionDist₂ (lowerBoundGraph p) t S w))
          = ((VoterModel.stepDist₂Aux (lowerBoundGraph p) t S ws).map (cliqueRestrict p a)).bind
            (fun T' : Finset (CliqueVertex p.k) =>
              PMF.map (fun isZero : Bool => bif isZero then insert (toCliqueVtx p a w) T' else T')
                (VoterModel.nextOpinionDist₂ (staticCliqueGraph p.k) 0 (cliqueRestrict p a S)
                  (toCliqueVtx p a w))) from ?_]
      · rw [ih]
      -- Subgoal: (∀ T) the integrand expressed via cliqueRestrict equals the static-clique form
      rw [PMF.bind_map]
      apply congr_arg ((VoterModel.stepDist₂Aux (lowerBoundGraph p) t S ws).bind)
      ext T
      simp only [Function.comp_def]
      -- Bridge via nextOpinionDist₂_clique_eq
      rw [nextOpinionDist₂_clique_eq p a j t ht_lo ht_hi ha S w hw]
      -- Both sides are (nextOpinionDist₂ (clq) ...).map (...)
      have hfun : (fun x : Bool => cliqueRestrict p a (bif x then insert w T else T)) =
          (fun isZero : Bool => bif isZero then insert (toCliqueVtx p a w) (cliqueRestrict p a T)
            else cliqueRestrict p a T) := by
        funext b
        cases b
        · rfl
        · show cliqueRestrict p a (insert w T) =
            insert (toCliqueVtx p a w) (cliqueRestrict p a T)
          exact cliqueRestrict_insert_mem p a w hw T
      rw [hfun]
    · -- w ∉ clique
      have hfilter : ((w :: ws).filter (· ∈ cliqueFinset p a)) =
          ws.filter (· ∈ cliqueFinset p a) := by
        simp [List.filter, hw]
      rw [hfilter]
      simp only [VoterModel.stepDist₂Aux]
      rw [PMF.map_bind]
      -- LHS: (stepDist₂Aux ws).bind (fun T => ((nextOpinionDist₂ w).map (cond)).map cliqueRestrict)
      -- The inner map of map: (cliqueRestrict ∘ cond) which on cond b T (insert w T) gives
      -- cliqueRestrict T or cliqueRestrict (insert w T) = cliqueRestrict T (since w ∉ clique)
      -- So inner = (nextOpinionDist₂ w).map (fun _ => cliqueRestrict T) = pure (cliqueRestrict T)
      simp only [PMF.map_comp]
      have hbind_const : ∀ T : Finset (VertexSet p),
          PMF.map ((cliqueRestrict p a) ∘ fun isZero : Bool => bif isZero then insert w T else T)
            (VoterModel.nextOpinionDist₂ (lowerBoundGraph p) t S w) =
          PMF.pure (cliqueRestrict p a T) := by
        intro T
        have hconst : (cliqueRestrict p a) ∘
            (fun isZero : Bool => bif isZero then insert w T else T) =
            fun _ : Bool => cliqueRestrict p a T := by
          funext b
          cases b
          · rfl
          · simp only [Function.comp_def, cond_true]
            exact cliqueRestrict_insert_nmem p a w hw T
        rw [hconst]
        exact PMF.map_const _ _
      simp_rw [hbind_const]
      -- LHS: (stepDist₂Aux ws).bind (fun T => pure (cliqueRestrict T))
      -- = (stepDist₂Aux ws).map cliqueRestrict
      -- = stepDist₂Aux (clq) 0 (cliqueRestrict S) ((ws.filter ...).map toCliqueVtx)  by ih
      show (VoterModel.stepDist₂Aux (lowerBoundGraph p) t S ws).bind
          (fun T => PMF.pure (cliqueRestrict p a T)) = _
      rw [show (VoterModel.stepDist₂Aux (lowerBoundGraph p) t S ws).bind
              (fun T => PMF.pure (cliqueRestrict p a T)) =
            (VoterModel.stepDist₂Aux (lowerBoundGraph p) t S ws).map (cliqueRestrict p a) from rfl]
      exact ih

/-- One-step factorization: `stepDist₂` of the lower-bound graph, marginalised to the clique,
    equals `stepDist₂` of the static clique applied to the restricted state. -/
theorem stepDist₂_clique_marginal (p : Params) (a : Fin p.z)
    (j t : ℕ) (ht_lo : j * p.T ≤ t) (ht_hi : t < (j + 1) * p.T)
    (ha : a.val % 2 = j % 2)
    (S : Finset (VertexSet p)) :
    (VoterModel.stepDist₂ (lowerBoundGraph p) t S).map (cliqueRestrict p a) =
    VoterModel.stepDist₂ (staticCliqueGraph p.k) 0 (cliqueRestrict p a S) := by
  rw [← VoterModel.stepDist₂Aux_eq_stepDist₂ (lowerBoundGraph p) t S,
      ← VoterModel.stepDist₂Aux_eq_stepDist₂ (staticCliqueGraph p.k) 0 (cliqueRestrict p a S)]
  rw [stepDist₂Aux_clique_marginal p a j t ht_lo ht_hi ha S Finset.univ.toList]
  -- The two lists ((univ.toList.filter ...).map toCliqueVtx) and univ.toList are both Nodup
  -- and have toFinset = univ. Use stepDist₂Aux_perm to conclude.
  apply stepDist₂Aux_perm
  have hfilter_nd : (Finset.univ.toList.filter (· ∈ cliqueFinset p a)).Nodup :=
    (Finset.univ.nodup_toList).filter _
  have hmap_nd : ((Finset.univ.toList.filter (· ∈ cliqueFinset p a)).map (toCliqueVtx p a)).Nodup := by
    apply List.Nodup.map_on _ hfilter_nd
    intro v hv w hw heq
    have hv' : v ∈ cliqueFinset p a := by
      have := List.of_mem_filter hv; simpa using this
    have hw' : w ∈ cliqueFinset p a := by
      have := List.of_mem_filter hw; simpa using this
    exact toCliqueVtx_injOn p a hv' hw' heq
  apply List.perm_of_nodup_nodup_toFinset_eq hmap_nd Finset.univ.nodup_toList
  -- toFinset equality: both equal univ over CliqueVertex p.k
  ext w; constructor
  · intro _; exact List.mem_toFinset.mpr (Finset.mem_toList.mpr (Finset.mem_univ _))
  · intro _
    rw [List.mem_toFinset, List.mem_map]
    have himg : w ∈ (cliqueFinset p a).image (toCliqueVtx p a) := by
      rw [cliqueFinset_image_eq_univ]; exact Finset.mem_univ _
    rw [Finset.mem_image] at himg
    obtain ⟨v, hv_mem, hv_eq⟩ := himg
    exact ⟨v, List.mem_filter.mpr ⟨List.mem_toFinset.mp (by simp), by simpa using hv_mem⟩, hv_eq⟩

/-- Multi-step factorization: for `n ≤ p.T` steps starting from `j·T`, the marginal of
    `opinionProcess₂ (lowerBoundGraph p)` on the clique equals
    `opinionProcess₂ (staticCliqueGraph p.k)` applied to the restricted initial state. -/
theorem opinionProcess₂_clique_marginal (p : Params) (a : Fin p.z)
    (j n : ℕ) (hn : n ≤ p.T) (ha : a.val % 2 = j % 2)
    (S : Finset (VertexSet p)) :
    (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) n S).map (cliqueRestrict p a) =
    VoterModel.opinionProcess₂ (staticCliqueGraph p.k) 0 n (cliqueRestrict p a S) := by
  induction n with
  | zero =>
    show PMF.map (cliqueRestrict p a) (PMF.pure S) = PMF.pure (cliqueRestrict p a S)
    rw [PMF.pure_map]
  | succ n ih =>
    have hn_lt : n < p.T := by omega
    have ih' := ih (by omega)
    show (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) (n + 1) S).map
            (cliqueRestrict p a) =
         VoterModel.opinionProcess₂ (staticCliqueGraph p.k) 0 (n + 1) (cliqueRestrict p a S)
    show ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) n S).bind
            (VoterModel.stepDist₂ (lowerBoundGraph p) (j * p.T + n))).map (cliqueRestrict p a) =
         (VoterModel.opinionProcess₂ (staticCliqueGraph p.k) 0 n (cliqueRestrict p a S)).bind
            (VoterModel.stepDist₂ (staticCliqueGraph p.k) (0 + n))
    rw [PMF.map_bind, ← ih']
    rw [PMF.bind_map]
    apply congr_arg ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) n S).bind)
    funext T
    simp only [Function.comp_def, zero_add]
    -- Need: stepDist₂_clique_marginal applied at time t = j*p.T + n
    have ht_lo : j * p.T ≤ j * p.T + n := Nat.le_add_right _ _
    have ht_hi : j * p.T + n < (j + 1) * p.T := by
      rw [Nat.succ_mul]; omega
    exact stepDist₂_clique_marginal p a j (j * p.T + n) ht_lo ht_hi ha T

/-- If the clique of anchor `a` is in consensus in `S` and `S'` is reachable from `S`
    in one interval under `lowerBoundGraph`, then the clique is in consensus in `S'`. -/
theorem opinionProcess₂_consensus_preserved (p : Params) (a : Fin p.z)
    (j : ℕ) (ha : a.val % 2 = j % 2)
    (S S' : Finset (VertexSet p))
    (hcons : block p a ∪ block p (a + 1) ⊆ S ∨ Disjoint (block p a ∪ block p (a + 1)) S)
    (hop : VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S' ≠ 0) :
    block p a ∪ block p (a + 1) ⊆ S' ∨ Disjoint (block p a ∪ block p (a + 1)) S' := by
  rw [cliqueFinset_consensus_iff] at hcons ⊢
  have hmarg := opinionProcess₂_clique_marginal p a j p.T (le_refl _) ha S
  -- S' reachable → its clique restriction has nonzero weight under the marginal map
  have hmap_ne : (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S).map
      (cliqueRestrict p a) (cliqueRestrict p a S') ≠ 0 := by
    rw [PMF.map_apply]
    apply ne_of_gt
    have hpos : 0 < VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S' :=
      lt_of_le_of_ne zero_le (Ne.symm hop)
    refine lt_of_lt_of_le hpos ?_
    have hle := ENNReal.le_tsum
      (f := fun a_1 => if cliqueRestrict p a S' = cliqueRestrict p a a_1 then
          VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S a_1 else 0) S'
    simp only at hle
    simp only [if_true] at hle; exact_mod_cast hle
  rw [hmarg] at hmap_ne
  rcases hcons with huniv | hempty
  · -- absorbing univ: after the interval the restriction is still univ
    rw [huniv, opinionProcess₂_univ_eq_pure, PMF.pure_apply] at hmap_ne
    left
    split_ifs at hmap_ne with h
    · exact h
    · exact absurd rfl hmap_ne
  · -- absorbing ∅: after the interval the restriction is still ∅
    rw [hempty, opinionProcess₂_empty_eq_pure, PMF.pure_apply] at hmap_ne
    right
    split_ifs at hmap_ne with h
    · exact h
    · exact absurd rfl hmap_ne

/-! ### PMF geometric bound for the static clique -/

/-- \label{lem:static-clique-voter}

Amplification part of `lem:static-clique-voter`: given the per-round `1/2` bound for
`Γ' * k` steps (`berenbrink_step_bound_pmf` supplies `Γ'` and this hypothesis), after
`α * Γ' * k` steps the static clique reaches consensus with probability at least
`1 − (1/2)^α`. -/
theorem geometric_boundary_bound_pmf_static
    (k : ℕ) [NeZero k] (Γ' : ℕ)
    (hstep : ∀ (t : ℕ) (T : Finset (CliqueVertex k)),
        (1 / 2 : ENNReal) ≤
          VoterModel.opinionProcess₂ (staticCliqueGraph k) t (Γ' * k) T Finset.univ +
          VoterModel.opinionProcess₂ (staticCliqueGraph k) t (Γ' * k) T ∅)
    (α : ℕ) (hα : 1 ≤ α) (T₀ : Finset (CliqueVertex k)) :
    ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ α) ≤
      VoterModel.opinionProcess₂ (staticCliqueGraph k) 0 (α * Γ' * k) T₀ Finset.univ +
      VoterModel.opinionProcess₂ (staticCliqueGraph k) 0 (α * Γ' * k) T₀ ∅ := by
  set op := VoterModel.opinionProcess₂ (staticCliqueGraph k) with hopdef
  induction α with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · -- Base case: n = 0, so n + 1 = 1
      subst hn0
      simp only [zero_add, one_mul, pow_one]
      have h12 : ENNReal.ofReal (1 - 1 / 2 : ℝ) = 1 / 2 := by
        simp only [show (1:ℝ) - 1/2 = 2⁻¹ from by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
        norm_num
      rw [h12]
      exact hstep 0 T₀
    · have hn1 : 1 ≤ n := Nat.one_le_of_lt (Nat.pos_of_ne_zero hn0)
      have ih' := ih hn1
      -- Weights: p T = op 0 (n*Γ'*k) T₀ T
      let p : Finset (CliqueVertex k) → ENNReal := fun T => op 0 (n * Γ' * k) T₀ T
      let f : Finset (CliqueVertex k) → ENNReal :=
        fun T => op (n * Γ' * k) (Γ' * k) T Finset.univ + op (n * Γ' * k) (Γ' * k) T ∅
      have hf_half : ∀ T, (1 / 2 : ENNReal) ≤ f T := fun T => hstep (n * Γ' * k) T
      have hf_empty : f ∅ = 1 := by
        show op (n * Γ' * k) (Γ' * k) ∅ Finset.univ +
             op (n * Γ' * k) (Γ' * k) ∅ ∅ = 1
        show VoterModel.opinionProcess₂ (staticCliqueGraph k) (n * Γ' * k) (Γ' * k) ∅ Finset.univ +
             VoterModel.opinionProcess₂ (staticCliqueGraph k) (n * Γ' * k) (Γ' * k) ∅ ∅ = 1
        rw [opinionProcess₂_empty_eq_pure (staticCliqueGraph k) (n * Γ' * k) (Γ' * k)]
        simp [PMF.pure_apply, Finset.univ_nonempty.ne_empty]
      have hf_univ : f Finset.univ = 1 := by
        show op (n * Γ' * k) (Γ' * k) Finset.univ Finset.univ +
             op (n * Γ' * k) (Γ' * k) Finset.univ ∅ = 1
        show VoterModel.opinionProcess₂ (staticCliqueGraph k) (n * Γ' * k) (Γ' * k) Finset.univ
                Finset.univ +
             VoterModel.opinionProcess₂ (staticCliqueGraph k) (n * Γ' * k) (Γ' * k) Finset.univ ∅ = 1
        rw [opinionProcess₂_univ_eq_pure (staticCliqueGraph k) (n * Γ' * k) (Γ' * k)]
        simp [PMF.pure_apply, Finset.univ_nonempty.ne_empty.symm]
      -- Chapman-Kolmogorov via opinionProcess₂_compose
      have hCK : ∀ S', op 0 ((n + 1) * Γ' * k) T₀ S' =
          ∑ T, p T * op (n * Γ' * k) (Γ' * k) T S' := by
        intro S'
        show VoterModel.opinionProcess₂ (staticCliqueGraph k) 0 ((n + 1) * Γ' * k) T₀ S' =
          ∑ T, VoterModel.opinionProcess₂ (staticCliqueGraph k) 0 (n * Γ' * k) T₀ T *
            VoterModel.opinionProcess₂ (staticCliqueGraph k) (n * Γ' * k) (Γ' * k) T S'
        rw [show (n + 1) * Γ' * k = n * Γ' * k + Γ' * k from by ring]
        rw [opinionProcess₂_compose (staticCliqueGraph k) 0 (n * Γ' * k) (Γ' * k) T₀]
        simp [PMF.bind_apply, tsum_fintype, zero_add]
      have hQ_sum :
          op 0 ((n + 1) * Γ' * k) T₀ Finset.univ +
            op 0 ((n + 1) * Γ' * k) T₀ ∅ =
          ∑ T, p T * f T := by
        rw [hCK, hCK, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro T _
        rw [← mul_add]
      -- ∑ p T = 1: total mass of opinionProcess₂
      have hsum_p : ∑ T : Finset (CliqueVertex k), p T = 1 := by
        change ∑ T : Finset (CliqueVertex k),
          op 0 (n * Γ' * k) T₀ T = 1
        have := (op 0 (n * Γ' * k) T₀).tsum_coe
        rw [tsum_fintype] at this
        exact this
      have hf_split : ∀ T, f T = 1 / 2 + (f T - 1 / 2) :=
        fun T => (add_tsub_cancel_of_le (hf_half T)).symm
      have hsum_split :
          ∑ T, p T * f T = 1 / 2 + ∑ T, p T * (f T - 1 / 2) := by
        have hsplit : ∀ T ∈ Finset.univ, p T * f T =
            p T * (1 / 2) + p T * (f T - 1 / 2) := by
          intro T _; rw [← mul_add, ← hf_split T]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        congr 1
        simp_rw [mul_comm (p _) (1 / 2 : ENNReal)]
        rw [← Finset.mul_sum, hsum_p, mul_one]
      have hone_sub_half : (1 : ENNReal) - 1 / 2 = 1 / 2 :=
        (ENNReal.eq_sub_of_add_eq (by norm_num : (1/2 : ENNReal) ≠ ⊤)
          (ENNReal.add_halves 1)).symm
      have hf_empty_sub : f ∅ - 1 / 2 = 1 / 2 := by rw [hf_empty]; exact hone_sub_half
      have hf_univ_sub : f Finset.univ - 1 / 2 = 1 / 2 := by
        rw [hf_univ]; exact hone_sub_half
      have hne : (∅ : Finset (CliqueVertex k)) ≠ Finset.univ :=
        Finset.univ_nonempty.ne_empty.symm
      have hsum_lower :
          p ∅ * (1 / 2) + p Finset.univ * (1 / 2) ≤ ∑ T, p T * (f T - 1 / 2) := by
        calc p ∅ * (1 / 2) + p Finset.univ * (1 / 2)
            = p ∅ * (f ∅ - 1 / 2) + p Finset.univ * (f Finset.univ - 1 / 2) := by
                rw [hf_empty_sub, hf_univ_sub]
          _ = ∑ T ∈ ({∅, Finset.univ} : Finset (Finset (CliqueVertex k))),
                p T * (f T - 1 / 2) :=
                  (Finset.sum_pair (f := fun T => p T * (f T - 1 / 2)) hne).symm
          _ ≤ ∑ T, p T * (f T - 1 / 2) :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
      have hQn1_lower :
          1 / 2 + 1 / 2 * (p ∅ + p Finset.univ) ≤ ∑ T, p T * f T := by
        rw [hsum_split, mul_add, mul_comm (1 / 2 : ENNReal) (p ∅),
            mul_comm (1 / 2 : ENNReal) (p Finset.univ)]
        gcongr
      have h_half_pos : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have h_tail_pos : (0 : ℝ) ≤ 1 / 2 * (1 - (1 / 2) ^ n) := by
        have h : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
      have h12 : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
        simp only [show (1/2:ℝ) = 2⁻¹ from by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
        norm_num
      calc ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (n + 1))
          = ENNReal.ofReal (1 / 2 + 1 / 2 * (1 - (1 / 2 : ℝ) ^ n)) := by
              congr 1; ring
        _ = ENNReal.ofReal (1 / 2) +
              ENNReal.ofReal (1 / 2 * (1 - (1 / 2 : ℝ) ^ n)) :=
              ENNReal.ofReal_add h_half_pos h_tail_pos
        _ = ENNReal.ofReal (1 / 2) +
              ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ n) := by
              rw [ENNReal.ofReal_mul h_half_pos]
        _ = 1 / 2 + 1 / 2 * ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ n) := by rw [h12]
        _ ≤ 1 / 2 + 1 / 2 * (p ∅ + p Finset.univ) := by
              gcongr
              calc ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ n)
                  ≤ p Finset.univ + p ∅ := ih'
                _ = p ∅ + p Finset.univ := add_comm _ _
        _ ≤ ∑ T, p T * f T := hQn1_lower
        _ = op 0 ((n + 1) * Γ' * k) T₀ Finset.univ +
              op 0 ((n + 1) * Γ' * k) T₀ ∅ := hQ_sum.symm

/-- Monotonicity: consensus probability for the static clique is non-decreasing in steps. -/
private theorem opinionProcess₂_consensus_sum_mono
    (k : ℕ) [NeZero k]
    (m n : ℕ) (hmn : m ≤ n) (T₀ : Finset (CliqueVertex k)) :
    VoterModel.opinionProcess₂ (staticCliqueGraph k) 0 m T₀ Finset.univ +
    VoterModel.opinionProcess₂ (staticCliqueGraph k) 0 m T₀ ∅ ≤
    VoterModel.opinionProcess₂ (staticCliqueGraph k) 0 n T₀ Finset.univ +
    VoterModel.opinionProcess₂ (staticCliqueGraph k) 0 n T₀ ∅ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  -- We need: op 0 m T₀ univ + op 0 m T₀ ∅ ≤ op 0 (m+d) T₀ univ + op 0 (m+d) T₀ ∅.
  -- Use opinionProcess₂_compose to expand the RHS:
  --   op 0 (m+d) T₀ X = ∑_T (op 0 m T₀ T) * (op m d T X).
  -- For X ∈ {univ, ∅}, the T = univ and T = ∅ contributions are exactly
  --   op 0 m T₀ univ * 1[X=univ] + op 0 m T₀ ∅ * 1[X=∅]
  -- (by opinionProcess₂_univ_eq_pure / opinionProcess₂_empty_eq_pure).
  -- Summing X over {univ, ∅} gives exactly LHS plus nonneg remainder.
  set op := VoterModel.opinionProcess₂ (staticCliqueGraph k) with hopdef
  have hCK : ∀ X, op 0 (m + d) T₀ X =
      ∑ T, op 0 m T₀ T * op m d T X := by
    intro X
    show VoterModel.opinionProcess₂ (staticCliqueGraph k) 0 (m + d) T₀ X =
      ∑ T, VoterModel.opinionProcess₂ (staticCliqueGraph k) 0 m T₀ T *
        VoterModel.opinionProcess₂ (staticCliqueGraph k) m d T X
    rw [opinionProcess₂_compose (staticCliqueGraph k) 0 m d T₀]
    simp [PMF.bind_apply, tsum_fintype, zero_add]
  -- Decompose the sum by separating T = univ and T = ∅
  have hne : (∅ : Finset (CliqueVertex k)) ≠ Finset.univ :=
    Finset.univ_nonempty.ne_empty.symm
  have hsubset : ({∅, Finset.univ} : Finset (Finset (CliqueVertex k))) ⊆ Finset.univ := by
    intro x _; exact Finset.mem_univ _
  -- For T = univ: op m d univ = pure univ, so op m d univ X = 1[X=univ]
  have hpure_univ : ∀ X, op m d Finset.univ X = if X = Finset.univ then 1 else 0 := by
    intro X
    show VoterModel.opinionProcess₂ (staticCliqueGraph k) m d Finset.univ X =
      if X = Finset.univ then 1 else 0
    rw [opinionProcess₂_univ_eq_pure (staticCliqueGraph k) m d, PMF.pure_apply]
    split_ifs with hX <;> simp
  have hpure_empty : ∀ X, op m d ∅ X = if X = ∅ then 1 else 0 := by
    intro X
    show VoterModel.opinionProcess₂ (staticCliqueGraph k) m d ∅ X =
      if X = ∅ then 1 else 0
    rw [opinionProcess₂_empty_eq_pure (staticCliqueGraph k) m d, PMF.pure_apply]
    split_ifs with hX <;> simp
  -- Now compute the lower bound
  have hsum_univ : ∑ T, op 0 m T₀ T * op m d T Finset.univ ≥
      op 0 m T₀ Finset.univ := by
    calc op 0 m T₀ Finset.univ
        = op 0 m T₀ Finset.univ * 1 := (mul_one _).symm
      _ = op 0 m T₀ Finset.univ * op m d Finset.univ Finset.univ := by
            rw [hpure_univ]; simp
      _ = ∑ T ∈ ({Finset.univ} : Finset (Finset (CliqueVertex k))),
            op 0 m T₀ T * op m d T Finset.univ := by
            rw [Finset.sum_singleton]
      _ ≤ ∑ T, op 0 m T₀ T * op m d T Finset.univ :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
  have hsum_empty : ∑ T, op 0 m T₀ T * op m d T ∅ ≥
      op 0 m T₀ ∅ := by
    calc op 0 m T₀ ∅
        = op 0 m T₀ ∅ * 1 := (mul_one _).symm
      _ = op 0 m T₀ ∅ * op m d ∅ ∅ := by
            rw [hpure_empty]; simp
      _ = ∑ T ∈ ({∅} : Finset (Finset (CliqueVertex k))),
            op 0 m T₀ T * op m d T ∅ := by
            rw [Finset.sum_singleton]
      _ ≤ ∑ T, op 0 m T₀ T * op m d T ∅ :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
  -- Combine
  show op 0 m T₀ Finset.univ + op 0 m T₀ ∅ ≤
       op 0 (m + d) T₀ Finset.univ + op 0 (m + d) T₀ ∅
  rw [hCK Finset.univ, hCK ∅]
  exact add_le_add hsum_univ hsum_empty

/-! ### Per-interval lower bound -/

/-- For any initial state `S` and anchor `a` with `a.val % 2 = j % 2`, the probability
    that the K_{2k} clique `block p a ∪ block p (a+1)` reaches consensus within the
    full interval `[j·T, (j+1)·T]` is at least `1 − (1/2)^α`. -/
theorem perInterval_prob_lower (p : Params) (a : Fin p.z) (j : ℕ)
    (ha : a.val % 2 = j % 2)
    (Γ : ℕ) (α : ℕ) (hα : 1 ≤ α) (hΓαT : Γ * α * p.k ≤ p.T)
    (hstep : ∀ (t : ℕ) (T : Finset (CliqueVertex p.k)),
        (1 / 2 : ENNReal) ≤
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T Finset.univ +
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T ∅)
    (S : Finset (VertexSet p)) :
    ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ α) ≤
      ∑ S' ∈ Finset.univ.filter (fun S' : Finset (VertexSet p) =>
          block p a ∪ block p (a + 1) ⊆ S' ∨
          Disjoint (block p a ∪ block p (a + 1)) S'),
        VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S' := by
  -- Step 1: convert filter sum to PMF.map sum
  rw [sum_consensus_eq_pmf_map_sum p a (VoterModel.opinionProcess₂ (lowerBoundGraph p)
        (j * p.T) p.T S)]
  -- Step 2: rewrite PMF map at p.T via clique marginal (need n = p.T ≤ p.T)
  rw [opinionProcess₂_clique_marginal p a j p.T (le_refl _) ha S]
  -- Step 3: bound p.T by α * Γ * p.k via mono (consensus prob increases over time)
  have hk_pos : 1 ≤ p.k := p.hk_pos
  have hαΓk_le : α * Γ * p.k ≤ p.T := by rw [show α * Γ = Γ * α from Nat.mul_comm _ _]; exact hΓαT
  have hmono := opinionProcess₂_consensus_sum_mono p.k (α * Γ * p.k) p.T hαΓk_le
    (cliqueRestrict p a S)
  -- Step 4: apply geometric bound at α * Γ * p.k
  have hgeo := geometric_boundary_bound_pmf_static p.k Γ hstep α hα
    (cliqueRestrict p a S)
  -- Combine
  exact hgeo.trans hmono

end TemporalGraph.VoterProcess.LowerBound

end

/-! ### LowerBound.ArcDecomposition -/

section

/-! ## Arc decomposition via seam-clique anchors

Characterizes `IsContiguousArc` via per-clique consensus and boundary anchors.

For an arc `S = block b ∪ … ∪ block (b+m-1)`, the *seam cliques* are pairs
`block a ∪ block (a+1)`. Interior seam cliques of `S` start in consensus (all-in or all-out),
while the two *boundary anchors* `aL = b-1` and `aR = b+m-1` are the only seam cliques
that can be in mixed state.

## Main results
- `arc_anchors_card_le_two` — at most 2 seam cliques per arc can be mixed.
- `arcExtensionConsensus` — the two consensus values that preserve the arc at each boundary.
- `arc_consensus_classify` — if an arc transitions, the result is still an arc or shrinks.
-/



namespace TemporalGraph.VoterProcess.LowerBound

open MeasureTheory Finset
open scoped BigOperators

/-- The seam clique anchors of arc `S`: the (at most 2) block indices `a` such that
`block a ∪ block (a+1)` is NOT in consensus w.r.t. `S` (i.e., neither `⊆ S` nor `Disjoint S`).
For an arc `S = ⋃_{i<m} block(b+i)`, only `a = b-1` (left boundary) and `a = b+m-1`
(right boundary) are mixed. -/
def seamMixedAnchors (p : Params) (S : Finset (VertexSet p)) : Finset (Fin p.z) :=
  Finset.univ.filter fun a =>
    ¬ ((block p a ∪ block p ⟨(a.val + 1) % p.z, Nat.mod_lt _ p.hz_pos⟩) ⊆ S ∨
       Disjoint (block p a ∪ block p ⟨(a.val + 1) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Finset _) S)

/-- Auxiliary: for an arc `S`, every block is either fully in `S` or disjoint from `S`. -/
private theorem arc_block_dichotomy (p : Params) (S : Finset (VertexSet p))
    (h : IsContiguousArc p S) (c : Fin p.z) :
    block p c ⊆ S ∨ Disjoint (block p c) S := by
  obtain ⟨b, m, _hm, hS⟩ := h
  by_cases hex : ∃ i ∈ Finset.range m,
      c = (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z)
  · left
    obtain ⟨i, hi, hci⟩ := hex
    intro v hv
    rw [mem_block] at hv
    rw [hS]
    refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
    rw [mem_block, hv, hci]
  · right
    refine Finset.disjoint_left.mpr ?_
    intro v hvb hvS
    apply hex
    rw [hS] at hvS
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvS
    refine ⟨i, hi, ?_⟩
    rw [mem_block] at hvb hvi
    rw [← hvb, hvi]

/-- Auxiliary: blocks are nonempty (since `p.k > 0`). -/
private theorem block_nonempty (p : Params) (c : Fin p.z) : (block p c).Nonempty :=
  ⟨(c, ⟨0, p.hk_pos⟩), (mem_block p c _).mpr rfl⟩

/-- Auxiliary: for an arc, `block c ⊆ S` and `Disjoint (block c) S` are mutually exclusive. -/
private theorem arc_block_subset_iff_not_disjoint (p : Params) (S : Finset (VertexSet p))
    (h : IsContiguousArc p S) (c : Fin p.z) :
    block p c ⊆ S ↔ ¬ Disjoint (block p c) S := by
  constructor
  · intro hsub hdisj
    obtain ⟨v, hv⟩ := block_nonempty p c
    exact (Finset.disjoint_left.mp hdisj) hv (hsub hv)
  · intro hndisj
    rcases arc_block_dichotomy p S h c with hsub | hdisj
    · exact hsub
    · exact (hndisj hdisj).elim

/-- For a contiguous arc, at most 2 seam cliques are mixed: the two boundary anchors. -/
theorem arc_anchors_card_le_two (p : Params) (S : Finset (VertexSet p))
    (h : IsContiguousArc p S) :
    (seamMixedAnchors p S).card ≤ 2 := by
  -- An arc is a union of consecutive blocks. Interior seam cliques have both blocks inside
  -- (→ ⊆ S) or both outside (→ Disjoint). Only the left and right boundary cliques
  -- straddle the arc boundary, contributing one mixed anchor each.
  -- Strategy: define inArc(c) := block c ⊆ S, then a seam at anchor a is mixed iff
  -- inArc(a) ≠ inArc(a+1). Show seamMixedAnchors ⊆ {aL, aR} for explicit aL, aR.
  obtain ⟨b, m, hm_le, hS⟩ := h
  -- Define inArc: a block index is "in the arc" iff its block ⊆ S.
  let inArc : Fin p.z → Prop := fun c => block p c ⊆ S
  -- Equivalent characterization for arcs:
  have hinArc_iff : ∀ c : Fin p.z, inArc c ↔
      ∃ i ∈ Finset.range m, c = (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) := by
    intro c
    constructor
    · intro hsub
      obtain ⟨v, hv⟩ := block_nonempty p c
      have hvS : v ∈ S := hsub hv
      rw [hS] at hvS
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvS
      rw [mem_block] at hv hvi
      exact ⟨i, hi, hv ▸ hvi⟩
    · rintro ⟨i, hi, hci⟩
      intro v hv
      rw [mem_block] at hv
      rw [hS]
      refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
      rw [mem_block, hv, hci]
  -- The successor in Fin p.z.
  let succ : Fin p.z → Fin p.z := fun a => ⟨(a.val + 1) % p.z, Nat.mod_lt _ p.hz_pos⟩
  -- A seam at anchor a is mixed iff inArc a ≠ inArc (succ a).
  have hmixed_iff : ∀ a : Fin p.z, a ∈ seamMixedAnchors p S ↔ (inArc a ↔ ¬ inArc (succ a)) := by
    intro a
    classical
    have hdich_a := arc_block_dichotomy p S ⟨b, m, hm_le, hS⟩ a
    have hdich_s := arc_block_dichotomy p S ⟨b, m, hm_le, hS⟩ (succ a)
    have hexcl_a := arc_block_subset_iff_not_disjoint p S ⟨b, m, hm_le, hS⟩ a
    have hexcl_s := arc_block_subset_iff_not_disjoint p S ⟨b, m, hm_le, hS⟩ (succ a)
    simp only [seamMixedAnchors, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hnconsensus
      -- hnconsensus: ¬ (block a ∪ block (succ a) ⊆ S ∨ Disjoint (block a ∪ block (succ a)) S)
      push Not at hnconsensus
      obtain ⟨hnsub, hndisj⟩ := hnconsensus
      -- Mixed: not both subset and not fully disjoint
      have hnboth_sub : ¬ (inArc a ∧ inArc (succ a)) := by
        intro ⟨ha, hs⟩; exact hnsub (Finset.union_subset ha hs)
      have hnboth_disj : ¬ (Disjoint (block p a) S ∧ Disjoint (block p (succ a)) S) := by
        intro ⟨ha, hs⟩
        exact hndisj (Finset.disjoint_union_left.mpr ⟨ha, hs⟩)
      -- inArc a XOR inArc (succ a)
      rcases hdich_a with hain | hadisj
      · rcases hdich_s with hsin | hsdisj
        · exact (hnboth_sub ⟨hain, hsin⟩).elim
        · -- inArc a holds, ¬ inArc (succ a) by disjointness
          have hns : ¬ inArc (succ a) := fun hin => (hexcl_s.mp hin) hsdisj
          exact ⟨fun _ => hns, fun _ => hain⟩
      · rcases hdich_s with hsin | hsdisj
        · -- ¬ inArc a (by disjoint), inArc (succ a) — both directions vacuous
          have hna : ¬ inArc a := fun hin => (hexcl_a.mp hin) hadisj
          exact ⟨fun ha => absurd ha hna, fun hns => absurd hsin hns⟩
        · exact (hnboth_disj ⟨hadisj, hsdisj⟩).elim
    · intro hxor
      -- Goal: ¬ (subset ∨ Disjoint)
      push Not
      refine ⟨?_, ?_⟩
      · intro hsub
        have ha : inArc a := fun v hv => hsub (Finset.mem_union_left _ hv)
        have hs : inArc (succ a) := fun v hv => hsub (Finset.mem_union_right _ hv)
        exact (hxor.mp ha) hs
      · intro hdisj
        rcases hdich_a with hain | hadisj
        · rcases hdich_s with hsin | hsdisj
          · exact (hxor.mp hain) hsin
          · obtain ⟨v, hv⟩ := block_nonempty p a
            have hvU : v ∈ block p a ∪ block p (succ a) := Finset.mem_union_left _ hv
            exact (Finset.disjoint_left.mp hdisj) hvU (hain hv)
        · rcases hdich_s with hsin | hsdisj
          · obtain ⟨v, hv⟩ := block_nonempty p (succ a)
            have hvU : v ∈ block p a ∪ block p (succ a) := Finset.mem_union_right _ hv
            exact (Finset.disjoint_left.mp hdisj) hvU (hsin hv)
          · -- both blocks disjoint from S, so neither is in arc
            have hna : ¬ inArc a := fun hin => (hexcl_a.mp hin) hadisj
            have hns : ¬ inArc (succ a) := fun hin => (hexcl_s.mp hin) hsdisj
            -- xor says inArc a ↔ ¬ inArc (succ a). Given ¬ inArc (succ a), get inArc a, contradicting hna.
            exact hna (hxor.mpr hns)
  -- The set of indices in the arc: image of range m under (b + ·) mod z.
  let arcIdx : Finset (Fin p.z) := (Finset.range m).image
    (fun i => (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z))
  -- inArc c ↔ c ∈ arcIdx
  have hinArc_iff' : ∀ c : Fin p.z, inArc c ↔ c ∈ arcIdx := by
    intro c
    rw [hinArc_iff c]
    simp only [arcIdx, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨i, hi, hci⟩ => ⟨i, hi, hci.symm⟩, fun ⟨i, hi, hci⟩ => ⟨i, hi, hci.symm⟩⟩
  -- Now bound. Cases on m = 0, m = p.z, or 0 < m < p.z.
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · -- m = 0: arc is empty, no mixed anchors.
    have : seamMixedAnchors p S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a hamem
      rw [hmixed_iff a] at hamem
      have hna : ¬ inArc a := by
        rw [hinArc_iff a]; rintro ⟨i, hi, _⟩
        rw [hm0, Finset.range_zero] at hi; exact (Finset.notMem_empty _) hi
      have hns : ¬ inArc (succ a) := by
        rw [hinArc_iff (succ a)]; rintro ⟨i, hi, _⟩
        rw [hm0, Finset.range_zero] at hi; exact (Finset.notMem_empty _) hi
      exact hna (hamem.mpr hns)
    rw [this]; simp
  · -- m ≥ 1.
    by_cases hm_full : m = p.z
    · -- m = p.z: arcIdx = univ, every block is in arc, no mixed anchors.
      have harc_univ : arcIdx = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro c
        -- c.val < p.z, find i = (c.val - b.val + p.z) % p.z < m = p.z
        let i : ℕ := (c.val + p.z - b.val) % p.z
        have hi_lt : i < p.z := Nat.mod_lt _ p.hz_pos
        have hi_lt_m : i < m := hm_full ▸ hi_lt
        refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_lt_m, ?_⟩
        apply Fin.ext
        show (b.val + i) % p.z = c.val
        have h1 : (b.val + (c.val + p.z - b.val) % p.z) % p.z = c.val := by
          have hbz : b.val < p.z := b.isLt
          have hcz : c.val < p.z := c.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : b.val + (c.val + p.z - b.val) = c.val + p.z := by omega
          rw [this, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hcz
        exact h1
      have : seamMixedAnchors p S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a hamem
        rw [hmixed_iff a] at hamem
        have ha : inArc a := (hinArc_iff' a).mpr (harc_univ ▸ Finset.mem_univ _)
        have hs : inArc (succ a) := (hinArc_iff' (succ a)).mpr (harc_univ ▸ Finset.mem_univ _)
        exact (hamem.mp ha) hs
      rw [this]; simp
    · -- 0 < m < p.z: define explicit aL and aR boundaries.
      have hm_lt : m < p.z := lt_of_le_of_ne hm_le hm_full
      -- aL: predecessor of b, the "left boundary" anchor.
      let aL : Fin p.z := ⟨(b.val + p.z - 1) % p.z, Nat.mod_lt _ p.hz_pos⟩
      -- aR: b + m - 1, the "right boundary" anchor.
      let aR : Fin p.z := ⟨(b.val + m - 1) % p.z, Nat.mod_lt _ p.hz_pos⟩
      -- Show seamMixedAnchors p S ⊆ {aL, aR}.
      have hsub : seamMixedAnchors p S ⊆ {aL, aR} := by
        intro a ha
        rw [hmixed_iff a] at ha
        rw [hinArc_iff' a, hinArc_iff' (succ a)] at ha
        -- ha : a ∈ arcIdx ↔ ¬ (succ a ∈ arcIdx)
        -- I.e., exactly one of a, succ a is in arcIdx.
        -- Case 1: a ∈ arcIdx, succ a ∉ arcIdx → a = aR.
        -- Case 2: a ∉ arcIdx, succ a ∈ arcIdx → a = aL.
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases ha_in : a ∈ arcIdx
        · right
          have hs_out : succ a ∉ arcIdx := ha.mp ha_in
          -- a ∈ arcIdx: a = b + i for some i < m. succ a = b + i + 1.
          -- succ a ∉ arcIdx: i + 1 ≥ m. So i = m - 1 and a = b + m - 1 = aR.
          obtain ⟨i, hi, ha_eq⟩ := Finset.mem_image.mp ha_in
          rw [Finset.mem_range] at hi
          have hi_eq_pred : i = m - 1 := by
            by_contra hne
            have hi_lt_pred : i < m - 1 := Nat.lt_of_le_of_ne (Nat.le_pred_of_lt hi) hne
            have hi1_lt : i + 1 < m := by omega
            apply hs_out
            refine Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr hi1_lt, ?_⟩
            apply Fin.ext
            show (b.val + (i + 1)) % p.z = (a.val + 1) % p.z
            rw [← ha_eq]
            show (b.val + (i + 1)) % p.z = ((b.val + i) % p.z + 1) % p.z
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            ring_nf
          -- so a.val = (b.val + (m - 1)) % p.z
          show a = aR
          apply Fin.ext
          rw [← ha_eq]
          show (b.val + i) % p.z = (b.val + m - 1) % p.z
          rw [hi_eq_pred]
          congr 1
          omega
        · left
          have hs_in : succ a ∈ arcIdx := by
            by_contra hs_out
            have ha_in' : a ∈ arcIdx := ha.mpr hs_out
            exact ha_in ha_in'
          -- succ a ∈ arcIdx: succ a = b + i for some i < m.
          -- a ∉ arcIdx: a = succ a - 1 = b + i - 1, which is not in arcIdx.
          -- So i = 0, succ a = b, a = b - 1 = aL.
          obtain ⟨i, hi, hs_eq⟩ := Finset.mem_image.mp hs_in
          rw [Finset.mem_range] at hi
          have hi_eq_zero : i = 0 := by
            by_contra hne
            have hi_pos : 0 < i := Nat.pos_of_ne_zero hne
            apply ha_in
            refine Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
            apply Fin.ext
            -- a.val = (succ a).val - 1 ... but in modular arithmetic.
            -- We have (succ a).val = (a.val + 1) % p.z.
            -- And (succ a).val = (b.val + i) % p.z.
            -- We want a.val = (b.val + (i - 1)) % p.z.
            have h_sa_val : (succ a).val = (b.val + i) % p.z := by
              rw [Fin.ext_iff] at hs_eq; exact hs_eq.symm
            -- (a.val + 1) % p.z = (b.val + i) % p.z
            have h_aval_succ : (a.val + 1) % p.z = (b.val + i) % p.z := h_sa_val
            -- We want (b.val + (i - 1)) % p.z = a.val.
            show (b.val + (i - 1)) % p.z = a.val
            -- Approach: use the relation (a.val + 1) % p.z = (b.val + i) % p.z
            -- Subtracting 1: a.val = (b.val + i - 1) % p.z = (b.val + (i-1)) % p.z.
            have ha_lt : a.val < p.z := a.isLt
            have hbz : b.val < p.z := b.isLt
            have hiz : i < p.z := lt_of_lt_of_le hi hm_le
            -- (a.val + 1) is either < p.z or = p.z.
            by_cases h_aval_p : a.val + 1 < p.z
            · rw [Nat.mod_eq_of_lt h_aval_p] at h_aval_succ
              -- h_aval_succ : a.val + 1 = (b.val + i) % p.z
              -- We use: b.val + i = (b.val + i) % p.z + p.z * ((b.val + i) / p.z).
              have hbi_eq : b.val + i = (b.val + i) % p.z + p.z * ((b.val + i) / p.z) := by
                have := Nat.div_add_mod (b.val + i) p.z; omega
              rw [← h_aval_succ] at hbi_eq
              set q := (b.val + i) / p.z
              -- b.val + (i-1) = a.val + p.z * q (using i ≥ 1).
              have hbi_pred : b.val + (i - 1) = a.val + p.z * q := by omega
              rw [hbi_pred, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt]
            · -- a.val + 1 = p.z, so (a.val + 1) % p.z = 0 = (b.val + i) % p.z.
              have h_aval_eq : a.val + 1 = p.z := by omega
              have h_zero : (a.val + 1) % p.z = 0 := by rw [h_aval_eq, Nat.mod_self]
              rw [h_zero] at h_aval_succ
              have ha_eq : a.val = p.z - 1 := by omega
              -- b.val + i = p.z * q (since (b.val+i) % p.z = 0).
              have hbi_eq : b.val + i = (b.val + i) % p.z + p.z * ((b.val + i) / p.z) := by
                have := Nat.div_add_mod (b.val + i) p.z; omega
              rw [← h_aval_succ, Nat.zero_add] at hbi_eq
              set q := (b.val + i) / p.z
              have hq_pos : 0 < q := by
                have hbi_pos : 0 < b.val + i := by omega
                rw [hbi_eq] at hbi_pos
                rcases Nat.eq_zero_or_pos q with hz | hz
                · simp [hz] at hbi_pos
                · exact hz
              -- b.val + (i-1) = p.z * q - 1 = a.val + p.z * (q-1) (using a.val = p.z - 1).
              have hbi_pred : b.val + (i - 1) = a.val + p.z * (q - 1) := by
                have hq_eq : p.z * q = p.z * (q - 1) + p.z := by
                  have := hq_pos; have hz := p.hz_pos
                  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq_pos)
                    with ⟨q', hq'⟩
                  rw [hq']; simp [Nat.mul_succ]
                omega
              rw [hbi_pred, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt]
          show a = aL
          apply Fin.ext
          show a.val = (b.val + p.z - 1) % p.z
          -- We know succ a ∈ arcIdx with i = 0, so (succ a).val = b.val.
          -- And (succ a).val = (a.val + 1) % p.z, so (a.val + 1) % p.z = b.val.
          have h_sa_eq_b : (succ a).val = b.val := by
            rw [Fin.ext_iff] at hs_eq
            rw [hs_eq.symm]
            show (b.val + i) % p.z = b.val
            rw [hi_eq_zero, Nat.add_zero, Nat.mod_eq_of_lt b.isLt]
          have h_aval_succ : (a.val + 1) % p.z = b.val := h_sa_eq_b
          have ha_lt : a.val < p.z := a.isLt
          have hbz : b.val < p.z := b.isLt
          by_cases hb_pos : 0 < b.val
          · -- a.val + 1 = b.val < p.z, so a.val = b.val - 1.
            have : a.val + 1 = b.val := by
              by_cases h_p : a.val + 1 < p.z
              · rw [Nat.mod_eq_of_lt h_p] at h_aval_succ; exact h_aval_succ
              · -- a.val + 1 = p.z, so mod = 0 = b.val? But b.val > 0. Contradiction.
                have : a.val + 1 = p.z := by omega
                rw [this, Nat.mod_self] at h_aval_succ; omega
            have : a.val = b.val - 1 := by omega
            rw [this]
            -- Goal: b.val - 1 = (b.val + p.z - 1) % p.z
            have : b.val + p.z - 1 = p.z + (b.val - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt]
            omega
          · -- b.val = 0, so (a.val + 1) % p.z = 0, so a.val + 1 = p.z (or a.val + 1 = 0 impossible).
            have hb0 : b.val = 0 := Nat.eq_zero_of_not_pos hb_pos
            have h0 : (a.val + 1) % p.z = 0 := hb0 ▸ h_aval_succ
            have h_aval : a.val + 1 = p.z := by
              have h1 := a.isLt
              -- a.val + 1 ≤ p.z, and (a.val + 1) % p.z = 0
              by_cases h_eq : a.val + 1 = p.z
              · exact h_eq
              · have h_lt : a.val + 1 < p.z := by omega
                rw [Nat.mod_eq_of_lt h_lt] at h0
                omega
            -- aL.val = (0 + p.z - 1) % p.z = (p.z - 1) % p.z = p.z - 1.
            show a.val = (b.val + p.z - 1) % p.z
            rw [hb0, Nat.zero_add, Nat.mod_eq_of_lt (by have := p.hz_pos; omega : p.z - 1 < p.z)]
            omega
      calc (seamMixedAnchors p S).card
          ≤ ({aL, aR} : Finset (Fin p.z)).card := Finset.card_le_card hsub
        _ ≤ 2 := by
            apply le_trans (Finset.card_insert_le _ _)
            simp

end TemporalGraph.VoterProcess.LowerBound

end

/-! ### LowerBound.Absorption.Defs -/

section

/-! ## Main results

Field-free absorption-time event inclusions, initial half-cut state
`halfCutLow`, block-count / boundary-delta definitions, and their
basic arithmetic/contiguous-arc lemmas. -/


open MeasureTheory ProbabilityTheory
open scoped BigOperators


namespace TemporalGraph.VoterProcess.LowerBound

-- NeZero instance for staticCliqueGraph p.k in hstep signatures

/-! ### Absorption-time event inclusions (field-free, law-only)

These local set inclusions connect the honest ℕ∞ ceiling/floor survival events
directly via `absorptionTime`, using only ℕ∞/ℕ/ℝ threshold monotonicity. They
replace the former `T_abs`-cast bridge lemmas: a real-threshold inequality
between the two budgets yields the ℕ∞ inclusion of the survival events. -/

/-- The initial state `s₀`: all vertices in the first `z/2` blocks.
In the paper's notation, `s₀ = V₁ ∪ … ∪ V_{z/2}` (1-indexed). -/
def halfCutLow (p : Params) : Finset (VertexSet p) :=
  Finset.univ.filter fun v => v.1.val < p.z / 2

/-- The block-count process: `W j ω = #{i | block i ⊆ A(j·T, ω)}`.

Starting from `halfCutLow`, `W 0 = z/2`. Under the coupling argument, `W` behaves
as an unbiased ±1 random walk: in each interval I_j the active K_{2k} absorbs (by
`berenbrink_step_bound_pmf` + `geometric_boundary_bound_pmf_static`), flipping exactly one block's opinion with equal
probability. The voter model has absorbed iff `W` hits `{0, z}`. -/
def blockCount (p : Params) {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω) (j : ℕ) (ω : Ω) : ℕ :=
  (Finset.univ.filter fun i : Fin p.z => block p i ⊆ vm.opinionZeroSet (j * p.T) ω).card

/-- `W 0 = z/2` under the `halfCutLow` initial condition.

Block `i` is entirely in opinion 0 iff `i.val < z/2`, so the count equals
`#{i : Fin p.z | i.val < p.z / 2} = p.z / 2`. -/
theorem blockCount_initial (p : Params) {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω)
    {ω : Ω} (hA₀ : vm.opinionZeroSet 0 ω = halfCutLow p) :
    blockCount p vm 0 ω = p.z / 2 := by
  show (Finset.univ.filter fun i : Fin p.z => block p i ⊆ vm.opinionZeroSet (0 * p.T) ω).card = p.z / 2
  rw [Nat.zero_mul, hA₀]
  -- Goal: #{i : Fin p.z | block p i ⊆ halfCutLow p} = p.z / 2.
  -- block p i ⊆ halfCutLow p ↔ i.val < p.z / 2 (since block i = column i).
  have hblock_iff : ∀ i : Fin p.z,
      block p i ⊆ halfCutLow p ↔ i.val < p.z / 2 := by
    intro i
    constructor
    · intro hsub
      have hmem : (i, ⟨0, p.hk_pos⟩) ∈ block p i := by
        simp [block, Finset.mem_image]
      exact (Finset.mem_filter.mp (hsub hmem)).2
    · intro hi v hv
      simp only [halfCutLow, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_block p i v).mp hv ▸ hi
  simp_rw [hblock_iff]
  rw [Fin.card_filter_val_lt, min_eq_right (Nat.div_le_self p.z 2)]

/-- Active-parity anchors with mixed seam in `S`.

`activeMixed p j S` is the set of anchors `a : Fin p.z` whose parity matches `j`
(i.e. `a.val % 2 = j % 2`) and whose seam `block a ∪ block (a+1)` is *mixed* in `S`,
meaning neither fully contained in `S` nor disjoint from `S`. These are exactly the
boundary anchors that contribute to the per-interval boundary increment `W̃`. -/
def activeMixed (p : Params) (j : ℕ) (S : Finset (VertexSet p)) :
    Finset (Fin p.z) :=
  Finset.univ.filter (fun a : Fin p.z => a.val % 2 = j % 2 ∧
    ¬ (block p a ∪ block p (a + 1) ⊆ S ∨ Disjoint (block p a ∪ block p (a + 1)) S))

/-- Per-interval boundary increment `Δ_j(S, S')`.

For a contiguous arc `S` and any `S'`, this is the signed count of active mixed-seam
anchors whose clique restriction in `S'` is either `univ` (contributes `+1`) or empty
(contributes `−1`). Outside the contiguous-arc regime the increment is set to `0`. -/
noncomputable def boundaryDelta (p : Params) (j : ℕ)
    (S S' : Finset (VertexSet p)) : ℝ :=
  @ite ℝ (IsContiguousArc p S) (Classical.dec _)
    (∑ a ∈ activeMixed p j S,
      ((if cliqueRestrict p a S' = Finset.univ then (1 : ℝ) else 0) -
        (if cliqueRestrict p a S' = ∅ then (1 : ℝ) else 0)))
    0

/-- Accumulated boundary-increment process `W̃_j`.

Starts at `p.z / 2` and accumulates `boundaryDelta p j` between consecutive boundary
times. Adapted to `boundaryFiltration p vm` (proved downstream). -/
noncomputable def boundaryDeltaProcess (p : Params) {Ω : Type}
    [MeasurableSpace Ω] (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω) :
    ℕ → Ω → ℝ
  | 0, _ => ((p.z / 2 : ℕ) : ℝ)
  | (j + 1), ω => boundaryDeltaProcess p vm j ω +
      boundaryDelta p j (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω)

/-- For the lower-bound graph, the minority set is empty iff the state is `∅`
or `Finset.univ` (consensus). This is a structural fact about regular graphs:
since all vertices have the same positive degree, `vol(S) = (2k-1)·#S`. -/
theorem minoritySet_lowerBoundGraph_eq_empty_iff (p : Params) (t : ℕ)
    (S : Finset (VertexSet p)) :
    VoterModel.minoritySet (lowerBoundGraph p) t S = ∅ ↔
      S = ∅ ∨ S = Finset.univ := by
  -- volume(U) = (2k-1) · #U in the (2k-1)-regular lower-bound graph
  have hdeg : ∀ v : VertexSet p,
      ((lowerBoundGraph p).snapshot t).degree v = 2 * p.k - 1 := by
    intro v
    have h := lowerBoundGraph_degree p t v
    -- TemporalGraph.degree unfolds to SimpleGraph.degree on graph t
    show ((lowerBoundGraph p).snapshot t).degree v = 2 * p.k - 1
    exact h
  have hvol_eq : ∀ (U : Finset (VertexSet p)),
      TemporalGraph.volume (lowerBoundGraph p) t U = (2 * p.k - 1) * U.card := by
    intro U
    simp only [TemporalGraph.volume, SimpleGraph.volume]
    rw [Finset.sum_congr rfl (fun v _ => hdeg v)]
    rw [Finset.sum_const, smul_eq_mul]
    ring
  have h2k_pos : 0 < 2 * p.k - 1 := by
    have hk : 1 ≤ p.k := p.hk_pos
    omega
  unfold VoterModel.minoritySet
  rw [hvol_eq S, hvol_eq (Finset.univ \ S)]
  constructor
  · intro h
    split_ifs at h with hcase
    · left; exact h
    · right
      exact le_antisymm (Finset.subset_univ _)
        (Finset.sdiff_eq_empty_iff_subset.mp h)
  · rintro (hS | hS)
    · subst hS
      simp
    · subst hS
      -- After subst: goal is the if-then-else with S = univ.
      have hsdiff : (Finset.univ : Finset (VertexSet p)) \ Finset.univ = ∅ :=
        Finset.sdiff_self _
      have hcard_univ_pos : 0 < (Finset.univ : Finset (VertexSet p)).card := by
        rw [Finset.card_univ]
        exact Fintype.card_pos
      have hne : ¬ (2 * p.k - 1) * (Finset.univ : Finset (VertexSet p)).card ≤
          (2 * p.k - 1) * (Finset.univ \ Finset.univ : Finset (VertexSet p)).card := by
        rw [hsdiff]
        simp only [Finset.card_empty, Nat.mul_zero, not_le]
        exact Nat.mul_pos h2k_pos hcard_univ_pos
      rw [if_neg hne, hsdiff]

/-- Helper (c) – voter absorption time dominates `T · (block-count hitting time)`.

If the voter model has absorbed strictly before interval boundary `j` (i.e.
`absorptionTime ω < ⌈T·j⌉₊ = T·j`), then by a.e. permanence the minority set is
empty at `j·T`, hence `blockCount p vm j ω = 0 ∨ blockCount p vm j ω = p.z`.
Stated a.e. (over `vm.μ`) since permanence is a.e. -/
theorem absorptionTime_lt_implies_blockCount_boundary (p : Params)
    {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω) (j : ℕ) :
    {ω | vm.absorptionTime ω < (⌈(p.T : ℝ) * j⌉₊ : ℕ∞)} ≤ᵐ[(vm.μ : Measure Ω)]
      {ω | ∃ i ≤ j, blockCount p vm i ω = 0 ∨ blockCount p vm i ω = p.z} := by
  have hfix := lowerBoundGraph_fixedDegrees p
  filter_upwards
    [TemporalGraph.VoterModelAbstract.ae_minoritySet_empty_of_absorptionTime_le
      (G := (lowerBoundGraph p).withFixed hfix) vm]
    with ω hperm hω
  -- After `filter_upwards`, membership is in applied form; read off the predicate.
  replace hω : vm.absorptionTime ω < (⌈(p.T : ℝ) * (j : ℝ)⌉₊ : ℕ∞) := hω
  -- `⌈(p.T:ℝ)*j⌉₊ = p.T * j` since `(p.T:ℝ)*j = ((p.T*j : ℕ):ℝ)`.
  have hceil : (⌈(p.T : ℝ) * (j : ℝ)⌉₊ : ℕ) = p.T * j := by
    rw [show (p.T : ℝ) * (j : ℝ) = ((p.T * j : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
  rw [hceil] at hω
  -- `absorptionTime ω ≤ (j*p.T : ℕ∞)`, then a.e. permanence gives emptiness at `j*T`.
  have hle : vm.absorptionTime ω ≤ ((j * p.T : ℕ) : ℕ∞) := by
    have hlt' : vm.absorptionTime ω ≤ ((p.T * j : ℕ) : ℕ∞) := le_of_lt hω
    rwa [Nat.mul_comm p.T j] at hlt'
  have hperm' := hperm (j * p.T) hle
  -- hperm' : minoritySet G (j*T) (vm.opinionZeroSet (j*T) ω) = ∅
  rcases (minoritySet_lowerBoundGraph_eq_empty_iff p (j * p.T) (vm.opinionZeroSet (j * p.T) ω)).mp hperm'
    with hA_empty | hA_univ
  · -- A = ∅ ⟹ blockCount = 0
    refine ⟨j, le_refl _, Or.inl ?_⟩
    show (Finset.univ.filter fun i : Fin p.z => block p i ⊆ vm.opinionZeroSet (j * p.T) ω).card = 0
    rw [hA_empty]
    -- block p i ⊆ ∅ iff block p i = ∅, which is false (block has card k ≥ 1)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hsub
    have hsub_eq : block p i = ∅ := Finset.subset_empty.mp hsub
    have : (block p i).card = 0 := by rw [hsub_eq]; rfl
    rw [card_block] at this
    exact absurd this (Nat.pos_iff_ne_zero.mp p.hk_pos)
  · -- A = univ ⟹ blockCount = p.z
    refine ⟨j, le_refl _, Or.inr ?_⟩
    show (Finset.univ.filter fun i : Fin p.z => block p i ⊆ vm.opinionZeroSet (j * p.T) ω).card = p.z
    rw [hA_univ]
    -- every block ⊆ univ
    have hall : (Finset.univ.filter fun i : Fin p.z => block p i ⊆ Finset.univ) =
        Finset.univ := by
      apply Finset.filter_eq_self.mpr
      intro i _
      exact Finset.subset_univ _
    rw [hall, Finset.card_univ, Fintype.card_fin]

/-- The threshold `α := alphaOf p` chosen so that `1 - 2⁻ᵅ ≥ 1 - 1/p.z³`.

Conceptually `α = ⌈3 log₂ p.z⌉` (the paper's Claim 2 choice). We package its
existence (along with the two properties we need) into a single existential to
keep the arithmetic side quest contained. -/
theorem exists_alpha_witness (Γ : ℕ) (p : Params)
    (hz20 : 20 ≤ p.z)
    (hTbound : (10 : ℝ) * Γ * p.k * Real.log p.z ≤ (p.T : ℝ)) :
    ∃ α : ℕ, 1 ≤ α ∧ ((1 : ℝ) / 2) ^ α ≤ 1 / (p.z : ℝ) ^ 3 ∧
      Γ * α * p.k ≤ p.T := by
  -- Take `α := ⌈3 * logb 2 z⌉`. We verify the three required properties.
  -- Useful real-analytic facts about `z`.
  have hz_pos : (0 : ℝ) < (p.z : ℝ) := by exact_mod_cast p.hz_pos
  have hz_ge20R : (20 : ℝ) ≤ (p.z : ℝ) := by exact_mod_cast hz20
  have h_logz_pos : 0 < Real.log p.z := by
    apply Real.log_pos
    have : (1 : ℝ) < 20 := by norm_num
    linarith
  have h_log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  -- `log z ≥ 2 log 2` from `z ≥ 20 ≥ 4`.
  have h_logz_ge : 2 * Real.log 2 ≤ Real.log p.z := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    have h4lez : Real.log 4 ≤ Real.log p.z := by
      apply Real.log_le_log (by norm_num)
      linarith
    linarith
  have h_logz_ge_one : (1 : ℝ) ≤ Real.log p.z := by
    have : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
    linarith
  -- `3 * logb 2 z ≥ 0` since `z ≥ 1`.
  have h_logb_nonneg : 0 ≤ Real.logb 2 p.z := by
    apply Real.logb_nonneg (by norm_num)
    linarith
  have h_3logb_nonneg : 0 ≤ (3 : ℝ) * Real.logb 2 p.z := by positivity
  -- `3 * logb 2 z ≥ 3 * logb 2 20 ≥ 3 * 2 = 6 ≥ 1`.
  have h_3logb_ge_six : (6 : ℝ) ≤ 3 * Real.logb 2 p.z := by
    -- `logb 2 z = log z / log 2 ≥ 2 log 2 / log 2 = 2`.
    have h_logb_ge_two : (2 : ℝ) ≤ Real.logb 2 p.z := by
      unfold Real.logb
      rw [le_div_iff₀ h_log2_pos]
      linarith
    linarith
  set α : ℕ := ⌈(3 : ℝ) * Real.logb 2 p.z⌉₊ with hα_def
  refine ⟨α, ?_, ?_, ?_⟩
  -- Goal 1: `1 ≤ α`.
  · have : (1 : ℕ) ≤ ⌈(3 : ℝ) * Real.logb 2 p.z⌉₊ := by
      rw [Nat.one_le_iff_ne_zero, Ne, Nat.ceil_eq_zero, not_le]
      linarith
    exact this
  -- Goal 2: `(1/2)^α ≤ 1/z³`.
  · -- Equivalent to `z³ ≤ 2^α`, which follows from `α ≥ 3 * logb 2 z`.
    have hz_cube_pos : (0 : ℝ) < (p.z : ℝ) ^ 3 := by positivity
    have h_two_pos : (0 : ℝ) < 2 := by norm_num
    have h_two_ne_one : (2 : ℝ) ≠ 1 := by norm_num
    have h_one_lt_two : (1 : ℝ) < 2 := by norm_num
    -- `α ≥ 3 * logb 2 z`.
    have hα_ge : (3 : ℝ) * Real.logb 2 p.z ≤ (α : ℝ) := Nat.le_ceil _
    -- `(2 : ℝ)^(3 * logb 2 z) = z^3`.
    have h_rpow_eq : (2 : ℝ) ^ ((3 : ℝ) * Real.logb 2 p.z) = (p.z : ℝ) ^ 3 := by
      rw [mul_comm, Real.rpow_mul h_two_pos.le, Real.rpow_logb h_two_pos h_two_ne_one hz_pos]
      norm_num
    -- `(2 : ℝ)^(α : ℝ) ≥ z^3`.
    have h_rpow_le : (p.z : ℝ) ^ 3 ≤ (2 : ℝ) ^ ((α : ℕ) : ℝ) := by
      rw [← h_rpow_eq]
      exact Real.rpow_le_rpow_of_exponent_le h_one_lt_two.le hα_ge
    -- Convert to natural-number power.
    have h_two_pow_eq : (2 : ℝ) ^ ((α : ℕ) : ℝ) = (2 : ℝ) ^ α := by
      rw [Real.rpow_natCast]
    rw [h_two_pow_eq] at h_rpow_le
    -- Now `(1/2)^α = 1 / 2^α ≤ 1 / z^3`.
    have h_two_pow_pos : (0 : ℝ) < (2 : ℝ) ^ α := by positivity
    rw [one_div_pow, one_div, one_div]
    rw [inv_le_inv₀ h_two_pow_pos hz_cube_pos]
    exact h_rpow_le
  -- Goal 3: `Γ * α * k ≤ T`.
  · -- We show `(Γ * α * k : ℝ) ≤ (p.T : ℝ)` then cast back.
    rw [show (Γ * α * p.k : ℕ) = (Γ * α * p.k : ℕ) from rfl]
    -- Push to ℝ.
    have hgoal_real : ((Γ * α * p.k : ℕ) : ℝ) ≤ (p.T : ℝ) := by
      push_cast
      -- `α ≤ 3 * logb 2 z + 1` from `Nat.ceil_lt_add_one`.
      have hα_lt : (α : ℝ) < 3 * Real.logb 2 p.z + 1 := by
        have := Nat.ceil_lt_add_one h_3logb_nonneg
        exact_mod_cast this
      have hα_le : (α : ℝ) ≤ 3 * Real.logb 2 p.z + 1 := hα_lt.le
      -- `3 * logb 2 z + 1 ≤ 6 * log z`.
      -- `3 * logb 2 z = 3 * log z / log 2`. We need:
      --   `3 * log z / log 2 + 1 ≤ 6 * log z`
      -- ⟺ `3 * log z + log 2 ≤ 6 * log z * log 2` (multiplying by log 2 > 0)
      -- ⟺ `log 2 ≤ (6 * log 2 - 3) * log z`.
      -- Since `log z ≥ 2 * log 2 > 1.38` and `6 * log 2 - 3 > 1.15`,
      -- RHS ≥ `1.15 * 1.38 > 1.59` > `log 2 ≈ 0.69`.
      have h_α_le_6logz : (α : ℝ) ≤ 6 * Real.log p.z := by
        have h_logb : Real.logb 2 p.z = Real.log p.z / Real.log 2 := rfl
        rw [h_logb] at hα_le
        -- Multiply through by log 2.
        have h_step : (α : ℝ) * Real.log 2 ≤ 3 * Real.log p.z + Real.log 2 := by
          have := mul_le_mul_of_nonneg_right hα_le h_log2_pos.le
          calc (α : ℝ) * Real.log 2
              ≤ (3 * (Real.log p.z / Real.log 2) + 1) * Real.log 2 := this
            _ = 3 * Real.log p.z + Real.log 2 := by
                field_simp
        -- We want `α * log 2 ≤ 6 * log z * log 2`, i.e.
        -- `3 * log z + log 2 ≤ 6 * log z * log 2`.
        have h_aux : 3 * Real.log p.z + Real.log 2 ≤ 6 * Real.log p.z * Real.log 2 := by
          nlinarith [h_log2_gt, h_logz_ge, h_log2_pos, h_logz_pos]
        have h_α_log2 : (α : ℝ) * Real.log 2 ≤ 6 * Real.log p.z * Real.log 2 := by
          linarith
        -- Cancel log 2 > 0.
        have := (mul_le_mul_iff_of_pos_right h_log2_pos).mp h_α_log2
        linarith
      -- `Γ * α * k ≤ Γ * (6 * log z) * k ≤ Γ * (10 * log z) * k = 10 * Γ * k * log z ≤ T`.
      have hΓ_nn : (0 : ℝ) ≤ (Γ : ℝ) := by positivity
      have hk_nn : (0 : ℝ) ≤ (p.k : ℝ) := by positivity
      have h1 : (Γ : ℝ) * (α : ℝ) * (p.k : ℝ)
          ≤ (Γ : ℝ) * (6 * Real.log p.z) * (p.k : ℝ) := by
        have := mul_le_mul_of_nonneg_left h_α_le_6logz hΓ_nn
        nlinarith [this, hk_nn]
      have h_prod_nn : (0 : ℝ) ≤ (Γ : ℝ) * (p.k : ℝ) * Real.log p.z := by
        positivity
      have h2 : (Γ : ℝ) * (6 * Real.log p.z) * (p.k : ℝ)
          ≤ 10 * (Γ : ℝ) * (p.k : ℝ) * Real.log p.z := by
        have : (Γ : ℝ) * (6 * Real.log p.z) * (p.k : ℝ)
            = 6 * ((Γ : ℝ) * (p.k : ℝ) * Real.log p.z) := by ring
        rw [this]
        have : (10 : ℝ) * (Γ : ℝ) * (p.k : ℝ) * Real.log p.z
            = 10 * ((Γ : ℝ) * (p.k : ℝ) * Real.log p.z) := by ring
        rw [this]
        linarith [h_prod_nn]
      linarith [h1, h2, hTbound]
    exact_mod_cast hgoal_real

-- `IsContiguousArc` is defined in `Defs.lean`; `halfCutLow_isContiguousArc` proved here
-- since `halfCutLow` is defined in this file.

theorem halfCutLow_isContiguousArc (p : Params) :
    IsContiguousArc p (halfCutLow p) :=
  ⟨⟨0, p.hz_pos⟩, p.z / 2, Nat.div_le_self p.z 2, by
    ext v
    simp only [halfCutLow, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, mem_block]
    constructor
    · intro hv
      exact ⟨v.1.val, hv, Fin.ext (by simp [Nat.mod_eq_of_lt v.1.isLt])⟩
    · rintro ⟨i, hi, hvi⟩
      have hiz : i < p.z := Nat.lt_of_lt_of_le hi (Nat.div_le_self p.z 2)
      rw [Fin.ext_iff] at hvi
      simp only [Nat.zero_add, Nat.mod_eq_of_lt hiz] at hvi
      omega⟩

theorem blockCount_arc_zero_iff (p : Params) (S : Finset (VertexSet p))
    (h : IsContiguousArc p S) :
    (Finset.univ.filter fun i : Fin p.z => block p i ⊆ S).card = 0 ↔ S = ∅ := by
  obtain ⟨b, m, _hm, hS⟩ := h
  constructor
  · intro hcard
    by_contra hne
    have hempty : Finset.univ.filter (fun i : Fin p.z => block p i ⊆ S) = ∅ :=
      Finset.card_eq_zero.mp hcard
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp [Finset.range_zero, Finset.biUnion_empty] at hS; exact absurd hS hne
      · exact hpos
    have hblock_sub : block p b ⊆ S := by
      rw [hS]; intro v hv; rw [mem_block] at hv
      exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hm_pos, by
        rw [mem_block]; rw [hv]
        exact Fin.ext (by simp [Nat.mod_eq_of_lt b.isLt])⟩
    have hb_in : b ∈ Finset.univ.filter (fun i : Fin p.z => block p i ⊆ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblock_sub⟩
    simp [hempty] at hb_in
  · rintro rfl
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hbi
    exact absurd (Finset.subset_empty.mp hbi)
      (Finset.nonempty_iff_ne_empty.mp ⟨(i, ⟨0, p.hk_pos⟩), (mem_block p i _).mpr rfl⟩)

theorem blockCount_z_iff (p : Params) (S : Finset (VertexSet p)) :
    (Finset.univ.filter fun i : Fin p.z => block p i ⊆ S).card = p.z ↔ S = Finset.univ := by
  constructor
  · intro hcard
    apply Finset.eq_univ_of_forall
    intro v
    have heq : Finset.univ.filter (fun i : Fin p.z => block p i ⊆ S) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [Fintype.card_fin]; exact hcard)
    have hv1 : v.1 ∈ Finset.univ.filter (fun i : Fin p.z => block p i ⊆ S) := by
      rw [heq]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hv1).2 ((mem_block p v.1 v).mpr rfl)
  · rintro rfl
    rw [Finset.filter_true_of_mem (fun _ _ => Finset.subset_univ _)]
    simp [Finset.card_univ, Fintype.card_fin]

/-- Helper for `contiguousArc_step_structure`, part 1: blockCount change bound.

For a contiguous arc `S` and interval `j`, every reachable `S'` (i.e., with
`opinionProcess₂ (j*T) T S S' ≠ 0`) differs in blockCount by at most 2.

Mathematically: in interval `I_j`, `lowerBoundGraph` is a disjoint union of K_{2k}
cliques `block a ∪ block (a+1)` for anchors `a` with `a.val % 2 = j % 2`. Vertices
not in any active clique are isolated, so their opinion is preserved by `stepDist₂`
(`nextOpinionDist₂_eq_pure_of_not_nonempty`). For an arc `S = ⋃ block(b+i)`, only
the (at most two) boundary cliques are mixed; interior active cliques start at
consensus (block-aligned consensus is preserved by the synchronous voter model on
the K_{2k}). Hence `block i ⊆ S` can change only for the ≤ 2 blocks per boundary
clique pair, and the blockCount changes by at most 2.

Formalising this requires:
- `stepDist₂` preservation for vertices in non-active edges (isolated case);
- `stepDist₂` preservation of block-aligned consensus on active cliques (interior case);
- inductive lift to `opinionProcess₂` over `p.T` steps.
This infrastructure is not yet in the project; deferred. -/
theorem contiguousArc_blockCount_diff_le_two (p : Params) (j : ℕ)
    (S S' : Finset (VertexSet p)) (hS : IsContiguousArc p S)
    (hop : VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S' ≠ 0) :
    |(((Finset.univ.filter (block p · ⊆ S')).card : ℤ) -
      ((Finset.univ.filter (block p · ⊆ S)).card : ℤ))| ≤ 2 := by
  -- Local helpers (private in ArcDecomposition.lean, reproduced here)
  have local_block_ne : ∀ c : Fin p.z, (block p c).Nonempty :=
    fun c => ⟨(c, ⟨0, p.hk_pos⟩), (mem_block p c _).mpr rfl⟩
  have local_arc_dichotomy : ∀ c : Fin p.z, block p c ⊆ S ∨ Disjoint (block p c) S := by
    obtain ⟨b, m, _hm, hS_eq⟩ := hS; intro c
    by_cases hex : ∃ i ∈ Finset.range m,
        c = (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z)
    · left; obtain ⟨i, hi, hci⟩ := hex; intro v hv; rw [mem_block] at hv; rw [hS_eq]
      exact Finset.mem_biUnion.mpr ⟨i, hi, by rw [mem_block, hv, hci]⟩
    · right; refine Finset.disjoint_left.mpr fun v hvb hvS => hex ?_
      rw [hS_eq] at hvS; obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvS
      exact ⟨i, hi, by rw [mem_block] at hvb hvi; rw [← hvb, hvi]⟩
  -- `⟨(a.val+1)%p.z, _⟩ = a + 1` in Fin p.z
  have succ_eq : ∀ a : Fin p.z,
      (⟨(a.val + 1) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = a + 1 :=
    fun a => Fin.ext (by simp [Fin.val_add])
  -- Shared: `cliqueRestrict p a S'` has nonzero probability at S' given S reachable
  have hmap_ne_S' : ∀ a : Fin p.z, a.val % 2 = j % 2 →
      VoterModel.opinionProcess₂ (staticCliqueGraph p.k) 0 p.T (cliqueRestrict p a S)
        (cliqueRestrict p a S') ≠ 0 := by
    intro a ha
    have hmarg := opinionProcess₂_clique_marginal p a j p.T (le_refl _) ha S
    have hpos : 0 < VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S' :=
      lt_of_le_of_ne zero_le (Ne.symm hop)
    have hmap_ne : (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S).map
        (cliqueRestrict p a) (cliqueRestrict p a S') ≠ 0 := by
      rw [PMF.map_apply]; apply ne_of_gt; refine lt_of_lt_of_le hpos ?_
      have hle := ENNReal.le_tsum
        (f := fun a_1 => if cliqueRestrict p a S' = cliqueRestrict p a a_1 then
            VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S a_1 else 0) S'
      rw [if_pos rfl] at hle
      refine hle.trans (le_of_eq ?_); congr 1; ext; split_ifs <;> rfl
    rwa [← hmarg]
  -- Same-case: Disjoint seam S → Disjoint seam S'
  have seam_disj_preserved : ∀ a : Fin p.z, a.val % 2 = j % 2 →
      Disjoint (block p a ∪ block p (a + 1)) S →
      Disjoint (block p a ∪ block p (a + 1)) S' := by
    intro a ha hdisj
    have hempty_cr : cliqueRestrict p a S = ∅ := by
      simp only [cliqueRestrict, cliqueFinset]
      rw [Finset.image_eq_empty]
      exact Finset.disjoint_iff_inter_eq_empty.mp hdisj.symm
    have hne := hmap_ne_S' a ha
    rw [hempty_cr, opinionProcess₂_empty_eq_pure, PMF.pure_apply] at hne
    have hempty_cr' : cliqueRestrict p a S' = ∅ := by
      split_ifs at hne with h; exact h; exact absurd rfl hne
    rw [Finset.disjoint_left]
    intro v hvseam hvS'
    have hmem := (mem_cliqueRestrict_iff p a S' v (by simp [cliqueFinset, hvseam])).mpr hvS'
    simp [hempty_cr'] at hmem
  -- Same-case: seam ⊆ S → seam ⊆ S'
  have seam_sub_preserved : ∀ a : Fin p.z, a.val % 2 = j % 2 →
      block p a ∪ block p (a + 1) ⊆ S → block p a ∪ block p (a + 1) ⊆ S' := by
    intro a ha hfull
    have huniv_cr : cliqueRestrict p a S = Finset.univ := by
      simp only [cliqueRestrict, cliqueFinset]
      rw [show S ∩ (block p a ∪ block p (a + 1)) = block p a ∪ block p (a + 1) from
            Finset.inter_eq_right.mpr hfull]
      simpa [cliqueFinset] using cliqueFinset_image_eq_univ p a
    have hne := hmap_ne_S' a ha
    rw [huniv_cr, opinionProcess₂_univ_eq_pure, PMF.pure_apply] at hne
    have huniv_cr' : cliqueRestrict p a S' = Finset.univ := by
      split_ifs at hne with h; exact h; exact absurd rfl hne
    intro v hvseam
    exact (mem_cliqueRestrict_iff p a S' v (by simp [cliqueFinset, hvseam])).mp
      (huniv_cr' ▸ Finset.mem_univ _)
  -- parity boolean and block-count filter sets
  let odd : Bool := decide (j % 2 = 1)
  let fS  := Finset.univ.filter (fun c : Fin p.z => block p c ⊆ S)
  let fS' := Finset.univ.filter (fun c : Fin p.z => block p c ⊆ S')
  let gained := fS' \ fS
  let lost   := fS  \ fS'
  show |(((fS' : Finset _).card : ℤ) - (fS : Finset _).card)| ≤ 2
  suffices hbd : gained.card ≤ 2 ∧ lost.card ≤ 2 by
    have hcard_eq : (fS'.card : ℤ) - fS.card = gained.card - lost.card := by
      have h1 : gained.card + (fS' ∩ fS).card = fS'.card :=
        Finset.card_sdiff_add_card_inter fS' fS
      have h2 : lost.card + (fS' ∩ fS).card = fS.card := by
        have := Finset.card_sdiff_add_card_inter fS fS'
        rwa [Finset.inter_comm] at this
      omega
    rw [hcard_eq, abs_le]
    have hg : (gained.card : ℤ) ≤ 2 := by exact_mod_cast hbd.1
    have hl : (lost.card : ℤ) ≤ 2 := by exact_mod_cast hbd.2
    constructor <;> omega
  -- Step 1: map c ↦ activeAnchor p odd c lands in seamMixedAnchors p S
  have gained_into_mixed : ∀ c ∈ gained, activeAnchor p odd c ∈ seamMixedAnchors p S := by
    intro c hcg
    simp only [gained, fS, fS', Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and] at hcg
    obtain ⟨hcsub', hcnsub⟩ := hcg
    have hdisj_c : Disjoint (block p c) S := (local_arc_dichotomy c).resolve_left hcnsub
    let a := activeAnchor p odd c
    have ha_par : a.val % 2 = parityNat odd := activeAnchor_parity p odd c
    have ha_jmod : a.val % 2 = j % 2 := activeAnchor_parity_jmod2 p j c
    have hc_or : c = a ∨ c = a + 1 := (activeAnchor_eq_iff_eq_or_succ p odd a c ha_par).mp rfl
    have hc_sub : block p c ⊆ block p a ∪ block p (a + 1) :=
      hc_or.elim (· ▸ Finset.subset_union_left) (· ▸ Finset.subset_union_right)
    rw [seamMixedAnchors, Finset.mem_filter, succ_eq]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hcons
    rcases hcons with hfull | hdisj
    · -- seam ⊆ S and Disjoint (block c) S: pick v ∈ block c ⊆ seam ⊆ S, contradiction
      obtain ⟨v, hv⟩ := local_block_ne c
      exact absurd (hc_sub.trans hfull hv) (Finset.disjoint_left.mp hdisj_c hv)
    · -- Disjoint seam S → Disjoint seam S': block c ⊆ seam, pick v ∈ block c ⊆ S', contradiction
      have hdisj_seam' := seam_disj_preserved a ha_jmod hdisj
      obtain ⟨v, hv⟩ := local_block_ne c
      exact absurd (hcsub' hv) (Finset.disjoint_left.mp hdisj_seam' (hc_sub hv))
  have lost_into_mixed : ∀ c ∈ lost, activeAnchor p odd c ∈ seamMixedAnchors p S := by
    intro c hcl
    simp only [lost, fS, fS', Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and] at hcl
    obtain ⟨hcsub, hcnsub'⟩ := hcl
    let a := activeAnchor p odd c
    have ha_par : a.val % 2 = parityNat odd := activeAnchor_parity p odd c
    have ha_jmod : a.val % 2 = j % 2 := activeAnchor_parity_jmod2 p j c
    have hc_or : c = a ∨ c = a + 1 := (activeAnchor_eq_iff_eq_or_succ p odd a c ha_par).mp rfl
    have hc_sub : block p c ⊆ block p a ∪ block p (a + 1) :=
      hc_or.elim (· ▸ Finset.subset_union_left) (· ▸ Finset.subset_union_right)
    rw [seamMixedAnchors, Finset.mem_filter, succ_eq]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hcons
    rcases hcons with hfull | hdisj
    · -- seam ⊆ S → seam ⊆ S': block c ⊆ seam ⊆ S', contradicts ¬ block c ⊆ S'
      exact absurd (hc_sub.trans (seam_sub_preserved a ha_jmod hfull)) hcnsub'
    · -- Disjoint seam S: block c ⊆ seam → Disjoint (block c) S, contradicts block c ⊆ S
      obtain ⟨v, hv⟩ := local_block_ne c
      exact absurd (hcsub hv) (Finset.disjoint_left.mp hdisj (hc_sub hv))
  -- Step 2: the map is injective on gained and lost
  have gained_inj : Set.InjOn (activeAnchor p odd) (gained : Set (Fin p.z)) := by
    intro c hcg c' hcg' heq
    set a := activeAnchor p odd c with ha_def
    have ha_par : a.val % 2 = parityNat odd := activeAnchor_parity p odd c
    have hc_or  : c  = a ∨ c  = a + 1 := (activeAnchor_eq_iff_eq_or_succ p odd a c  ha_par).mp rfl
    have hc'_or : c' = a ∨ c' = a + 1 :=
      (activeAnchor_eq_iff_eq_or_succ p odd a c' ha_par).mp heq.symm
    by_contra hne
    have hcc' : (c = a ∧ c' = a + 1) ∨ (c = a + 1 ∧ c' = a) := by
      rcases hc_or with hca | hca <;> rcases hc'_or with hca' | hca'
      · exact absurd (hca.trans hca'.symm) hne
      · exact Or.inl ⟨hca, hca'⟩
      · exact Or.inr ⟨hca, hca'⟩
      · exact absurd (hca.trans hca'.symm) hne
    have hcg_mem : c ∈ gained := hcg
    have hcg'_mem : c' ∈ gained := hcg'
    simp only [gained, fS, fS', Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and] at hcg_mem hcg'_mem
    have hdisj_c  : Disjoint (block p c)  S := (local_arc_dichotomy c).resolve_left hcg_mem.2
    have hdisj_c' : Disjoint (block p c') S := (local_arc_dichotomy c').resolve_left hcg'_mem.2
    have hdisj_seam : Disjoint (block p a ∪ block p (a + 1)) S := by
      rcases hcc' with ⟨hca, hca'⟩ | ⟨hca, hca'⟩
      · -- c = a, c' = a + 1
        rw [show block p a ∪ block p (a + 1) = block p c ∪ block p c' from by rw [hca, hca']]
        exact Finset.disjoint_union_left.mpr ⟨hdisj_c, hdisj_c'⟩
      · -- c = a + 1, c' = a
        rw [show block p a ∪ block p (a + 1) = block p c' ∪ block p c from by rw [hca, hca']]
        exact Finset.disjoint_union_left.mpr ⟨hdisj_c', hdisj_c⟩
    have hmixed := gained_into_mixed c (Finset.mem_coe.mp hcg)
    rw [seamMixedAnchors, Finset.mem_filter, succ_eq] at hmixed
    exact absurd (Or.inr hdisj_seam) hmixed.2
  have lost_inj : Set.InjOn (activeAnchor p odd) (lost : Set (Fin p.z)) := by
    intro c hcl c' hcl' heq
    set a := activeAnchor p odd c with ha_def
    have ha_par : a.val % 2 = parityNat odd := activeAnchor_parity p odd c
    have ha_jmod : a.val % 2 = j % 2 := activeAnchor_parity_jmod2 p j c
    have hc_or  : c  = a ∨ c  = a + 1 := (activeAnchor_eq_iff_eq_or_succ p odd a c  ha_par).mp rfl
    have hc'_or : c' = a ∨ c' = a + 1 :=
      (activeAnchor_eq_iff_eq_or_succ p odd a c' ha_par).mp heq.symm
    by_contra hne
    have hcc' : (c = a ∧ c' = a + 1) ∨ (c = a + 1 ∧ c' = a) := by
      rcases hc_or with hca | hca <;> rcases hc'_or with hca' | hca'
      · exact absurd (hca.trans hca'.symm) hne
      · exact Or.inl ⟨hca, hca'⟩
      · exact Or.inr ⟨hca, hca'⟩
      · exact absurd (hca.trans hca'.symm) hne
    have hcl_mem : c ∈ lost := hcl
    have hcl'_mem : c' ∈ lost := hcl'
    simp only [lost, fS, fS', Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and] at hcl_mem hcl'_mem
    have hsub_c  : block p c  ⊆ S := hcl_mem.1
    have hsub_c' : block p c' ⊆ S := hcl'_mem.1
    have hseam_sub : block p a ∪ block p (a + 1) ⊆ S := by
      rcases hcc' with ⟨hca, hca'⟩ | ⟨hca, hca'⟩
      · rw [show block p a ∪ block p (a + 1) = block p c ∪ block p c' from by rw [hca, hca']]
        exact Finset.union_subset hsub_c hsub_c'
      · rw [show block p a ∪ block p (a + 1) = block p c' ∪ block p c from by rw [hca, hca']]
        exact Finset.union_subset hsub_c' hsub_c
    have hseam_sub' : block p a ∪ block p (a + 1) ⊆ S' :=
      seam_sub_preserved a ha_jmod hseam_sub
    have hc'_sub_seam : block p c' ⊆ block p a ∪ block p (a + 1) :=
      hc'_or.elim (· ▸ Finset.subset_union_left) (· ▸ Finset.subset_union_right)
    exact absurd (hc'_sub_seam.trans hseam_sub') hcl'_mem.2
  -- Conclude: injection into seamMixedAnchors p S (card ≤ 2)
  constructor
  · exact le_trans (Finset.card_le_card_of_injOn (activeAnchor p odd) gained_into_mixed gained_inj)
      (arc_anchors_card_le_two p S hS)
  · exact le_trans (Finset.card_le_card_of_injOn (activeAnchor p odd) lost_into_mixed lost_inj)
      (arc_anchors_card_le_two p S hS)

end TemporalGraph.VoterProcess.LowerBound

end

/-! ### LowerBound.CliqueIndependence -/

section

/-! ## K_{2k} clique symmetry and boundary-pair independence

This file provides two groups of lemmas used in the lower-bound martingale proof:

**Phase A — Clique symmetry**: The voter model on a single K_{2k} clique is symmetric
under the complement involution: `P[reaching univ | start S] = P[reaching ∅ | start S̄]`.
Concretely, `stepDist₂` commutes with the complement-on-clique operation.

**Phase C — Boundary-pair independence**: The joint evolution of two *disjoint* cliques
`cliqueFinset aL` and `cliqueFinset aR` over one interval factors as a product of marginals.

## Main results
- `cliqueComplement` — complement-on-clique operation.
- `stepDist₂_clique_complement_symmetric` — one-step symmetry.
- `opinionProcess₂_boundary_pair_factors` — joint factorization for two disjoint cliques.
-/



namespace TemporalGraph.VoterProcess.LowerBound

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

/-! ### Phase A: K_{2k} complement symmetry -/

/-! ### Helpers for clique complement symmetry -/

/-! ### Phase C: Boundary-pair joint independence -/

/-- `stepDist₂Aux` is invariant under list permutation.
    (Private copy from SubProcess.lean — same proof.) -/
private theorem stepDist₂Aux_perm_ci
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraph V) (t : ℕ) (S : Finset V)
    {l₁ l₂ : List V} (h : List.Perm l₁ l₂) :
    VoterModel.stepDist₂Aux G t S l₁ = VoterModel.stepDist₂Aux G t S l₂ := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [VoterModel.stepDist₂Aux, ih]
  | swap u w l =>
    simp only [VoterModel.stepDist₂Aux]
    rw [PMF.bind_bind, PMF.bind_bind]
    apply congr_arg ((VoterModel.stepDist₂Aux G t S l).bind)
    funext T
    rw [PMF.bind_map, PMF.bind_map]
    apply PMF.ext
    intro T'
    have hLHS_form :
        ((VoterModel.nextOpinionDist₂ G t S w).bind
          (fun b_w : Bool =>
            (PMF.map (fun isZero : Bool => bif isZero then insert u (bif b_w then insert w T else T)
                                          else (bif b_w then insert w T else T))
              (VoterModel.nextOpinionDist₂ G t S u)))) T' =
        ∑ b_w : Bool, ∑ b_u : Bool,
          (VoterModel.nextOpinionDist₂ G t S w) b_w *
            (VoterModel.nextOpinionDist₂ G t S u) b_u *
            (if T' = (bif b_u then insert u (bif b_w then insert w T else T)
                              else (bif b_w then insert w T else T)) then 1 else 0) := by
      rw [PMF.bind_apply, tsum_fintype]
      apply Finset.sum_congr rfl; intro b_w _
      rw [PMF.map_apply, tsum_fintype]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b_u _
      split_ifs with hT
      · simp
      · simp
    have hRHS_form :
        ((VoterModel.nextOpinionDist₂ G t S u).bind
          (fun b_u : Bool =>
            (PMF.map (fun isZero : Bool => bif isZero then insert w (bif b_u then insert u T else T)
                                          else (bif b_u then insert u T else T))
              (VoterModel.nextOpinionDist₂ G t S w)))) T' =
        ∑ b_u : Bool, ∑ b_w : Bool,
          (VoterModel.nextOpinionDist₂ G t S u) b_u *
            (VoterModel.nextOpinionDist₂ G t S w) b_w *
            (if T' = (bif b_w then insert w (bif b_u then insert u T else T)
                              else (bif b_u then insert u T else T)) then 1 else 0) := by
      rw [PMF.bind_apply, tsum_fintype]
      apply Finset.sum_congr rfl; intro b_u _
      rw [PMF.map_apply, tsum_fintype]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b_w _
      split_ifs with hT
      · simp
      · simp
    simp only [Function.comp_def]
    rw [hRHS_form, hLHS_form]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b_w _
    apply Finset.sum_congr rfl; intro b_u _
    have hinsert_eq :
        (bif b_u then insert u (bif b_w then insert w T else T)
          else (bif b_w then insert w T else T)) =
        (bif b_w then insert w (bif b_u then insert u T else T)
          else (bif b_u then insert u T else T)) := by
      cases b_u <;> cases b_w <;> simp [Finset.insert_comm]
    rw [hinsert_eq]
    ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Phase D: Static-clique balanced absorption symmetry

The voter dynamics on the static clique `K_{2k}` is invariant under any permutation
`σ : CliqueVertex k ≃ CliqueVertex k` (because the underlying graph is the complete
graph, on which every permutation is an automorphism). In particular, for any
"balanced" initial state `T₀` with `|T₀| = k`, the symmetric automorphism that
exchanges the two halves of the clique maps `T₀` to its complement; combined with
the standard complement symmetry of the voter dynamics, this yields equal
absorption probabilities at `Finset.univ` and at `∅`. -/

/-- Complement-symmetry of the iterated opinion process (private copy from
    `DeterministicFiber.lean` to avoid an upward dependency). -/
private lemma opinionProcess₂_complement_full
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : TemporalGraph V) (t₀ : ℕ) (Δ : ℕ) (a : Finset V) :
    VoterModel.opinionProcess₂ G t₀ Δ (Finset.univ \ a) =
      (VoterModel.opinionProcess₂ G t₀ Δ a).map (fun T => Finset.univ \ T) := by
  induction Δ with
  | zero => simp [VoterModel.opinionProcess₂, PMF.pure_map]
  | succ Δ' ih =>
    show (VoterModel.opinionProcess₂ G t₀ Δ' (Finset.univ \ a)).bind
            (fun S' => VoterModel.stepDist₂ G (t₀ + Δ') S') =
        ((VoterModel.opinionProcess₂ G t₀ Δ' a).bind
            (fun S' => VoterModel.stepDist₂ G (t₀ + Δ') S')).map (fun T => Finset.univ \ T)
    rw [ih, PMF.bind_map, PMF.map_bind]
    congr 1
    funext T
    exact VoterModel.stepDist₂_complement G (t₀ + Δ') T

/-! ### Static-clique permutation invariance -/

/-- For an `Equiv σ : V ≃ V` and a finset `s : Finset V`, the PMF
    `PMF.uniformOfFinset (s.image σ) _` equals `(PMF.uniformOfFinset s _).map σ`. -/
private lemma uniformOfFinset_image_equiv {α : Type*} [DecidableEq α] [Fintype α]
    (σ : α ≃ α) (s : Finset α) (hs : s.Nonempty) :
    PMF.map σ (PMF.uniformOfFinset s hs) =
      PMF.uniformOfFinset (s.image σ) (hs.image σ) := by
  apply PMF.ext; intro b
  rw [PMF.map_apply, PMF.uniformOfFinset_apply]
  rw [tsum_fintype]
  by_cases hb : b ∈ s.image σ
  · -- Only `σ.symm b` contributes.
    have hbpre : σ.symm b ∈ s := by
      rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      simpa using ha
    rw [Finset.sum_eq_single (σ.symm b)]
    · have heq : b = σ (σ.symm b) := by simp
      rw [if_pos heq, PMF.uniformOfFinset_apply_of_mem hs hbpre, if_pos hb,
          Finset.card_image_of_injective s σ.injective]
    · intro a _ ha
      have hne : b ≠ σ a := by
        intro h
        apply ha
        have : σ.symm b = σ.symm (σ a) := by rw [h]
        simp at this
        exact this.symm
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · -- All terms vanish.
    rw [if_neg hb]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hab : b = σ a
    · by_cases has : a ∈ s
      · exfalso
        apply hb
        rw [hab]
        exact Finset.mem_image.mpr ⟨a, has, rfl⟩
      · rw [if_pos hab, PMF.uniformOfFinset_apply_of_notMem hs has]
    · simp [hab]

/-- The static-clique neighborhood is invariant under vertex permutations:
    `(staticCliqueGraph k).neighborFinset t (σ v)` is the image under σ of
    `(staticCliqueGraph k).neighborFinset t v`. -/
private lemma neighborFinset_staticClique_perm (k : ℕ) [NeZero k]
    (σ : CliqueVertex k ≃ CliqueVertex k) (t : ℕ) (v : CliqueVertex k) :
    (staticCliqueGraph k).neighborFinset t (σ v) =
      ((staticCliqueGraph k).neighborFinset t v).image σ := by
  rw [neighbors_staticClique, neighbors_staticClique]
  rw [Finset.image_erase σ.injective, Finset.image_univ_equiv]

/-- The static-clique neighborhood of a vertex is nonempty: for `CliqueVertex k = Fin (2k)`
    with `NeZero k` (so `k ≥ 1`, hence `2k ≥ 2`). -/
private lemma neighborFinset_staticClique_nonempty (k : ℕ) [NeZero k]
    (t : ℕ) (v : CliqueVertex k) :
    ((staticCliqueGraph k).neighborFinset t v).Nonempty := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [neighbors_staticClique]
  apply Finset.Nontrivial.erase_nonempty
  rw [Finset.univ_nontrivial_iff]
  rw [show (CliqueVertex k : Type) = Fin (2 * k) from rfl]
  exact Fin.nontrivial_iff_two_le.mpr (by omega)

/-- Single-vertex permutation equivariance for `nextOpinionDist₂` on the static clique:
    `nextOpinionDist₂ (staticCliqueGraph k) t (S.image σ) (σ v) =
       nextOpinionDist₂ (staticCliqueGraph k) t S v`. -/
private lemma nextOpinionDist₂_staticClique_perm
    (k : ℕ) [NeZero k] (σ : CliqueVertex k ≃ CliqueVertex k)
    (t : ℕ) (S : Finset (CliqueVertex k)) (v : CliqueVertex k) :
    VoterModel.nextOpinionDist₂ (staticCliqueGraph k) t (S.image σ) (σ v) =
      VoterModel.nextOpinionDist₂ (staticCliqueGraph k) t S v := by
  have hN : ((staticCliqueGraph k).neighborFinset t v).Nonempty :=
    neighborFinset_staticClique_nonempty k t v
  have hN' : ((staticCliqueGraph k).neighborFinset t (σ v)).Nonempty :=
    neighborFinset_staticClique_nonempty k t (σ v)
  rw [VoterModel.nextOpinionDist₂_eq_bind_of_nonempty _ _ _ _ hN]
  rw [VoterModel.nextOpinionDist₂_eq_bind_of_nonempty _ _ _ _ hN']
  congr 1
  funext b
  cases b
  · simp only [cond_false]
    -- LHS: (uniformOfFinset (nbr (σ v)) hN').map (fun w => decide (w ∈ S.image σ))
    -- RHS: (uniformOfFinset (nbr v) hN).map (fun w => decide (w ∈ S))
    have hNbr : (staticCliqueGraph k).neighborFinset t (σ v) =
        ((staticCliqueGraph k).neighborFinset t v).image σ :=
      neighborFinset_staticClique_perm k σ t v
    have hN_img : (((staticCliqueGraph k).neighborFinset t v).image σ).Nonempty :=
      hN.image σ
    -- Rewrite the LHS uniformOfFinset via congruence in its first argument.
    have hPMFeq :
        PMF.uniformOfFinset ((staticCliqueGraph k).neighborFinset t (σ v)) hN' =
        PMF.uniformOfFinset (((staticCliqueGraph k).neighborFinset t v).image σ) hN_img := by
      congr 1
    rw [hPMFeq]
    rw [← uniformOfFinset_image_equiv σ _ hN]
    rw [PMF.map_comp]
    congr 1
    funext w
    simp only [Function.comp_apply]
    exact decide_eq_decide.mpr (Function.Injective.mem_finset_image σ.injective)
  · simp only [cond_true]
    congr 1
    exact decide_eq_decide.mpr (Function.Injective.mem_finset_image σ.injective)

/-- `stepDist₂Aux` on the static clique is invariant under vertex permutation:
    pulling σ through both the initial state and the list of vertices preserves the PMF
    (up to applying σ to outputs). -/
private lemma stepDist₂Aux_staticClique_perm
    (k : ℕ) [NeZero k] (σ : CliqueVertex k ≃ CliqueVertex k)
    (t : ℕ) (S : Finset (CliqueVertex k)) (l : List (CliqueVertex k)) :
    VoterModel.stepDist₂Aux (staticCliqueGraph k) t (S.image σ) (l.map σ) =
      (VoterModel.stepDist₂Aux (staticCliqueGraph k) t S l).map (fun T => T.image σ) := by
  induction l with
  | nil => simp [VoterModel.stepDist₂Aux, PMF.pure_map]
  | cons w ws ih =>
    simp only [List.map_cons, VoterModel.stepDist₂Aux]
    rw [PMF.map_bind]
    rw [ih]
    rw [PMF.bind_map]
    -- Now both sides are bind over the same PMF; compare the inner functions
    congr 1
    funext T
    -- LHS: (nextOpinionDist₂ .. t (S.image σ) (σ w)).map (fun b => cond b (insert (σ w) (T.image σ)) (T.image σ))
    -- RHS: ((nextOpinionDist₂ .. t S w).map (fun b => cond b (insert w T) T)).map (fun U => U.image σ)
    rw [PMF.map_comp]
    rw [nextOpinionDist₂_staticClique_perm k σ t S w]
    show PMF.map (fun isZero => bif isZero then insert (σ w) (T.image σ) else T.image σ)
            (VoterModel.nextOpinionDist₂ (staticCliqueGraph k) t S w) =
         PMF.map (Finset.image σ ∘ fun isZero => bif isZero then insert w T else T)
            (VoterModel.nextOpinionDist₂ (staticCliqueGraph k) t S w)
    congr 1
    funext b
    cases b
    · simp
    · simp [Finset.image_insert]

/-- `stepDist₂` on the static clique is invariant under vertex permutation. -/
private lemma stepDist₂_staticClique_perm
    (k : ℕ) [NeZero k] (σ : CliqueVertex k ≃ CliqueVertex k)
    (t : ℕ) (S : Finset (CliqueVertex k)) :
    VoterModel.stepDist₂ (staticCliqueGraph k) t (S.image σ) =
      (VoterModel.stepDist₂ (staticCliqueGraph k) t S).map (fun T => T.image σ) := by
  rw [← VoterModel.stepDist₂Aux_eq_stepDist₂ (staticCliqueGraph k) t (S.image σ),
      ← VoterModel.stepDist₂Aux_eq_stepDist₂ (staticCliqueGraph k) t S]
  -- Need stepDist₂Aux on .toList = stepDist₂Aux on (.toList.map σ) up to perm of list
  have hperm : List.Perm ((Finset.univ : Finset (CliqueVertex k)).toList.map σ)
                 (Finset.univ : Finset (CliqueVertex k)).toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · refine List.Nodup.map σ.injective ?_
      exact Finset.nodup_toList _
    · exact Finset.nodup_toList _
    · ext x
      simp only [Finset.toList_toFinset, List.mem_toFinset, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and, iff_true]
      exact ⟨σ.symm x, by simp⟩
  calc VoterModel.stepDist₂Aux (staticCliqueGraph k) t (S.image σ)
        (Finset.univ : Finset (CliqueVertex k)).toList
      = VoterModel.stepDist₂Aux (staticCliqueGraph k) t (S.image σ)
          ((Finset.univ : Finset (CliqueVertex k)).toList.map σ) := by
        exact (stepDist₂Aux_perm_ci (staticCliqueGraph k) t (S.image σ) hperm).symm
    _ = (VoterModel.stepDist₂Aux (staticCliqueGraph k) t S
          (Finset.univ : Finset (CliqueVertex k)).toList).map (fun T => T.image σ) :=
        stepDist₂Aux_staticClique_perm k σ t S _

/-- `opinionProcess₂` on the static clique is invariant under vertex permutation. -/
private lemma opinionProcess₂_staticClique_perm
    (k : ℕ) [NeZero k] (σ : CliqueVertex k ≃ CliqueVertex k)
    (t n : ℕ) (S : Finset (CliqueVertex k)) :
    VoterModel.opinionProcess₂ (staticCliqueGraph k) t n (S.image σ) =
      (VoterModel.opinionProcess₂ (staticCliqueGraph k) t n S).map (fun T => T.image σ) := by
  induction n with
  | zero => simp [VoterModel.opinionProcess₂, PMF.pure_map]
  | succ n' ih =>
    show (VoterModel.opinionProcess₂ (staticCliqueGraph k) t n' (S.image σ)).bind
            (fun S' => VoterModel.stepDist₂ (staticCliqueGraph k) (t + n') S') =
          ((VoterModel.opinionProcess₂ (staticCliqueGraph k) t n' S).bind
            (fun S' => VoterModel.stepDist₂ (staticCliqueGraph k) (t + n') S')).map
              (fun T => T.image σ)
    rw [ih, PMF.bind_map, PMF.map_bind]
    congr 1
    funext T
    exact stepDist₂_staticClique_perm k σ (t + n') T

/-- An involution `σ : CliqueVertex k ≃ CliqueVertex k` that maps a balanced subset
    `T₀` (with `|T₀| = k`) to its complement `Finset.univ \ T₀`. -/
private lemma exists_perm_image_eq_compl
    (k : ℕ) [NeZero k] (T₀ : Finset (CliqueVertex k)) (hT₀ : T₀.card = k) :
    ∃ σ : CliqueVertex k ≃ CliqueVertex k,
      T₀.image σ = Finset.univ \ T₀ := by
  classical
  -- The complement has cardinality k.
  have hcompl_card : (Finset.univ \ T₀).card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T₀), Finset.card_univ]
    show Fintype.card (CliqueVertex k) - T₀.card = k
    have : Fintype.card (CliqueVertex k) = 2 * k := Fintype.card_fin _
    rw [this, hT₀]; omega
  -- Get e : ↥T₀ ≃ ↥(univ \ T₀).
  have hcard_eq : T₀.card = (Finset.univ \ T₀).card := by rw [hT₀, hcompl_card]
  let e : ↥T₀ ≃ ↥(Finset.univ \ T₀) := Finset.equivOfCardEq hcard_eq
  -- Build σ : CliqueVertex k → CliqueVertex k as an involution.
  let f : CliqueVertex k → CliqueVertex k := fun v =>
    if hv : v ∈ T₀ then (e ⟨v, hv⟩).val
    else if hv' : v ∈ Finset.univ \ T₀ then (e.symm ⟨v, hv'⟩).val
    else v
  -- Compute f on each branch.
  have hfT : ∀ v (hv : v ∈ T₀), f v = (e ⟨v, hv⟩).val := by
    intro v hv; show (if hv : v ∈ T₀ then (e ⟨v, hv⟩).val else _) = _; rw [dif_pos hv]
  have hfC : ∀ v (hv' : v ∈ Finset.univ \ T₀), f v = (e.symm ⟨v, hv'⟩).val := by
    intro v hv'
    have hvT : v ∉ T₀ := (Finset.mem_sdiff.mp hv').2
    show (if hv : v ∈ T₀ then (e ⟨v, hv⟩).val
            else if hv' : v ∈ Finset.univ \ T₀ then (e.symm ⟨v, hv'⟩).val else v) = _
    rw [dif_neg hvT, dif_pos hv']
  -- Step 1: f maps T₀ into T₀ᶜ and T₀ᶜ into T₀.
  have hf_T : ∀ v ∈ T₀, f v ∈ Finset.univ \ T₀ := by
    intro v hv
    rw [hfT v hv]
    exact (e ⟨v, hv⟩).property
  have hf_C : ∀ v ∈ Finset.univ \ T₀, f v ∈ T₀ := by
    intro v hv
    rw [hfC v hv]
    exact (e.symm ⟨v, hv⟩).property
  -- Step 2: f is an involution.
  have hff : ∀ v, f (f v) = v := by
    intro v
    by_cases hv : v ∈ T₀
    · have h1 := hfT v hv
      have hfv_compl : f v ∈ Finset.univ \ T₀ := hf_T v hv
      rw [hfC (f v) hfv_compl]
      have h3 : (⟨f v, hfv_compl⟩ : ↥(Finset.univ \ T₀)) = e ⟨v, hv⟩ :=
        Subtype.ext h1
      rw [h3]
      simp
    · by_cases hv' : v ∈ Finset.univ \ T₀
      · have h1 := hfC v hv'
        have hfv_T : f v ∈ T₀ := hf_C v hv'
        rw [hfT (f v) hfv_T]
        have h3 : (⟨f v, hfv_T⟩ : ↥T₀) = e.symm ⟨v, hv'⟩ :=
          Subtype.ext h1
        rw [h3]
        simp
      · -- v ∉ T₀ and v ∉ univ \ T₀, impossible
        exfalso
        apply hv'
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
  -- Build the Equiv.
  refine ⟨⟨f, f, hff, hff⟩, ?_⟩
  -- Show T₀.image f = univ \ T₀
  ext y
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hfx_compl : f x ∈ Finset.univ \ T₀ := hf_T x hx
    exact (Finset.mem_sdiff.mp hfx_compl).2
  · intro hy
    have hy_compl : y ∈ Finset.univ \ T₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩
    refine ⟨f y, hf_C y hy_compl, ?_⟩
    exact hff y

/-- Static-clique balanced absorption symmetry. For any `T₀ ⊆ CliqueVertex k` with
`|T₀| = k`, the probability that `opinionProcess₂ (staticCliqueGraph k) t n T₀`
reaches `Finset.univ` equals the probability it reaches `∅`.

**Math content**: For balanced `T₀` (`|T₀| = k = (2k)/2`), the complement
`Finset.univ \ T₀` also has cardinality `k`. Choose a permutation
`σ : CliqueVertex k ≃ CliqueVertex k` with `T₀.image σ = Finset.univ \ T₀` (exists
because both finsets have the same size). Since `staticCliqueGraph k` is the
complete graph, `σ` is a graph automorphism and so the voter dynamics is
σ-equivariant. Combined with the complement involution on the voter dynamics
(`VoterModel.stepDist₂_complement`, lifted inductively to `opinionProcess₂` via
`opinionProcess₂_complement_full`), this gives
`opP T₀ univ = opP (univ \ T₀) ∅ = opP T₀ ∅`. -/
theorem opinionProcess₂_staticClique_balanced_absorption_symmetric
    (k : ℕ) [NeZero k] (_hk : 1 ≤ k)
    (t n : ℕ) (T₀ : Finset (CliqueVertex k)) (hT₀ : T₀.card = k) :
    VoterModel.opinionProcess₂ (staticCliqueGraph k) t n T₀ Finset.univ =
      VoterModel.opinionProcess₂ (staticCliqueGraph k) t n T₀ ∅ := by
  -- Step 1: by complement-map, opP T₀ univ = opP (univ \ T₀) ∅
  -- Indeed: P (opP T₀) univ = P (opP T₀.map (univ\·)) ∅ = P (opP (univ\T₀)) ∅
  -- by opinionProcess₂_complement_full applied with a := T₀.
  have h1 : VoterModel.opinionProcess₂ (staticCliqueGraph k) t n T₀ Finset.univ =
            VoterModel.opinionProcess₂ (staticCliqueGraph k) t n (Finset.univ \ T₀) ∅ := by
    rw [opinionProcess₂_complement_full (staticCliqueGraph k) t n T₀]
    rw [PMF.map_apply]
    rw [tsum_eq_single Finset.univ]
    · simp
    · intro T hT
      have : ¬ (∅ : Finset (CliqueVertex k)) = Finset.univ \ T := fun h => by
        have h' : Finset.univ \ T = ∅ := h.symm
        have hT_eq : T = Finset.univ :=
          Finset.eq_univ_of_forall fun x => by
            by_contra hx
            have : x ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
            rw [h'] at this; exact Finset.notMem_empty _ this
        exact hT hT_eq
      simp [this]
  -- Step 2: get σ : CliqueVertex k ≃ CliqueVertex k with T₀.image σ = univ \ T₀.
  obtain ⟨σ, hσ⟩ := exists_perm_image_eq_compl k T₀ hT₀
  -- Step 3: by perm-invariance, opP (univ \ T₀) ∅ = opP T₀ ∅.
  -- (opP T₀ ∅).map (image σ) = opP (T₀.image σ) (∅.image σ) = opP (univ \ T₀) ∅
  -- so opP (univ \ T₀) S' = opP T₀ (σ.symm.image S') (using injectivity).
  -- In particular at S' = ∅: σ.symm.image ∅ = ∅.
  have hperm : VoterModel.opinionProcess₂ (staticCliqueGraph k) t n T₀ ∅ =
                VoterModel.opinionProcess₂ (staticCliqueGraph k) t n (Finset.univ \ T₀) ∅ := by
    have hkey := opinionProcess₂_staticClique_perm k σ t n T₀
    -- hkey: opP (T₀.image σ) = (opP T₀).map (image σ)
    -- so opP (univ \ T₀) = (opP T₀).map (image σ)
    rw [hσ] at hkey
    rw [hkey, PMF.map_apply]
    -- Sum over T with (T.image σ) = ∅
    rw [tsum_eq_single ∅]
    · simp [Finset.image_empty]
    · intro T hT
      -- Need: (if ∅ = T.image σ then p T else 0) = 0
      -- Suffices to show ∅ ≠ T.image σ
      have hne : (∅ : Finset (CliqueVertex k)) ≠ T.image σ := by
        intro h
        apply hT
        -- h : ∅ = T.image σ, so T.image σ = ∅. Since σ injective, T = ∅.
        have h' : T.image σ = ∅ := h.symm
        by_contra hT_ne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hT_ne
        have hσx : σ x ∈ T.image σ := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        rw [h'] at hσx
        exact (Finset.notMem_empty _) hσx
      simp [hne]
  rw [h1, ← hperm]

end TemporalGraph.VoterProcess.LowerBound

end

/-! ### VoterProcess.DeterministicFiber -/

section

/-! ## DeterministicFiber

σ-algebra bridge: if a stopping time equals a constant deterministically, its
stopped σ-algebra equals the filtration at that time step.

## Main results
- `multistep_markov_filtration₂`: iterated Markov property over the filtration `ℱ_t`.
- `cylinder_markov_finite_tuple`: finite-tuple cylinder factorization of the opinion process.
-/

public section


open MeasureTheory ProbabilityTheory TemporalGraph

namespace VoterModel

/-- Iterated Markov property over the filtration `ℱ_t`.

For any `B ∈ ℱ_t`, the joint event `B ∩ {A_{t+Δ} = S'}` has probability
`∫_B (opinionProcess₂ G t Δ (A_t ω)) S' dμ`.

Proof by induction on `Δ`. The base case (`Δ = 0`) reduces to
`B ∩ {A_t = S'}` and an indicator computation. The step case partitions over
the atoms `{A_{t+Δ'} = T'}` and applies the one-step `markovProperty` field
together with the inductive hypothesis.

Relocated from `Spec/TheoremUpperBound.lean` (was `private`) so it can also
be used in `condExp_const_voter_fiber` (L58). -/
theorem multistep_markov_filtration₂
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (G : TemporalGraph V) (vm : TemporalGraph.VoterModelAbstract G 2 Ω)
    (t Δ : ℕ) (S' : Finset V) (B : Set Ω)
    (hB : @MeasurableSet Ω (vm.ℱ t) B) :
    (vm.μ : Measure _) (B ∩ {ω | vm.opinionZeroSet (t + Δ) ω = S'}) =
      ∫⁻ ω in B, (VoterModel.opinionProcess₂ G t Δ (vm.opinionZeroSet t ω)) S' ∂ vm.μ := by
  -- Measurability helpers
  have hAmeas : ∀ (j : ℕ), @Measurable Ω (Finset V) mΩ ⊤ (vm.opinionZeroSet j) :=
    fun j s _ => vm.A_meas j _ ⟨s, trivial, rfl⟩
  have hAset_meas : ∀ (j : ℕ) (T : Finset V), MeasurableSet {ω : Ω | vm.opinionZeroSet j ω = T} :=
    fun j T => hAmeas j (measurableSet_singleton T)
  -- Ambient measurability of B (from vm.ℱ t ≤ mΩ)
  have hBm : MeasurableSet B := vm.ℱ.le t B hB
  -- Measurability of opinionProcess₂ values as functions on Ω
  have hmeas_op : ∀ (n : ℕ) (T' : Finset V),
      Measurable (fun ω => (VoterModel.opinionProcess₂ G t n (vm.opinionZeroSet t ω)) T') :=
    fun n T' => (measurable_of_finite (fun s => (VoterModel.opinionProcess₂ G t n s) T')).comp
      (hAmeas t)
  induction Δ generalizing S' with
  | zero =>
    -- opinionProcess₂ G t 0 a = PMF.pure a, so (PMF.pure a) S' = if S' = a then 1 else 0
    simp only [VoterModel.opinionProcess₂, PMF.pure_apply, Nat.add_zero]
    -- Goal: (vm.μ : Measure _) (B ∩ {ω | vm.opinionZeroSet t ω = S'}) = ∫⁻ ω in B, if S' = vm.opinionZeroSet t ω then 1 else 0 ∂ vm.μ
    have hbase : ∫⁻ (ω : Ω) in B, (if S' = vm.opinionZeroSet t ω then (1:ENNReal) else 0) ∂ vm.μ
        = (vm.μ : Measure _) (B ∩ {x | vm.opinionZeroSet t x = S'}) := by
      have heq : ∀ ω, (if S' = vm.opinionZeroSet t ω then (1:ENNReal) else 0) =
          Set.indicator {x | vm.opinionZeroSet t x = S'} (fun _ => 1) ω :=
        fun ω => by simp [Set.indicator_apply, eq_comm]
      simp_rw [heq, setLIntegral_indicator (hAset_meas t S'), setLIntegral_one, Set.inter_comm]
    exact_mod_cast hbase.symm
  | succ Δ' ih =>
    -- Step case: t + (Δ' + 1) = (t + Δ') + 1
    show (vm.μ : Measure _) (B ∩ {ω | vm.opinionZeroSet ((t + Δ') + 1) ω = S'}) =
      ∫⁻ ω in B, (VoterModel.opinionProcess₂ G t (Δ' + 1) (vm.opinionZeroSet t ω)) S' ∂ vm.μ
    -- opinionProcess₂ G t (Δ'+1) a S' = ∑' T', opinionProcess₂ G t Δ' a T' * stepDist₂ G (t+Δ') T' S'
    simp only [VoterModel.opinionProcess₂, PMF.bind_apply]
    -- Partition B ∩ {A(t+Δ'+1)=S'} over atoms {A(t+Δ')=T'}
    have hB_eq : B ∩ {ω | vm.opinionZeroSet ((t + Δ') + 1) ω = S'} =
        ⋃ T' : Finset V, B ∩ {ω | vm.opinionZeroSet (t + Δ') ω = T'} ∩ {ω | vm.opinionZeroSet ((t + Δ') + 1) ω = S'} := by
      ext ω; simp [eq_comm]
    have hpw : Pairwise fun (T1 T2 : Finset V) =>
        Disjoint (B ∩ {ω | vm.opinionZeroSet (t + Δ') ω = T1} ∩ {ω | vm.opinionZeroSet ((t + Δ') + 1) ω = S'})
                 (B ∩ {ω | vm.opinionZeroSet (t + Δ') ω = T2} ∩ {ω | vm.opinionZeroSet ((t + Δ') + 1) ω = S'}) :=
      fun T1 T2 hne => Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.1.2 ▸ h2.1.2)
    have hmset : ∀ T' : Finset V,
        MeasurableSet (B ∩ {ω | vm.opinionZeroSet (t + Δ') ω = T'} ∩ {ω | vm.opinionZeroSet ((t + Δ') + 1) ω = S'}) :=
      fun T' => (hBm.inter (hAset_meas (t + Δ') T')).inter (hAset_meas ((t + Δ') + 1) S')
    -- LHS: partition over T'
    rw [hB_eq, measure_iUnion (fun T1 T2 hne => hpw hne) hmset]
    -- ℱ(t+Δ')-measurability of B (upgraded from ℱ t via filtration monotonicity)
    have hBt_meas : @MeasurableSet Ω (vm.ℱ (t + Δ')) B :=
      vm.ℱ.mono (Nat.le_add_right t Δ') B hB
    -- Apply markovProperty to each atom: μ(B∩{A(t+Δ')=T'}∩{A(t+Δ'+1)=S'}) = stepDist₂ T' S' * μ(B∩{...})
    have hcM : ∀ T' : Finset V,
        (vm.μ : Measure _) (B ∩ {ω | vm.opinionZeroSet (t + Δ') ω = T'} ∩ {ω | vm.opinionZeroSet ((t + Δ') + 1) ω = S'}) =
          (VoterModel.stepDist₂ G (t + Δ') T') S' * (vm.μ : Measure _) (B ∩ {ω | vm.opinionZeroSet (t + Δ') ω = T'}) := by
      intro T'
      have hBT'_filt : @MeasurableSet Ω (⨆ j ∈ Finset.Iic (t + Δ'),
          MeasurableSpace.comap (vm.opinionZeroSet j) ⊤) (B ∩ {ω | vm.opinionZeroSet (t + Δ') ω = T'}) := by
        apply @MeasurableSet.inter _ _ _ _ (vm.fmeas_to_Asup hBt_meas)
        exact Measurable.of_comap_le
          (le_iSup₂_of_le (t + Δ') (Finset.mem_Iic.mpr le_rfl) le_rfl)
          (measurableSet_singleton T')
      rw [vm.A_markovProperty (t + Δ') S' (B ∩ {ω | vm.opinionZeroSet (t + Δ') ω = T'}) hBT'_filt]
      rw [setLIntegral_congr_fun (hBm.inter (hAset_meas (t + Δ') T'))
          (fun ω hω => by rw [hω.2])]
      rw [setLIntegral_const, mul_comm]
    simp_rw [hcM]
    -- Apply IH: μ(B∩{A(t+Δ')=T'}) = ∫⁻ ω in B, opinionProcess₂ G t Δ' (A t ω) T' ∂ μ
    simp_rw [ih]
    -- Pull constant stepDist₂ out of integral and commute ∑' with ∫⁻
    have hpull : ∀ T' : Finset V,
        (VoterModel.stepDist₂ G (t + Δ') T') S' *
            ∫⁻ (ω : Ω) in B, (VoterModel.opinionProcess₂ G t Δ' (vm.opinionZeroSet t ω)) T' ∂ vm.μ =
          ∫⁻ (ω : Ω) in B,
            (VoterModel.stepDist₂ G (t + Δ') T') S' *
              (VoterModel.opinionProcess₂ G t Δ' (vm.opinionZeroSet t ω)) T' ∂ vm.μ :=
      fun T' => (lintegral_const_mul _ (hmeas_op Δ' T')).symm
    trans (∑' T' : Finset V,
        ∫⁻ (ω : Ω) in B,
          (VoterModel.stepDist₂ G (t + Δ') T') S' *
            (VoterModel.opinionProcess₂ G t Δ' (vm.opinionZeroSet t ω)) T' ∂ vm.μ)
    · congr 1; ext T'; exact hpull T'
    · rw [← lintegral_tsum (fun T' => ((hmeas_op Δ' T').const_mul _).aemeasurable.restrict)]
      congr 1; ext ω; apply tsum_congr; intro T'; ring

/-! ### Per-fiber Markov constancy bridge

The proof of `condExp_const_voter_fiber` decomposes Ω (a.s.) into two
`ℱ_t`-measurable fibers, applies the iterated conditional Markov property
on each fiber, and assembles via `ae_of_ae_restrict_fiber_cover` (L59).

We have proved:
* The two-fiber pointwise cover (`fiber_cover_pointwise`).
* Measurability of each fiber in `ℱ_t` (`A_measurable_in_filtration`).
* Iterated marginal Markov property (`multistep_markov_filtration₂`).
* Assembly via L59 (`ae_of_ae_restrict_fiber_cover`).
* Per-fiber constancy (`hH38_per_fiber`): on each A-fiber `{A t = a}`,
  the conditional expectation equals the unconditional integral.
-/

/-! ### Kernel.traj-mediated bridge

We adopt the Mathlib Ionescu–Tulcea API
(`Mathlib.Probability.Kernel.IonescuTulcea.Traj`) to set up the bridge
from the one-step conditional Markov property `vm.A_markovProperty` to a
path-level factorization of `∫_B φ(T_next, S_{T_next}) dμ`.

The opinion-set values live in `Finset V`, which we equip locally with
the discrete (top) σ-algebra (matching the convention used elsewhere in
this file, e.g. `cylinder_markov_finite_tuple` at line ~162 which has
`@Measurable Ω (Finset V) mΩ ⊤ (vm.opinionZeroSet j)`).

The current proof skeleton routes through `cylinder_markov_finite_tuple`
(the finite-tuple cylinder factorization, already proved), with the
remaining substantive content packaged into `fiber_factorization_at_total`. -/

section KernelTrajBridge

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- Local discrete σ-algebra on `Finset V` for the kernel construction.
Matching the convention in this file's earlier proofs (codomain `⊤`). -/
private instance (priority := high) : MeasurableSpace (Finset V) := ⊤

/-- All sets in `Finset V` are measurable under the discrete σ-algebra. -/
private instance : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

variable {Ω : Type*} [MeasurableSpace Ω]

end KernelTrajBridge

/-! ### Helper lemmas for `fiber_factorization_at_total`

The following helpers structure the cylinder-enumeration proof:

* `minoritySet_complement_eq_of_no_tie` — definitional collapse of
  `minoritySet` on complement pairs at non-ties.
* `minoritySet_volume_eq` — `vol (minoritySet G k T)` depends only on
  `(vol T, vol (univ\T))` (in fact on the smaller of the two).
-/

/-! ### L88 helpers — path extension and cylinder set

Notation:
- A "post-anchor path" is `π : Fin (N - t) → Finset V`, representing the
  values `(vm.opinionZeroSet (t+1), vm.opinionZeroSet (t+2), …, vm.opinionZeroSet N)`.
- `extendPath a π : ℕ → Finset V` prepends `a` so we have
  `(extendPath a π) 0 = a` and `(extendPath a π) (k+1) = π k`
  (within the valid range), matching the shape expected by
  `cylinder_markov_finite_tuple`.
- `cylinderOf t π : Set Ω` is the cylinder
  `⋂ k : Fin (N - t), {ω | vm.opinionZeroSet (t + k.val + 1) ω = π k}`.
-/

end VoterModel

end

/-! ### LowerBound.Absorption.SeamCases -/

section

/-! ## Main results

The nine-row seam-witness table (`row4_witness` … `row9_witness`) and the
per-step arc-failure analysis: `contiguousArc_step_structure`,
`arc_fail_has_two_seam_events`, `arc_fail_per_step`, `arc_fail_event_le`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators


namespace TemporalGraph.VoterProcess.LowerBound

/-- Row 4 of the 9-row witness table in `contiguousArc_break_seam_mixed`:
    inactive/active parity, both seams `sub` ⇒ witness `(b - 1, m + 2)` (or `(0, p.z)` if `m + 2 > p.z`). -/
private theorem row4_witness {p : Params} {S S' : Finset (VertexSet p)}
    (b aL aR bm1 : Fin p.z) (m : ℕ) (hm_ge2 : 1 < m) (hm_lt : m < p.z)
    (arcVtx : ℕ → Fin p.z)
    (arcVtx_def : ∀ i, arcVtx i = ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩)
    (arcVtx_inj : ∀ {i k : ℕ}, i < p.z → k < p.z → arcVtx i = arcVtx k → i = k)
    (arcVtx_succ : ∀ i, arcVtx (i + 1) = arcVtx i + 1)
    (arcVtx_zero : arcVtx 0 = b)
    (arcVtx_pred_succ : arcVtx m.pred + 1 = arcVtx m)
    (arcIdx : Finset (Fin p.z))
    (arcVtx_mem_arcIdx : ∀ i, i < m → arcVtx i ∈ arcIdx)
    (harcIdx : ∀ c : Fin p.z, c ∈ arcIdx ↔ block p c ⊆ S)
    (harc_mem_iff : ∀ c : Fin p.z, c ∈ arcIdx ↔ ∃ i ∈ Finset.range m, c = arcVtx i)
    (succ_eq : ∀ a : Fin p.z, (⟨(a.val + 1) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = a + 1)
    (block_dichotomy_S' : ∀ c : Fin p.z, block p c ⊆ S' ∨ Disjoint (block p c) S')
    (interior_block_iff_S' : ∀ c : Fin p.z,
      c ≠ aL → c ≠ aL + 1 → c ≠ aR → c ≠ aR + 1 → (block p c ⊆ S' ↔ block p c ⊆ S))
    (build_arc_witness : ∀ (b' : Fin p.z) (m' : ℕ), m' ≤ p.z →
      (∀ c : Fin p.z, block p c ⊆ S' ↔
        ∃ i ∈ Finset.range m', c = ⟨(b'.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩) →
      IsContiguousArc p S')
    (haL_succ : aL + 1 = b) (haR_bm1 : aR = bm1)
    (bm1_eq_arcVtx : bm1 = arcVtx m.pred)
    (haL_sub : block p aL ∪ block p (aL + 1) ⊆ S')
    (haR_sub : block p aR ∪ block p (aR + 1) ⊆ S') :
    IsContiguousArc p S' := by
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ p.z := le_of_lt hm_lt
  have h1_mod : (1 : ℕ) % p.z = 1 := Nat.mod_eq_of_lt (by omega)
  have h_aL_sub_S' : block p aL ⊆ S' :=
    fun v hv => haL_sub (Finset.mem_union_left _ hv)
  have h_aL1_sub_S' : block p (aL + 1) ⊆ S' :=
    fun v hv => haL_sub (Finset.mem_union_right _ hv)
  have h_aR_sub_S' : block p aR ⊆ S' :=
    fun v hv => haR_sub (Finset.mem_union_left _ hv)
  have h_aR1_sub_S' : block p (aR + 1) ⊆ S' :=
    fun v hv => haR_sub (Finset.mem_union_right _ hv)
  -- arcVtx2 i := ⟨(aL.val + i) % p.z, _⟩
  let arcVtx2 : ℕ → Fin p.z := fun i => ⟨(aL.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩
  have arcVtx2_zero : arcVtx2 0 = aL := Fin.ext (by simp [arcVtx2, Nat.mod_eq_of_lt aL.isLt])
  have arcVtx2_one : arcVtx2 1 = aL + 1 := succ_eq aL
  have arcVtx2_succ : ∀ i, arcVtx2 (i + 1) = arcVtx2 i + 1 := by
    intro i
    rw [← succ_eq (arcVtx2 i)]
    apply Fin.ext
    show (aL.val + (i + 1)) % p.z = ((aL.val + i) % p.z + 1) % p.z
    have h1 : aL.val + (i + 1) = (aL.val + i) + 1 := by ring
    rw [h1, Nat.add_mod (aL.val + i) 1 p.z, h1_mod]
  have arcVtx2_shift : ∀ i, arcVtx2 (i + 1) = arcVtx i := by
    intro i
    induction i with
    | zero => rw [arcVtx2_one, haL_succ, ← arcVtx_zero]
    | succ k ih => rw [arcVtx2_succ (k + 1), ih, ← arcVtx_succ]
  by_cases hm_edge : m + 2 ≤ p.z
  · -- Standard case: witness (aL, m + 2)
    refine build_arc_witness aL (m + 2) hm_edge ?_
    intro c
    show block p c ⊆ S' ↔ ∃ i ∈ Finset.range (m + 2), c = arcVtx2 i
    refine ⟨?_, ?_⟩
    · intro hc_sub
      by_cases hcaL : c = aL
      · exact ⟨0, Finset.mem_range.mpr (by omega), by rw [hcaL]; exact arcVtx2_zero.symm⟩
      by_cases hcaL1 : c = aL + 1
      · exact ⟨1, Finset.mem_range.mpr (by omega), by rw [hcaL1]; exact arcVtx2_one.symm⟩
      by_cases hcaR : c = aR
      · refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
        have hmp : m.pred + 1 = m := Nat.succ_pred_eq_of_pos hm_pos
        rw [hcaR, haR_bm1, bm1_eq_arcVtx, ← arcVtx2_shift m.pred, hmp]
      by_cases hcaR1 : c = aR + 1
      · refine ⟨m + 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [hcaR1, haR_bm1, bm1_eq_arcVtx, arcVtx_pred_succ, ← arcVtx2_shift m]
      have hc_S : block p c ⊆ S :=
        (interior_block_iff_S' c hcaL hcaL1 hcaR hcaR1).mp hc_sub
      have hc_arc : c ∈ arcIdx := (harcIdx c).mpr hc_S
      obtain ⟨i, hi, rfl⟩ := (harc_mem_iff c).mp hc_arc
      rw [Finset.mem_range] at hi
      refine ⟨i + 1, Finset.mem_range.mpr (by omega), ?_⟩
      exact (arcVtx2_shift i).symm
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      by_cases h0 : i = 0
      · subst h0; rw [arcVtx2_zero]; exact h_aL_sub_S'
      by_cases h1 : i = 1
      · subst h1; rw [arcVtx2_one]; exact h_aL1_sub_S'
      by_cases h_m1 : i = m + 1
      · -- arcVtx2 (m+1) = arcVtx m = aR + 1
        subst h_m1
        rw [arcVtx2_shift, ← arcVtx_pred_succ, ← bm1_eq_arcVtx, ← haR_bm1]
        exact h_aR1_sub_S'
      have hi_pos : 1 ≤ i := by omega
      have hi_pred : i - 1 < m := by omega
      have hi_rw : i = (i - 1) + 1 := by omega
      rw [hi_rw, arcVtx2_shift]
      by_cases hci_R : arcVtx (i - 1) = aR
      · rw [hci_R]; exact h_aR_sub_S'
      have hci_arc : arcVtx (i - 1) ∈ arcIdx := arcVtx_mem_arcIdx (i - 1) hi_pred
      have hci_S : block p (arcVtx (i - 1)) ⊆ S := (harcIdx _).mp hci_arc
      have hizpz : i - 1 < p.z := Nat.lt_of_lt_of_le hi_pred hm_le
      have hci_L : arcVtx (i - 1) ≠ aL := by
        intro heq
        have h_succ : arcVtx (i - 1) + 1 = arcVtx 0 := by
          rw [arcVtx_zero, ← haL_succ, heq]
        have h_arc_i : arcVtx i = arcVtx (i - 1) + 1 := by
          have hi_rw : i = (i - 1) + 1 := by omega
          conv_lhs => rw [hi_rw]
          exact arcVtx_succ (i - 1)
        rw [← h_arc_i] at h_succ
        have hizpz' : i < p.z := Nat.lt_of_lt_of_le hi (by omega : m + 2 ≤ p.z)
        have : i = 0 := arcVtx_inj hizpz' p.hz_pos h_succ
        exact h0 this
      have hci_L1 : arcVtx (i - 1) ≠ aL + 1 := by
        intro heq
        rw [haL_succ] at heq
        have : arcVtx (i - 1) = arcVtx 0 := by rw [heq, arcVtx_zero]
        have h0_eq : i - 1 = 0 := arcVtx_inj hizpz p.hz_pos this
        exact h1 (by omega)
      have hci_R1 : arcVtx (i - 1) ≠ aR + 1 := by
        rw [haR_bm1, bm1_eq_arcVtx, arcVtx_pred_succ]; intro heq
        have : i - 1 = m := arcVtx_inj hizpz hm_lt heq
        omega
      exact (interior_block_iff_S' (arcVtx (i - 1)) hci_L hci_L1 hci_R hci_R1).mpr hci_S
  · -- Edge case: m + 2 > p.z, so m = p.z - 1. Show S' = Finset.univ.
    push Not at hm_edge
    have hm_eq : m = p.z - 1 := by omega
    -- Every block ⊆ S':
    -- arcVtx 0..arcVtx(m-1) are in S (via arcIdx) and seam aL covers block_(b-1)=aL and block_b=aL+1=arcVtx 0.
    -- Seam aR covers block_aR=arcVtx(m-1)=bm1 and block_(aR+1)=arcVtx m.
    -- arcVtx m = arcVtx (p.z - 1). Cyclically this is the "block before b" = aL!
    -- So {aL, aL+1, ..., aR+1} cyclically covers everything.
    -- We argue every block is in S' via the four boundary statuses + interior_block_iff_S'.
    have h_all_subS' : ∀ c : Fin p.z, block p c ⊆ S' := by
      intro c
      by_cases hcaL : c = aL
      · rw [hcaL]; exact h_aL_sub_S'
      by_cases hcaL1 : c = aL + 1
      · rw [hcaL1]; exact h_aL1_sub_S'
      by_cases hcaR : c = aR
      · rw [hcaR]; exact h_aR_sub_S'
      by_cases hcaR1 : c = aR + 1
      · rw [hcaR1]; exact h_aR1_sub_S'
      -- Interior: block c ⊆ S iff block c ⊆ S'. Need block c ⊆ S.
      -- c ∉ {aL, aL+1, aR, aR+1} ⊆ {aL, b, bm1, arcVtx m}.
      -- We argue c ∈ arcIdx. Since m = p.z - 1, arcIdx = {arcVtx 0, ..., arcVtx (p.z-2)},
      -- missing exactly one element: arcVtx (p.z-1).
      -- We need to show arcVtx (p.z-1) = aL (i.e., the missing block is aL = b-1).
      -- aL + 1 = b = arcVtx 0, so aL = arcVtx 0 - 1 cyclically. In Fin: aL = arcVtx (p.z - 1).
      have haL_arcVtx_z1 : aL = arcVtx (p.z - 1) := by
        -- aL + 1 = b and arcVtx (p.z - 1) + 1 = b cyclically.
        have h1 : aL + 1 = arcVtx (p.z - 1) + 1 := by
          rw [haL_succ]
          apply Fin.ext
          show b.val = (arcVtx (p.z - 1) + 1).val
          rw [← succ_eq (arcVtx (p.z - 1))]
          show b.val = ((arcVtx (p.z - 1)).val + 1) % p.z
          rw [arcVtx_def]
          show b.val = ((b.val + (p.z - 1)) % p.z + 1) % p.z
          have hbz : b.val < p.z := b.isLt
          -- (b + (p.z - 1)) % p.z is either b.val - 1 (if b ≥ 1) or p.z - 1 (if b = 0).
          -- Case 1: b.val ≥ 1. Then b + p.z - 1 ≥ p.z, so (b + p.z - 1) % p.z = b - 1.
          -- (b - 1 + 1) % p.z = b % p.z = b. ✓
          -- Case 2: b.val = 0. Then b + p.z - 1 = p.z - 1 < p.z, so (b + p.z - 1) % p.z = p.z - 1.
          -- (p.z - 1 + 1) % p.z = p.z % p.z = 0 = b. ✓
          by_cases hbpos : b.val ≥ 1
          · have h_inner : (b.val + (p.z - 1)) % p.z = b.val - 1 := by
              have h1 : b.val + (p.z - 1) = (b.val - 1) + p.z := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h_inner]
            have h_outer : (b.val - 1 + 1) % p.z = b.val := by
              have : b.val - 1 + 1 = b.val := by omega
              rw [this, Nat.mod_eq_of_lt hbz]
            exact h_outer.symm
          · push Not at hbpos
            have hb0 : b.val = 0 := by omega
            have h_inner : (b.val + (p.z - 1)) % p.z = p.z - 1 := by
              rw [hb0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [h_inner]
            have h_outer : (p.z - 1 + 1) % p.z = 0 := by
              have : p.z - 1 + 1 = p.z := by omega
              rw [this, Nat.mod_self]
            rw [h_outer, hb0]
        have heq : aL + 1 + (-1 : Fin p.z) = arcVtx (p.z - 1) + 1 + (-1 : Fin p.z) :=
          congrArg (· + (-1 : Fin p.z)) h1
        simpa [add_assoc] using heq
      -- So c ∈ {arcVtx 0, ..., arcVtx (p.z-1)} \ {aL} = arcIdx (since arcIdx misses only aL).
      -- Now c ≠ aL, so c = arcVtx i for some i < p.z - 1 = m, i.e., c ∈ arcIdx.
      have hc_S : block p c ⊆ S := by
        -- Use block_dichotomy_S': either block c ⊆ S' (then use interior_block_iff_S') or disjoint.
        -- Actually for our argument: block c ⊆ S iff c ∈ arcIdx. We show c ∈ arcIdx by exhaustion.
        rcases block_dichotomy_S' c with h | h
        · -- We want to show block c ⊆ S. Use interior_block_iff_S' since c is interior.
          exact (interior_block_iff_S' c hcaL hcaL1 hcaR hcaR1).mp h
        · -- block c disjoint S'. But we need block c ⊆ S' below. Need to derive contradiction.
          -- Argument: c ∉ {aL, aL+1, aR, aR+1}. Cyclically these four points and arcIdx cover everything when m = p.z - 1.
          -- Concretely: arcIdx = {arcVtx 0, ..., arcVtx (p.z-2)} (all except aL).
          -- {aL, aL+1, aR, aR+1} = {aL, arcVtx 0, arcVtx (m-1), arcVtx m}.
          -- Since m = p.z - 1, arcVtx m = arcVtx (p.z - 1) = aL.
          -- So {aL, aL+1, aR, aR+1} = {aL, arcVtx 0, arcVtx (p.z - 2), aL} = {aL, b, arcVtx (p.z - 2)}.
          -- arcIdx covers {arcVtx 0, ..., arcVtx (p.z - 2)}.
          -- Combined: every c is either aL or in arcIdx.
          -- If c ≠ aL, then c ∈ arcIdx, so block c ⊆ S.
          -- (Independent of haR_disj; ignore the false hypothesis.)
          exfalso
          have hc_arcIdx : c ∈ arcIdx := by
            -- Show c ∈ arcIdx for all c ≠ aL.
            -- Strategy: use that c = arcVtx j for some j < p.z, and j ≠ p.z - 1 (else c = aL).
            -- Then j < p.z - 1 = m, so c ∈ arcIdx.
            obtain ⟨j, hj_lt, hj_eq⟩ : ∃ j, j < p.z ∧ c = arcVtx j := by
              refine ⟨(c.val + p.z - b.val) % p.z, Nat.mod_lt _ p.hz_pos, ?_⟩
              apply Fin.ext
              rw [arcVtx_def]
              show c.val = (b.val + (c.val + p.z - b.val) % p.z) % p.z
              have hb : b.val < p.z := b.isLt
              have hcc : c.val < p.z := c.isLt
              rw [Nat.add_mod b.val _ p.z, Nat.mod_mod, ← Nat.add_mod]
              have heq2 : b.val + (c.val + p.z - b.val) = c.val + p.z := by omega
              rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hcc]
            rw [hj_eq] at hcaL
            have hj_ne : j ≠ p.z - 1 := by
              intro h
              apply hcaL
              rw [haL_arcVtx_z1, h]
            rw [hj_eq]
            refine (harc_mem_iff (arcVtx j)).mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
            omega
          have hc_S : block p c ⊆ S := (harcIdx c).mp hc_arcIdx
          -- Now block c ⊆ S. Combined with c ≠ aL, aL+1, aR, aR+1, interior_block_iff_S' gives block c ⊆ S'.
          -- But h : Disjoint (block c) S'. Contradiction.
          have hcS' := (interior_block_iff_S' c hcaL hcaL1 hcaR hcaR1).mpr hc_S
          obtain ⟨v, hv⟩ := (⟨_, (mem_block p c (c, ⟨0, p.hk_pos⟩)).mpr rfl⟩ :
            (block p c).Nonempty)
          exact (Finset.disjoint_left.mp h) hv (hcS' hv)
      exact (interior_block_iff_S' c hcaL hcaL1 hcaR hcaR1).mpr hc_S
    -- Witness: (⟨0, _⟩, p.z) with S' = univ.
    refine ⟨⟨0, p.hz_pos⟩, p.z, le_refl _, ?_⟩
    have hS'_univ : S' = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      exact h_all_subS' v.1 ((mem_block p v.1 v).mpr rfl)
    rw [hS'_univ]; symm
    apply Finset.eq_univ_of_forall; intro v
    refine Finset.mem_biUnion.mpr ⟨v.1.val, Finset.mem_range.mpr v.1.isLt, ?_⟩
    rw [mem_block]; apply Fin.ext
    show v.1.val = (0 + v.1.val) % p.z
    rw [Nat.zero_add, Nat.mod_eq_of_lt v.1.isLt]

/-- Row 7 of the 9-row witness table in `contiguousArc_break_seam_mixed`:
    inactive/active parity, both seams `disj` ⇒ witness `(b + 1, m - 2)`. -/
private theorem row7_witness {p : Params} {S S' : Finset (VertexSet p)}
    (b aL aR bm1 : Fin p.z) (m : ℕ) (hm_ge2 : 1 < m) (hm_lt : m < p.z)
    (arcVtx : ℕ → Fin p.z)
    (arcVtx_def : ∀ i, arcVtx i = ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩)
    (arcVtx_inj : ∀ {i k : ℕ}, i < p.z → k < p.z → arcVtx i = arcVtx k → i = k)
    (arcVtx_succ : ∀ i, arcVtx (i + 1) = arcVtx i + 1)
    (arcVtx_zero : arcVtx 0 = b)
    (arcVtx_pred_succ : arcVtx m.pred + 1 = arcVtx m)
    (arcIdx : Finset (Fin p.z))
    (arcVtx_mem_arcIdx : ∀ i, i < m → arcVtx i ∈ arcIdx)
    (harcIdx : ∀ c : Fin p.z, c ∈ arcIdx ↔ block p c ⊆ S)
    (harc_mem_iff : ∀ c : Fin p.z, c ∈ arcIdx ↔ ∃ i ∈ Finset.range m, c = arcVtx i)
    (interior_block_iff_S' : ∀ c : Fin p.z,
      c ≠ aL → c ≠ aL + 1 → c ≠ aR → c ≠ aR + 1 → (block p c ⊆ S' ↔ block p c ⊆ S))
    (build_arc_witness : ∀ (b' : Fin p.z) (m' : ℕ), m' ≤ p.z →
      (∀ c : Fin p.z, block p c ⊆ S' ↔
        ∃ i ∈ Finset.range m', c = ⟨(b'.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩) →
      IsContiguousArc p S')
    (haL_succ : aL + 1 = b) (haR_bm1 : aR = bm1)
    (bm1_eq_arcVtx : bm1 = arcVtx m.pred)
    (haL_disj : Disjoint (block p aL ∪ block p (aL + 1)) S')
    (haR_disj : Disjoint (block p aR ∪ block p (aR + 1)) S') :
    IsContiguousArc p S' := by
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ p.z := le_of_lt hm_lt
  have h1_mod : (1 : ℕ) % p.z = 1 := Nat.mod_eq_of_lt (by omega)
  have h_aL_ndj_S' : ¬ block p aL ⊆ S' := by
    intro hsub
    obtain ⟨v, hv⟩ := (⟨_, (mem_block p aL (aL, ⟨0, p.hk_pos⟩)).mpr rfl⟩ :
      (block p aL).Nonempty)
    exact (Finset.disjoint_left.mp haL_disj) (Finset.mem_union_left _ hv) (hsub hv)
  have h_aL1_ndj_S' : ¬ block p (aL + 1) ⊆ S' := by
    intro hsub
    obtain ⟨v, hv⟩ := (⟨_, (mem_block p (aL+1) (aL+1, ⟨0, p.hk_pos⟩)).mpr rfl⟩ :
      (block p (aL+1)).Nonempty)
    exact (Finset.disjoint_left.mp haL_disj) (Finset.mem_union_right _ hv) (hsub hv)
  have h_aR_ndj_S' : ¬ block p aR ⊆ S' := by
    intro hsub
    obtain ⟨v, hv⟩ := (⟨_, (mem_block p aR (aR, ⟨0, p.hk_pos⟩)).mpr rfl⟩ :
      (block p aR).Nonempty)
    exact (Finset.disjoint_left.mp haR_disj) (Finset.mem_union_left _ hv) (hsub hv)
  have h_aR1_ndj_S' : ¬ block p (aR + 1) ⊆ S' := by
    intro hsub
    obtain ⟨v, hv⟩ := (⟨_, (mem_block p (aR+1) (aR+1, ⟨0, p.hk_pos⟩)).mpr rfl⟩ :
      (block p (aR+1)).Nonempty)
    exact (Finset.disjoint_left.mp haR_disj) (Finset.mem_union_right _ hv) (hsub hv)
  refine build_arc_witness (b + 1) (m - 2) (by omega) ?_
  intro c
  have b1_eq_arcVtx : ∀ i, (⟨((b + 1).val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) =
      arcVtx (i + 1) := by
    intro i
    have h_b1_val : (b + 1 : Fin p.z).val = (b.val + 1) % p.z := by simp [Fin.val_add]
    apply Fin.ext
    show ((b + 1).val + i) % p.z = (arcVtx (i + 1)).val
    rw [arcVtx_def, h_b1_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    ring_nf
  show block p c ⊆ S' ↔ ∃ i ∈ Finset.range (m - 2), c =
      (⟨((b + 1).val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z)
  refine ⟨?_, ?_⟩
  · intro hc_sub
    by_cases hcaL : c = aL
    · exfalso; rw [hcaL] at hc_sub; exact h_aL_ndj_S' hc_sub
    by_cases hcaL1 : c = aL + 1
    · exfalso; rw [hcaL1] at hc_sub; exact h_aL1_ndj_S' hc_sub
    by_cases hcaR : c = aR
    · exfalso; rw [hcaR] at hc_sub; exact h_aR_ndj_S' hc_sub
    by_cases hcaR1 : c = aR + 1
    · exfalso; rw [hcaR1] at hc_sub; exact h_aR1_ndj_S' hc_sub
    -- Interior
    have hc_S : block p c ⊆ S :=
      (interior_block_iff_S' c hcaL hcaL1 hcaR hcaR1).mp hc_sub
    have hc_arc : c ∈ arcIdx := (harcIdx c).mpr hc_S
    obtain ⟨i, hi, rfl⟩ := (harc_mem_iff c).mp hc_arc
    rw [Finset.mem_range] at hi
    have hi_pos : 0 < i := by
      by_contra h0
      push Not at h0
      apply hcaL1
      rw [haL_succ, ← arcVtx_zero]
      have : i = 0 := by omega
      rw [this]
    have hi_ne_pred : i ≠ m.pred := by
      intro h
      apply hcaR
      rw [haR_bm1, bm1_eq_arcVtx, h]
    have hmp : m.pred = m - 1 := Nat.pred_eq_sub_one
    refine ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [b1_eq_arcVtx]
    congr 1
    omega
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [b1_eq_arcVtx]
    have hi_succ : i + 1 < m := by omega
    have hci_arc : arcVtx (i + 1) ∈ arcIdx := arcVtx_mem_arcIdx (i + 1) hi_succ
    have hci_S : block p (arcVtx (i + 1)) ⊆ S := (harcIdx _).mp hci_arc
    have hizpz : i + 1 < p.z := Nat.lt_of_lt_of_le hi_succ hm_le
    have h_L : arcVtx (i + 1) ≠ aL := by
      intro heq
      have hi2 : i + 2 < p.z := by omega
      have h_succ_arc : arcVtx (i + 1) + 1 = arcVtx 0 := by
        rw [arcVtx_zero, ← haL_succ, heq]
      have h_eq : arcVtx (i + 2) = arcVtx 0 := by
        rw [← arcVtx_succ (i + 1)] at h_succ_arc; exact h_succ_arc
      have : i + 2 = 0 := arcVtx_inj hi2 p.hz_pos h_eq
      omega
    have h_L1 : arcVtx (i + 1) ≠ aL + 1 := by
      intro heq
      rw [haL_succ] at heq
      have : arcVtx (i + 1) = arcVtx 0 := by rw [heq, arcVtx_zero]
      have : i + 1 = 0 := arcVtx_inj hizpz p.hz_pos this
      omega
    have h_R : arcVtx (i + 1) ≠ aR := by
      rw [haR_bm1, bm1_eq_arcVtx]; intro heq
      have hmpredz : m.pred < p.z := Nat.lt_of_le_of_lt (Nat.pred_le _) hm_lt
      have : i + 1 = m.pred := arcVtx_inj hizpz hmpredz heq
      have hmp : m.pred = m - 1 := Nat.pred_eq_sub_one
      omega
    have h_R1 : arcVtx (i + 1) ≠ aR + 1 := by
      rw [haR_bm1, bm1_eq_arcVtx, arcVtx_pred_succ]; intro heq
      have : i + 1 = m := arcVtx_inj hizpz hm_lt heq
      omega
    exact (interior_block_iff_S' (arcVtx (i + 1)) h_L h_L1 h_R h_R1).mpr hci_S

/-- Row 5 of the 9-row witness table in `contiguousArc_break_seam_mixed`:
    inactive/active parity, `haL=sub`, `haR=disj` ⇒ witness `(b - 1, m)`. -/
private theorem row5_witness {p : Params} {S S' : Finset (VertexSet p)}
    (b aL aR bm1 : Fin p.z) (m : ℕ) (hm_ge2 : 1 < m) (hm_lt : m < p.z)
    (arcVtx : ℕ → Fin p.z)
    (arcVtx_inj : ∀ {i k : ℕ}, i < p.z → k < p.z → arcVtx i = arcVtx k → i = k)
    (arcVtx_succ : ∀ i, arcVtx (i + 1) = arcVtx i + 1)
    (arcVtx_zero : arcVtx 0 = b)
    (arcVtx_pred_succ : arcVtx m.pred + 1 = arcVtx m)
    (arcIdx : Finset (Fin p.z))
    (arcVtx_mem_arcIdx : ∀ i, i < m → arcVtx i ∈ arcIdx)
    (harcIdx : ∀ c : Fin p.z, c ∈ arcIdx ↔ block p c ⊆ S)
    (harc_mem_iff : ∀ c : Fin p.z, c ∈ arcIdx ↔ ∃ i ∈ Finset.range m, c = arcVtx i)
    (succ_eq : ∀ a : Fin p.z, (⟨(a.val + 1) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = a + 1)
    (interior_block_iff_S' : ∀ c : Fin p.z,
      c ≠ aL → c ≠ aL + 1 → c ≠ aR → c ≠ aR + 1 → (block p c ⊆ S' ↔ block p c ⊆ S))
    (build_arc_witness : ∀ (b' : Fin p.z) (m' : ℕ), m' ≤ p.z →
      (∀ c : Fin p.z, block p c ⊆ S' ↔
        ∃ i ∈ Finset.range m', c = ⟨(b'.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩) →
      IsContiguousArc p S')
    (haL_succ : aL + 1 = b) (haR_bm1 : aR = bm1)
    (bm1_eq_arcVtx : bm1 = arcVtx m.pred)
    (haL_sub : block p aL ∪ block p (aL + 1) ⊆ S')
    (haR_disj : Disjoint (block p aR ∪ block p (aR + 1)) S') :
    IsContiguousArc p S' := by
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ p.z := le_of_lt hm_lt
  have h1_mod : (1 : ℕ) % p.z = 1 := Nat.mod_eq_of_lt (by omega)
  have h_aL_sub_S' : block p aL ⊆ S' :=
    fun v hv => haL_sub (Finset.mem_union_left _ hv)
  have h_aL1_sub_S' : block p (aL + 1) ⊆ S' :=
    fun v hv => haL_sub (Finset.mem_union_right _ hv)
  have h_aR_ndj_S' : ¬ block p aR ⊆ S' := by
    intro hsub
    obtain ⟨v, hv⟩ := (⟨_, (mem_block p aR (aR, ⟨0, p.hk_pos⟩)).mpr rfl⟩ :
      (block p aR).Nonempty)
    exact (Finset.disjoint_left.mp haR_disj) (Finset.mem_union_left _ hv) (hsub hv)
  have h_aR1_ndj_S' : ¬ block p (aR + 1) ⊆ S' := by
    intro hsub
    obtain ⟨v, hv⟩ := (⟨_, (mem_block p (aR+1) (aR+1, ⟨0, p.hk_pos⟩)).mpr rfl⟩ :
      (block p (aR+1)).Nonempty)
    exact (Finset.disjoint_left.mp haR_disj) (Finset.mem_union_right _ hv) (hsub hv)
  -- arcVtx2 i := ⟨(aL.val + i) % p.z, _⟩
  let arcVtx2 : ℕ → Fin p.z := fun i => ⟨(aL.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩
  have arcVtx2_zero : arcVtx2 0 = aL := Fin.ext (by simp [arcVtx2, Nat.mod_eq_of_lt aL.isLt])
  have arcVtx2_one : arcVtx2 1 = aL + 1 := succ_eq aL
  have arcVtx2_succ : ∀ i, arcVtx2 (i + 1) = arcVtx2 i + 1 := by
    intro i
    rw [← succ_eq (arcVtx2 i)]
    apply Fin.ext
    show (aL.val + (i + 1)) % p.z = ((aL.val + i) % p.z + 1) % p.z
    have h1 : aL.val + (i + 1) = (aL.val + i) + 1 := by ring
    rw [h1, Nat.add_mod (aL.val + i) 1 p.z, h1_mod]
  have arcVtx2_shift : ∀ i, arcVtx2 (i + 1) = arcVtx i := by
    intro i
    induction i with
    | zero => rw [arcVtx2_one, haL_succ, ← arcVtx_zero]
    | succ k ih => rw [arcVtx2_succ (k + 1), ih, ← arcVtx_succ]
  refine build_arc_witness aL m hm_le ?_
  intro c
  show block p c ⊆ S' ↔ ∃ i ∈ Finset.range m, c = arcVtx2 i
  refine ⟨?_, ?_⟩
  · intro hc_sub
    by_cases hcaR : c = aR
    · exfalso; rw [hcaR] at hc_sub; exact h_aR_ndj_S' hc_sub
    by_cases hcaR1 : c = aR + 1
    · exfalso; rw [hcaR1] at hc_sub; exact h_aR1_ndj_S' hc_sub
    by_cases hcaL : c = aL
    · exact ⟨0, Finset.mem_range.mpr hm_pos, by rw [hcaL]; exact arcVtx2_zero.symm⟩
    by_cases hcaL1 : c = aL + 1
    · exact ⟨1, Finset.mem_range.mpr (by omega), by rw [hcaL1]; exact arcVtx2_one.symm⟩
    have hc_S : block p c ⊆ S :=
      (interior_block_iff_S' c hcaL hcaL1 hcaR hcaR1).mp hc_sub
    have hc_arc : c ∈ arcIdx := (harcIdx c).mpr hc_S
    obtain ⟨i, hi, rfl⟩ := (harc_mem_iff c).mp hc_arc
    rw [Finset.mem_range] at hi
    -- arcVtx i ≠ aR means i ≠ m.pred, so i ≤ m - 2, so i + 1 ≤ m - 1 < m
    have hi_ne_pred : i ≠ m.pred := by
      intro h
      apply hcaR
      rw [haR_bm1, bm1_eq_arcVtx, h]
    have hmp : m.pred = m - 1 := Nat.pred_eq_sub_one
    refine ⟨i + 1, Finset.mem_range.mpr (by omega), ?_⟩
    exact (arcVtx2_shift i).symm
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    by_cases h0 : i = 0
    · subst h0; rw [arcVtx2_zero]; exact h_aL_sub_S'
    by_cases h1 : i = 1
    · subst h1; rw [arcVtx2_one]; exact h_aL1_sub_S'
    have hi_pos : 1 ≤ i := by omega
    have hi_pred : i - 1 < m - 1 := by omega
    have hi_pred' : i - 1 < m := by omega
    have hi_rw : i = (i - 1) + 1 := by omega
    rw [hi_rw, arcVtx2_shift]
    have hci_arc : arcVtx (i - 1) ∈ arcIdx := arcVtx_mem_arcIdx (i - 1) hi_pred'
    have hci_S : block p (arcVtx (i - 1)) ⊆ S := (harcIdx _).mp hci_arc
    have hizpz : i - 1 < p.z := Nat.lt_of_lt_of_le hi_pred' hm_le
    have hci_L : arcVtx (i - 1) ≠ aL := by
      intro heq
      have h_succ : arcVtx (i - 1) + 1 = arcVtx 0 := by
        rw [arcVtx_zero, ← haL_succ, heq]
      have h_arc_i : arcVtx i = arcVtx (i - 1) + 1 := by
        have hi_rw : i = (i - 1) + 1 := by omega
        conv_lhs => rw [hi_rw]
        exact arcVtx_succ (i - 1)
      rw [← h_arc_i] at h_succ
      have hizpz' : i < p.z := Nat.lt_of_lt_of_le hi hm_le
      have : i = 0 := arcVtx_inj hizpz' p.hz_pos h_succ
      exact h0 this
    have hci_L1 : arcVtx (i - 1) ≠ aL + 1 := by
      intro heq
      rw [haL_succ] at heq
      have : arcVtx (i - 1) = arcVtx 0 := by rw [heq, arcVtx_zero]
      have h0_eq : i - 1 = 0 := arcVtx_inj hizpz p.hz_pos this
      exact h1 (by omega)
    have hci_R : arcVtx (i - 1) ≠ aR := by
      rw [haR_bm1, bm1_eq_arcVtx]; intro heq
      have hmpredz : m.pred < p.z := Nat.lt_of_le_of_lt (Nat.pred_le _) hm_lt
      have : i - 1 = m.pred := arcVtx_inj hizpz hmpredz heq
      have hmp : m.pred = m - 1 := Nat.pred_eq_sub_one
      omega
    have hci_R1 : arcVtx (i - 1) ≠ aR + 1 := by
      rw [haR_bm1, bm1_eq_arcVtx, arcVtx_pred_succ]; intro heq
      have : i - 1 = m := arcVtx_inj hizpz hm_lt heq
      omega
    exact (interior_block_iff_S' (arcVtx (i - 1)) hci_L hci_L1 hci_R hci_R1).mpr hci_S

/-- Row 6 of the 9-row witness table in `contiguousArc_break_seam_mixed`:
    inactive/active parity, `haL=disj`, `haR=sub` ⇒ witness `(b + 1, m)`. -/
private theorem row6_witness {p : Params} {S S' : Finset (VertexSet p)}
    (b aL aR bm1 : Fin p.z) (m : ℕ) (hm_ge2 : 1 < m) (hm_lt : m < p.z)
    (arcVtx : ℕ → Fin p.z)
    (arcVtx_def : ∀ i, arcVtx i = ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩)
    (arcVtx_inj : ∀ {i k : ℕ}, i < p.z → k < p.z → arcVtx i = arcVtx k → i = k)
    (arcVtx_succ : ∀ i, arcVtx (i + 1) = arcVtx i + 1)
    (arcVtx_zero : arcVtx 0 = b)
    (arcVtx_pred_succ : arcVtx m.pred + 1 = arcVtx m)
    (arcIdx : Finset (Fin p.z))
    (arcVtx_mem_arcIdx : ∀ i, i < m → arcVtx i ∈ arcIdx)
    (harcIdx : ∀ c : Fin p.z, c ∈ arcIdx ↔ block p c ⊆ S)
    (harc_mem_iff : ∀ c : Fin p.z, c ∈ arcIdx ↔ ∃ i ∈ Finset.range m, c = arcVtx i)
    (interior_block_iff_S' : ∀ c : Fin p.z,
      c ≠ aL → c ≠ aL + 1 → c ≠ aR → c ≠ aR + 1 → (block p c ⊆ S' ↔ block p c ⊆ S))
    (build_arc_witness : ∀ (b' : Fin p.z) (m' : ℕ), m' ≤ p.z →
      (∀ c : Fin p.z, block p c ⊆ S' ↔
        ∃ i ∈ Finset.range m', c = ⟨(b'.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩) →
      IsContiguousArc p S')
    (haL_succ : aL + 1 = b) (haR_bm1 : aR = bm1)
    (bm1_eq_arcVtx : bm1 = arcVtx m.pred)
    (haL_disj : Disjoint (block p aL ∪ block p (aL + 1)) S')
    (haR_sub : block p aR ∪ block p (aR + 1) ⊆ S') :
    IsContiguousArc p S' := by
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ p.z := le_of_lt hm_lt
  have h1_mod : (1 : ℕ) % p.z = 1 := Nat.mod_eq_of_lt (by omega)
  have h_aL_ndj_S' : ¬ block p aL ⊆ S' := by
    intro hsub
    obtain ⟨v, hv⟩ := (⟨_, (mem_block p aL (aL, ⟨0, p.hk_pos⟩)).mpr rfl⟩ :
      (block p aL).Nonempty)
    exact (Finset.disjoint_left.mp haL_disj) (Finset.mem_union_left _ hv) (hsub hv)
  have h_aL1_ndj_S' : ¬ block p (aL + 1) ⊆ S' := by
    intro hsub
    obtain ⟨v, hv⟩ := (⟨_, (mem_block p (aL+1) (aL+1, ⟨0, p.hk_pos⟩)).mpr rfl⟩ :
      (block p (aL+1)).Nonempty)
    exact (Finset.disjoint_left.mp haL_disj) (Finset.mem_union_right _ hv) (hsub hv)
  have h_aR_sub_S' : block p aR ⊆ S' :=
    fun v hv => haR_sub (Finset.mem_union_left _ hv)
  have h_aR1_sub_S' : block p (aR + 1) ⊆ S' :=
    fun v hv => haR_sub (Finset.mem_union_right _ hv)
  refine build_arc_witness (b + 1) m hm_le ?_
  intro c
  have b1_eq_arcVtx : ∀ i, (⟨((b + 1).val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) =
      arcVtx (i + 1) := by
    intro i
    have h_b1_val : (b + 1 : Fin p.z).val = (b.val + 1) % p.z := by simp [Fin.val_add]
    apply Fin.ext
    show ((b + 1).val + i) % p.z = (arcVtx (i + 1)).val
    rw [arcVtx_def, h_b1_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    ring_nf
  show block p c ⊆ S' ↔ ∃ i ∈ Finset.range m, c =
      (⟨((b + 1).val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z)
  refine ⟨?_, ?_⟩
  · intro hc_sub
    by_cases hcaL : c = aL
    · exfalso; rw [hcaL] at hc_sub; exact h_aL_ndj_S' hc_sub
    by_cases hcaL1 : c = aL + 1
    · exfalso; rw [hcaL1] at hc_sub; exact h_aL1_ndj_S' hc_sub
    by_cases hcaR : c = aR
    · -- c = aR = bm1 = arcVtx (m-1). b1 index: i = m - 2.
      refine ⟨m - 2, Finset.mem_range.mpr (by omega), ?_⟩
      rw [hcaR, haR_bm1, bm1_eq_arcVtx, b1_eq_arcVtx]
      have hmp : m.pred = m - 2 + 1 := by
        have : m.pred = m - 1 := Nat.pred_eq_sub_one
        omega
      rw [hmp]
    by_cases hcaR1 : c = aR + 1
    · -- c = aR + 1 = arcVtx m. b1 index: i = m - 1.
      refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
      -- Goal: c = ⟨((b+1).val + (m-1))%p.z, _⟩
      -- We have c = aR + 1 = bm1 + 1 = arcVtx m.pred + 1 = arcVtx m
      -- And b1 m-1 = arcVtx ((m-1) + 1) = arcVtx m. ✓
      rw [hcaR1, haR_bm1, bm1_eq_arcVtx, arcVtx_pred_succ]
      rw [b1_eq_arcVtx]
      have hmp : m = m - 1 + 1 := by omega
      conv_lhs => rw [hmp]
    -- Interior
    have hc_S : block p c ⊆ S :=
      (interior_block_iff_S' c hcaL hcaL1 hcaR hcaR1).mp hc_sub
    have hc_arc : c ∈ arcIdx := (harcIdx c).mpr hc_S
    obtain ⟨i, hi, rfl⟩ := (harc_mem_iff c).mp hc_arc
    rw [Finset.mem_range] at hi
    have hi_pos : 0 < i := by
      by_contra h0
      push Not at h0
      apply hcaL1
      rw [haL_succ, ← arcVtx_zero]
      have : i = 0 := by omega
      rw [this]
    refine ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [b1_eq_arcVtx]
    congr 1
    omega
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [b1_eq_arcVtx]
    have hi_succ : i + 1 < m + 1 := by omega
    by_cases h_R : arcVtx (i + 1) = aR
    · rw [h_R]; exact h_aR_sub_S'
    by_cases h_R1 : arcVtx (i + 1) = aR + 1
    · rw [h_R1]; exact h_aR1_sub_S'
    -- arcVtx (i+1) ∈ arcIdx iff i+1 < m
    have hi_succ_lt_m : i + 1 < m := by
      by_contra hge
      push Not at hge
      -- i + 1 = m. Then arcVtx (i+1) = arcVtx m = aR + 1.
      have hi_eq : i + 1 = m := by omega
      apply h_R1
      rw [haR_bm1, bm1_eq_arcVtx, arcVtx_pred_succ]
      rw [hi_eq]
    have hci_arc : arcVtx (i + 1) ∈ arcIdx := arcVtx_mem_arcIdx (i + 1) hi_succ_lt_m
    have hci_S : block p (arcVtx (i + 1)) ⊆ S := (harcIdx _).mp hci_arc
    have hizpz : i + 1 < p.z := Nat.lt_of_lt_of_le hi_succ_lt_m hm_le
    have h_L : arcVtx (i + 1) ≠ aL := by
      intro heq
      have hi2 : i + 2 < p.z := by omega
      have h_succ_arc : arcVtx (i + 1) + 1 = arcVtx 0 := by
        rw [arcVtx_zero, ← haL_succ, heq]
      have h_eq : arcVtx (i + 2) = arcVtx 0 := by
        rw [← arcVtx_succ (i + 1)] at h_succ_arc
        exact h_succ_arc
      have : i + 2 = 0 := arcVtx_inj hi2 p.hz_pos h_eq
      omega
    have h_L1 : arcVtx (i + 1) ≠ aL + 1 := by
      intro heq
      rw [haL_succ] at heq
      have : arcVtx (i + 1) = arcVtx 0 := by rw [heq, arcVtx_zero]
      have : i + 1 = 0 := arcVtx_inj hizpz p.hz_pos this
      omega
    exact (interior_block_iff_S' (arcVtx (i + 1)) h_L h_L1 h_R h_R1).mpr hci_S

/-- Row 9 of the 9-row witness table in `contiguousArc_break_seam_mixed`:
    inactive/inactive parity, `haL=disj`, `haR=sub` ⇒ witness `(b + 1, m - 1)`. -/
private theorem row9_witness {p : Params} {S S' : Finset (VertexSet p)}
    (b aL aR bm1 : Fin p.z) (m : ℕ) (hm_ge2 : 1 < m) (hm_lt : m < p.z)
    (arcVtx : ℕ → Fin p.z)
    (arcVtx_def : ∀ i, arcVtx i = ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩)
    (arcVtx_inj : ∀ {i k : ℕ}, i < p.z → k < p.z → arcVtx i = arcVtx k → i = k)
    (arcVtx_succ : ∀ i, arcVtx (i + 1) = arcVtx i + 1)
    (arcVtx_zero : arcVtx 0 = b)
    (arcVtx_predpred_succ : arcVtx (m.pred - 1) + 1 = arcVtx m.pred)
    (arcIdx : Finset (Fin p.z))
    (arcVtx_mem_arcIdx : ∀ i, i < m → arcVtx i ∈ arcIdx)
    (harcIdx : ∀ c : Fin p.z, c ∈ arcIdx ↔ block p c ⊆ S)
    (harc_mem_iff : ∀ c : Fin p.z, c ∈ arcIdx ↔ ∃ i ∈ Finset.range m, c = arcVtx i)
    (interior_block_iff_S' : ∀ c : Fin p.z,
      c ≠ aL → c ≠ aL + 1 → c ≠ aR → c ≠ aR + 1 → (block p c ⊆ S' ↔ block p c ⊆ S))
    (build_arc_witness : ∀ (b' : Fin p.z) (m' : ℕ), m' ≤ p.z →
      (∀ c : Fin p.z, block p c ⊆ S' ↔
        ∃ i ∈ Finset.range m', c = ⟨(b'.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩) →
      IsContiguousArc p S')
    (haL_succ : aL + 1 = b) (haR_succ : aR + 1 = bm1)
    (bm1_eq_arcVtx : bm1 = arcVtx m.pred)
    (haL_disj : Disjoint (block p aL ∪ block p (aL + 1)) S')
    (haR_sub : block p aR ∪ block p (aR + 1) ⊆ S') :
    IsContiguousArc p S' := by
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ p.z := le_of_lt hm_lt
  have h1_mod : (1 : ℕ) % p.z = 1 := Nat.mod_eq_of_lt (by omega)
  have h_aL_ndj_S' : ¬ block p aL ⊆ S' := by
    intro hsub
    obtain ⟨v, hv⟩ := (⟨_, (mem_block p aL (aL, ⟨0, p.hk_pos⟩)).mpr rfl⟩ :
      (block p aL).Nonempty)
    exact (Finset.disjoint_left.mp haL_disj) (Finset.mem_union_left _ hv) (hsub hv)
  have h_aL1_ndj_S' : ¬ block p (aL + 1) ⊆ S' := by
    intro hsub
    obtain ⟨v, hv⟩ := (⟨_, (mem_block p (aL+1) (aL+1, ⟨0, p.hk_pos⟩)).mpr rfl⟩ :
      (block p (aL+1)).Nonempty)
    exact (Finset.disjoint_left.mp haL_disj) (Finset.mem_union_right _ hv) (hsub hv)
  have h_aR_sub_S' : block p aR ⊆ S' :=
    fun v hv => haR_sub (Finset.mem_union_left _ hv)
  have h_aR1_sub_S' : block p (aR + 1) ⊆ S' :=
    fun v hv => haR_sub (Finset.mem_union_right _ hv)
  -- aR = arcVtx (m.pred - 1)
  have haR_arcVtx : aR = arcVtx (m.pred - 1) := by
    have h1 : aR + 1 = arcVtx (m.pred - 1) + 1 := by
      rw [haR_succ, bm1_eq_arcVtx, arcVtx_predpred_succ]
    have heq : aR + 1 + (-1 : Fin p.z) = arcVtx (m.pred - 1) + 1 + (-1 : Fin p.z) :=
      congrArg (· + (-1 : Fin p.z)) h1
    simpa [add_assoc] using heq
  -- arcVtx_b1 i := ⟨((aL+1).val + i)%p.z, _⟩ (i.e., starting at b = aL+1)
  -- Show arcVtx_b1 i = arcVtx (i+1).
  -- m = 2 corner case: aR = arcVtx 0 = b = aL + 1, so block_aR ⊆ S' from haR_sub
  -- contradicts block_(aL+1) disj S' from haL_disj.
  -- For m ≥ 3, the construction proceeds normally.
  -- First, eliminate the m = 2 corner via direct contradiction:
  by_cases hm2 : m = 2
  · exfalso
    -- haR_arcVtx : aR = arcVtx (m.pred - 1) = arcVtx 0 = b.
    -- haL_succ : aL + 1 = b. So aR = aL + 1.
    have haR_eq_aL1 : aR = aL + 1 := by
      rw [haR_arcVtx]
      have hmp : m.pred - 1 = 0 := by
        have : m.pred = m - 1 := Nat.pred_eq_sub_one
        omega
      rw [hmp, arcVtx_zero, ← haL_succ]
    -- block_aR ⊆ S' but block_(aL+1) disj S'.
    have h_aL1_S' : block p (aL + 1) ⊆ S' := haR_eq_aL1 ▸ h_aR_sub_S'
    exact h_aL1_ndj_S' h_aL1_S'
  have hm_ge3 : 3 ≤ m := by omega
  refine build_arc_witness (b + 1) (m - 1) (by omega) ?_
  intro c
  -- Re-index: ⟨((b+1).val + i)%p.z, _⟩ = arcVtx (i + 1).
  have b1_eq_arcVtx : ∀ i, (⟨((b + 1).val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) =
      arcVtx (i + 1) := by
    intro i
    have h_b1_val : (b + 1 : Fin p.z).val = (b.val + 1) % p.z := by simp [Fin.val_add]
    apply Fin.ext
    show ((b + 1).val + i) % p.z = (arcVtx (i + 1)).val
    have arcVtx_succ_val : (arcVtx (i + 1)).val = (b.val + (i + 1)) % p.z := by
      rw [arcVtx_def]
    rw [arcVtx_succ_val, h_b1_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    ring_nf
  show block p c ⊆ S' ↔ ∃ i ∈ Finset.range (m - 1), c =
      (⟨((b + 1).val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z)
  refine ⟨?_, ?_⟩
  · intro hc_sub
    by_cases hcaL : c = aL
    · exfalso; rw [hcaL] at hc_sub; exact h_aL_ndj_S' hc_sub
    by_cases hcaL1 : c = aL + 1
    · exfalso; rw [hcaL1] at hc_sub; exact h_aL1_ndj_S' hc_sub
    by_cases hcaR : c = aR
    · -- c = aR = arcVtx (m.pred - 1) = arcVtx (m-2). b1 index: i s.t. arcVtx (i+1) = arcVtx (m-2),
      -- so i + 1 = m - 2, i.e., i = m - 3.
      refine ⟨m - 3, Finset.mem_range.mpr (by omega), ?_⟩
      rw [hcaR, haR_arcVtx, b1_eq_arcVtx]
      have hmp : m.pred - 1 = m - 3 + 1 := by
        have : m.pred = m - 1 := Nat.pred_eq_sub_one
        omega
      rw [hmp]
    by_cases hcaR1 : c = aR + 1
    · -- c = aR + 1 = bm1 = arcVtx (m-1). b1 index: i = m - 2.
      refine ⟨m - 2, Finset.mem_range.mpr (by omega), ?_⟩
      rw [hcaR1, haR_succ, bm1_eq_arcVtx, b1_eq_arcVtx]
      have hmp : m.pred = m - 2 + 1 := by
        have : m.pred = m - 1 := Nat.pred_eq_sub_one
        omega
      rw [hmp]
    -- Interior
    have hc_S : block p c ⊆ S :=
      (interior_block_iff_S' c hcaL hcaL1 hcaR hcaR1).mp hc_sub
    have hc_arc : c ∈ arcIdx := (harcIdx c).mpr hc_S
    obtain ⟨i, hi, rfl⟩ := (harc_mem_iff c).mp hc_arc
    rw [Finset.mem_range] at hi
    -- arcVtx i. We need to express c = arcVtx i = arcVtx_b1 (i - 1) = arcVtx_b1 j with j < m - 1.
    -- i ≠ 0 since c ≠ aL+1 = b = arcVtx 0.
    have hi_pos : 0 < i := by
      by_contra h0
      push Not at h0
      apply hcaL1
      rw [haL_succ, ← arcVtx_zero]
      have : i = 0 := by omega
      rw [this]
    refine ⟨i - 1, Finset.mem_range.mpr ?_, ?_⟩
    · -- i ≠ m - 1 (since c ≠ aR + 1 = bm1 = arcVtx (m-1))
      have hi_ne : i ≠ m - 1 := by
        intro h
        apply hcaR1
        rw [haR_succ, bm1_eq_arcVtx]
        have hmp : m.pred = m - 1 := Nat.pred_eq_sub_one
        rw [hmp, ← h]
      omega
    rw [b1_eq_arcVtx]
    congr 1
    omega
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [b1_eq_arcVtx]
    -- arcVtx (i+1), with i+1 ∈ [1, m-1]
    have hi_succ : i + 1 < m := by omega
    by_cases h_R : arcVtx (i + 1) = aR
    · rw [h_R]; exact h_aR_sub_S'
    by_cases h_R1 : arcVtx (i + 1) = aR + 1
    · rw [h_R1]; exact h_aR1_sub_S'
    have hci_arc : arcVtx (i + 1) ∈ arcIdx := arcVtx_mem_arcIdx (i + 1) hi_succ
    have hci_S : block p (arcVtx (i + 1)) ⊆ S := (harcIdx _).mp hci_arc
    have hizpz : i + 1 < p.z := Nat.lt_of_lt_of_le hi_succ hm_le
    have h_L : arcVtx (i + 1) ≠ aL := by
      intro heq
      -- aL = b - 1, but arcVtx (i+1) is at index i+1 ≥ 1. aL would correspond to arcVtx (p.z - 1).
      -- Argue: arcVtx (i+1) = aL = b + (-1). Then arcVtx (i+1) + 1 = b = arcVtx 0.
      -- arcVtx (i+1) + 1 = arcVtx (i+2). So arcVtx (i+2) = arcVtx 0 → i + 2 ≡ 0 (mod p.z).
      -- Since 0 ≤ i + 2 < p.z (i + 1 < p.z, but i + 2 might equal p.z), we need bound.
      -- Actually i + 2 ≤ m < p.z (since i + 1 ≤ m - 1 < m ≤ p.z - 1).
      have hi2 : i + 2 < p.z := by omega
      have h_succ_arc : arcVtx (i + 1) + 1 = arcVtx 0 := by
        rw [arcVtx_zero, ← haL_succ, heq]
      have h_eq : arcVtx (i + 2) = arcVtx 0 := by
        rw [← arcVtx_succ (i + 1)] at h_succ_arc
        exact h_succ_arc
      have : i + 2 = 0 := arcVtx_inj hi2 p.hz_pos h_eq
      omega
    have h_L1 : arcVtx (i + 1) ≠ aL + 1 := by
      intro heq
      rw [haL_succ] at heq
      have : arcVtx (i + 1) = arcVtx 0 := by rw [heq, arcVtx_zero]
      have : i + 1 = 0 := arcVtx_inj hizpz p.hz_pos this
      omega
    exact (interior_block_iff_S' (arcVtx (i + 1)) h_L h_L1 h_R h_R1).mpr hci_S

/-- Row 8 of the 9-row witness table in `contiguousArc_break_seam_mixed`:
    inactive/inactive parity, both seams `sub` ⇒ witness `(b - 1, m + 1)`.

All abstract data is passed as explicit parameters to escape the parent proof's
heartbeats budget. -/
private theorem row8_witness {p : Params} {S S' : Finset (VertexSet p)}
    (b aL aR bm1 : Fin p.z) (m : ℕ) (hm_ge2 : 1 < m) (hm_lt : m < p.z)
    (arcVtx : ℕ → Fin p.z)
    (arcVtx_inj : ∀ {i k : ℕ}, i < p.z → k < p.z → arcVtx i = arcVtx k → i = k)
    (arcVtx_succ : ∀ i, arcVtx (i + 1) = arcVtx i + 1)
    (arcVtx_zero : arcVtx 0 = b)
    (arcVtx_predpred_succ : arcVtx (m.pred - 1) + 1 = arcVtx m.pred)
    (arcIdx : Finset (Fin p.z))
    (arcVtx_mem_arcIdx : ∀ i, i < m → arcVtx i ∈ arcIdx)
    (harcIdx : ∀ c : Fin p.z, c ∈ arcIdx ↔ block p c ⊆ S)
    (harc_mem_iff : ∀ c : Fin p.z, c ∈ arcIdx ↔ ∃ i ∈ Finset.range m, c = arcVtx i)
    (succ_eq : ∀ a : Fin p.z, (⟨(a.val + 1) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = a + 1)
    (interior_block_iff_S' : ∀ c : Fin p.z,
      c ≠ aL → c ≠ aL + 1 → c ≠ aR → c ≠ aR + 1 → (block p c ⊆ S' ↔ block p c ⊆ S))
    (build_arc_witness : ∀ (b' : Fin p.z) (m' : ℕ), m' ≤ p.z →
      (∀ c : Fin p.z, block p c ⊆ S' ↔
        ∃ i ∈ Finset.range m', c = ⟨(b'.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩) →
      IsContiguousArc p S')
    (haL_succ : aL + 1 = b) (haR_succ : aR + 1 = bm1)
    (bm1_eq_arcVtx : bm1 = arcVtx m.pred)
    (haL_sub : block p aL ∪ block p (aL + 1) ⊆ S')
    (haR_sub : block p aR ∪ block p (aR + 1) ⊆ S') :
    IsContiguousArc p S' := by
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ p.z := le_of_lt hm_lt
  have h1_mod : (1 : ℕ) % p.z = 1 := Nat.mod_eq_of_lt (by omega)
  have h_aL_sub_S' : block p aL ⊆ S' :=
    fun v hv => haL_sub (Finset.mem_union_left _ hv)
  have h_aL1_sub_S' : block p (aL + 1) ⊆ S' :=
    fun v hv => haL_sub (Finset.mem_union_right _ hv)
  have h_aR_sub_S' : block p aR ⊆ S' :=
    fun v hv => haR_sub (Finset.mem_union_left _ hv)
  have h_aR1_sub_S' : block p (aR + 1) ⊆ S' :=
    fun v hv => haR_sub (Finset.mem_union_right _ hv)
  have haR_arcVtx : aR = arcVtx (m.pred - 1) := by
    have h1 : aR + 1 = arcVtx (m.pred - 1) + 1 := by
      rw [haR_succ, bm1_eq_arcVtx, arcVtx_predpred_succ]
    have heq : aR + 1 + (-1 : Fin p.z) = arcVtx (m.pred - 1) + 1 + (-1 : Fin p.z) :=
      congrArg (· + (-1 : Fin p.z)) h1
    simpa [add_assoc] using heq
  let arcVtx2 : ℕ → Fin p.z := fun i => ⟨(aL.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩
  have arcVtx2_zero : arcVtx2 0 = aL := Fin.ext (by simp [arcVtx2, Nat.mod_eq_of_lt aL.isLt])
  have arcVtx2_one : arcVtx2 1 = aL + 1 := succ_eq aL
  have arcVtx2_succ : ∀ i, arcVtx2 (i + 1) = arcVtx2 i + 1 := by
    intro i
    rw [← succ_eq (arcVtx2 i)]
    apply Fin.ext
    show (aL.val + (i + 1)) % p.z = ((aL.val + i) % p.z + 1) % p.z
    have h1 : aL.val + (i + 1) = (aL.val + i) + 1 := by ring
    rw [h1, Nat.add_mod (aL.val + i) 1 p.z, h1_mod]
  have arcVtx2_shift : ∀ i, arcVtx2 (i + 1) = arcVtx i := by
    intro i
    induction i with
    | zero => rw [arcVtx2_one, haL_succ, ← arcVtx_zero]
    | succ k ih => rw [arcVtx2_succ (k + 1), ih, ← arcVtx_succ]
  refine build_arc_witness aL (m + 1) (by omega) ?_
  intro c
  show block p c ⊆ S' ↔ ∃ i ∈ Finset.range (m + 1), c = arcVtx2 i
  refine ⟨?_, ?_⟩
  · intro hc_sub
    by_cases hcaL : c = aL
    · exact ⟨0, Finset.mem_range.mpr (by omega), by rw [hcaL]; exact arcVtx2_zero.symm⟩
    by_cases hcaL1 : c = aL + 1
    · exact ⟨1, Finset.mem_range.mpr (by omega), by rw [hcaL1]; exact arcVtx2_one.symm⟩
    by_cases hcaR : c = aR
    · refine ⟨m.pred, Finset.mem_range.mpr (by have := Nat.pred_le m; omega), ?_⟩
      have hmp : m.pred - 1 + 1 = m.pred := by
        have hp : m.pred = m - 1 := Nat.pred_eq_sub_one
        omega
      rw [hcaR, haR_arcVtx, ← arcVtx2_shift (m.pred - 1), hmp]
    by_cases hcaR1 : c = aR + 1
    · refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
      have hmp : m.pred + 1 = m := Nat.succ_pred_eq_of_pos hm_pos
      rw [hcaR1, haR_succ, bm1_eq_arcVtx, ← arcVtx2_shift m.pred, hmp]
    have hc_S : block p c ⊆ S :=
      (interior_block_iff_S' c hcaL hcaL1 hcaR hcaR1).mp hc_sub
    have hc_arc : c ∈ arcIdx := (harcIdx c).mpr hc_S
    obtain ⟨i, hi, rfl⟩ := (harc_mem_iff c).mp hc_arc
    rw [Finset.mem_range] at hi
    refine ⟨i + 1, Finset.mem_range.mpr (by omega), ?_⟩
    exact (arcVtx2_shift i).symm
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    by_cases h0 : i = 0
    · subst h0; rw [arcVtx2_zero]; exact h_aL_sub_S'
    by_cases h1 : i = 1
    · subst h1; rw [arcVtx2_one]; exact h_aL1_sub_S'
    have hi_pos : 1 ≤ i := by omega
    have hi_pred : i - 1 < m := by omega
    have hi_rw : i = (i - 1) + 1 := by omega
    rw [hi_rw, arcVtx2_shift]
    by_cases hci_R : arcVtx (i - 1) = aR
    · rw [hci_R]; exact h_aR_sub_S'
    by_cases hci_R1 : arcVtx (i - 1) = aR + 1
    · rw [hci_R1]; exact h_aR1_sub_S'
    have hci_arc : arcVtx (i - 1) ∈ arcIdx := arcVtx_mem_arcIdx (i - 1) hi_pred
    have hci_S : block p (arcVtx (i - 1)) ⊆ S := (harcIdx _).mp hci_arc
    have hizpz : i - 1 < p.z := Nat.lt_of_lt_of_le hi_pred hm_le
    have hci_L : arcVtx (i - 1) ≠ aL := by
      intro heq
      have h_succ : arcVtx (i - 1) + 1 = arcVtx 0 := by
        rw [arcVtx_zero, ← haL_succ, heq]
      have h_arc_i : arcVtx i = arcVtx (i - 1) + 1 := by
        have hi_rw : i = (i - 1) + 1 := by omega
        conv_lhs => rw [hi_rw]
        exact arcVtx_succ (i - 1)
      rw [← h_arc_i] at h_succ
      have hizpz' : i < p.z := Nat.lt_of_lt_of_le hi (by omega : m + 1 ≤ p.z)
      have : i = 0 := arcVtx_inj hizpz' p.hz_pos h_succ
      exact h0 this
    have hci_L1 : arcVtx (i - 1) ≠ aL + 1 := by
      intro heq
      rw [haL_succ] at heq
      have : arcVtx (i - 1) = arcVtx 0 := by rw [heq, arcVtx_zero]
      have h0_eq : i - 1 = 0 := arcVtx_inj hizpz p.hz_pos this
      exact h1 (by omega)
    exact (interior_block_iff_S' (arcVtx (i - 1)) hci_L hci_L1 hci_R hci_R1).mpr hci_S

private theorem zero_lt_sub_one_of_two_le {m : ℕ} (h : 2 ≤ m) : 0 < m - 1 := by omega

private theorem eq_two_of_le_and_sub_le {m : ℕ} (h1 : 2 ≤ m) (h2 : m - 1 ≤ 1) : m = 2 := by omega

private theorem pred_lt_of_pos {m : ℕ} (h : 0 < m) : m.pred < m := by
  have : m.pred = m - 1 := Nat.pred_eq_sub_one
  omega

private theorem pred_sub_one_lt_of_pos {m : ℕ} (h : 0 < m) : m.pred - 1 < m := by
  have : m.pred = m - 1 := Nat.pred_eq_sub_one
  omega

/-- Helper for `contiguousArc_step_structure`, part 2: arc-breakage localisation.

If a one-interval reachable `S'` is not a contiguous arc, then at least one of the
two boundary seam K_{2k}-cliques (anchors `aL`, `aR` of parity `j % 2`) is *mixed*
in `S'` — i.e., neither fully contained in `S'` nor disjoint from `S'`.

Mathematically: interior seam cliques start at consensus (all in `S` or all out)
and consensus is absorbing (`voterModel_empty/univ_absorbing` analog at the
clique level), so they remain at consensus in `S'`. Together with isolated-vertex
preservation, this means all blocks except possibly those in the boundary cliques
have the same fully-in / fully-out status as in `S`. If `S'` is not an arc, at
least one boundary clique must have lost the consensus that `S` has on it (or the
mixed arc-end blocks would have to align block-coherently, contradicting the
hypothesis that `S'` is not an arc).

Formalising this requires the same infrastructure as
`contiguousArc_blockCount_diff_le_two`, plus a structural argument that
"arc + ≤ 2 boundary clique deviations preserved as consensus ⇒ arc". Deferred. -/
private theorem contiguousArc_break_seam_mixed (p : Params) (j : ℕ)
    (S S' : Finset (VertexSet p)) (hS : IsContiguousArc p S)
    (_hop : VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S' ≠ 0)
    (_hS'_break : ¬IsContiguousArc p S') :
    let odd : Bool := decide (j % 2 = 1)
    let b := hS.choose
    let m := hS.choose_spec.choose
    let aL : Fin p.z := activeAnchor p odd b
    let aR : Fin p.z := activeAnchor p odd ⟨(b.val + m.pred) % p.z, Nat.mod_lt _ p.hz_pos⟩
    ¬(block p aL ∪ block p (aL + 1) ⊆ S' ∨
        Disjoint (block p aL ∪ block p (aL + 1) : Finset _) S') ∨
    ¬(block p aR ∪ block p (aR + 1) ⊆ S' ∨
        Disjoint (block p aR ∪ block p (aR + 1) : Finset _) S') := by
  -- By contradiction: assume both boundary seams at consensus in S'.
  -- All active interior seams are preserved at consensus by opinionProcess₂_consensus_preserved.
  -- Then every block has a definite status in S' (from its active seam).
  -- These blocks form a contiguous arc, contradicting _hS'_break.
  intro odd b m aL aR
  by_contra h
  push Not at h
  obtain ⟨haL_cons, haR_cons⟩ := h
  -- b and m are let-bound to hS.choose and hS.choose_spec.choose.
  -- Extract the witnesses: b = hS.choose, m = hS.choose_spec.choose
  obtain ⟨hm_le, hS_eq⟩ := hS.choose_spec.choose_spec
  -- Handle m = 0 (S = ∅): opinionProcess₂ ∅ T fixes at ∅, which is an arc.
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · -- m is let-bound; use rfl to equate m with its definition, then rewrite
    have hS_empty : S = ∅ := by
      have hm_rfl : m = hS.choose_spec.choose := rfl
      rw [hS_eq, ← hm_rfl, hm0]; simp
    rw [hS_empty, opinionProcess₂_empty_eq_pure, PMF.pure_apply] at _hop
    split_ifs at _hop with h
    · exact _hS'_break ⟨⟨0, p.hz_pos⟩, 0, Nat.zero_le _, by simp [← h]⟩
    · exact absurd rfl _hop
  -- Local helpers (same as contiguousArc_blockCount_diff_le_two)
  have local_block_ne : ∀ c : Fin p.z, (block p c).Nonempty :=
    fun c => ⟨(c, ⟨0, p.hk_pos⟩), (mem_block p c _).mpr rfl⟩
  have local_arc_dichotomy : ∀ c : Fin p.z, block p c ⊆ S ∨ Disjoint (block p c) S := by
    intro c
    by_cases hex : ∃ i ∈ Finset.range m,
        c = (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z)
    · left; obtain ⟨i, hi, hci⟩ := hex; intro v hv; rw [mem_block] at hv; rw [hS_eq]
      exact Finset.mem_biUnion.mpr ⟨i, hi, by rw [mem_block, hv, hci]⟩
    · right; refine Finset.disjoint_left.mpr fun v hvb hvS => hex ?_
      rw [hS_eq] at hvS; obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvS
      exact ⟨i, hi, by rw [mem_block] at hvb hvi; rw [← hvb, hvi]⟩
  have succ_eq : ∀ a : Fin p.z,
      (⟨(a.val + 1) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = a + 1 :=
    fun a => Fin.ext (by simp [Fin.val_add])
  have hmap_ne_S' : ∀ a : Fin p.z, a.val % 2 = j % 2 →
      VoterModel.opinionProcess₂ (staticCliqueGraph p.k) 0 p.T (cliqueRestrict p a S)
        (cliqueRestrict p a S') ≠ 0 := by
    intro a ha
    have hmarg := opinionProcess₂_clique_marginal p a j p.T (le_refl _) ha S
    have hpos : 0 < VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S' :=
      lt_of_le_of_ne zero_le (Ne.symm _hop)
    have hmap_ne : (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S).map
        (cliqueRestrict p a) (cliqueRestrict p a S') ≠ 0 := by
      rw [PMF.map_apply]; apply ne_of_gt; refine lt_of_lt_of_le hpos ?_
      have hle := ENNReal.le_tsum
        (f := fun a_1 => if cliqueRestrict p a S' = cliqueRestrict p a a_1 then
            VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S a_1 else 0) S'
      rw [if_pos rfl] at hle
      refine hle.trans (le_of_eq ?_); congr 1; ext; split_ifs <;> rfl
    rwa [← hmarg]
  have seam_disj_preserved : ∀ a : Fin p.z, a.val % 2 = j % 2 →
      Disjoint (block p a ∪ block p (a + 1)) S →
      Disjoint (block p a ∪ block p (a + 1)) S' := by
    intro a ha hdisj
    have hempty_cr : cliqueRestrict p a S = ∅ := by
      simp only [cliqueRestrict, cliqueFinset]
      rw [Finset.image_eq_empty]
      exact Finset.disjoint_iff_inter_eq_empty.mp hdisj.symm
    have hne := hmap_ne_S' a ha
    rw [hempty_cr, opinionProcess₂_empty_eq_pure, PMF.pure_apply] at hne
    have hempty_cr' : cliqueRestrict p a S' = ∅ := by
      split_ifs at hne with h; exact h; exact absurd rfl hne
    rw [Finset.disjoint_left]
    intro v hvseam hvS'
    have hmem := (mem_cliqueRestrict_iff p a S' v (by simp [cliqueFinset, hvseam])).mpr hvS'
    simp [hempty_cr'] at hmem
  have seam_sub_preserved : ∀ a : Fin p.z, a.val % 2 = j % 2 →
      block p a ∪ block p (a + 1) ⊆ S → block p a ∪ block p (a + 1) ⊆ S' := by
    intro a ha hfull
    have huniv_cr : cliqueRestrict p a S = Finset.univ := by
      simp only [cliqueRestrict, cliqueFinset]
      rw [show S ∩ (block p a ∪ block p (a + 1)) = block p a ∪ block p (a + 1) from
            Finset.inter_eq_right.mpr hfull]
      simpa [cliqueFinset] using cliqueFinset_image_eq_univ p a
    have hne := hmap_ne_S' a ha
    rw [huniv_cr, opinionProcess₂_univ_eq_pure, PMF.pure_apply] at hne
    have huniv_cr' : cliqueRestrict p a S' = Finset.univ := by
      split_ifs at hne with h; exact h; exact absurd rfl hne
    intro v hvseam
    exact (mem_cliqueRestrict_iff p a S' v (by simp [cliqueFinset, hvseam])).mp
      (huniv_cr' ▸ Finset.mem_univ _)
  -- Parity setup
  -- odd, aL, aR are already let-bound from the `intro` at the top
  -- (odd = decide (j%2=1), aL = activeAnchor p odd b, aR = activeAnchor p odd ...)
  -- haL_cons and haR_cons already use `a + 1` notation (not Fin.mk form)
  -- Step 3: all active seams at consensus in S'
  -- For interior active seams (≠ aL, aR): they are at consensus in S (arc),
  -- hence preserved by opinionProcess₂_consensus_preserved.
  -- For boundary active seams aL, aR: assumed by hypothesis.
  have all_active_cons : ∀ a : Fin p.z, a.val % 2 = j % 2 →
      block p a ∪ block p (a + 1) ⊆ S' ∨ Disjoint (block p a ∪ block p (a + 1) : Finset _) S' := by
    intro a ha
    by_cases haL_eq : a = aL
    · subst haL_eq; exact haL_cons
    by_cases haR_eq : a = aR
    · subst haR_eq; exact haR_cons
    -- Interior active seam a (≠ aL, aR): must be at consensus in S (arc structure).
    -- The interior seams lie entirely inside or outside the arc, hence at consensus.
    -- (Interior seams lie entirely inside or outside the arc.)
    have hcons_S : block p a ∪ block p (a + 1) ⊆ S ∨
        Disjoint (block p a ∪ block p (a + 1) : Finset _) S := by
      rcases local_arc_dichotomy a with ha_sub | ha_disj
      · rcases local_arc_dichotomy (a + 1) with ha1_sub | ha1_disj
        · -- Both in S: union ⊆ S
          exact Or.inl (Finset.union_subset ha_sub ha1_sub)
        · -- a ⊆ S, a+1 disjoint S: a is the last block of the arc → aR = a
          exfalso
          -- Extract arc index i such that a = ⟨(b+i)%p.z, _⟩
          obtain ⟨v, hv_a⟩ := local_block_ne a
          have hv_S : v ∈ S := ha_sub hv_a
          rw [hS_eq] at hv_S
          obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv_S
          rw [mem_block] at hvi hv_a
          -- v.1 = a (from hv_a) and v.1 = ⟨(b+i)%p.z,_⟩ (from hvi)
          have ha_eq : a = (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) :=
            hv_a.symm.trans hvi
          have him : i < m := Finset.mem_range.mp hi
          -- Show i = m.pred: if i+1 < m, block (a+1) ⊆ S, contradicting ha1_disj
          have hi_pred : i = m.pred := by
            by_contra hi_ne
            have hmpred : m.pred + 1 = m := Nat.succ_pred_eq_of_pos hm_pos
            have hi1 : i + 1 < m := by omega
            -- a+1 = ⟨(b+(i+1))%p.z, _⟩
            have ha1_eq : (a + 1 : Fin p.z) =
                (⟨(b.val + (i + 1)) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) := by
              apply Fin.ext
              have hav : a.val = (b.val + i) % p.z := congr_arg Fin.val ha_eq
              have hsucc : (a + 1 : Fin p.z).val = (a.val + 1) % p.z := by
                simp [Fin.val_add]
              rw [hsucc, hav]
              show ((b.val + i) % p.z + 1) % p.z = (b.val + (i + 1)) % p.z
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; ring_nf
            have ha1_sub' : block p (a + 1) ⊆ S := by
              intro w hw; rw [mem_block] at hw; rw [hS_eq]
              exact Finset.mem_biUnion.mpr ⟨i + 1, Finset.mem_range.mpr hi1,
                by rw [mem_block, hw, ha1_eq]⟩
            obtain ⟨w, hw⟩ := local_block_ne (a + 1)
            exact absurd (ha1_sub' hw) (Finset.disjoint_left.mp ha1_disj hw)
          -- aR = activeAnchor p odd a (since a = ⟨(b+m.pred)%p.z,_⟩ = the aR input)
          have ha_par : a.val % 2 = parityNat odd := by
            unfold parityNat odd
            rcases Nat.mod_two_eq_zero_or_one j with hj | hj
            · simp only [hj]; norm_num; omega
            · simp only [hj]; norm_num; omega
          have haR_eq_a : aR = a := by
            show activeAnchor p odd ⟨(b.val + m.pred) % p.z, _⟩ = a
            have heq : (⟨(b.val + m.pred) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = a :=
              Fin.ext (by rw [ha_eq, hi_pred])
            rw [heq]; simp only [activeAnchor, ha_par, ite_true]
          exact haR_eq haR_eq_a.symm
      · rcases local_arc_dichotomy (a + 1) with ha1_sub | ha1_disj
        · -- a disjoint S, a+1 ⊆ S: a+1 is the first block of the arc → aL = a
          exfalso
          -- Extract arc index i such that a+1 = ⟨(b+i)%p.z, _⟩
          obtain ⟨v, hv_a1⟩ := local_block_ne (a + 1)
          have hv_S : v ∈ S := ha1_sub hv_a1
          rw [hS_eq] at hv_S
          obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv_S
          rw [mem_block] at hvi hv_a1
          have ha1_eq : (a + 1 : Fin p.z) =
              (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) :=
            hv_a1.symm.trans hvi
          have him : i < m := Finset.mem_range.mp hi
          -- Show i = 0: if i > 0, block a ⊆ S contradicting ha_disj
          have hi0 : i = 0 := by
            by_contra hi_ne
            have hi1 : 0 < i := by omega
            -- a = ⟨(b+(i-1))%p.z, _⟩
            have ha_eq' : a = (⟨(b.val + (i - 1)) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) := by
              apply Fin.ext
              have ha1v : (a + 1 : Fin p.z).val = (b.val + i) % p.z :=
                congr_arg Fin.val ha1_eq
              have hsucc : (a + 1 : Fin p.z).val = (a.val + 1) % p.z := by
                simp [Fin.val_add]
              -- (a.val+1) ≡ (b.val+i) mod p.z
              have heqmod : a.val + 1 ≡ b.val + i [MOD p.z] := by
                exact hsucc.symm.trans ha1v
              -- So a ≡ b+i-1 mod p.z (subtract 1 from both sides)
              have hpred : a.val ≡ b.val + i - 1 [MOD p.z] :=
                Nat.ModEq.sub (Nat.le_add_left 1 a.val) (by omega) heqmod (Nat.ModEq.refl 1)
              -- Since a < p.z, a % p.z = a, so a = (b+i-1) % p.z
              have haz : a.val < p.z := a.isLt
              have hbili : b.val + (i - 1) = b.val + i - 1 := by omega
              rw [hbili]
              unfold Nat.ModEq at hpred
              rw [Nat.mod_eq_of_lt haz] at hpred
              exact hpred
            have ha_sub' : block p a ⊆ S := by
              intro w hw; rw [mem_block] at hw; rw [hS_eq]
              exact Finset.mem_biUnion.mpr ⟨i - 1, Finset.mem_range.mpr (by omega),
                by rw [mem_block, hw, ha_eq']⟩
            obtain ⟨w, hw⟩ := local_block_ne a
            exact absurd (ha_sub' hw) (Finset.disjoint_left.mp ha_disj hw)
          -- aL = activeAnchor p odd b = a
          have ha_par : a.val % 2 = parityNat odd := by
            unfold parityNat odd
            rcases Nat.mod_two_eq_zero_or_one j with hj | hj
            · simp only [hj]; norm_num; omega
            · simp only [hj]; norm_num; omega
          have haL_eq_a : aL = a := by
            -- b = a+1 since a+1 = ⟨(b+0)%p.z,_⟩ = b
            have hb_eq : b = (a + 1 : Fin p.z) := by
              have h0 : (⟨(b.val + 0) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = b :=
                Fin.ext (by simp [Nat.mod_eq_of_lt b.isLt])
              rw [hi0] at ha1_eq; exact (h0 ▸ ha1_eq).symm
            show activeAnchor p odd b = a
            rw [hb_eq]; simp only [activeAnchor]
            have ha1_par : (a + 1).val % 2 ≠ parityNat odd :=
              (parity_add_one_ne_parity_iff p odd a).mpr ha_par
            simp only [ha1_par, ite_false]
            abel
          exact haL_eq haL_eq_a.symm
        · -- Both disjoint S
          exact Or.inr (Finset.disjoint_union_left.mpr ⟨ha_disj, ha1_disj⟩)
    exact opinionProcess₂_consensus_preserved p a j ha S S' hcons_S _hop
  -- Step 4: every block has a definite status in S' (from its active seam).
  have block_dichotomy_S' : ∀ c : Fin p.z, block p c ⊆ S' ∨ Disjoint (block p c) S' := by
    intro c
    let a := activeAnchor p odd c
    have ha_par : a.val % 2 = j % 2 := activeAnchor_parity_jmod2 p j c
    have ha_parity : a.val % 2 = parityNat odd := by
      show (activeAnchor p odd c).val % 2 = parityNat odd
      unfold activeAnchor
      by_cases hi : c.val % 2 = parityNat odd
      · simp [hi]
      · have hsub : (c + (-1) + 1 : Fin p.z) = c := by simp [add_assoc]
        have hneq : ((c + (-1) + 1).val % 2 ≠ parityNat odd) := by simpa [hsub] using hi
        have hpred : (c + (-1)).val % 2 = parityNat odd :=
          (parity_add_one_ne_parity_iff p odd (c + (-1))).1 hneq
        simp [hi, hpred]
    have hc_or : c = a ∨ c = a + 1 :=
      (activeAnchor_eq_iff_eq_or_succ p odd a c ha_parity).mp rfl
    rcases all_active_cons a ha_par with hsub | hdisj
    · rcases hc_or with hca | hca1
      · left; rw [hca]; exact fun v hv => hsub (Finset.mem_union_left _ hv)
      · left; rw [hca1]; exact fun v hv => hsub (Finset.mem_union_right _ hv)
    · rcases hc_or with hca | hca1
      · right; rw [hca]; exact Finset.disjoint_left.mpr fun v hv =>
          (Finset.disjoint_left.mp hdisj) (Finset.mem_union_left _ hv)
      · right; rw [hca1]; exact Finset.disjoint_left.mpr fun v hv =>
          (Finset.disjoint_left.mp hdisj) (Finset.mem_union_right _ hv)
  -- Step 5: construct an IsContiguousArc witness for S'.
  -- The in-blocks of S' form a consecutive arc: active seams give pairs {a, a+1}.
  -- If seam a ⊆ S', both blocks a and a+1 are in; if disjoint, both out.
  -- The pairs are consecutive (even-spaced), so the in-blocks form a run of blocks.
  -- We construct the witness directly using b' = first in-block and m' = count.
  apply _hS'_break
  -- Define the set of in-block indices
  let inB := (Finset.univ : Finset (Fin p.z)).filter (fun c => block p c ⊆ S')
  -- S' = biUnion of blocks in inB
  have hS'_eq : S' = inB.biUnion (block p) := by
    ext v
    simp only [inB, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      rcases block_dichotomy_S' v.1 with hsub | hdisj
      · exact ⟨v.1, hsub, (mem_block p v.1 v).mpr rfl⟩
      · exact absurd hv (Finset.disjoint_left.mp hdisj ((mem_block p v.1 v).mpr rfl))
    · rintro ⟨c, hcsub, hvc⟩
      exact hcsub hvc
  -- Step 5a: pair-closure of inB:
  -- for any active anchor a (parity j%2), a ∈ inB ↔ a+1 ∈ inB.
  have pair_closed : ∀ a : Fin p.z, a.val % 2 = j % 2 →
      (a ∈ inB ↔ (a + 1) ∈ inB) := by
    intro a ha
    simp only [inB, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases all_active_cons a ha with hsub | hdisj
    · constructor
      · intro _; exact fun v hv => hsub (Finset.mem_union_right _ hv)
      · intro _; exact fun v hv => hsub (Finset.mem_union_left _ hv)
    · constructor
      · intro ha_sub
        exfalso
        obtain ⟨v, hv⟩ := local_block_ne a
        exact (Finset.disjoint_left.mp hdisj) (Finset.mem_union_left _ hv) (ha_sub hv)
      · intro ha1_sub
        exfalso
        obtain ⟨v, hv⟩ := local_block_ne (a + 1)
        exact (Finset.disjoint_left.mp hdisj) (Finset.mem_union_right _ hv) (ha1_sub hv)
  -- Step 5b: parity flip: if c has parity ≠ j%2, then c+1 has parity = j%2.
  have parity_flip : ∀ c : Fin p.z, ¬(c.val % 2 = j % 2) → (c + 1).val % 2 = j % 2 := by
    intro c hpar
    have hsucc : (c + 1 : Fin p.z).val % 2 = (c.val + 1) % 2 := by
      have : (c + 1 : Fin p.z).val = (c.val + 1) % p.z := by simp [Fin.val_add]
      rw [this, Nat.mod_mod_of_dvd _ p.hz_even]
    rcases Nat.mod_two_eq_zero_or_one c.val with hcv | hcv <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> omega
  -- Step 5c: no-holes: if c ∈ inB and c+2 ∈ inB, then c+1 ∈ inB.
  -- (Stated as: c+1+1 so Lean unifies the "+2" in Fin operations.)
  have no_holes : ∀ c : Fin p.z, c ∈ inB → (c + 1 + 1) ∈ inB → (c + 1) ∈ inB := by
    intro c hc hc2
    by_cases hpar : c.val % 2 = j % 2
    · exact (pair_closed c hpar).mp hc
    · exact (pair_closed (c + 1) (parity_flip c hpar)).mpr hc2
  -- Step 5d: show inB is a consecutive cyclic interval using the arc structure of S.
  -- For interior active seams (a ≠ aL, a ≠ aR), the pair is at consensus in S,
  -- so seam_sub/disj_preserved gives: a ∈ inB ↔ block p a ⊆ S.
  -- The arc structure makes inB consecutive; we exhibit a witness directly.
  --
  -- arcIdx: the set of block indices in S (= arcIdx from the biUnion definition of S).
  let arcIdx : Finset (Fin p.z) :=
    (Finset.range m).image fun i => (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z)
  have harcIdx : ∀ c : Fin p.z, c ∈ arcIdx ↔ block p c ⊆ S := by
    intro c
    simp only [arcIdx, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, hci⟩ v hv
      rw [mem_block] at hv; rw [hS_eq]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, by rw [mem_block, hv, hci]⟩
    · intro hcsub
      obtain ⟨v, hv⟩ := local_block_ne c
      have hvS : v ∈ S := hcsub hv
      rw [hS_eq] at hvS
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvS
      rw [mem_block] at hv hvi
      exact ⟨i, Finset.mem_range.mp hi, by rw [← hv]; exact hvi.symm⟩
  -- For interior active anchor a (a ≠ aL, a ≠ aR): a ∈ inB ↔ a ∈ arcIdx.
  have interior_eq : ∀ a : Fin p.z, a.val % 2 = j % 2 → a ≠ aL → a ≠ aR →
      (a ∈ inB ↔ a ∈ arcIdx) := by
    intro a ha haL_ne haR_ne
    simp only [inB, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [harcIdx]
    constructor
    · -- block a ⊆ S' → block a ⊆ S
      intro ha_sub'
      -- From local_arc_dichotomy: block a ⊆ S ∨ Disjoint (block a) S.
      -- If disjoint: need to derive contradiction.
      rcases local_arc_dichotomy a with ha_sub | ha_disj
      · exact ha_sub
      · -- block a disjoint S.
        -- Subcase: block (a+1) ⊆ S → a = aL (would contradict haL_ne).
        rcases local_arc_dichotomy (a + 1) with ha1_sub | ha1_disj
        · -- a disjoint S, a+1 ⊆ S → (same arg as in all_active_cons) a = aL
          exfalso
          obtain ⟨v, hv_a1⟩ := local_block_ne (a + 1)
          have hv_S : v ∈ S := ha1_sub hv_a1
          rw [hS_eq] at hv_S
          obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv_S
          rw [mem_block] at hvi hv_a1
          have ha1_eq : (a + 1 : Fin p.z) =
              (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) := hv_a1.symm.trans hvi
          have him : i < m := Finset.mem_range.mp hi
          have hi0 : i = 0 := by
            by_contra hi_ne
            have hi1 : 0 < i := Nat.pos_of_ne_zero hi_ne
            have ha_eq' : a = (⟨(b.val + (i - 1)) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) := by
              apply Fin.ext
              have ha1v : (a + 1 : Fin p.z).val = (b.val + i) % p.z :=
                congr_arg Fin.val ha1_eq
              have hsucc : (a + 1 : Fin p.z).val = (a.val + 1) % p.z := by simp [Fin.val_add]
              have heqmod : a.val + 1 ≡ b.val + i [MOD p.z] := by
                exact hsucc.symm.trans ha1v
              have hpred : a.val ≡ b.val + i - 1 [MOD p.z] :=
                Nat.ModEq.sub (Nat.le_add_left 1 a.val) (by omega) heqmod (Nat.ModEq.refl 1)
              have haz : a.val < p.z := a.isLt
              have hbili : b.val + (i - 1) = b.val + i - 1 := by omega
              rw [hbili]; unfold Nat.ModEq at hpred
              rw [Nat.mod_eq_of_lt haz] at hpred; exact hpred
            have ha_sub' : block p a ⊆ S := by
              intro w hw; rw [mem_block] at hw; rw [hS_eq]
              exact Finset.mem_biUnion.mpr ⟨i - 1, Finset.mem_range.mpr (by omega),
                by rw [mem_block, hw, ha_eq']⟩
            obtain ⟨w, hw⟩ := local_block_ne a
            exact absurd (ha_sub' hw) (Finset.disjoint_left.mp ha_disj hw)
          -- i = 0, so a+1 = b. Then aL = activeAnchor p odd b = activeAnchor p odd (a+1).
          have ha_par : a.val % 2 = parityNat odd := by
            unfold parityNat odd
            rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
              simp only [hj] <;> norm_num <;> omega
          have haL_eq_a : aL = a := by
            have hb_eq : b = (a + 1 : Fin p.z) := by
              have h0 : (⟨(b.val + 0) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = b :=
                Fin.ext (by simp [Nat.mod_eq_of_lt b.isLt])
              rw [hi0] at ha1_eq; exact (h0 ▸ ha1_eq).symm
            show activeAnchor p odd b = a
            rw [hb_eq]; simp only [activeAnchor]
            have ha1_par : (a + 1).val % 2 ≠ parityNat odd :=
              (parity_add_one_ne_parity_iff p odd a).mpr ha_par
            simp only [ha1_par, ite_false]; abel
          exact haL_ne haL_eq_a.symm
        · -- both a and a+1 disjoint S → pair disjoint S → seam_disj_preserved → pair disj S'
          have hdisj_S : Disjoint (block p a ∪ block p (a + 1)) S :=
            Finset.disjoint_union_left.mpr ⟨ha_disj, ha1_disj⟩
          have hdisj_S' := seam_disj_preserved a ha hdisj_S
          exfalso
          obtain ⟨v, hv⟩ := local_block_ne a
          exact (Finset.disjoint_left.mp hdisj_S') (Finset.mem_union_left _ hv) (ha_sub' hv)
    · -- block a ⊆ S → block a ⊆ S'
      intro ha_sub
      -- For interior a (a ≠ aR): block (a+1) ⊆ S too (else a = aR).
      have ha1_sub : block p (a + 1) ⊆ S := by
        rcases local_arc_dichotomy (a + 1) with h | h
        · exact h
        · exfalso
          obtain ⟨v, hv_a⟩ := local_block_ne a
          have hv_S : v ∈ S := ha_sub hv_a
          rw [hS_eq] at hv_S
          obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv_S
          rw [mem_block] at hvi hv_a
          have ha_eq : a = (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) :=
            hv_a.symm.trans hvi
          have him : i < m := Finset.mem_range.mp hi
          have hi_pred : i = m.pred := by
            by_contra hi_ne
            have hmpred : m.pred + 1 = m := Nat.succ_pred_eq_of_pos hm_pos
            have hi1 : i + 1 < m := by omega
            have ha1_eq : (a + 1 : Fin p.z) =
                (⟨(b.val + (i + 1)) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) := by
              apply Fin.ext
              have hav : a.val = (b.val + i) % p.z := congr_arg Fin.val ha_eq
              have hsucc : (a + 1 : Fin p.z).val = (a.val + 1) % p.z := by simp [Fin.val_add]
              rw [hsucc, hav]
              show ((b.val + i) % p.z + 1) % p.z = (b.val + (i + 1)) % p.z
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; ring_nf
            have ha1_sub' : block p (a + 1) ⊆ S := by
              intro w hw; rw [mem_block] at hw; rw [hS_eq]
              exact Finset.mem_biUnion.mpr ⟨i + 1, Finset.mem_range.mpr hi1,
                by rw [mem_block, hw, ha1_eq]⟩
            obtain ⟨w, hw⟩ := local_block_ne (a + 1)
            exact absurd (ha1_sub' hw) (Finset.disjoint_left.mp h hw)
          -- a = b + m.pred → aR = a.
          have ha_par : a.val % 2 = parityNat odd := by
            unfold parityNat odd
            rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
              simp only [hj] <;> norm_num <;> omega
          have haR_eq_a : aR = a := by
            show activeAnchor p odd ⟨(b.val + m.pred) % p.z, _⟩ = a
            have heq : (⟨(b.val + m.pred) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = a :=
              Fin.ext (by rw [ha_eq, hi_pred])
            rw [heq]; simp only [activeAnchor, ha_par, ite_true]
          exact haR_ne haR_eq_a.symm
      -- pair ⊆ S → seam_sub_preserved → pair ⊆ S'
      have hpair_sub : block p a ∪ block p (a + 1) ⊆ S :=
        Finset.union_subset ha_sub ha1_sub
      have hpair_sub' := seam_sub_preserved a ha hpair_sub
      exact fun v hv => hpair_sub' (Finset.mem_union_left _ hv)
  -- Step 5e: handle m = p.z (S = univ → S' = univ, an arc).
  by_cases hm_full : m = p.z
  · -- S = univ
    have hS_univ : S = Finset.univ := by
      apply Finset.eq_univ_of_forall; intro v; rw [hS_eq]
      let i := (v.1.val + p.z - b.val) % p.z
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr ?_, ?_⟩
      · show i < m; rw [hm_full]; exact Nat.mod_lt _ p.hz_pos
      · rw [mem_block]; apply Fin.ext
        show v.1.val = (b.val + i) % p.z
        simp only [i]
        have hbz : b.val < p.z := b.isLt
        have hvz : v.1.val < p.z := v.1.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : b.val + (v.1.val + p.z - b.val) = v.1.val + p.z := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hvz]
    -- All blocks in S → all active seams ⊆ S → seam_sub_preserved → all blocks in S'.
    -- So S' = univ.
    have hS'_univ : S' = Finset.univ := by
      apply Finset.eq_univ_of_forall; intro v
      have hv_S : v ∈ S := hS_univ ▸ Finset.mem_univ _
      let a := activeAnchor p odd v.1
      have ha_par : a.val % 2 = j % 2 := activeAnchor_parity_jmod2 p j v.1
      have ha_parity : a.val % 2 = parityNat odd := by
        show (activeAnchor p odd v.1).val % 2 = parityNat odd
        exact activeAnchor_parity p odd v.1
      have hc_or : v.1 = a ∨ v.1 = a + 1 :=
        (activeAnchor_eq_iff_eq_or_succ p odd a v.1 ha_parity).mp rfl
      have hpair_sub : block p a ∪ block p (a + 1) ⊆ S :=
        fun w _ => hS_univ ▸ Finset.mem_univ _
      have hpair_sub' := seam_sub_preserved a ha_par hpair_sub
      rcases hc_or with h | h
      · exact hpair_sub' (Finset.mem_union_left _ ((mem_block p a v).mpr h))
      · exact hpair_sub' (Finset.mem_union_right _ ((mem_block p (a + 1) v).mpr h))
    exact ⟨⟨0, p.hz_pos⟩, p.z, le_refl _, by
      rw [hS'_univ]; symm
      apply Finset.eq_univ_of_forall; intro v
      refine Finset.mem_biUnion.mpr ⟨v.1.val, Finset.mem_range.mpr v.1.isLt, ?_⟩
      rw [mem_block]; apply Fin.ext
      show v.1.val = (0 + v.1.val) % p.z
      rw [Nat.zero_add, Nat.mod_eq_of_lt v.1.isLt]⟩
  -- Main case: 1 ≤ m < p.z. We construct an explicit `(b', m')` witness per case row.
  have hm_lt : m < p.z := lt_of_le_of_ne hm_le hm_full
  have hpz_two_le : 2 ≤ p.z := p.hz_two_le
  have h1_mod : (1 : ℕ) % p.z = 1 := Nat.mod_eq_of_lt (by omega)
  -- arcVtx: i-th cyclic block index starting at b. arcVtx 0 = b; arcVtx_succ; arcVtx_inj.
  let arcVtx : ℕ → Fin p.z := fun i => ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩
  have arcVtx_zero : arcVtx 0 = b :=
    Fin.ext (by simp [arcVtx, Nat.mod_eq_of_lt b.isLt])
  have hb_idx0 : (⟨(b.val + 0) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = b := arcVtx_zero
  -- Step (b): characterize `block p c ⊆ S'` for c outside the boundary set {aL, aL+1, aR, aR+1}.
  have interior_block_iff_S' : ∀ c : Fin p.z,
      c ≠ aL → c ≠ aL + 1 → c ≠ aR → c ≠ aR + 1 →
      (block p c ⊆ S' ↔ block p c ⊆ S) := by
    intro c hcL hcL1 hcR hcR1
    by_cases hc_par : c.val % 2 = j % 2
    · have hiff : c ∈ inB ↔ c ∈ arcIdx := interior_eq c hc_par hcL hcR
      simp only [inB, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      rw [harcIdx] at hiff; exact hiff
    · set a : Fin p.z := c + (-1 : Fin p.z) with ha_def
      have ha_succ : a + 1 = c := by simp [ha_def, add_assoc]
      have ha_par : a.val % 2 = j % 2 := by
        by_contra hne
        have : (a + 1).val % 2 = j % 2 := parity_flip a hne
        rw [ha_succ] at this; exact hc_par this
      have ha_ne_aL : a ≠ aL := fun h => hcL1 (by rw [← ha_succ, h])
      have ha_ne_aR : a ≠ aR := fun h => hcR1 (by rw [← ha_succ, h])
      have hpair_S' : (block p a ⊆ S') ↔ (block p c ⊆ S') := by
        have hpc := pair_closed a ha_par
        simp only [inB, Finset.mem_filter, Finset.mem_univ, true_and] at hpc
        rw [← ha_succ]; exact hpc
      have h_a_iff : (block p a ⊆ S') ↔ (block p a ⊆ S) := by
        have hint := interior_eq a ha_par ha_ne_aL ha_ne_aR
        simp only [inB, Finset.mem_filter, Finset.mem_univ, true_and] at hint
        rw [harcIdx] at hint; exact hint
      -- S-side consensus at the active interior pair {a, a+1}: derive from `local_arc_dichotomy`
      -- and exclusion of aL/aR (the active "boundary" anchors).
      have hpair_S : (block p a ⊆ S) ↔ (block p (a + 1) ⊆ S) := by
        rcases local_arc_dichotomy a with ha_subS | ha_disjS
        · rcases local_arc_dichotomy (a + 1) with ha1_subS | ha1_disjS
          · exact ⟨fun _ => ha1_subS, fun _ => ha_subS⟩
          · -- block a ⊆ S, block (a+1) disjoint S: would force aR = a, contradiction.
            exfalso
            obtain ⟨v, hv_a⟩ := local_block_ne a
            have hv_S : v ∈ S := ha_subS hv_a
            rw [hS_eq] at hv_S
            obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv_S
            rw [mem_block] at hvi hv_a
            have ha_eq : a = (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) :=
              hv_a.symm.trans hvi
            have him : i < m := Finset.mem_range.mp hi
            have hi_pred : i = m.pred := by
              by_contra hi_ne
              have hmpred : m.pred + 1 = m := Nat.succ_pred_eq_of_pos hm_pos
              have hi1 : i + 1 < m := by omega
              have ha1_eq : (a + 1 : Fin p.z) =
                  (⟨(b.val + (i + 1)) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) := by
                apply Fin.ext
                have hav : a.val = (b.val + i) % p.z := congr_arg Fin.val ha_eq
                have hsucc' : (a + 1 : Fin p.z).val = (a.val + 1) % p.z := by simp [Fin.val_add]
                rw [hsucc', hav]
                show ((b.val + i) % p.z + 1) % p.z = (b.val + (i + 1)) % p.z
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; ring_nf
              have ha1_subS' : block p (a + 1) ⊆ S := by
                intro w hw; rw [mem_block] at hw; rw [hS_eq]
                exact Finset.mem_biUnion.mpr ⟨i + 1, Finset.mem_range.mpr hi1,
                  by rw [mem_block, hw, ha1_eq]⟩
              obtain ⟨w, hw⟩ := local_block_ne (a + 1)
              exact absurd (ha1_subS' hw) (Finset.disjoint_left.mp ha1_disjS hw)
            have ha_p : a.val % 2 = parityNat odd := by
              unfold parityNat odd
              rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
                simp only [hj] <;> norm_num <;> omega
            have haR_eq_a : aR = a := by
              show activeAnchor p odd ⟨(b.val + m.pred) % p.z, _⟩ = a
              have heq : (⟨(b.val + m.pred) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = a :=
                Fin.ext (by rw [ha_eq, hi_pred])
              rw [heq]; simp only [activeAnchor, ha_p, ite_true]
            exact ha_ne_aR haR_eq_a.symm
        · rcases local_arc_dichotomy (a + 1) with ha1_subS | ha1_disjS
          · -- block a disjoint S, block (a+1) ⊆ S: would force aL = a, contradiction.
            exfalso
            obtain ⟨v, hv_a1⟩ := local_block_ne (a + 1)
            have hv_S : v ∈ S := ha1_subS hv_a1
            rw [hS_eq] at hv_S
            obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv_S
            rw [mem_block] at hvi hv_a1
            have ha1_eq : (a + 1 : Fin p.z) =
                (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) :=
              hv_a1.symm.trans hvi
            have him : i < m := Finset.mem_range.mp hi
            have hi0 : i = 0 := by
              by_contra hi_ne
              have hi1 : 0 < i := Nat.pos_of_ne_zero hi_ne
              have ha_eq' : a = (⟨(b.val + (i - 1)) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) := by
                apply Fin.ext
                have ha1v : (a + 1 : Fin p.z).val = (b.val + i) % p.z :=
                  congr_arg Fin.val ha1_eq
                have hsucc' : (a + 1 : Fin p.z).val = (a.val + 1) % p.z := by simp [Fin.val_add]
                have heqmod : a.val + 1 ≡ b.val + i [MOD p.z] := by
                  exact hsucc'.symm.trans ha1v
                have hpred : a.val ≡ b.val + i - 1 [MOD p.z] :=
                  Nat.ModEq.sub (Nat.le_add_left 1 a.val) (by omega) heqmod (Nat.ModEq.refl 1)
                have haz : a.val < p.z := a.isLt
                have hbili : b.val + (i - 1) = b.val + i - 1 := by omega
                rw [hbili]; unfold Nat.ModEq at hpred
                rw [Nat.mod_eq_of_lt haz] at hpred; exact hpred
              have ha_subS' : block p a ⊆ S := by
                intro w hw; rw [mem_block] at hw; rw [hS_eq]
                exact Finset.mem_biUnion.mpr ⟨i - 1, Finset.mem_range.mpr (by omega),
                  by rw [mem_block, hw, ha_eq']⟩
              obtain ⟨w, hw⟩ := local_block_ne a
              exact absurd (ha_subS' hw) (Finset.disjoint_left.mp ha_disjS hw)
            have ha_p : a.val % 2 = parityNat odd := by
              unfold parityNat odd
              rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
                simp only [hj] <;> norm_num <;> omega
            have haL_eq_a : aL = a := by
              have hb_eq : b = (a + 1 : Fin p.z) := by
                have h0 : (⟨(b.val + 0) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = b :=
                  Fin.ext (by simp [Nat.mod_eq_of_lt b.isLt])
                rw [hi0] at ha1_eq; exact (h0 ▸ ha1_eq).symm
              show activeAnchor p odd b = a
              rw [hb_eq]; simp only [activeAnchor]
              have ha1_p : (a + 1).val % 2 ≠ parityNat odd :=
                (parity_add_one_ne_parity_iff p odd a).mpr ha_p
              simp only [ha1_p, ite_false]; abel
            exact ha_ne_aL haL_eq_a.symm
          · -- both disjoint
            refine ⟨fun h => ?_, fun h => ?_⟩
            · exfalso
              obtain ⟨v, hv⟩ := local_block_ne a
              exact (Finset.disjoint_left.mp ha_disjS) hv (h hv)
            · exfalso
              obtain ⟨v, hv⟩ := local_block_ne (a + 1)
              exact (Finset.disjoint_left.mp ha1_disjS) hv (h hv)
      rw [← hpair_S', h_a_iff, hpair_S, ha_succ]
  -- Step (c): arc-witness assembler. Given a characterization of which c satisfy
  -- `block p c ⊆ S'` as a range image starting from `b'`, derive `IsContiguousArc p S'`.
  have build_arc_witness : ∀ (b' : Fin p.z) (m' : ℕ), m' ≤ p.z →
      (∀ c : Fin p.z, (block p c ⊆ S') ↔
          ∃ i ∈ Finset.range m',
            c = (⟨(b'.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z)) →
      IsContiguousArc p S' := by
    intro b' m' hm'_le hchar
    refine ⟨b', m', hm'_le, ?_⟩
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hv
      rcases block_dichotomy_S' v.1 with hsub | hdisj
      · obtain ⟨i, hi, hci⟩ := (hchar v.1).mp hsub
        refine ⟨i, Finset.mem_range.mp hi, ?_⟩
        rw [mem_block, hci]
      · exact absurd hv (Finset.disjoint_left.mp hdisj ((mem_block p v.1 v).mpr rfl))
    · rintro ⟨i, hi, hvi⟩
      rw [mem_block] at hvi
      have hcsub : block p ⟨(b'.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ ⊆ S' :=
        (hchar _).mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      exact hcsub ((mem_block p _ v).mpr hvi)
  -- Helper: arcIdx singleton when m = 1.
  have harc_mem_iff : ∀ c : Fin p.z, c ∈ arcIdx ↔
      ∃ i ∈ Finset.range m, c = (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) := by
    intro c; simp [arcIdx, Finset.mem_image, Finset.mem_range, eq_comm]
  -- Step (d): m = 1 case. aL = aR. Two subcases on haL_cons.
  rcases Nat.eq_or_lt_of_le hm_pos with hm1 | hm_ge2
  · have hm_one : m = 1 := hm1.symm
    have harcIdx_singleton : arcIdx = {b} := by
      ext c
      simp only [harc_mem_iff, hm_one, Finset.mem_range, Nat.lt_one_iff,
        Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, hci⟩; rw [hi] at hci; rw [hci, hb_idx0]
      · rintro rfl; exact ⟨0, rfl, hb_idx0.symm⟩
    have haR_eq_aL : aR = aL := by
      show activeAnchor p odd ⟨(b.val + m.pred) % p.z, Nat.mod_lt _ p.hz_pos⟩ =
          activeAnchor p odd b
      congr 1; apply Fin.ext
      simp [hm_one, Nat.mod_eq_of_lt b.isLt]
    -- aL ∈ {b, b+1} structurally; either way `haL_cons` gives sub/disj for the same pair.
    rcases haL_cons with haL_sub | haL_disj
    · -- haL_sub: seam_aL ⊆ S'. Witness (aL, 2).
      refine build_arc_witness aL 2 (by omega) ?_
      intro c
      refine ⟨?_, ?_⟩
      · intro hc_sub
        by_cases hcaL : c = aL
        · exact ⟨0, Finset.mem_range.mpr (by omega), by
            rw [hcaL]; apply Fin.ext; simp [Nat.mod_eq_of_lt aL.isLt]⟩
        by_cases hcaL1 : c = aL + 1
        · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [hcaL1, ← succ_eq]
        exfalso
        have hc_ne_aR : c ≠ aR := haR_eq_aL ▸ hcaL
        have hc_ne_aR1 : c ≠ aR + 1 := haR_eq_aL ▸ hcaL1
        have hc_S : block p c ⊆ S :=
          (interior_block_iff_S' c hcaL hcaL1 hc_ne_aR hc_ne_aR1).mp hc_sub
        have hc_arc : c ∈ arcIdx := (harcIdx c).mpr hc_S
        rw [harcIdx_singleton, Finset.mem_singleton] at hc_arc
        -- c = b. Note aL = b ∨ aL = b + (-1) (i.e. b = aL + 1).
        -- Cases: if aL = b, then c = aL, contradicting hcaL.
        --        if aL = b + (-1), then b = aL + 1, so c = aL + 1, contradicting hcaL1.
        by_cases hbp : b.val % 2 = parityNat odd
        · have haL_b : aL = b := by show (if _ then b else _) = b; simp [hbp]
          exact hcaL (hc_arc ▸ haL_b.symm)
        · have haL_pred : aL = b + (-1 : Fin p.z) := by
            show (if _ then b else _) = b + (-1); simp [hbp]
          have hb_eq_aL1 : b = aL + 1 := by rw [haL_pred]; simp [add_assoc]
          exact hcaL1 (hc_arc ▸ hb_eq_aL1)
      · rintro ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        interval_cases i
        · -- i = 0: c = aL.
          have : (⟨(aL.val + 0) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = aL :=
            Fin.ext (by simp [Nat.mod_eq_of_lt aL.isLt])
          rw [this]
          exact fun v hv => haL_sub (Finset.mem_union_left _ hv)
        · -- i = 1: c = aL + 1.
          have : (⟨(aL.val + 1) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = aL + 1 := succ_eq aL
          rw [this]
          exact fun v hv => haL_sub (Finset.mem_union_right _ hv)
    · -- haL_disj: seam_aL disjoint S'. S' has no blocks: witness (⟨0, _⟩, 0).
      refine build_arc_witness ⟨0, p.hz_pos⟩ 0 (Nat.zero_le _) ?_
      intro c
      refine ⟨?_, ?_⟩
      · intro hc_sub
        by_cases hcaL : c = aL
        · exfalso
          obtain ⟨v, hv⟩ := local_block_ne c
          exact (Finset.disjoint_left.mp haL_disj)
            (Finset.mem_union_left _ (hcaL ▸ hv)) (hc_sub hv)
        by_cases hcaL1 : c = aL + 1
        · exfalso
          obtain ⟨v, hv⟩ := local_block_ne c
          exact (Finset.disjoint_left.mp haL_disj)
            (Finset.mem_union_right _ (hcaL1 ▸ hv)) (hc_sub hv)
        exfalso
        have hc_ne_aR : c ≠ aR := haR_eq_aL ▸ hcaL
        have hc_ne_aR1 : c ≠ aR + 1 := haR_eq_aL ▸ hcaL1
        have hc_S : block p c ⊆ S :=
          (interior_block_iff_S' c hcaL hcaL1 hc_ne_aR hc_ne_aR1).mp hc_sub
        have hc_arc : c ∈ arcIdx := (harcIdx c).mpr hc_S
        rw [harcIdx_singleton, Finset.mem_singleton] at hc_arc
        by_cases hbp : b.val % 2 = parityNat odd
        · have haL_b : aL = b := by show (if _ then b else _) = b; simp [hbp]
          exact hcaL (hc_arc ▸ haL_b.symm)
        · have haL_pred : aL = b + (-1 : Fin p.z) := by
            show (if _ then b else _) = b + (-1); simp [hbp]
          have hb_eq_aL1 : b = aL + 1 := by rw [haL_pred]; simp [add_assoc]
          exact hcaL1 (hc_arc ▸ hb_eq_aL1)
      · rintro ⟨i, hi, _⟩
        simp at hi
  -- Main case: 2 ≤ m < p.z. The 9-case witness table.
  -- For each (b parity, b+m-1 parity, haL status, haR status), exhibit a witness (b', m'):
  -- - act/act/sub/sub  → (b, m+1)         act/act/sub/disj → (b, m-1)
  -- - act/inact/sub/sub → (b, m)          (act/inact/sub/disj is impossible by forcing rule)
  -- - inact/act/sub/sub → (b-1, m+2)      inact/act/sub/disj → (b-1, m)
  -- - inact/act/disj/sub → (b+1, m)       inact/act/disj/disj → (b+1, m-2)
  -- - inact/inact/sub/sub → (b-1, m+1)    inact/inact/disj/sub → (b+1, m-1)
  -- (Forcing rules: b active ⇒ aL = b ⇒ haL = sub. b+m-1 inactive ⇒ aR = b+m-2 ⇒ haR = sub.)
  -- ---------- Phase 1: concrete forms for aL, aR ----------
  have hm_ge2' : 2 ≤ m := hm_ge2
  have parity_eq : parityNat odd = j % 2 := by
    unfold parityNat odd
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> simp [hj]
  -- The "last block" anchor base: bm1 = ⟨(b+m.pred)%p.z,_⟩ = arcVtx (m-1)
  let bm1 : Fin p.z := ⟨(b.val + m.pred) % p.z, Nat.mod_lt _ p.hz_pos⟩
  have bm1_def : bm1 = arcVtx m.pred := rfl
  have hmpred_eq : m.pred = m - 1 := Nat.pred_eq_sub_one
  -- aL/aR are activeAnchor applied to b and bm1 respectively
  have haL_def_eq : aL = activeAnchor p odd b := rfl
  have haR_def_eq : aR = activeAnchor p odd bm1 := rfl
  -- Concrete forms by parity case-split
  have haL_act : b.val % 2 = j % 2 → aL = b := by
    intro hb
    rw [haL_def_eq]; unfold activeAnchor
    rw [parity_eq]; simp [hb]
  have haL_inact : ¬(b.val % 2 = j % 2) → aL = b + (-1 : Fin p.z) := by
    intro hb
    rw [haL_def_eq]; unfold activeAnchor
    rw [parity_eq]; simp [hb]
  have haR_act : bm1.val % 2 = j % 2 → aR = bm1 := by
    intro h
    rw [haR_def_eq]; unfold activeAnchor
    rw [parity_eq]; simp [h]
  have haR_inact : ¬(bm1.val % 2 = j % 2) → aR = bm1 + (-1 : Fin p.z) := by
    intro h
    rw [haR_def_eq]; unfold activeAnchor
    rw [parity_eq]; simp [h]
  -- Easy: when aL = c for some c, also aL + 1 = c + 1 (trivial)
  -- For "aL = b + (-1)": aL + 1 = b
  have haL_inact_succ : ¬(b.val % 2 = j % 2) → aL + 1 = b := by
    intro h; rw [haL_inact h]; simp [add_assoc]
  -- For "aR = bm1 + (-1)": aR + 1 = bm1
  have haR_inact_succ : ¬(bm1.val % 2 = j % 2) → aR + 1 = bm1 := by
    intro h; rw [haR_inact h]; simp [add_assoc]
  -- ---------- Phase 2: forcing-rule helpers ----------
  -- arcVtx i ∈ arcIdx for i < m
  have arcVtx_mem_arcIdx : ∀ i, i < m → arcVtx i ∈ arcIdx := by
    intro i hi
    simp only [arcIdx, Finset.mem_image, Finset.mem_range]
    exact ⟨i, hi, rfl⟩
  -- block (arcVtx i) ⊆ S for i < m
  have arcVtx_sub_S : ∀ i, i < m → block p (arcVtx i) ⊆ S := by
    intro i hi
    exact (harcIdx _).mp (arcVtx_mem_arcIdx i hi)
  -- arcVtx 1 = b + 1 (using succ_eq)
  have arcVtx_one_eq : arcVtx 1 = b + 1 := by
    show (⟨(b.val + 1) % p.z, _⟩ : Fin p.z) = b + 1
    exact succ_eq b
  -- arcVtx m.pred + 1 = arcVtx m (when m ≥ 1, the successor of last is the m-th arcVtx)
  have arcVtx_pred_succ : arcVtx m.pred + 1 = arcVtx m := by
    rw [← succ_eq (arcVtx m.pred)]
    apply Fin.ext
    show ((b.val + m.pred) % p.z + 1) % p.z = (b.val + m) % p.z
    have hm_eq : m.pred + 1 = m := Nat.succ_pred_eq_of_pos hm_pos
    have h1 : (b.val + m.pred) + 1 = b.val + m := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1]
  -- arcVtx (m.pred - 1) + 1 = arcVtx m.pred  (when m ≥ 2)
  have arcVtx_predpred_succ : arcVtx (m.pred - 1) + 1 = arcVtx m.pred := by
    rw [← succ_eq (arcVtx (m.pred - 1))]
    apply Fin.ext
    show ((b.val + (m.pred - 1)) % p.z + 1) % p.z = (b.val + m.pred) % p.z
    have h1 : (b.val + (m.pred - 1)) + 1 = b.val + m.pred := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1]
  -- bm1 = arcVtx m.pred (defeq)
  have bm1_eq_arcVtx : bm1 = arcVtx m.pred := rfl
  -- bm1 ≥ arcVtx 1 when m ≥ 2 (used to show block_b + block_{b+1} ⊆ S in the act case)
  -- Forcing rule 1: b active ⇒ aL = b ⇒ seam(b) ⊆ S' ⇒ haL_cons resolves to sub.
  have force_haL_sub : b.val % 2 = j % 2 →
      block p aL ∪ block p (aL + 1) ⊆ S' := by
    intro hb_par
    have haL_b : aL = b := haL_act hb_par
    -- block p b ⊆ S and block p (b+1) ⊆ S (both in arcIdx since m ≥ 2)
    have hb_sub_S : block p b ⊆ S := by
      have := arcVtx_sub_S 0 (by omega)
      rwa [show arcVtx 0 = b from arcVtx_zero] at this
    have hb1_sub_S : block p (b + 1) ⊆ S := by
      have := arcVtx_sub_S 1 (by omega)
      rwa [arcVtx_one_eq] at this
    have hpair_S : block p b ∪ block p (b + 1) ⊆ S := Finset.union_subset hb_sub_S hb1_sub_S
    have hpair_S' := seam_sub_preserved b hb_par hpair_S
    rw [haL_b]
    -- aL + 1 = b + 1 after rewriting aL = b
    exact hpair_S'
  -- Forcing rule 2: b+m-1 inactive ⇒ aR = b+m-2 ⇒ seam(aR) ⊆ S' ⇒ haR_cons resolves to sub.
  have force_haR_sub : ¬(bm1.val % 2 = j % 2) →
      block p aR ∪ block p (aR + 1) ⊆ S' := by
    intro hbm1_par
    -- aR = bm1 + (-1) = arcVtx (m.pred - 1) in Fin terms
    have haR_eq : aR = bm1 + (-1 : Fin p.z) := haR_inact hbm1_par
    have haR_succ_bm1 : aR + 1 = bm1 := haR_inact_succ hbm1_par
    -- aR is the "block before bm1" in the cyclic ordering. We need aR's parity.
    -- (aR + 1).val % 2 = bm1.val % 2 ≠ j % 2, so aR.val % 2 = j % 2 by parity_flip.
    have haR_par : aR.val % 2 = j % 2 := by
      -- aR + 1 = bm1 so aR has flipped parity
      by_contra hne
      have hflip : (aR + 1).val % 2 = j % 2 := parity_flip aR hne
      rw [haR_succ_bm1] at hflip
      exact hbm1_par hflip
    -- block p (arcVtx (m.pred - 1)) ⊆ S since (m.pred - 1) < m
    have h_pred_pred : m.pred - 1 < m := pred_sub_one_lt_of_pos hm_pos
    have h_pred : m.pred < m := pred_lt_of_pos hm_pos
    -- Identify aR with arcVtx (m.pred - 1) via aR + 1 = arcVtx m.pred (which equals bm1)
    have haR_arcVtx : aR = arcVtx (m.pred - 1) := by
      -- aR + 1 = bm1 = arcVtx m.pred, and arcVtx (m.pred - 1) + 1 = arcVtx m.pred
      -- So aR + 1 = arcVtx (m.pred - 1) + 1, hence aR = arcVtx (m.pred - 1)
      have h1 : aR + 1 = arcVtx (m.pred - 1) + 1 := by
        rw [haR_succ_bm1, bm1_eq_arcVtx, arcVtx_predpred_succ]
      -- add_right_cancel in Fin
      have := h1
      have heq : aR + 1 + (-1 : Fin p.z) = arcVtx (m.pred - 1) + 1 + (-1 : Fin p.z) :=
        congrArg (· + (-1 : Fin p.z)) this
      simpa [add_assoc] using heq
    have h_aR_sub_S : block p aR ⊆ S := by
      rw [haR_arcVtx]; exact arcVtx_sub_S (m.pred - 1) h_pred_pred
    have h_aR1_sub_S : block p (aR + 1) ⊆ S := by
      rw [haR_succ_bm1, bm1_eq_arcVtx]
      exact arcVtx_sub_S m.pred h_pred
    have hpair_S : block p aR ∪ block p (aR + 1) ⊆ S :=
      Finset.union_subset h_aR_sub_S h_aR1_sub_S
    exact seam_sub_preserved aR haR_par hpair_S
  -- Helpers to apply forcing rules to haL_cons / haR_cons
  -- (Given block p aL ∪ block p (aL+1) is nonempty, sub and disj are mutually exclusive.)
  have haL_seam_ne : (block p aL ∪ block p (aL + 1)).Nonempty := by
    obtain ⟨v, hv⟩ := local_block_ne aL
    exact ⟨v, Finset.mem_union_left _ hv⟩
  have haR_seam_ne : (block p aR ∪ block p (aR + 1)).Nonempty := by
    obtain ⟨v, hv⟩ := local_block_ne aR
    exact ⟨v, Finset.mem_union_left _ hv⟩
  -- arcVtx i = arcVtx k for 0 ≤ i,k < p.z iff i = k.
  have arcVtx_inj : ∀ {i k : ℕ}, i < p.z → k < p.z → arcVtx i = arcVtx k → i = k := by
    intro i k hik hkz heq
    have hval : (b.val + i) % p.z = (b.val + k) % p.z := congr_arg Fin.val heq
    have hmod : i ≡ k [MOD p.z] := (Nat.ModEq.refl b.val).add_left_cancel hval
    exact Nat.ModEq.eq_of_lt_of_lt hmod hik hkz
  -- arcVtx (i + 1) = arcVtx i + 1
  have arcVtx_succ : ∀ i, arcVtx (i + 1) = arcVtx i + 1 := by
    intro i
    rw [← succ_eq (arcVtx i)]
    apply Fin.ext
    show (b.val + (i + 1)) % p.z = ((b.val + i) % p.z + 1) % p.z
    have h1 : b.val + (i + 1) = (b.val + i) + 1 := by ring
    rw [h1, Nat.add_mod (b.val + i) 1 p.z, h1_mod]
  -- Disjoint-with-nonempty implies not subset and vice versa.
  -- If seam is sub and disjoint, that's a contradiction.
  have haL_resolve : (block p aL ∪ block p (aL + 1) ⊆ S') ∨
      Disjoint (block p aL ∪ block p (aL + 1) : Finset _) S' := haL_cons
  have haR_resolve : (block p aR ∪ block p (aR + 1) ⊆ S') ∨
      Disjoint (block p aR ∪ block p (aR + 1) : Finset _) S' := haR_cons
  -- ---------- Phase 3: 4-way parity case split and forced specialization ----------
  by_cases hb_par : b.val % 2 = j % 2
  · -- b active: aL = b, force haL sub.
    have haL_b : aL = b := haL_act hb_par
    have haL_sub : block p aL ∪ block p (aL + 1) ⊆ S' := force_haL_sub hb_par
    by_cases hbm1_par : bm1.val % 2 = j % 2
    · -- b active, bm1 active: aR = bm1. haR_cons can be sub or disj.
      have haR_bm1 : aR = bm1 := haR_act hbm1_par
      -- Row 1: sub/sub → (b, m+1)
      -- Row 2: sub/disj → (b, m-1)
      rcases haR_cons with haR_sub | haR_disj
      · -- Row 1: act/act/sub/sub → (b, m+1)
        -- aL = b = arcVtx 0, aL+1 = arcVtx 1; aR = bm1 = arcVtx m.pred, aR+1 = arcVtx m.
        -- Witness: (b, m+1) extending arcIdx by one block on the right (arcVtx m).
        have h_aL_sub_S' : block p aL ⊆ S' :=
          fun v hv => haL_sub (Finset.mem_union_left _ hv)
        have h_aL1_sub_S' : block p (aL + 1) ⊆ S' :=
          fun v hv => haL_sub (Finset.mem_union_right _ hv)
        have h_aR_sub_S' : block p aR ⊆ S' :=
          fun v hv => haR_sub (Finset.mem_union_left _ hv)
        have h_aR1_sub_S' : block p (aR + 1) ⊆ S' :=
          fun v hv => haR_sub (Finset.mem_union_right _ hv)
        refine build_arc_witness b (m + 1) hm_lt ?_
        intro c
        show block p c ⊆ S' ↔ ∃ i ∈ Finset.range (m + 1), c = arcVtx i
        refine ⟨?_, ?_⟩
        · intro hc_sub
          by_cases hcaL : c = aL
          · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), ?_⟩
            rw [hcaL, haL_b, arcVtx_zero]
          by_cases hcaL1 : c = aL + 1
          · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
            rw [hcaL1, haL_b]; exact arcVtx_one_eq.symm
          by_cases hcaR : c = aR
          · refine ⟨m.pred, Finset.mem_range.mpr (by have := Nat.pred_le m; omega), ?_⟩
            rw [hcaR, haR_bm1, bm1_eq_arcVtx]
          by_cases hcaR1 : c = aR + 1
          · refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
            rw [hcaR1, haR_bm1, bm1_eq_arcVtx, arcVtx_pred_succ]
          -- Interior
          have hc_S : block p c ⊆ S :=
            (interior_block_iff_S' c hcaL hcaL1 hcaR hcaR1).mp hc_sub
          have hc_arc : c ∈ arcIdx := (harcIdx c).mpr hc_S
          obtain ⟨i, hi, rfl⟩ := (harc_mem_iff c).mp hc_arc
          rw [Finset.mem_range] at hi
          exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
        · rintro ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi
          by_cases h0 : i = 0
          · subst h0; rw [arcVtx_zero, ← haL_b]; exact h_aL_sub_S'
          by_cases h1 : i = 1
          · subst h1; rw [arcVtx_one_eq, ← haL_b]; exact h_aL1_sub_S'
          by_cases hmpred : i = m.pred
          · subst hmpred; rw [← bm1_eq_arcVtx, ← haR_bm1]; exact h_aR_sub_S'
          by_cases hm_idx : i = m
          · subst hm_idx; rw [← arcVtx_pred_succ, ← bm1_eq_arcVtx, ← haR_bm1]
            exact h_aR1_sub_S'
          -- Interior i: 2 ≤ i ≤ m-2
          have hi_arc : i < m := by
            rcases Nat.lt_or_ge i m with h | h
            · exact h
            · omega
          have hci_arc : arcVtx i ∈ arcIdx := arcVtx_mem_arcIdx i hi_arc
          have hci_S : block p (arcVtx i) ⊆ S := (harcIdx _).mp hci_arc
          have hizpz : i < p.z := Nat.lt_of_lt_of_le hi_arc hm_le
          have hci_L : arcVtx i ≠ aL := by
            rw [haL_b]; intro heq
            have : arcVtx i = arcVtx 0 := by rw [heq, arcVtx_zero]
            exact h0 (arcVtx_inj hizpz p.hz_pos this)
          have hci_L1 : arcVtx i ≠ aL + 1 := by
            rw [haL_b]; intro heq
            have : arcVtx i = arcVtx 1 := by rw [heq, arcVtx_one_eq]
            exact h1 (arcVtx_inj hizpz (by omega) this)
          have hci_R : arcVtx i ≠ aR := by
            rw [haR_bm1, bm1_eq_arcVtx]; intro heq
            have hmpredz : m.pred < p.z := Nat.lt_of_le_of_lt (Nat.pred_le _) hm_lt
            exact hmpred (arcVtx_inj hizpz hmpredz heq)
          have hci_R1 : arcVtx i ≠ aR + 1 := by
            rw [haR_bm1, bm1_eq_arcVtx, arcVtx_pred_succ]; intro heq
            exact hm_idx (arcVtx_inj hizpz hm_lt heq)
          exact (interior_block_iff_S' (arcVtx i) hci_L hci_L1 hci_R hci_R1).mpr hci_S
      · -- Row 2: act/act/sub/disj → (b, m-1)
        -- aL = b, aR = bm1 = arcVtx m.pred. haR_disj: block_aR ∪ block_(aR+1) disj S'.
        -- Witness (b, m-1): arcVtx 0..arcVtx (m-2). Drop arcVtx (m-1) = bm1.
        have h_aL_sub_S' : block p aL ⊆ S' :=
          fun v hv => haL_sub (Finset.mem_union_left _ hv)
        have h_aL1_sub_S' : block p (aL + 1) ⊆ S' :=
          fun v hv => haL_sub (Finset.mem_union_right _ hv)
        have h_aR_ndj_S' : ¬ block p aR ⊆ S' := by
          intro hsub
          obtain ⟨v, hv⟩ := local_block_ne aR
          exact (Finset.disjoint_left.mp haR_disj) (Finset.mem_union_left _ hv) (hsub hv)
        have h_aR1_ndj_S' : ¬ block p (aR + 1) ⊆ S' := by
          intro hsub
          obtain ⟨v, hv⟩ := local_block_ne (aR + 1)
          exact (Finset.disjoint_left.mp haR_disj) (Finset.mem_union_right _ hv) (hsub hv)
        refine build_arc_witness b (m - 1) ((Nat.sub_le m 1).trans hm_lt.le) ?_
        intro c
        show block p c ⊆ S' ↔ ∃ i ∈ Finset.range (m - 1), c = arcVtx i
        refine ⟨?_, ?_⟩
        · intro hc_sub
          by_cases hcaR : c = aR
          · exfalso; apply h_aR_ndj_S'; rw [← hcaR]; exact hc_sub
          by_cases hcaR1 : c = aR + 1
          · exfalso; apply h_aR1_ndj_S'; rw [← hcaR1]; exact hc_sub
          by_cases hcaL : c = aL
          · refine ⟨0, Finset.mem_range.mpr (zero_lt_sub_one_of_two_le hm_ge2'), ?_⟩
            rw [hcaL, haL_b, arcVtx_zero]
          by_cases hcaL1 : c = aL + 1
          · -- c = aL+1 = arcVtx 1. Need 1 ∈ range (m-1), i.e., m ≥ 3. If m=2, then aL+1 = aR (contradiction with hcaR).
            refine ⟨1, Finset.mem_range.mpr ?_, ?_⟩
            · -- Need 1 < m - 1, i.e., m ≥ 3. Suppose m = 2. Then m.pred = 1, so aR = arcVtx 1 = b + 1 = aL+1.
              by_contra hge
              push Not at hge
              have hm2 : m = 2 := eq_two_of_le_and_sub_le hm_ge2' hge
              -- aL+1 = arcVtx 1 and aR = bm1 = arcVtx m.pred = arcVtx 1 = aL+1
              have hmpred1 : m.pred = 1 := by rw [hm2]; rfl
              have : aR = aL + 1 := by
                rw [haR_bm1, bm1_eq_arcVtx, hmpred1, haL_b]
                exact arcVtx_one_eq
              exact hcaR (hcaL1.trans this.symm)
            · rw [hcaL1, haL_b]; exact arcVtx_one_eq.symm
          -- Interior
          have hc_S : block p c ⊆ S :=
            (interior_block_iff_S' c hcaL hcaL1 hcaR hcaR1).mp hc_sub
          have hc_arc : c ∈ arcIdx := (harcIdx c).mpr hc_S
          obtain ⟨i, hi, rfl⟩ := (harc_mem_iff c).mp hc_arc
          rw [Finset.mem_range] at hi
          -- Need i ≠ m.pred. If i = m.pred, then arcVtx i = bm1 = aR, contradicting hcaR.
          have hi_ne_pred : i ≠ m.pred := by
            intro h_eq
            apply hcaR
            -- arcVtx i = arcVtx m.pred = bm1 = aR
            show arcVtx i = aR
            rw [h_eq, ← bm1_eq_arcVtx, ← haR_bm1]
          refine ⟨i, Finset.mem_range.mpr ?_, rfl⟩
          -- i < m and i ≠ m.pred = m - 1, so i ≤ m - 2 < m - 1.
          have hmp : m.pred = m - 1 := Nat.pred_eq_sub_one
          rw [hmp] at hi_ne_pred
          -- Now: hi : i < m, hi_ne_pred : i ≠ m - 1. Need: i < m - 1.
          have : i ≤ m - 1 := Nat.le_pred_of_lt hi
          have : i < m - 1 ∨ i = m - 1 := lt_or_eq_of_le this
          rcases this with h | h
          · exact h
          · exact absurd h hi_ne_pred
        · rintro ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi
          have hi_arc : i < m := by have := Nat.pred_le m; omega
          by_cases h0 : i = 0
          · subst h0; rw [arcVtx_zero, ← haL_b]; exact h_aL_sub_S'
          by_cases h1 : i = 1
          · subst h1; rw [arcVtx_one_eq, ← haL_b]; exact h_aL1_sub_S'
          -- Interior i: 2 ≤ i ≤ m-2, so arcVtx i ≠ aR (since i ≠ m-1) and ≠ aR+1.
          have hi_lt_pred : i < m.pred := by
            have hmp : m.pred = m - 1 := Nat.pred_eq_sub_one
            omega
          have hci_arc : arcVtx i ∈ arcIdx := arcVtx_mem_arcIdx i hi_arc
          have hci_S : block p (arcVtx i) ⊆ S := (harcIdx _).mp hci_arc
          have hizpz : i < p.z := Nat.lt_of_lt_of_le hi_arc hm_le
          have hci_L : arcVtx i ≠ aL := by
            rw [haL_b]; intro heq
            have : arcVtx i = arcVtx 0 := by rw [heq, arcVtx_zero]
            exact h0 (arcVtx_inj hizpz p.hz_pos this)
          have hci_L1 : arcVtx i ≠ aL + 1 := by
            rw [haL_b]; intro heq
            have : arcVtx i = arcVtx 1 := by rw [heq, arcVtx_one_eq]
            exact h1 (arcVtx_inj hizpz (by omega) this)
          have hci_R : arcVtx i ≠ aR := by
            rw [haR_bm1, bm1_eq_arcVtx]; intro heq
            have hmpredz : m.pred < p.z := Nat.lt_of_le_of_lt (Nat.pred_le _) hm_lt
            have : i = m.pred := arcVtx_inj hizpz hmpredz heq
            omega
          have hci_R1 : arcVtx i ≠ aR + 1 := by
            rw [haR_bm1, bm1_eq_arcVtx, arcVtx_pred_succ]; intro heq
            have : i = m := arcVtx_inj hizpz hm_lt heq
            omega
          exact (interior_block_iff_S' (arcVtx i) hci_L hci_L1 hci_R hci_R1).mpr hci_S
    · -- b active, bm1 inactive: aR = bm1 + (-1). Force haR sub.
      have haR_pred : aR = bm1 + (-1 : Fin p.z) := haR_inact hbm1_par
      have haR_succ : aR + 1 = bm1 := haR_inact_succ hbm1_par
      have haR_sub : block p aR ∪ block p (aR + 1) ⊆ S' := force_haR_sub hbm1_par
      -- Row 3: act/inact/sub/sub → (b, m)
      -- aL = b, aL+1 = b+1, aR = arcVtx (m-2), aR+1 = bm1 = arcVtx (m-1)
      -- Witness: (b, m). New arc = arcIdx exactly.
      have haR_arcVtx : aR = arcVtx (m.pred - 1) := by
        -- Same proof as in force_haR_sub
        have h1 : aR + 1 = arcVtx (m.pred - 1) + 1 := by
          rw [haR_succ, bm1_eq_arcVtx, arcVtx_predpred_succ]
        have heq : aR + 1 + (-1 : Fin p.z) = arcVtx (m.pred - 1) + 1 + (-1 : Fin p.z) :=
          congrArg (· + (-1 : Fin p.z)) h1
        simpa [add_assoc] using heq
      -- block_aR ⊆ S' (left half of haR_sub) and block_(aR+1) ⊆ S' (right half)
      have h_aR_sub_S' : block p aR ⊆ S' :=
        fun v hv => haR_sub (Finset.mem_union_left _ hv)
      have h_aR1_sub_S' : block p (aR + 1) ⊆ S' :=
        fun v hv => haR_sub (Finset.mem_union_right _ hv)
      have h_aL_sub_S' : block p aL ⊆ S' :=
        fun v hv => haL_sub (Finset.mem_union_left _ hv)
      have h_aL1_sub_S' : block p (aL + 1) ⊆ S' :=
        fun v hv => haL_sub (Finset.mem_union_right _ hv)
      refine build_arc_witness b m hm_le ?_
      intro c
      refine ⟨?_, ?_⟩
      · -- Forward: block p c ⊆ S' → ∃ i ∈ range m, c = arcVtx i
        intro hc_sub
        by_cases hcaL : c = aL
        · -- c = aL = b = arcVtx 0
          refine ⟨0, Finset.mem_range.mpr hm_pos, ?_⟩
          rw [hcaL, haL_b]; exact hb_idx0.symm
        by_cases hcaL1 : c = aL + 1
        · -- c = aL + 1 = b + 1 = arcVtx 1
          refine ⟨1, Finset.mem_range.mpr hm_ge2, ?_⟩
          rw [hcaL1, haL_b]; exact (succ_eq b).symm
        by_cases hcaR : c = aR
        · -- c = aR = arcVtx (m-2) = arcVtx (m.pred - 1)
          refine ⟨m.pred - 1, Finset.mem_range.mpr ?_, ?_⟩
          · have hmp : m.pred = m - 1 := Nat.pred_eq_sub_one
            calc m.pred - 1 ≤ m.pred := Nat.sub_le _ _
              _ < m := Nat.pred_lt (Nat.pos_iff_ne_zero.mp hm_pos)
          · rw [hcaR, haR_arcVtx]
        by_cases hcaR1 : c = aR + 1
        · -- c = aR + 1 = bm1 = arcVtx (m-1) = arcVtx m.pred
          refine ⟨m.pred, Finset.mem_range.mpr (Nat.pred_lt (Nat.pos_iff_ne_zero.mp hm_pos)), ?_⟩
          rw [hcaR1, haR_succ]
        -- Interior: use interior_block_iff_S'
        have hc_S : block p c ⊆ S :=
          (interior_block_iff_S' c hcaL hcaL1 hcaR hcaR1).mp hc_sub
        have hc_arc : c ∈ arcIdx := (harcIdx c).mpr hc_S
        exact (harc_mem_iff c).mp hc_arc
      · -- Reverse: ∃ i ∈ range m, c = arcVtx i → block p c ⊆ S'
        rintro ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        -- arcVtx i: case-split on whether it hits a boundary anchor.
        have harcVtx_def : (⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) = arcVtx i := rfl
        rw [harcVtx_def]
        by_cases h0 : i = 0
        · subst h0
          rw [arcVtx_zero, ← haL_b]; exact h_aL_sub_S'
        by_cases h1 : i = 1
        · subst h1
          rw [arcVtx_one_eq, ← haL_b]
          exact h_aL1_sub_S'
        by_cases hmpred : i = m.pred
        · subst hmpred
          rw [← bm1_eq_arcVtx, ← haR_succ]
          exact h_aR1_sub_S'
        by_cases hmpredm1 : i = m.pred - 1
        · subst hmpredm1
          rw [← haR_arcVtx]
          exact h_aR_sub_S'
        -- Interior i: 2 ≤ i ≤ m-3
        have harcVtx_i_arc : arcVtx i ∈ arcIdx := arcVtx_mem_arcIdx i hi
        have hc_S : block p (arcVtx i) ⊆ S := (harcIdx _).mp harcVtx_i_arc
        have hiz : i < p.z := lt_of_lt_of_le hi hm_le
        -- Show arcVtx i ≠ aL, aL+1, aR, aR+1.
        have hne_aL : arcVtx i ≠ aL := by
          rw [haL_b]; intro heq
          have h_arc : arcVtx i = arcVtx 0 := by rw [heq, arcVtx_zero]
          exact h0 (arcVtx_inj hiz p.hz_pos h_arc)
        have hne_aL1 : arcVtx i ≠ aL + 1 := by
          rw [haL_b]; intro heq
          have h_arc : arcVtx i = arcVtx 1 := by rw [heq, arcVtx_one_eq]
          exact h1 (arcVtx_inj hiz (Nat.lt_of_lt_of_le Nat.one_lt_two hpz_two_le) h_arc)
        have hne_aR : arcVtx i ≠ aR := by
          rw [haR_arcVtx]; intro heq
          have hmpredm1z : m.pred - 1 < p.z :=
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (Nat.pred_le _) hm_lt)
          exact hmpredm1 (arcVtx_inj hiz hmpredm1z heq)
        have hne_aR1 : arcVtx i ≠ aR + 1 := by
          rw [haR_succ, bm1_eq_arcVtx]; intro heq
          have hmpredz : m.pred < p.z := Nat.lt_of_le_of_lt (Nat.pred_le _) hm_lt
          exact hmpred (arcVtx_inj hiz hmpredz heq)
        exact (interior_block_iff_S' (arcVtx i) hne_aL hne_aL1 hne_aR hne_aR1).mpr hc_S
  · -- b inactive: aL = b + (-1). haL_cons can be sub or disj.
    have haL_pred : aL = b + (-1 : Fin p.z) := haL_inact hb_par
    have haL_succ : aL + 1 = b := haL_inact_succ hb_par
    by_cases hbm1_par : bm1.val % 2 = j % 2
    · -- b inactive, bm1 active: aR = bm1. 4 subcases.
      have haR_bm1 : aR = bm1 := haR_act hbm1_par
      rcases haL_cons with haL_sub | haL_disj
      · rcases haR_cons with haR_sub | haR_disj
        · -- Row 4: inact/act/sub/sub → (b-1, m+2)
          have arcVtx_def : ∀ i, arcVtx i = ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ :=
            fun _ => rfl
          exact row4_witness b aL aR bm1 m hm_ge2 hm_lt arcVtx arcVtx_def arcVtx_inj
            arcVtx_succ arcVtx_zero arcVtx_pred_succ arcIdx arcVtx_mem_arcIdx harcIdx
            harc_mem_iff succ_eq block_dichotomy_S' interior_block_iff_S' build_arc_witness
            haL_succ haR_bm1 bm1_eq_arcVtx haL_sub haR_sub
        · -- Row 5: inact/act/sub/disj → (b-1, m)
          exact row5_witness b aL aR bm1 m hm_ge2 hm_lt arcVtx arcVtx_inj arcVtx_succ
            arcVtx_zero arcVtx_pred_succ arcIdx arcVtx_mem_arcIdx harcIdx harc_mem_iff
            succ_eq interior_block_iff_S' build_arc_witness haL_succ haR_bm1
            bm1_eq_arcVtx haL_sub haR_disj
      · rcases haR_cons with haR_sub | haR_disj
        · -- Row 6: inact/act/disj/sub → (b+1, m)
          have arcVtx_def : ∀ i, arcVtx i = ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ :=
            fun _ => rfl
          exact row6_witness b aL aR bm1 m hm_ge2 hm_lt arcVtx arcVtx_def arcVtx_inj
            arcVtx_succ arcVtx_zero arcVtx_pred_succ arcIdx arcVtx_mem_arcIdx harcIdx
            harc_mem_iff interior_block_iff_S' build_arc_witness haL_succ haR_bm1
            bm1_eq_arcVtx haL_disj haR_sub
        · -- Row 7: inact/act/disj/disj → (b+1, m-2)
          have arcVtx_def : ∀ i, arcVtx i = ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ :=
            fun _ => rfl
          exact row7_witness b aL aR bm1 m hm_ge2 hm_lt arcVtx arcVtx_def arcVtx_inj
            arcVtx_succ arcVtx_zero arcVtx_pred_succ arcIdx arcVtx_mem_arcIdx harcIdx
            harc_mem_iff interior_block_iff_S' build_arc_witness haL_succ haR_bm1
            bm1_eq_arcVtx haL_disj haR_disj
    · -- b inactive, bm1 inactive: aR = bm1 + (-1). Force haR sub.
      have haR_pred : aR = bm1 + (-1 : Fin p.z) := haR_inact hbm1_par
      have haR_succ : aR + 1 = bm1 := haR_inact_succ hbm1_par
      have haR_sub : block p aR ∪ block p (aR + 1) ⊆ S' := force_haR_sub hbm1_par
      rcases haL_cons with haL_sub | haL_disj
      · -- Row 8: inact/inact/sub/sub → (b-1, m+1)
        exact row8_witness b aL aR bm1 m hm_ge2 hm_lt arcVtx arcVtx_inj arcVtx_succ
          arcVtx_zero arcVtx_predpred_succ arcIdx arcVtx_mem_arcIdx harcIdx harc_mem_iff
          succ_eq interior_block_iff_S' build_arc_witness haL_succ haR_succ bm1_eq_arcVtx
          haL_sub haR_sub
      · -- Row 9: inact/inact/disj/sub → (b+1, m-1)
        have arcVtx_def : ∀ i, arcVtx i = ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩ :=
          fun _ => rfl
        exact row9_witness b aL aR bm1 m hm_ge2 hm_lt arcVtx arcVtx_def arcVtx_inj
          arcVtx_succ arcVtx_zero arcVtx_predpred_succ arcIdx
          arcVtx_mem_arcIdx harcIdx harc_mem_iff interior_block_iff_S'
          build_arc_witness haL_succ haR_succ bm1_eq_arcVtx haL_disj haR_sub

/-- Structural lemma: for a contiguous arc `S` and interval `j`, there exist two seam
K_{2k}-clique anchors `aL` and `aR` (both of parity `j % 2`, possibly equal) such that for
every one-interval reachable state `S'` (i.e., `opinionProcess₂ S S' ≠ 0`):
1. The blockCount changes by at most 2.
2. If `S'` breaks the arc invariant, then seam `aL` or seam `aR` is mixed in `S'`.
These are the (at most two) boundary seam cliques of `S` with parity `j % 2`. -/
private theorem contiguousArc_step_structure (p : Params) (j : ℕ)
    (S : Finset (VertexSet p)) (hS : IsContiguousArc p S) :
    ∃ (aL aR : Fin p.z), aL.val % 2 = j % 2 ∧ aR.val % 2 = j % 2 ∧
      ∀ S' : Finset (VertexSet p),
          VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S' ≠ 0 →
          |(((Finset.univ.filter (block p · ⊆ S')).card : ℤ) -
            ((Finset.univ.filter (block p · ⊆ S)).card : ℤ))| ≤ 2 ∧
          (¬IsContiguousArc p S' →
            ¬(block p aL ∪ block p (aL + 1) ⊆ S' ∨
              Disjoint (block p aL ∪ block p (aL + 1) : Finset _) S') ∨
            ¬(block p aR ∪ block p (aR + 1) ⊆ S' ∨
              Disjoint (block p aR ∪ block p (aR + 1) : Finset _) S')) := by
  set b : Fin p.z := hS.choose with hb_def
  set m : ℕ := hS.choose_spec.choose with hm_def
  -- Parity boolean for interval j: active seam cliques have anchor parity j % 2
  set odd : Bool := decide (j % 2 = 1) with hodd_def
  -- Left boundary anchor: K_{2k} clique containing block b (leftmost block of S)
  set aL : Fin p.z := activeAnchor p odd b with haL_def
  -- Right boundary anchor: K_{2k} clique containing block (b + m - 1) % z (rightmost block)
  -- Use m.pred to avoid ℕ underflow at m = 0; when m = 0, S = ∅ (absorbing), so
  -- the conclusion is vacuous regardless of which anchor we pick.
  set aR : Fin p.z := activeAnchor p odd ⟨(b.val + m.pred) % p.z, Nat.mod_lt _ p.hz_pos⟩
    with haR_def
  -- Parity conditions: `activeAnchor_parity_jmod2` (public, Defs.lean).
  have haL_par : aL.val % 2 = j % 2 := activeAnchor_parity_jmod2 p j b
  have haR_par : aR.val % 2 = j % 2 :=
    activeAnchor_parity_jmod2 p j ⟨(b.val + m.pred) % p.z, Nat.mod_lt _ p.hz_pos⟩
  refine ⟨aL, aR, haL_par, haR_par, ?_⟩
  intro S' hop
  refine ⟨?_, ?_⟩
  · -- |blockCount(S') - blockCount(S)| ≤ 2: only the ≤ 2 boundary seam K_{2k}-cliques
    -- aL and aR (parity j % 2) interact with the arc boundary; interior cliques start
    -- at consensus and are preserved.
    exact contiguousArc_blockCount_diff_le_two p j S S' hS hop
  · -- Arc breakage → boundary seam mixed: if S' is not a contiguous arc, the breakage
    -- must occur at one of the boundary seams aL or aR.
    intro hS'_break
    have := contiguousArc_break_seam_mixed p j S S' hS hop hS'_break
    -- The helper's let-bindings unfold to our `aL` / `aR`.
    simpa [haL_def, haR_def, hodd_def, hb_def, hm_def] using this

/-- The first-failure event {arc ok at all i < j} ∩ {arc fails at j} is covered by two sets
F₁ and F₂, each with measure ≤ (1/2)^α.

When the arc holds at step (j−1)·T but breaks at j·T, the two seam K_{2k}-cliques at the
arc boundaries are the only active cliques (parity `a.val % 2 = (j−1) % 2`). Each seam
clique fails to absorb with conditional probability ≤ (1/2)^α via `perInterval_prob_lower`
and the voter model Markov property. This lemma packages the event containment and the two
per-clique probability bounds. -/
private theorem arc_fail_has_two_seam_events (Γ : ℕ) (p : Params)
    (α : ℕ) (hα : 1 ≤ α)
    (hαT : Γ * α * p.k ≤ p.T)
    (hstep : ∀ (t : ℕ) (T : Finset (CliqueVertex p.k)),
        (1 / 2 : ENNReal) ≤
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T Finset.univ +
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T ∅)
    {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ (F₁ F₂ : Set Ω),
      ({ω | ∀ i < j, IsContiguousArc p (vm.opinionZeroSet (i * p.T) ω)} ∩
       {ω | ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)}) ⊆ F₁ ∪ F₂ ∧
      ((vm.μ : Measure _) F₁).toReal ≤ (1 / 2 : ℝ) ^ α ∧
      ((vm.μ : Measure _) F₂).toReal ≤ (1 / 2 : ℝ) ^ α := by
  classical
  -- Choose seam anchors aL, aR for each arc S using contiguousArc_step_structure.
  -- We use j' = j - 1 as the interval index.
  set jm1 : ℕ := j - 1 with hjm1_def
  have hjm1_succ : jm1 + 1 = j := by rw [hjm1_def]; omega
  have hidx : jm1 * p.T + p.T = j * p.T := by
    have : jm1 + 1 = j := hjm1_succ
    calc jm1 * p.T + p.T = (jm1 + 1) * p.T := by ring
      _ = j * p.T := by rw [this]
  -- Helper: extract aL, aR per arc using Classical.choose (existence is given by
  -- contiguousArc_step_structure).
  let aL : (S : Finset (VertexSet p)) → IsContiguousArc p S → Fin p.z :=
    fun S hS => (contiguousArc_step_structure p jm1 S hS).choose
  let aR : (S : Finset (VertexSet p)) → IsContiguousArc p S → Fin p.z :=
    fun S hS => (contiguousArc_step_structure p jm1 S hS).choose_spec.choose
  -- Properties of aL, aR.
  have aL_prop : ∀ (S : Finset (VertexSet p)) (hS : IsContiguousArc p S),
      (aL S hS).val % 2 = jm1 % 2 ∧
      ∀ S' : Finset (VertexSet p),
          VoterModel.opinionProcess₂ (lowerBoundGraph p) (jm1 * p.T) p.T S S' ≠ 0 →
          |(((Finset.univ.filter (block p · ⊆ S')).card : ℤ) -
            ((Finset.univ.filter (block p · ⊆ S)).card : ℤ))| ≤ 2 ∧
          (¬IsContiguousArc p S' →
            ¬(block p (aL S hS) ∪ block p (aL S hS + 1) ⊆ S' ∨
              Disjoint (block p (aL S hS) ∪ block p (aL S hS + 1) : Finset _) S') ∨
            ¬(block p (aR S hS) ∪ block p (aR S hS + 1) ⊆ S' ∨
              Disjoint (block p (aR S hS) ∪ block p (aR S hS + 1) : Finset _) S')) := by
    intro S hS
    have hcs := (contiguousArc_step_structure p jm1 S hS).choose_spec.choose_spec
    refine ⟨hcs.1, ?_⟩
    intro S' hop
    exact hcs.2.2 S' hop
  have aR_prop : ∀ (S : Finset (VertexSet p)) (hS : IsContiguousArc p S),
      (aR S hS).val % 2 = jm1 % 2 := by
    intro S hS
    exact (contiguousArc_step_structure p jm1 S hS).choose_spec.choose_spec.2.1
  -- Define F₂_main(S, hS) and F₁_main(S, hS): seam not absorbed events.
  let F₂_main : (S : Finset (VertexSet p)) → IsContiguousArc p S → Set Ω :=
    fun S hS =>
      {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩
      {ω | ¬(block p (aR S hS) ∪ block p (aR S hS + 1) ⊆ vm.opinionZeroSet (j * p.T) ω ∨
            Disjoint (block p (aR S hS) ∪ block p (aR S hS + 1) : Finset _)
              (vm.opinionZeroSet (j * p.T) ω))}
  let F₁_main : (S : Finset (VertexSet p)) → IsContiguousArc p S → Set Ω :=
    fun S hS =>
      {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩
      {ω | ¬(block p (aL S hS) ∪ block p (aL S hS + 1) ⊆ vm.opinionZeroSet (j * p.T) ω ∨
            Disjoint (block p (aL S hS) ∪ block p (aL S hS + 1) : Finset _)
              (vm.opinionZeroSet (j * p.T) ω))}
  -- Failure event.
  set FE : Set Ω :=
    {ω | ∀ i < j, IsContiguousArc p (vm.opinionZeroSet (i * p.T) ω)} ∩
    {ω | ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)} with hFE_def
  -- F₂ := union of F₂_main over arcs S.
  set F₂ : Set Ω := ⋃ (S : Finset (VertexSet p)) (hS : IsContiguousArc p S), F₂_main S hS
    with hF₂_def
  -- F₁ := FE \ F₂. Then F₁ ∪ F₂ ⊇ FE trivially.
  set F₁ : Set Ω := FE \ F₂ with hF₁_def
  refine ⟨F₁, F₂, ?_, ?_, ?_⟩
  · -- Cover: FE ⊆ F₁ ∪ F₂.
    intro ω hω
    by_cases hω₂ : ω ∈ F₂
    · exact Or.inr hω₂
    · exact Or.inl ⟨hω, hω₂⟩
  · -- μ(F₁) ≤ (1/2)^α.
    -- F₁ ⊆ F₁_main_union ∪ NullPocket.
    -- F₁_main_union := ⋃ S arc, F₁_main(S, hS).
    -- NullPocket := FE ∩ ⋃ S arc, S' not arc, opp(S, S') = 0, {A=S, A'=S'} -- has measure 0.
    set F₁_main_union : Set Ω := ⋃ (S : Finset (VertexSet p)) (hS : IsContiguousArc p S),
        F₁_main S hS with hF₁_main_union_def
    -- NullPart := union over (S arc, S' not arc, opp = 0) of {A=S, A'=S'}.
    set NullPocket : Set Ω :=
      ⋃ (S : Finset (VertexSet p)) (_ : IsContiguousArc p S)
          (S' : Finset (VertexSet p)) (_ : ¬IsContiguousArc p S')
          (_ : VoterModel.opinionProcess₂ (lowerBoundGraph p) (jm1 * p.T) p.T S S' = 0),
        {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ {ω | vm.opinionZeroSet (j * p.T) ω = S'} with hNullPocket_def
    have hF₁_sub : F₁ ⊆ F₁_main_union ∪ NullPocket := by
      intro ω hω
      obtain ⟨hω_FE, hω_notF₂⟩ := hω
      -- ω is in failure event and not in F₂.
      simp only [hFE_def, Set.mem_inter_iff, Set.mem_setOf_eq] at hω_FE
      obtain ⟨h_arc_all, h_not_arc_j⟩ := hω_FE
      -- S = A(jm1*T) ω is an arc (jm1 < j).
      have hjm1_lt_j : jm1 < j := by rw [hjm1_def]; omega
      have hS_arc : IsContiguousArc p (vm.opinionZeroSet (jm1 * p.T) ω) := h_arc_all jm1 hjm1_lt_j
      set S := vm.opinionZeroSet (jm1 * p.T) ω with hS_def
      set S' := vm.opinionZeroSet (j * p.T) ω with hS'_def
      have hS'_notarc : ¬IsContiguousArc p S' := h_not_arc_j
      -- ω ∉ F₂ means: ω ∉ F₂_main(S, hS_arc), i.e., seam aR(S) is absorbed in S'.
      have hω_notF₂_main : ω ∉ F₂_main S hS_arc := by
        intro h
        apply hω_notF₂
        exact Set.mem_iUnion₂.mpr ⟨S, hS_arc, h⟩
      have hseam_aR : block p (aR S hS_arc) ∪ block p (aR S hS_arc + 1) ⊆ S' ∨
          Disjoint (block p (aR S hS_arc) ∪ block p (aR S hS_arc + 1) : Finset _) S' := by
        by_contra hbad
        apply hω_notF₂_main
        exact ⟨rfl, hbad⟩
      -- Now: case on whether opinionProcess₂(jm1*T, T, S, S') = 0 or not.
      by_cases hop : VoterModel.opinionProcess₂ (lowerBoundGraph p) (jm1 * p.T) p.T S S' = 0
      · -- ω ∈ NullPocket.
        right
        refine Set.mem_iUnion₂.mpr ⟨S, hS_arc, ?_⟩
        refine Set.mem_iUnion₂.mpr ⟨S', hS'_notarc, ?_⟩
        refine Set.mem_iUnion.mpr ⟨hop, ?_⟩
        exact ⟨rfl, rfl⟩
      · -- opp ≠ 0, apply hreach: seam aL or seam aR fails.
        have hreach_S' := (aL_prop S hS_arc).2 S' hop
        rcases hreach_S'.2 hS'_notarc with h_aL_fail | h_aR_fail
        · -- aL fails. ω ∈ F₁_main(S, hS_arc).
          left
          exact Set.mem_iUnion₂.mpr ⟨S, hS_arc, ⟨rfl, h_aL_fail⟩⟩
        · -- aR fails. But hseam_aR says aR is absorbed. Contradiction.
          exact absurd hseam_aR h_aR_fail
    -- μ(F₁_main_union) ≤ (1/2)^α and μ(NullPocket) = 0.
    -- Step 1: μ(NullPocket) = 0.
    have h_nullPocket_zero : (vm.μ : Measure _) NullPocket = 0 := by
      rw [hNullPocket_def]
      rw [measure_iUnion_null_iff]
      intro S
      rw [measure_iUnion_null_iff]
      intro _hS
      rw [measure_iUnion_null_iff]
      intro S'
      rw [measure_iUnion_null_iff]
      intro _hS'
      rw [measure_iUnion_null_iff]
      intro hop
      have hMk := vm.A_markovMarginal (jm1 * p.T) p.T S S'
      rw [hidx] at hMk
      rw [hMk, hop, mul_zero]
    -- Step 2: μ(F₁_main_union) ≤ (1/2)^α.
    -- F₁_main_union ⊆ ⋃_S {A=S} ∩ {seam aL(S) NOT absorbed}.
    -- Each fiber has measure ≤ μ{A=S} * (1/2)^α via complement of perInterval_prob_lower.
    have h_F₁_main_bound : ((vm.μ : Measure _) F₁_main_union).toReal ≤ (1 / 2 : ℝ) ^ α := by
      classical
      -- arcs : Finset of contiguous arcs.
      set arcs : Finset (Finset (VertexSet p)) :=
        Finset.univ.filter (IsContiguousArc p) with harcs_def
      -- F₁_main_union as a finite union over arcs S.
      have hUnion_finset :
          F₁_main_union = ⋃ S ∈ arcs, ⋃ (hS : IsContiguousArc p S), F₁_main S hS := by
        ext ω
        simp only [F₁_main_union, arcs, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
                   true_and]
        constructor
        · rintro ⟨S, hS, hω⟩; exact ⟨S, hS, hS, hω⟩
        · rintro ⟨S, hS, hS', hω⟩; exact ⟨S, hS', hω⟩
      -- Bound: μ(F₁_main_union) ≤ Σ_{S ∈ arcs} μ(F₁_main S hS).
      have h_meas_le : (vm.μ : Measure _) F₁_main_union ≤
          ∑ S ∈ arcs, (vm.μ : Measure _) (⋃ (hS : IsContiguousArc p S), F₁_main S hS) := by
        rw [hUnion_finset]
        exact measure_biUnion_finset_le _ _
      -- For each arc S, with hS : IsContiguousArc p S:
      -- μ(F₁_main S hS) ≤ μ{A=S} * (1/2)^α.
      -- The "absorbed" event for seam aL has measure ≥ μ{A=S} * (1 - (1/2)^α).
      -- Use perInterval_prob_lower with anchor aL.
      have h_arc_bound : ∀ S ∈ arcs,
          (vm.μ : Measure _) (⋃ (hS : IsContiguousArc p S), F₁_main S hS) ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ α) * (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} := by
        intro S hS_mem
        have hS : IsContiguousArc p S := (Finset.mem_filter.mp hS_mem).2
        -- Single fiber.
        have hUnion_single :
            (⋃ (hS' : IsContiguousArc p S), F₁_main S hS') = F₁_main S hS := by
          ext ω; simp only [Set.mem_iUnion]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hS, h⟩⟩
        rw [hUnion_single]
        -- F₁_main S hS = {A=S} ∩ {seam aL not absorbed}.
        have haL_par : (aL S hS).val % 2 = jm1 % 2 := (aL_prop S hS).1
        -- The "absorbed" event = ⋃_{S' ∈ consF} {A(j * p.T) = S'}.
        set consF : Finset (Finset (VertexSet p)) :=
          Finset.univ.filter (fun S' : Finset (VertexSet p) =>
            block p (aL S hS) ∪ block p (aL S hS + 1) ⊆ S' ∨
            Disjoint (block p (aL S hS) ∪ block p (aL S hS + 1)) S') with hconsF_def
        set Absorbed : Set Ω :=
          {ω | block p (aL S hS) ∪ block p (aL S hS + 1) ⊆ vm.opinionZeroSet (j * p.T) ω ∨
              Disjoint (block p (aL S hS) ∪ block p (aL S hS + 1)) (vm.opinionZeroSet (j * p.T) ω)}
          with hAbsorbed_def
        have hAbsorbed_eq :
            Absorbed = ⋃ S' ∈ consF, {ω : Ω | vm.opinionZeroSet (j * p.T) ω = S'} := by
          ext ω
          simp only [Absorbed, consF, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
                     true_and, Set.mem_setOf_eq, exists_prop]
          constructor
          · intro h; exact ⟨vm.opinionZeroSet (j * p.T) ω, h, rfl⟩
          · rintro ⟨S', h1, h2⟩; rw [h2]; exact h1
        -- Inclusion-style: F₁_main S hS ⊆ {A=S} \ ({A=S} ∩ Absorbed).
        -- Actually: F₁_main S hS = {A=S} ∩ Absorbedᶜ.
        have hF₁_eq : F₁_main S hS = {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbedᶜ := by
          rfl
        rw [hF₁_eq]
        -- μ({A=S} ∩ Absᶜ) = μ{A=S} - μ({A=S} ∩ Abs)
        -- Use measure_diff_le_iff or rewrite to inter complement.
        -- Plan: μ({A=S} ∩ Absᶜ) + μ({A=S} ∩ Abs) = μ{A=S}.
        -- By markovMarginal chained: μ({A=S} ∩ Abs) = μ{A=S} * (∑_{S' ∈ consF} opinionProcess₂ S S').
        -- ∑ ≥ ofReal(1 - (1/2)^α) (perInterval_prob_lower).
        have markovMarginal_sum :
            (vm.μ : Measure _) ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbed) =
              (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} *
                ∑ S' ∈ consF,
                  VoterModel.opinionProcess₂ (lowerBoundGraph p) (jm1 * p.T) p.T S S' := by
          rw [hAbsorbed_eq]
          rw [show ({ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩
              ⋃ S' ∈ consF, {ω : Ω | vm.opinionZeroSet (j * p.T) ω = S'}) =
              ⋃ S' ∈ consF, ({ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩
                {ω : Ω | vm.opinionZeroSet (j * p.T) ω = S'}) from by
            rw [Set.inter_iUnion]; ext ω; simp [Set.mem_iUnion]]
          rw [measure_biUnion_finset]
          · simp_rw [show ∀ S' : Finset (VertexSet p),
              ({ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ {ω : Ω | vm.opinionZeroSet (j * p.T) ω = S'}) =
              ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ {ω | vm.opinionZeroSet (jm1 * p.T + p.T) ω = S'}) from by
              intro S'
              rw [hidx]]
            simp_rw [vm.A_markovMarginal (jm1 * p.T) p.T S]
            rw [Finset.mul_sum]
          · -- pairwise disjoint
            intro S₁ _ S₂ _ hne
            apply Set.disjoint_left.mpr
            rintro ω ⟨_, hω₁⟩ ⟨_, hω₂⟩
            exact hne ((Set.mem_setOf.mp hω₁).symm.trans (Set.mem_setOf.mp hω₂))
          · -- measurable
            intro S' _
            apply MeasurableSet.inter
            · exact vm.A_meas (jm1 * p.T) _ ⟨{S}, trivial, by ext; simp⟩
            · exact vm.A_meas (j * p.T) _ ⟨{S'}, trivial, by ext; simp⟩
        -- perInterval_prob_lower.
        have h_sum_lb := perInterval_prob_lower p (aL S hS) jm1 haL_par Γ α hα hαT hstep S
        -- Rewrite ofReal(1 - (1/2)^α) as 1 - ofReal((1/2)^α) in ENNReal.
        have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by positivity
        have hpow_le_one : (1 / 2 : ℝ) ^ α ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        have h_sub_eq : ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ α) =
            1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ α) := by
          rw [ENNReal.ofReal_sub _ hpow_nn]
          simp
        rw [h_sub_eq] at h_sum_lb
        -- μ({A=S} ∩ Absᶜ) = μ{A=S} - μ({A=S} ∩ Abs).
        have h_inter_le : (vm.μ : Measure _) ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbed) ≤
            (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} := measure_mono Set.inter_subset_left
        have h_meas_S_ne_top : (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ≠ ⊤ := measure_ne_top _ _
        have h_compl_eq :
            (vm.μ : Measure _) ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbedᶜ) =
              (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} -
                (vm.μ : Measure _) ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbed) := by
          have hsplit : ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbed) ∪
              ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbedᶜ) =
              {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} := by
            rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
          have hdisj : Disjoint ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbed)
              ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbedᶜ) := by
            rw [Set.disjoint_left]
            rintro ω ⟨_, hω₁⟩ ⟨_, hω₂⟩
            exact hω₂ hω₁
          have hAbs_meas : MeasurableSet Absorbed := by
            rw [hAbsorbed_eq]
            refine MeasurableSet.biUnion consF.countable_toSet (fun S' _ => ?_)
            exact vm.A_meas (j * p.T) _ ⟨{S'}, trivial, by ext; simp⟩
          have h_meas_inter_abs_c : MeasurableSet
              ({ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbedᶜ) := by
            apply MeasurableSet.inter _ hAbs_meas.compl
            exact vm.A_meas (jm1 * p.T) _ ⟨{S}, trivial, by ext; simp⟩
          have h_union_meas : (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} =
              (vm.μ : Measure _) ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbed) +
                (vm.μ : Measure _) ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbedᶜ) := by
            rw [← measure_union hdisj h_meas_inter_abs_c, hsplit]
          rw [h_union_meas, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
        rw [h_compl_eq, markovMarginal_sum]
        have hofR_le_one : ENNReal.ofReal ((1 / 2 : ℝ) ^ α) ≤ 1 := by
          rw [show (1 : ENNReal) = ENNReal.ofReal 1 from by simp]
          exact ENNReal.ofReal_le_ofReal hpow_le_one
        calc (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} -
              (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} *
                ∑ S' ∈ consF,
                  VoterModel.opinionProcess₂ (lowerBoundGraph p) (jm1 * p.T) p.T S S'
            ≤ (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} -
              (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} *
                (1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ α)) := by
              apply tsub_le_tsub_left
              exact mul_le_mul_right h_sum_lb _
          _ = (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} *
              ENNReal.ofReal ((1 / 2 : ℝ) ^ α) := by
              rw [ENNReal.mul_sub (fun _ _ => h_meas_S_ne_top), mul_one]
              rw [ENNReal.sub_sub_cancel h_meas_S_ne_top
                (mul_le_of_le_one_right' hofR_le_one)]
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ α) *
              (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} := mul_comm _ _
      -- Sum the per-arc bounds.
      have h_sum_bound : ∑ S ∈ arcs,
          (vm.μ : Measure _) (⋃ (hS : IsContiguousArc p S), F₁_main S hS) ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ α) * 1 := by
        calc ∑ S ∈ arcs, (vm.μ : Measure _) (⋃ (hS : IsContiguousArc p S), F₁_main S hS)
            ≤ ∑ S ∈ arcs, ENNReal.ofReal ((1 / 2 : ℝ) ^ α) *
                (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} := Finset.sum_le_sum h_arc_bound
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ α) *
                ∑ S ∈ arcs, (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} := by rw [Finset.mul_sum]
          _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ α) * 1 := by
              apply mul_le_mul_right
              -- ∑ over arcs ≤ ∑ over univ = 1.
              calc ∑ S ∈ arcs, (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S}
                  ≤ ∑ S : Finset (VertexSet p), (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} := by
                    apply Finset.sum_le_sum_of_subset
                    intro S _; exact Finset.mem_univ _
                _ = 1 := by
                  -- total mass.
                  have hdisj : Pairwise (fun T₁ T₂ => Disjoint
                      ({ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = T₁}) ({ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = T₂})) := by
                    intro T₁ T₂ hne; rw [Set.disjoint_left]
                    exact fun ω h1 h2 =>
                      hne ((Set.mem_setOf_eq.mp h1).symm.trans (Set.mem_setOf_eq.mp h2))
                  have hmeasT : ∀ T : Finset (VertexSet p),
                      MeasurableSet {ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = T} :=
                    fun T => vm.A_meas (jm1 * p.T) _ ⟨{T}, trivial, by ext; simp⟩
                  have huniv : (⋃ T : Finset (VertexSet p),
                      {ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = T}) = Set.univ := by
                    ext ω; simp
                  rw [← measure_univ (μ := (vm.μ : Measure Ω)), ← huniv,
                      measure_iUnion hdisj hmeasT, tsum_fintype]
      -- Combine.
      have h_F₁_main_meas_le :
          (vm.μ : Measure _) F₁_main_union ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ α) := by
        calc (vm.μ : Measure _) F₁_main_union
            ≤ ∑ S ∈ arcs, (vm.μ : Measure _) (⋃ (hS : IsContiguousArc p S), F₁_main S hS) := h_meas_le
          _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ α) * 1 := h_sum_bound
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ α) := mul_one _
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by positivity
      have h_toReal :
          ((vm.μ : Measure _) F₁_main_union).toReal ≤ (1 / 2 : ℝ) ^ α := by
        rw [show ((1 / 2 : ℝ) ^ α) = (ENNReal.ofReal ((1 / 2 : ℝ) ^ α)).toReal from
            (ENNReal.toReal_ofReal hpow_nn).symm]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h_F₁_main_meas_le
      exact h_toReal
    -- Combine: F₁ ⊆ F₁_main_union ∪ NullPocket; μ(F₁) ≤ μ(F₁_main) + μ(NullPocket).
    have hF₁_meas_le :
        (vm.μ : Measure _) F₁ ≤ (vm.μ : Measure _) F₁_main_union + (vm.μ : Measure _) NullPocket := by
      calc (vm.μ : Measure _) F₁ ≤ (vm.μ : Measure _) (F₁_main_union ∪ NullPocket) := measure_mono hF₁_sub
        _ ≤ (vm.μ : Measure _) F₁_main_union + (vm.μ : Measure _) NullPocket := measure_union_le _ _
    have hF₁_meas_le' :
        (vm.μ : Measure _) F₁ ≤ (vm.μ : Measure _) F₁_main_union := by
      rw [h_nullPocket_zero, add_zero] at hF₁_meas_le
      exact hF₁_meas_le
    have hF1_ne : (vm.μ : Measure _) F₁ ≠ ⊤ := measure_ne_top _ _
    have hF1main_ne : (vm.μ : Measure _) F₁_main_union ≠ ⊤ := measure_ne_top _ _
    have :=
      ENNReal.toReal_mono hF1main_ne hF₁_meas_le'
    linarith [this, h_F₁_main_bound]
  · -- μ(F₂) ≤ (1/2)^α: same proof structure, using aR.
    classical
    set arcs : Finset (Finset (VertexSet p)) :=
      Finset.univ.filter (IsContiguousArc p) with harcs_def
    have hUnion_finset :
        F₂ = ⋃ S ∈ arcs, ⋃ (hS : IsContiguousArc p S), F₂_main S hS := by
      ext ω
      simp only [F₂, arcs, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
                 true_and]
      constructor
      · rintro ⟨S, hS, hω⟩; exact ⟨S, hS, hS, hω⟩
      · rintro ⟨S, hS, hS', hω⟩; exact ⟨S, hS', hω⟩
    have h_meas_le : (vm.μ : Measure _) F₂ ≤
        ∑ S ∈ arcs, (vm.μ : Measure _) (⋃ (hS : IsContiguousArc p S), F₂_main S hS) := by
      rw [hUnion_finset]
      exact measure_biUnion_finset_le _ _
    have h_arc_bound : ∀ S ∈ arcs,
        (vm.μ : Measure _) (⋃ (hS : IsContiguousArc p S), F₂_main S hS) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ α) * (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} := by
      intro S hS_mem
      have hS : IsContiguousArc p S := (Finset.mem_filter.mp hS_mem).2
      have hUnion_single :
          (⋃ (hS' : IsContiguousArc p S), F₂_main S hS') = F₂_main S hS := by
        ext ω; simp only [Set.mem_iUnion]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hS, h⟩⟩
      rw [hUnion_single]
      have haR_par : (aR S hS).val % 2 = jm1 % 2 := aR_prop S hS
      set consF : Finset (Finset (VertexSet p)) :=
        Finset.univ.filter (fun S' : Finset (VertexSet p) =>
          block p (aR S hS) ∪ block p (aR S hS + 1) ⊆ S' ∨
          Disjoint (block p (aR S hS) ∪ block p (aR S hS + 1)) S') with hconsF_def
      set Absorbed : Set Ω :=
        {ω | block p (aR S hS) ∪ block p (aR S hS + 1) ⊆ vm.opinionZeroSet (j * p.T) ω ∨
            Disjoint (block p (aR S hS) ∪ block p (aR S hS + 1)) (vm.opinionZeroSet (j * p.T) ω)}
        with hAbsorbed_def
      have hAbsorbed_eq :
          Absorbed = ⋃ S' ∈ consF, {ω : Ω | vm.opinionZeroSet (j * p.T) ω = S'} := by
        ext ω
        simp only [Absorbed, consF, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
                   true_and, Set.mem_setOf_eq, exists_prop]
        constructor
        · intro h; exact ⟨vm.opinionZeroSet (j * p.T) ω, h, rfl⟩
        · rintro ⟨S', h1, h2⟩; rw [h2]; exact h1
      have hF₂_eq : F₂_main S hS = {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbedᶜ := by
        rfl
      rw [hF₂_eq]
      have markovMarginal_sum :
          (vm.μ : Measure _) ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbed) =
            (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} *
              ∑ S' ∈ consF,
                VoterModel.opinionProcess₂ (lowerBoundGraph p) (jm1 * p.T) p.T S S' := by
        rw [hAbsorbed_eq]
        rw [show ({ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩
            ⋃ S' ∈ consF, {ω : Ω | vm.opinionZeroSet (j * p.T) ω = S'}) =
            ⋃ S' ∈ consF, ({ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩
              {ω : Ω | vm.opinionZeroSet (j * p.T) ω = S'}) from by
          rw [Set.inter_iUnion]; ext ω; simp [Set.mem_iUnion]]
        rw [measure_biUnion_finset]
        · simp_rw [show ∀ S' : Finset (VertexSet p),
            ({ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ {ω : Ω | vm.opinionZeroSet (j * p.T) ω = S'}) =
            ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ {ω | vm.opinionZeroSet (jm1 * p.T + p.T) ω = S'}) from by
            intro S'; rw [hidx]]
          simp_rw [vm.A_markovMarginal (jm1 * p.T) p.T S]
          rw [Finset.mul_sum]
        · intro S₁ _ S₂ _ hne
          apply Set.disjoint_left.mpr
          rintro ω ⟨_, hω₁⟩ ⟨_, hω₂⟩
          exact hne ((Set.mem_setOf.mp hω₁).symm.trans (Set.mem_setOf.mp hω₂))
        · intro S' _
          apply MeasurableSet.inter
          · exact vm.A_meas (jm1 * p.T) _ ⟨{S}, trivial, by ext; simp⟩
          · exact vm.A_meas (j * p.T) _ ⟨{S'}, trivial, by ext; simp⟩
      have h_sum_lb := perInterval_prob_lower p (aR S hS) jm1 haR_par Γ α hα hαT hstep S
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by positivity
      have hpow_le_one : (1 / 2 : ℝ) ^ α ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have h_sub_eq : ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ α) =
          1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ α) := by
        rw [ENNReal.ofReal_sub _ hpow_nn]; simp
      rw [h_sub_eq] at h_sum_lb
      have h_meas_S_ne_top : (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ≠ ⊤ := measure_ne_top _ _
      have h_compl_eq :
          (vm.μ : Measure _) ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbedᶜ) =
            (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} -
              (vm.μ : Measure _) ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbed) := by
        have hsplit : ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbed) ∪
            ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbedᶜ) =
            {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} := by
          rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
        have hdisj : Disjoint ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbed)
            ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbedᶜ) := by
          rw [Set.disjoint_left]
          rintro ω ⟨_, hω₁⟩ ⟨_, hω₂⟩
          exact hω₂ hω₁
        have hAbs_meas : MeasurableSet Absorbed := by
          rw [hAbsorbed_eq]
          refine MeasurableSet.biUnion consF.countable_toSet (fun S' _ => ?_)
          exact vm.A_meas (j * p.T) _ ⟨{S'}, trivial, by ext; simp⟩
        have h_meas_inter_abs_c : MeasurableSet
            ({ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbedᶜ) := by
          apply MeasurableSet.inter _ hAbs_meas.compl
          exact vm.A_meas (jm1 * p.T) _ ⟨{S}, trivial, by ext; simp⟩
        have h_union_meas : (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} =
            (vm.μ : Measure _) ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbed) +
              (vm.μ : Measure _) ({ω | vm.opinionZeroSet (jm1 * p.T) ω = S} ∩ Absorbedᶜ) := by
          rw [← measure_union hdisj h_meas_inter_abs_c, hsplit]
        rw [h_union_meas, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
      rw [h_compl_eq, markovMarginal_sum]
      have hofR_le_one : ENNReal.ofReal ((1 / 2 : ℝ) ^ α) ≤ 1 := by
        rw [show (1 : ENNReal) = ENNReal.ofReal 1 from by simp]
        exact ENNReal.ofReal_le_ofReal hpow_le_one
      calc (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} -
            (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} *
              ∑ S' ∈ consF,
                VoterModel.opinionProcess₂ (lowerBoundGraph p) (jm1 * p.T) p.T S S'
          ≤ (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} -
            (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} *
              (1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ α)) := by
            apply tsub_le_tsub_left
            exact mul_le_mul_right h_sum_lb _
        _ = (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} *
            ENNReal.ofReal ((1 / 2 : ℝ) ^ α) := by
            rw [ENNReal.mul_sub (fun _ _ => h_meas_S_ne_top), mul_one]
            rw [ENNReal.sub_sub_cancel h_meas_S_ne_top
              (mul_le_of_le_one_right' hofR_le_one)]
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ α) *
            (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} := mul_comm _ _
    have h_sum_bound : ∑ S ∈ arcs,
        (vm.μ : Measure _) (⋃ (hS : IsContiguousArc p S), F₂_main S hS) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ α) * 1 := by
      calc ∑ S ∈ arcs, (vm.μ : Measure _) (⋃ (hS : IsContiguousArc p S), F₂_main S hS)
          ≤ ∑ S ∈ arcs, ENNReal.ofReal ((1 / 2 : ℝ) ^ α) *
              (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} := Finset.sum_le_sum h_arc_bound
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ α) *
              ∑ S ∈ arcs, (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} := by rw [Finset.mul_sum]
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ α) * 1 := by
            apply mul_le_mul_right
            calc ∑ S ∈ arcs, (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S}
                ≤ ∑ S : Finset (VertexSet p), (vm.μ : Measure _) {ω | vm.opinionZeroSet (jm1 * p.T) ω = S} := by
                  apply Finset.sum_le_sum_of_subset
                  intro S _; exact Finset.mem_univ _
              _ = 1 := by
                have hdisj : Pairwise (fun T₁ T₂ => Disjoint
                    ({ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = T₁}) ({ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = T₂})) := by
                  intro T₁ T₂ hne; rw [Set.disjoint_left]
                  exact fun ω h1 h2 =>
                    hne ((Set.mem_setOf_eq.mp h1).symm.trans (Set.mem_setOf_eq.mp h2))
                have hmeasT : ∀ T : Finset (VertexSet p),
                    MeasurableSet {ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = T} :=
                  fun T => vm.A_meas (jm1 * p.T) _ ⟨{T}, trivial, by ext; simp⟩
                have huniv : (⋃ T : Finset (VertexSet p),
                    {ω : Ω | vm.opinionZeroSet (jm1 * p.T) ω = T}) = Set.univ := by
                  ext ω; simp
                rw [← measure_univ (μ := (vm.μ : Measure Ω)), ← huniv,
                    measure_iUnion hdisj hmeasT, tsum_fintype]
    have h_F₂_meas_le :
        (vm.μ : Measure _) F₂ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ α) := by
      calc (vm.μ : Measure _) F₂
          ≤ ∑ S ∈ arcs, (vm.μ : Measure _) (⋃ (hS : IsContiguousArc p S), F₂_main S hS) := h_meas_le
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ α) * 1 := h_sum_bound
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ α) := mul_one _
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by positivity
    rw [show ((1 / 2 : ℝ) ^ α) = (ENNReal.ofReal ((1 / 2 : ℝ) ^ α)).toReal from
        (ENNReal.toReal_ofReal hpow_nn).symm]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h_F₂_meas_le

/-- Per-step arc-failure bound.

If the arc invariant holds at all steps `0, …, j-1` but fails at step `j`
(i.e., the state is NOT a contiguous arc of whole blocks at time `j·T`), then
some seam K_{2k}-clique in interval `I_j` failed to absorb. There are at most
two such seam cliques, each failing with probability `≤ (1/2)^α` by
`arc_fail_has_two_seam_events`. Hence this first-failure event has measure
`≤ 2 · (1/2)^α`. -/
private theorem arc_fail_per_step (Γ : ℕ) (p : Params)
    (α : ℕ) (hα : 1 ≤ α)
    (hαT : Γ * α * p.k ≤ p.T)
    (hstep : ∀ (t : ℕ) (T : Finset (CliqueVertex p.k)),
        (1 / 2 : ENNReal) ≤
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T Finset.univ +
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T ∅)
    {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω)
    (j : ℕ) (hj : 1 ≤ j) :
    ((vm.μ : Measure _) ({ω | ∀ i < j, IsContiguousArc p (vm.opinionZeroSet (i * p.T) ω)} ∩
           {ω | ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)})).toReal
    ≤ 2 * (1 / 2 : ℝ) ^ α := by
  obtain ⟨F₁, F₂, hcover, hF₁, hF₂⟩ :=
    arc_fail_has_two_seam_events Γ p α hα hαT hstep vm j hj
  have hF1ne : (vm.μ : Measure _) F₁ ≠ ⊤ := measure_ne_top _ _
  have hF2ne : (vm.μ : Measure _) F₂ ≠ ⊤ := measure_ne_top _ _
  have hF12ne : (vm.μ : Measure _) F₁ + (vm.μ : Measure _) F₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hF1ne, hF2ne⟩
  calc ((vm.μ : Measure _) ({ω | ∀ i < j, IsContiguousArc p (vm.opinionZeroSet (i * p.T) ω)} ∩
               {ω | ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)})).toReal
      ≤ ((vm.μ : Measure _) (F₁ ∪ F₂)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcover)
    _ ≤ ((vm.μ : Measure _) F₁ + (vm.μ : Measure _) F₂).toReal :=
          ENNReal.toReal_mono hF12ne (measure_union_le _ _)
    _ = ((vm.μ : Measure _) F₁).toReal + ((vm.μ : Measure _) F₂).toReal :=
          ENNReal.toReal_add hF1ne hF2ne
    _ ≤ (1 / 2 : ℝ) ^ α + (1 / 2 : ℝ) ^ α := add_le_add hF₁ hF₂
    _ = 2 * (1 / 2 : ℝ) ^ α := by ring

/-- Step-failure bound: P(∃ j ≤ N, arc invariant fails at j·T) ≤ 1/450.

At most 2 seam cliques are mixed per interval; each fails consensus with
probability ≤ (1/2)^α (by `perInterval_prob_lower`). Union bound over N
intervals: P(arcFails) ≤ N · 2 · (1/2)^α ≤ (z²/45) · (2/z³) = 2/(45z) ≤ 1/450. -/
theorem arc_fail_event_le (Γ : ℕ) (p : Params)
    (hz20 : 20 ≤ p.z)
    (α : ℕ) (hα : 1 ≤ α) (hαz2 : (1 / 2 : ℝ) ^ α ≤ 1 / (p.z : ℝ) ^ 3)
    (hαT : Γ * α * p.k ≤ p.T)
    (hstep : ∀ (t : ℕ) (T : Finset (CliqueVertex p.k)),
        (1 / 2 : ENNReal) ≤
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T Finset.univ +
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T ∅)
    {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω)
    (hA₀ : ∀ᵐ ω ∂(vm.μ : Measure Ω), vm.opinionZeroSet 0 ω = halfCutLow p) (N : ℕ)
    (hN : (N : ℝ) < (p.z : ℝ) ^ 2 / 45) :
    ((vm.μ : Measure _) {ω | ∃ j ≤ N, ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)}).toReal ≤ 1 / 450 := by
  classical
  -- First-failure decomposition. Define
  --   FF j = {arc holds at all i < j} ∩ {arc fails at j}.
  -- Then {∃ j ≤ N, ¬arc(j)} ⊆ ⋃ j ∈ Icc 1 N, FF j, because arc(0) is true
  -- (from `hA₀` + `halfCutLow_isContiguousArc`), so the minimal failing index
  -- is ≥ 1 and ≤ N.
  set FF : ℕ → Set Ω :=
    fun j => {ω | ∀ i < j, IsContiguousArc p (vm.opinionZeroSet (i * p.T) ω)} ∩
             {ω | ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)}
  -- The initial arc holds only a.e.; its complement is a null set `Bad0`.
  set Bad0 : Set Ω := {ω | ¬IsContiguousArc p (vm.opinionZeroSet 0 ω)} with hBad0_def
  have hBad0_zero : (vm.μ : Measure _) Bad0 = 0 := by
    rw [hBad0_def, ← MeasureTheory.ae_iff]
    filter_upwards [hA₀] with ω hω
    rw [hω]; exact halfCutLow_isContiguousArc p
  -- On the good event (arc holds at 0), a first arc failure occurs at some `1 ≤ j ≤ N`;
  -- outcomes violating this land in the null set `Bad0`.
  have h_sub : {ω : Ω | ∃ j ≤ N, ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)} ⊆
      (⋃ j ∈ Finset.Icc 1 N, FF j) ∪ Bad0 := by
    intro ω hω
    by_cases harc0ω : IsContiguousArc p (vm.opinionZeroSet 0 ω)
    · refine Set.mem_union_left _ ?_
      -- Predicate `Q j ↔ j ≤ N ∧ ¬arc(j)`.
      obtain ⟨j₀, hj₀N, hj₀⟩ := hω
      let Q : ℕ → Prop := fun j => j ≤ N ∧ ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)
      have hQj₀ : Q j₀ := ⟨hj₀N, hj₀⟩
      let j_star := Nat.find ⟨j₀, hQj₀⟩
      have hQjs : Q j_star := Nat.find_spec ⟨j₀, hQj₀⟩
      have hjs_min : ∀ i, i < j_star → ¬ Q i := fun i hi => Nat.find_min _ hi
      have hjs_le : j_star ≤ N := hQjs.1
      have hjs_fail : ¬IsContiguousArc p (vm.opinionZeroSet (j_star * p.T) ω) := hQjs.2
      have hjs_pos : 1 ≤ j_star := by
        by_contra hlt
        push Not at hlt
        interval_cases j_star
        have : IsContiguousArc p (vm.opinionZeroSet (0 * p.T) ω) := by
          rw [Nat.zero_mul]; exact harc0ω
        exact hjs_fail this
      refine Set.mem_iUnion₂.mpr ⟨j_star, ?_, ?_, hjs_fail⟩
      · exact Finset.mem_Icc.mpr ⟨hjs_pos, hjs_le⟩
      · intro i hi
        have hQi : ¬ Q i := hjs_min i hi
        by_contra hne
        exact hQi ⟨Nat.le_trans (Nat.le_of_lt hi) hjs_le, hne⟩
    · exact Set.mem_union_right _ harc0ω
  -- Sub-additivity: μ(⋃ FF j) ≤ ∑ μ(FF j).
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by positivity
  have h2pow_nn : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ α := by positivity
  have h_per : ∀ j ∈ Finset.Icc 1 N, ((vm.μ : Measure _) (FF j)).toReal ≤ 2 * (1 / 2 : ℝ) ^ α := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact arc_fail_per_step Γ p α hα hαT hstep vm j hj1
  -- Step 1: μ(bad) ≤ μ(⋃ FF) ≤ ∑ μ(FF).
  have h_meas_le :
      (vm.μ : Measure _) {ω : Ω | ∃ j ≤ N, ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)} ≤
        ∑ j ∈ Finset.Icc 1 N, (vm.μ : Measure _) (FF j) := by
    calc (vm.μ : Measure _) {ω : Ω | ∃ j ≤ N, ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)}
        ≤ (vm.μ : Measure _) ((⋃ j ∈ Finset.Icc 1 N, FF j) ∪ Bad0) := measure_mono h_sub
      _ ≤ (vm.μ : Measure _) (⋃ j ∈ Finset.Icc 1 N, FF j) + (vm.μ : Measure _) Bad0 :=
            measure_union_le _ _
      _ = (vm.μ : Measure _) (⋃ j ∈ Finset.Icc 1 N, FF j) := by rw [hBad0_zero, add_zero]
      _ ≤ ∑ j ∈ Finset.Icc 1 N, (vm.μ : Measure _) (FF j) := measure_biUnion_finset_le _ _
  -- Step 2: convert to ℝ via toReal monotonicity, then bound the sum.
  have h_sum_ne_top : ∀ j ∈ Finset.Icc 1 N, (vm.μ : Measure _) (FF j) ≠ ⊤ :=
    fun j _ => measure_ne_top _ _
  have h_sum_total_ne_top : (∑ j ∈ Finset.Icc 1 N, (vm.μ : Measure _) (FF j)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr h_sum_ne_top
  have h_real_le :
      ((vm.μ : Measure _) {ω : Ω | ∃ j ≤ N, ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)}).toReal ≤
        ∑ j ∈ Finset.Icc 1 N, ((vm.μ : Measure _) (FF j)).toReal := by
    have h1 : ((vm.μ : Measure _) {ω : Ω | ∃ j ≤ N, ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)}).toReal ≤
        (∑ j ∈ Finset.Icc 1 N, (vm.μ : Measure _) (FF j)).toReal :=
      ENNReal.toReal_mono h_sum_total_ne_top h_meas_le
    have h2 : (∑ j ∈ Finset.Icc 1 N, (vm.μ : Measure _) (FF j)).toReal =
        ∑ j ∈ Finset.Icc 1 N, ((vm.μ : Measure _) (FF j)).toReal :=
      ENNReal.toReal_sum h_sum_ne_top
    linarith [h2 ▸ h1]
  have h_sum_le :
      ∑ j ∈ Finset.Icc 1 N, ((vm.μ : Measure _) (FF j)).toReal ≤
        ∑ _j ∈ Finset.Icc 1 N, 2 * (1 / 2 : ℝ) ^ α :=
    Finset.sum_le_sum h_per
  have h_sum_const :
      ∑ _j ∈ Finset.Icc 1 N, (2 * (1 / 2 : ℝ) ^ α) =
        (N : ℝ) * (2 * (1 / 2 : ℝ) ^ α) := by
    rw [Finset.sum_const, Nat.card_Icc]
    have hNN : (N + 1 - 1 : ℕ) = N := by omega
    rw [hNN, nsmul_eq_mul]
  -- Step 3: arithmetic. N · 2 · (1/2)^α ≤ (z²/45) · 2 · (1/z³) = 2/(45z) ≤ 1/450.
  have hzR_pos : (0 : ℝ) < (p.z : ℝ) := by
    have : (1 : ℕ) ≤ p.z := p.hz_pos
    exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos this
  have hz20R : (20 : ℝ) ≤ (p.z : ℝ) := by exact_mod_cast hz20
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  -- N · 2 · (1/2)^α ≤ N · 2 · (1/z³)
  have h_step1 : (N : ℝ) * (2 * (1 / 2 : ℝ) ^ α) ≤
      (N : ℝ) * (2 * (1 / (p.z : ℝ) ^ 3)) := by
    have : (2 : ℝ) * (1 / 2 : ℝ) ^ α ≤ 2 * (1 / (p.z : ℝ) ^ 3) := by
      have h2nn : (0 : ℝ) ≤ 2 := by norm_num
      linarith [hαz2]
    nlinarith [hN_nn, this]
  -- N · 2 · (1/z³) ≤ (z²/45) · 2 · (1/z³) = 2/(45z) ≤ 1/450
  have h_step2 : (N : ℝ) * (2 * (1 / (p.z : ℝ) ^ 3)) ≤ 1 / 450 := by
    have h_inv_nn : (0 : ℝ) ≤ 2 * (1 / (p.z : ℝ) ^ 3) := by positivity
    -- N · (2/z³) ≤ (z²/45) · (2/z³)
    have hmul : (N : ℝ) * (2 * (1 / (p.z : ℝ) ^ 3)) ≤
        ((p.z : ℝ) ^ 2 / 45) * (2 * (1 / (p.z : ℝ) ^ 3)) := by
      exact mul_le_mul_of_nonneg_right hN.le h_inv_nn
    have hz_ne : ((p.z : ℝ)) ≠ 0 := ne_of_gt hzR_pos
    have hsimpl : ((p.z : ℝ) ^ 2 / 45) * (2 * (1 / (p.z : ℝ) ^ 3)) = 2 / (45 * (p.z : ℝ)) := by
      field_simp
    have hfin : 2 / (45 * (p.z : ℝ)) ≤ 1 / 450 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 450)]
      linarith [hz20R]
    linarith [hmul, hsimpl.le, hsimpl.ge, hfin]
  -- Chain everything.
  calc ((vm.μ : Measure _) {ω : Ω | ∃ j ≤ N, ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)}).toReal
      ≤ ∑ j ∈ Finset.Icc 1 N, ((vm.μ : Measure _) (FF j)).toReal := h_real_le
    _ ≤ ∑ _j ∈ Finset.Icc 1 N, (2 * (1 / 2 : ℝ) ^ α) := h_sum_le
    _ = (N : ℝ) * (2 * (1 / 2 : ℝ) ^ α) := h_sum_const
    _ ≤ (N : ℝ) * (2 * (1 / (p.z : ℝ) ^ 3)) := h_step1
    _ ≤ 1 / 450 := h_step2

end TemporalGraph.VoterProcess.LowerBound

end

/-! ### LowerBound.Absorption.Martingale -/

section

/-! ## Main results

The boundary filtration, `boundaryDelta` conditional-expectation and
martingale structure of `boundaryDeltaProcess`, the Azuma exponential
bound, and `blockCount_good_azuma_bound` / `blockCount_absorbed_ub`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators


namespace TemporalGraph.VoterProcess.LowerBound

/-- First interval index at which the arc invariant fails; `⊤` if arc holds forever.
Equal to `inf {j : WithTop ℕ | j ≠ ⊤ ∧ ¬IsContiguousArc at j·T ω}`. -/
noncomputable def arcFailTime (p : Params) {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω) (ω : Ω) : WithTop ℕ :=
  sInf {j : WithTop ℕ | j ≠ ⊤ ∧ ¬IsContiguousArc p (vm.opinionZeroSet (j.getD 0 * p.T) ω)}

/-- Filtration at boundary times `j·T`, pulled back from `vm.ℱ`. -/
noncomputable def boundaryFiltration (p : Params) {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω) :
    MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq j := vm.ℱ (j * p.T)
  mono' {_ _} hij := vm.ℱ.mono (Nat.mul_le_mul_right p.T hij)
  le' j := vm.ℱ.le (j * p.T)

/-- Strong consensus preservation: if `seam(a) ⊆ S` then `seam(a) ⊆ S'`. -/
private theorem opinionProcess₂_seam_subset_preserved (p : Params) (a : Fin p.z)
    (j : ℕ) (ha : a.val % 2 = j % 2) (S S' : Finset (VertexSet p))
    (hsub : block p a ∪ block p (a + 1) ⊆ S)
    (hop : VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S' ≠ 0) :
    block p a ∪ block p (a + 1) ⊆ S' := by
  -- Use opinionProcess₂_clique_marginal: cliqueRestrict a S = univ → cliqueRestrict a S' = univ.
  have hres_S : cliqueRestrict p a S = (Finset.univ : Finset (CliqueVertex p.k)) := by
    have h_iff := (cliqueFinset_consensus_iff p a S).mp (Or.inl hsub)
    rcases h_iff with huniv | hempty
    · exact huniv
    · exfalso
      have hblock_a_nonempty : (block p a).Nonempty := by
        have := card_block p a
        exact Finset.card_pos.mp (this ▸ p.hk_pos)
      obtain ⟨w, hw⟩ := hblock_a_nonempty
      have hw_seam : w ∈ block p a ∪ block p (a + 1) := Finset.mem_union_left _ hw
      have hw_S : w ∈ S := hsub hw_seam
      have hw_in : toCliqueVtx p a w ∈ cliqueRestrict p a S :=
        (mem_cliqueRestrict_iff p a S w hw_seam).mpr hw_S
      rw [hempty] at hw_in
      exact (Finset.notMem_empty _) hw_in
  have hmarg := opinionProcess₂_clique_marginal p a j p.T (le_refl _) ha S
  have hmap_ne : (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S).map
      (cliqueRestrict p a) (cliqueRestrict p a S') ≠ 0 := by
    rw [PMF.map_apply]
    apply ne_of_gt
    have hpos : 0 < VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S' :=
      lt_of_le_of_ne zero_le (Ne.symm hop)
    refine lt_of_lt_of_le hpos ?_
    have hle := ENNReal.le_tsum
      (f := fun a_1 => if cliqueRestrict p a S' = cliqueRestrict p a a_1 then
          VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S a_1 else 0) S'
    simp only [if_true] at hle; refine hle.trans (le_of_eq ?_); congr 1; ext; split_ifs <;> rfl
  rw [hmarg, hres_S, opinionProcess₂_univ_eq_pure, PMF.pure_apply] at hmap_ne
  split_ifs at hmap_ne with hcr
  · -- cliqueRestrict a S' = univ. So all of cliqueFinset a ⊆ S'.
    -- hcr : Finset.univ = cliqueRestrict p a S' (from pure_apply if-then-else).
    intro v hv
    have hcr' : cliqueRestrict p a S' = Finset.univ := hcr
    rcases (cliqueFinset_consensus_iff p a S').mpr (Or.inl hcr') with huniv | hempty
    · exact huniv hv
    · -- disjoint(seam, S'), contradicts seam ⊆ S' (need block a non-empty).
      exfalso
      have hblock_a_nonempty : (block p a).Nonempty := by
        have := card_block p a
        exact Finset.card_pos.mp (this ▸ p.hk_pos)
      obtain ⟨w, hw⟩ := hblock_a_nonempty
      have hw_seam : w ∈ block p a ∪ block p (a + 1) := Finset.mem_union_left _ hw
      have hw_S' : w ∈ S' := by
        have hin : toCliqueVtx p a w ∈ cliqueRestrict p a S' := by
          rw [hcr']; exact Finset.mem_univ _
        exact (mem_cliqueRestrict_iff p a S' w hw_seam).mp hin
      exact Finset.disjoint_left.mp hempty hw_seam hw_S'
  · exact absurd rfl hmap_ne

/-- Strong consensus preservation: if `seam(a)` disjoint from `S` then `seam(a)` disjoint from `S'`. -/
private theorem opinionProcess₂_seam_disjoint_preserved (p : Params) (a : Fin p.z)
    (j : ℕ) (ha : a.val % 2 = j % 2) (S S' : Finset (VertexSet p))
    (hdisj : Disjoint (block p a ∪ block p (a + 1)) S)
    (hop : VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S' ≠ 0) :
    Disjoint (block p a ∪ block p (a + 1)) S' := by
  have hres_S : cliqueRestrict p a S = (∅ : Finset (CliqueVertex p.k)) := by
    have h_iff := (cliqueFinset_consensus_iff p a S).mp (Or.inr hdisj)
    rcases h_iff with huniv | hempty
    · exfalso
      have hblock_a_nonempty : (block p a).Nonempty := by
        have := card_block p a
        exact Finset.card_pos.mp (this ▸ p.hk_pos)
      obtain ⟨w, hw⟩ := hblock_a_nonempty
      have hw_seam : w ∈ block p a ∪ block p (a + 1) := Finset.mem_union_left _ hw
      have hw_nS : w ∉ S := fun hw_S => Finset.disjoint_left.mp hdisj hw_seam hw_S
      have hw_in_univ : toCliqueVtx p a w ∈ cliqueRestrict p a S := by
        rw [huniv]; exact Finset.mem_univ _
      have hw_S : w ∈ S := (mem_cliqueRestrict_iff p a S w hw_seam).mp hw_in_univ
      exact hw_nS hw_S
    · exact hempty
  have hmarg := opinionProcess₂_clique_marginal p a j p.T (le_refl _) ha S
  have hmap_ne : (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S).map
      (cliqueRestrict p a) (cliqueRestrict p a S') ≠ 0 := by
    rw [PMF.map_apply]
    apply ne_of_gt
    have hpos : 0 < VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S' :=
      lt_of_le_of_ne zero_le (Ne.symm hop)
    refine lt_of_lt_of_le hpos ?_
    have hle := ENNReal.le_tsum
      (f := fun a_1 => if cliqueRestrict p a S' = cliqueRestrict p a a_1 then
          VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S a_1 else 0) S'
    simp only [if_true] at hle; refine hle.trans (le_of_eq ?_); congr 1; ext; split_ifs <;> rfl
  rw [hmarg, hres_S, opinionProcess₂_empty_eq_pure, PMF.pure_apply] at hmap_ne
  split_ifs at hmap_ne with hcr
  · -- cliqueRestrict a S' = ∅. So all of cliqueFinset a is disjoint from S'.
    have hcr' : cliqueRestrict p a S' = ∅ := hcr
    rcases (cliqueFinset_consensus_iff p a S').mpr (Or.inr hcr') with huniv | hempty
    · -- seam ⊆ S', then cliqueRestrict ≠ ∅.
      exfalso
      have hblock_a_nonempty : (block p a).Nonempty := by
        have := card_block p a
        exact Finset.card_pos.mp (this ▸ p.hk_pos)
      obtain ⟨w, hw⟩ := hblock_a_nonempty
      have hw_seam : w ∈ block p a ∪ block p (a + 1) := Finset.mem_union_left _ hw
      have hw_S' : w ∈ S' := huniv hw_seam
      have hw_in : toCliqueVtx p a w ∈ cliqueRestrict p a S' :=
        (mem_cliqueRestrict_iff p a S' w hw_seam).mpr hw_S'
      rw [hcr'] at hw_in
      exact (Finset.notMem_empty _) hw_in
    · exact hempty
  · exact absurd rfl hmap_ne

/-- Auxiliary iff: `block p a ⊆ S' ∧ block p (a+1) ⊆ S' ↔ cliqueRestrict p a S' = univ`.

Holds for any `S'` (no contiguity assumption needed). Follows from
`cliqueFinset_consensus_iff` together with the fact that `cliqueRestrict = univ`
forces every clique vertex into `S'`. -/
private theorem block_pair_subset_iff_cliqueRestrict_univ (p : Params) (a : Fin p.z)
    (S' : Finset (VertexSet p)) :
    (block p a ⊆ S' ∧ block p (a + 1) ⊆ S') ↔
      cliqueRestrict p a S' = (Finset.univ : Finset (CliqueVertex p.k)) := by
  constructor
  · rintro ⟨hba, hba1⟩
    have hsub : block p a ∪ block p (a + 1) ⊆ S' := Finset.union_subset hba hba1
    have h_iff := (cliqueFinset_consensus_iff p a S').mp (Or.inl hsub)
    rcases h_iff with huniv | hempty
    · exact huniv
    · exfalso
      have hblock_a_nonempty : (block p a).Nonempty := by
        have := card_block p a
        exact Finset.card_pos.mp (this ▸ p.hk_pos)
      obtain ⟨w, hw⟩ := hblock_a_nonempty
      have hw_seam : w ∈ block p a ∪ block p (a + 1) := Finset.mem_union_left _ hw
      have hw_S' : w ∈ S' := hba hw
      have hw_in : toCliqueVtx p a w ∈ cliqueRestrict p a S' :=
        (mem_cliqueRestrict_iff p a S' w hw_seam).mpr hw_S'
      rw [hempty] at hw_in
      exact (Finset.notMem_empty _) hw_in
  · intro huniv
    -- cliqueRestrict = univ ⟹ every v ∈ cliqueFinset p a lies in S'.
    have hall : ∀ v ∈ cliqueFinset p a, v ∈ S' := by
      intro v hv
      have : toCliqueVtx p a v ∈ cliqueRestrict p a S' := by
        rw [huniv]; exact Finset.mem_univ _
      exact (mem_cliqueRestrict_iff p a S' v hv).mp this
    refine ⟨?_, ?_⟩
    · intro v hv
      exact hall v (Finset.mem_union_left _ hv)
    · intro v hv
      exact hall v (Finset.mem_union_right _ hv)

/-- Auxiliary iff, contiguous case: for `S'` a contiguous arc,
`¬ block p a ⊆ S' ∧ ¬ block p (a+1) ⊆ S' ↔ cliqueRestrict p a S' = ∅`.

Crucially uses `IsContiguousArc p S'` to convert "block c ⊄ S'" to
"block c disjoint from S'" via block-alignment. -/
private theorem not_block_pair_subset_iff_cliqueRestrict_empty_of_contig
    (p : Params) (a : Fin p.z) (S' : Finset (VertexSet p))
    (hS' : IsContiguousArc p S') :
    (¬ block p a ⊆ S' ∧ ¬ block p (a + 1) ⊆ S') ↔
      cliqueRestrict p a S' = (∅ : Finset (CliqueVertex p.k)) := by
  -- Block-aligned dichotomy for contig S': each block is ⊆ S' or disjoint.
  have hblock_align : ∀ c : Fin p.z, block p c ⊆ S' ∨ Disjoint (block p c) S' := by
    intro c
    obtain ⟨b, m, hm_le, hS'_eq⟩ := hS'
    rw [hS'_eq]
    classical
    by_cases hc_in : ∃ i ∈ Finset.range m,
        c = ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩
    · left
      obtain ⟨i, hi_range, hc_eq⟩ := hc_in
      intro v hv
      rw [Finset.mem_biUnion]
      exact ⟨i, hi_range, hc_eq ▸ hv⟩
    · right
      rw [Finset.disjoint_right]
      intro v hv hv_blockc
      rw [Finset.mem_biUnion] at hv
      obtain ⟨i, hi_range, hv_block⟩ := hv
      apply hc_in
      refine ⟨i, hi_range, ?_⟩
      rw [mem_block] at hv_blockc hv_block
      rw [← hv_blockc, hv_block]
  have hk_pos : 0 < p.k := p.hk_pos
  have h_block_nonempty : ∀ c : Fin p.z, (block p c).Nonempty := fun c =>
    Finset.card_pos.mp ((card_block p c).symm ▸ hk_pos)
  have h_nsub_iff_disj : ∀ c : Fin p.z, ¬ block p c ⊆ S' ↔ Disjoint (block p c) S' := by
    intro c
    constructor
    · intro hns
      rcases hblock_align c with hin | hdisj
      · exact absurd hin hns
      · exact hdisj
    · intro hdisj hsub
      obtain ⟨v, hv⟩ := h_block_nonempty c
      exact (Finset.disjoint_left.mp hdisj hv) (hsub hv)
  constructor
  · rintro ⟨hna, hna1⟩
    have hda := (h_nsub_iff_disj a).mp hna
    have hda1 := (h_nsub_iff_disj (a + 1)).mp hna1
    have hdisj_union : Disjoint (block p a ∪ block p (a + 1)) S' := by
      rw [Finset.disjoint_union_left]; exact ⟨hda, hda1⟩
    rcases (cliqueFinset_consensus_iff p a S').mp (Or.inr hdisj_union) with huniv | hempty
    · -- cliqueRestrict = univ ⟹ some clique vertex in S' — contradiction with disjoint.
      exfalso
      obtain ⟨w, hw⟩ := h_block_nonempty a
      have hw_seam : w ∈ cliqueFinset p a := Finset.mem_union_left _ hw
      have : toCliqueVtx p a w ∈ cliqueRestrict p a S' := by
        rw [huniv]; exact Finset.mem_univ _
      have hwS' : w ∈ S' := (mem_cliqueRestrict_iff p a S' w hw_seam).mp this
      exact (Finset.disjoint_left.mp hda hw) hwS'
    · exact hempty
  · intro hempty
    -- cliqueRestrict = ∅ ⟹ no v ∈ cliqueFinset a lies in S'.
    have hnone : ∀ v ∈ cliqueFinset p a, v ∉ S' := by
      intro v hv hvS'
      have : toCliqueVtx p a v ∈ cliqueRestrict p a S' :=
        (mem_cliqueRestrict_iff p a S' v hv).mpr hvS'
      rw [hempty] at this
      exact (Finset.notMem_empty _) this
    refine ⟨?_, ?_⟩
    · intro hsub
      obtain ⟨v, hv⟩ := h_block_nonempty a
      exact hnone v (Finset.mem_union_left _ hv) (hsub hv)
    · intro hsub
      obtain ⟨v, hv⟩ := h_block_nonempty (a + 1)
      exact hnone v (Finset.mem_union_right _ hv) (hsub hv)

/-- Clique-restriction cardinality at a mixed seam on a contiguous arc.

For a contiguous arc `S` and an active anchor `a` (parity `j % 2`) whose seam
`block a ∪ block (a+1)` is mixed in `S` (neither fully in `S` nor disjoint from `S`),
the clique restriction `cliqueRestrict p a S` has size `p.k`.

**Proof**: `IsContiguousArc p S` is block-aligned, so each `block c` either lies in `S`
or is disjoint from it. The mixed-seam hypothesis rules out both blocks being in `S`
(would give `block a ∪ block (a+1) ⊆ S`) and both being disjoint (would give
`Disjoint (block a ∪ block (a+1)) S`). Hence exactly one of `block a`, `block (a+1)`
is in `S`; its image under `toCliqueVtx p a` has size `p.k` by `card_block` and
`toCliqueVtx_injOn`.

The `j`-parity hypothesis is unused in the conclusion but kept for API consistency
with the neighbouring `blockCount_balanced_absorption_symmetry`. -/
private theorem cliqueRestrict_card_eq_k_of_mixed_on_contig
    (p : Params) (S : Finset (VertexSet p)) (hS : IsContiguousArc p S)
    (a : Fin p.z)
    (h_mixed : ¬ (block p a ∪ block p (a + 1) ⊆ S ∨
        Disjoint (block p a ∪ block p (a + 1)) S)) :
    (cliqueRestrict p a S).card = p.k := by
  classical
  -- We argue by cases on whether block a ⊆ S.
  have hblock_align : ∀ c : Fin p.z, block p c ⊆ S ∨ Disjoint (block p c) S := by
    intro c
    obtain ⟨b, m, hm_le, hS_eq⟩ := hS
    rw [hS_eq]
    classical
    -- block c is either one of the arc blocks (⊆) or disjoint.
    by_cases hc_in : ∃ i ∈ Finset.range m,
        c = ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩
    · left
      obtain ⟨i, hi_range, hc_eq⟩ := hc_in
      intro v hv
      rw [Finset.mem_biUnion]
      exact ⟨i, hi_range, hc_eq ▸ hv⟩
    · right
      rw [Finset.disjoint_right]
      intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨i, hi_range, hv_block⟩ := hv
      intro hv_blockc
      apply hc_in
      refine ⟨i, hi_range, ?_⟩
      rw [mem_block] at hv_blockc hv_block
      rw [← hv_blockc, hv_block]
  have ha_in_or_disj := hblock_align a
  have ha1_in_or_disj := hblock_align (a + 1)
  -- h_mixed rules out (both in) and (both disjoint).
  have hcase : (block p a ⊆ S ∧ Disjoint (block p (a + 1)) S) ∨
               (Disjoint (block p a) S ∧ block p (a + 1) ⊆ S) := by
    rcases ha_in_or_disj with ha_in | ha_disj
    · rcases ha1_in_or_disj with ha1_in | ha1_disj
      · -- both in: contradicts h_mixed (block a ∪ block (a+1) ⊆ S).
        exact absurd (Or.inl (Finset.union_subset ha_in ha1_in)) h_mixed
      · exact Or.inl ⟨ha_in, ha1_disj⟩
    · rcases ha1_in_or_disj with ha1_in | ha1_disj
      · exact Or.inr ⟨ha_disj, ha1_in⟩
      · -- both disjoint: contradicts h_mixed.
        have hdisj_union : Disjoint (block p a ∪ block p (a + 1)) S := by
          rw [Finset.disjoint_union_left]; exact ⟨ha_disj, ha1_disj⟩
        exact absurd (Or.inr hdisj_union) h_mixed
  -- cliqueRestrict a S = image (toCliqueVtx a) (S ∩ cliqueFinset a).
  -- In each case, this image equals image of block a or image of block (a+1) (size k).
  rcases hcase with ⟨ha_in, ha1_disj⟩ | ⟨ha_disj, ha1_in⟩
  · -- block a ⊆ S, block (a+1) disjoint from S.
    have hint : S ∩ cliqueFinset p a = block p a := by
      rw [cliqueFinset]
      ext v
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hvS, hv | hv⟩
        · exact hv
        · exact absurd hv ((Finset.disjoint_left.mp (disjoint_comm.mp ha1_disj)) hvS)
      · intro hv
        exact ⟨ha_in hv, Or.inl hv⟩
    show ((S ∩ cliqueFinset p a).image (toCliqueVtx p a)).card = p.k
    rw [hint, Finset.card_image_of_injOn]
    · exact card_block p a
    · intro v hv w hw heq
      have hv' : v ∈ cliqueFinset p a := Finset.mem_union_left _ hv
      have hw' : w ∈ cliqueFinset p a := Finset.mem_union_left _ hw
      exact toCliqueVtx_injOn p a hv' hw' heq
  · -- block (a+1) ⊆ S, block a disjoint from S.
    have hint : S ∩ cliqueFinset p a = block p (a + 1) := by
      rw [cliqueFinset]
      ext v
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hvS, hv | hv⟩
        · exact absurd hv ((Finset.disjoint_left.mp (disjoint_comm.mp ha_disj)) hvS)
        · exact hv
      · intro hv
        exact ⟨ha1_in hv, Or.inr hv⟩
    show ((S ∩ cliqueFinset p a).image (toCliqueVtx p a)).card = p.k
    rw [hint, Finset.card_image_of_injOn]
    · exact card_block p (a + 1)
    · intro v hv w hw heq
      have hv' : v ∈ cliqueFinset p a := Finset.mem_union_right _ hv
      have hw' : w ∈ cliqueFinset p a := Finset.mem_union_right _ hw
      exact toCliqueVtx_injOn p a hv' hw' heq

/-- \label{lem:opinion-process-clique-marginal-balanced-univ-eq-empty}

Full marginal symmetry: for a contiguous arc `S` with mixed seam at active anchor `a`
(parity `j % 2`), the full sum of `[cliqueRestrict a S' = univ] · opP_lbg(S, S').toReal`
equals the full sum with `univ` replaced by `∅`.

No `IsContiguousArc p S'` restriction is imposed on the sum; this is the *full*
marginal identity (no leak step).

**Proof.** Each side equals the `.toReal` of the marginal PMF
`(opP_lbg(S, ·)).map (cliqueRestrict p a)` evaluated at `univ` and `∅` respectively.
By `opinionProcess₂_clique_marginal`, this marginal equals
`opP_static(cliqueRestrict p a S, ·)`. By `cliqueRestrict_card_eq_k_of_mixed_on_contig`
(L99), `|cliqueRestrict p a S| = p.k`, so
`opinionProcess₂_staticClique_balanced_absorption_symmetric` (L69) gives equality at
`univ` and `∅`. -/
theorem opinionProcess₂_clique_marginal_balanced_univ_eq_empty
    (p : Params) (j : ℕ) (S : Finset (VertexSet p)) (hS : IsContiguousArc p S)
    (a : Fin p.z) (ha_par : a.val % 2 = j % 2)
    (h_mixed : ¬ (block p a ∪ block p (a + 1) ⊆ S ∨
        Disjoint (block p a ∪ block p (a + 1) ) S)) :
    ∑ S' : Finset (VertexSet p),
        ((@ite ℝ (cliqueRestrict p a S' = (Finset.univ : Finset (CliqueVertex p.k)))
              (Classical.dec _) 1 0) *
          (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S').toReal) =
      ∑ S' : Finset (VertexSet p),
        ((@ite ℝ (cliqueRestrict p a S' = (∅ : Finset (CliqueVertex p.k)))
              (Classical.dec _) 1 0) *
          (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S').toReal) := by
  classical
  -- Abbreviation for the per-S' weight.
  set opP : Finset (VertexSet p) → ℝ := fun S' =>
    (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S').toReal with hopP_def
  set Aunivℝ : Finset (VertexSet p) → ℝ := fun S' =>
    (@ite ℝ (cliqueRestrict p a S' = (Finset.univ : Finset (CliqueVertex p.k)))
      (Classical.dec _) 1 0) * opP S' with hAuniv_def
  set Aempℝ : Finset (VertexSet p) → ℝ := fun S' =>
    (@ite ℝ (cliqueRestrict p a S' = (∅ : Finset (CliqueVertex p.k)))
      (Classical.dec _) 1 0) * opP S' with hAemp_def
  -- L99: |cliqueRestrict p a S| = p.k at a mixed seam on a contig arc.
  have hcard : (cliqueRestrict p a S).card = p.k :=
    cliqueRestrict_card_eq_k_of_mixed_on_contig p S hS a h_mixed
  -- L69: static-clique balanced absorption is symmetric at any T₀ with card = k.
  have h_static :
      VoterModel.opinionProcess₂ (staticCliqueGraph p.k) 0 p.T
        (cliqueRestrict p a S) Finset.univ =
      VoterModel.opinionProcess₂ (staticCliqueGraph p.k) 0 p.T
        (cliqueRestrict p a S) ∅ :=
    opinionProcess₂_staticClique_balanced_absorption_symmetric p.k p.hk_pos 0 p.T
      (cliqueRestrict p a S) hcard
  -- Marginal identity: (opP_lbg S).map(cliqueRestrict a) = opP_static(cliqueRestrict S).
  have hmarg := opinionProcess₂_clique_marginal p a j p.T (le_refl _) ha_par S
  -- Sum of Aunivℝ = (full marginal at univ).toReal.
  have hAuniv_sum : (∑ S' : Finset (VertexSet p), Aunivℝ S') =
      (VoterModel.opinionProcess₂ (staticCliqueGraph p.k) 0 p.T
        (cliqueRestrict p a S) Finset.univ).toReal := by
    have hmap_apply : ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S).map
          (cliqueRestrict p a)) Finset.univ =
        ∑' S' : Finset (VertexSet p),
          (@ite ENNReal (Finset.univ = cliqueRestrict p a S') (Classical.dec _)
            ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S) S') 0) := by
      rw [PMF.map_apply]
    rw [hmarg] at hmap_apply
    have h_tsum_eq : ∑' S' : Finset (VertexSet p),
          (@ite ENNReal (Finset.univ = cliqueRestrict p a S') (Classical.dec _)
            ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S) S') 0) =
        ∑ S' : Finset (VertexSet p),
          (@ite ENNReal (Finset.univ = cliqueRestrict p a S') (Classical.dec _)
            ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S) S') 0) :=
      tsum_eq_sum (fun b hb => absurd (Finset.mem_univ _) hb)
    rw [h_tsum_eq] at hmap_apply
    have hlt_each : ∀ S' : Finset (VertexSet p),
        (@ite ENNReal (Finset.univ = cliqueRestrict p a S') (Classical.dec _)
          ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S) S') 0) ≠ ⊤ := by
      intro S'
      by_cases h : (Finset.univ : Finset (CliqueVertex p.k)) = cliqueRestrict p a S'
      · simp [h, PMF.apply_ne_top]
      · simp [h]
    have hsum_real_eq :
        (∑ S' : Finset (VertexSet p),
          (@ite ENNReal (Finset.univ = cliqueRestrict p a S') (Classical.dec _)
            ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S) S') 0)).toReal =
        ∑ S' : Finset (VertexSet p), Aunivℝ S' := by
      rw [ENNReal.toReal_sum (fun S' _ => hlt_each S')]
      apply Finset.sum_congr rfl
      intro S' _
      rw [hAuniv_def]
      dsimp only
      by_cases h : (Finset.univ : Finset (CliqueVertex p.k)) = cliqueRestrict p a S'
      · have h' : cliqueRestrict p a S' = Finset.univ := h.symm
        rw [if_pos h, if_pos h', one_mul]
      · have h' : cliqueRestrict p a S' ≠ Finset.univ := fun heq => h heq.symm
        rw [if_neg h, if_neg h', zero_mul]
        rfl
    rw [← hsum_real_eq, ← hmap_apply]
  have hAemp_sum : (∑ S' : Finset (VertexSet p), Aempℝ S') =
      (VoterModel.opinionProcess₂ (staticCliqueGraph p.k) 0 p.T
        (cliqueRestrict p a S) ∅).toReal := by
    have hmap_apply : ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S).map
          (cliqueRestrict p a)) ∅ =
        ∑' S' : Finset (VertexSet p),
          (@ite ENNReal (∅ = cliqueRestrict p a S') (Classical.dec _)
            ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S) S') 0) := by
      rw [PMF.map_apply]
    rw [hmarg] at hmap_apply
    have h_tsum_eq : ∑' S' : Finset (VertexSet p),
          (@ite ENNReal (∅ = cliqueRestrict p a S') (Classical.dec _)
            ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S) S') 0) =
        ∑ S' : Finset (VertexSet p),
          (@ite ENNReal (∅ = cliqueRestrict p a S') (Classical.dec _)
            ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S) S') 0) :=
      tsum_eq_sum (fun b hb => absurd (Finset.mem_univ _) hb)
    rw [h_tsum_eq] at hmap_apply
    have hlt_each : ∀ S' : Finset (VertexSet p),
        (@ite ENNReal (∅ = cliqueRestrict p a S') (Classical.dec _)
          ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S) S') 0) ≠ ⊤ := by
      intro S'
      by_cases h : (∅ : Finset (CliqueVertex p.k)) = cliqueRestrict p a S'
      · simp [h, PMF.apply_ne_top]
      · simp [h]
    have hsum_real_eq :
        (∑ S' : Finset (VertexSet p),
          (@ite ENNReal (∅ = cliqueRestrict p a S') (Classical.dec _)
            ((VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S) S') 0)).toReal =
        ∑ S' : Finset (VertexSet p), Aempℝ S' := by
      rw [ENNReal.toReal_sum (fun S' _ => hlt_each S')]
      apply Finset.sum_congr rfl
      intro S' _
      rw [hAemp_def]
      dsimp only
      by_cases h : (∅ : Finset (CliqueVertex p.k)) = cliqueRestrict p a S'
      · have h' : cliqueRestrict p a S' = ∅ := h.symm
        rw [if_pos h, if_pos h', one_mul]
      · have h' : cliqueRestrict p a S' ≠ ∅ := fun heq => h heq.symm
        rw [if_neg h, if_neg h', zero_mul]
        rfl
    rw [← hsum_real_eq, ← hmap_apply]
  rw [hAuniv_sum, hAemp_sum, h_static]

/-- \label{lem:boundary-delta-cond-exp-zero}

`E[Δ_j(A_{jT}, A_{(j+1)T}) | ℱ_{jT}] = 0` a.s.

For the voter model `vm` on `lowerBoundGraph p` and parity `j : ℕ`, the
conditional expectation of `boundaryDelta p j (A_{jT}, A_{(j+1)T})` given
`ℱ_{jT}` equals 0 almost surely.

**Proof.** Apply uniqueness of the conditional expectation
(`ae_eq_condExp_of_forall_setIntegral_eq`). For each ℱ_{jT}-measurable
`s` decompose `s = ⋃_S (s ∩ {A(jT) = S})`. On non-contiguous atoms the
integrand vanishes by `boundaryDelta`'s `ite` guard. On contiguous atoms
expand `boundaryDelta` over `activeMixed p j S` and use
`multistep_markov_filtration₂` to rewrite each measure
`vm.μ(atomS ∩ {A((j+1)T) = S'})` as `opP·vm.μ(atomS)`. The remaining sum
factors via `Finset.sum_comm` into `∑_{a ∈ activeMixed} (univ-side − ∅-side)`,
which is zero by `opinionProcess₂_clique_marginal_balanced_univ_eq_empty`
(L100). -/
theorem boundaryDelta_condExp_zero
    (p : Params) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω)
    (j : ℕ) :
    (vm.μ : Measure _)[(fun ω => boundaryDelta p j (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω)) |
        vm.ℱ (j * p.T)] =ᵐ[(vm.μ : Measure _)] (0 : Ω → ℝ) := by
  classical
  haveI : IsProbabilityMeasure (vm.μ : Measure Ω) := inferInstance
  -- σ-algebra at time j*T.
  have hfilt_le : vm.ℱ (j * p.T) ≤ (inferInstance : MeasurableSpace Ω) := vm.ℱ.le _
  haveI : SigmaFinite ((vm.μ : Measure _).trim hfilt_le) := inferInstance
  -- The integrand `f`.
  set f : Ω → ℝ := fun ω =>
    boundaryDelta p j (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω) with hf_def
  -- Pointwise bound on `f`: `|boundaryDelta| ≤ |activeMixed| ≤ p.z`.
  have hf_bound : ∀ ω, |f ω| ≤ (p.z : ℝ) := by
    intro ω
    simp only [hf_def, boundaryDelta]
    split_ifs with hcont
    · -- |∑| ≤ ∑|·| ≤ ∑ 1 ≤ |activeMixed| ≤ p.z.
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ a ∈ activeMixed p j (vm.opinionZeroSet (j * p.T) ω),
          |(if cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = Finset.univ then (1 : ℝ) else 0) -
            (if cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = ∅ then (1 : ℝ) else 0)| ≤ 1 := by
        intro a _
        rcases (em (cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = Finset.univ)) with h1 | h1
        · rw [if_pos h1]
          rcases (em (cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = ∅)) with h2 | h2
          · rw [if_pos h2]; norm_num
          · rw [if_neg h2]; norm_num
        · rw [if_neg h1]
          rcases (em (cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = ∅)) with h2 | h2
          · rw [if_pos h2]; norm_num
          · rw [if_neg h2]; norm_num
      calc ∑ a ∈ activeMixed p j (vm.opinionZeroSet (j * p.T) ω),
              |(if cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = Finset.univ then (1 : ℝ) else 0) -
                (if cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = ∅ then (1 : ℝ) else 0)|
            ≤ ∑ _a ∈ activeMixed p j (vm.opinionZeroSet (j * p.T) ω), (1 : ℝ) := by
              exact Finset.sum_le_sum hterm_le
          _ = ((activeMixed p j (vm.opinionZeroSet (j * p.T) ω)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ((Finset.univ : Finset (Fin p.z)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          _ = (p.z : ℝ) := by rw [Finset.card_univ, Fintype.card_fin]
    · simp [abs_zero, Nat.cast_nonneg]
  -- Strong measurability of `f` factoring through `(A(jT), A((j+1)T))`.
  have hAjm : Measurable (vm.opinionZeroSet (j * p.T)) :=
    (VoterModelAbstract.A_stronglyAdapted vm (j * p.T)).measurable.mono (vm.ℱ.le _) le_rfl
  have hAj1m : Measurable (vm.opinionZeroSet ((j + 1) * p.T)) :=
    (VoterModelAbstract.A_stronglyAdapted vm ((j + 1) * p.T)).measurable.mono (vm.ℱ.le _) le_rfl
  have hf_sm : StronglyMeasurable f := by
    have hprodm : Measurable
        (fun ω => (vm.opinionZeroSet (j * p.T) ω, vm.opinionZeroSet ((j + 1) * p.T) ω)) :=
      hAjm.prodMk hAj1m
    have hcomp : Measurable f := by
      have : f = (fun (st : Finset (VertexSet p) × Finset (VertexSet p)) =>
          boundaryDelta p j st.1 st.2) ∘
          (fun ω => (vm.opinionZeroSet (j * p.T) ω, vm.opinionZeroSet ((j + 1) * p.T) ω)) := by
        funext ω; rfl
      rw [this]
      exact Measurable.of_discrete.comp hprodm
    exact hcomp.stronglyMeasurable
  -- Integrability of `f`.
  have hf_int : Integrable f vm.μ :=
    MeasureTheory.Integrable.of_bound hf_sm.aestronglyMeasurable (p.z : ℝ)
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hf_bound ω)
  -- Apply uniqueness of conditional expectation.
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hfilt_le hf_int
  · intro s _ _; exact (integrable_zero _ _ _).integrableOn
  · intro s hs _
    -- ∫_s 0 = 0; need ∫_s f = 0.
    simp only [Pi.zero_apply, MeasureTheory.integral_zero]
    symm
    -- Atom-decompose s by `vm.opinionZeroSet (j*T)`.
    set atomS : Finset (VertexSet p) → Set Ω :=
      fun S => s ∩ {ω : Ω | vm.opinionZeroSet (j * p.T) ω = S} with hatomS_def
    have hAj_meas_F : ∀ S : Finset (VertexSet p),
        @MeasurableSet Ω (vm.ℱ (j * p.T)) {ω : Ω | vm.opinionZeroSet (j * p.T) ω = S} := by
      intro S
      have hAm : Measurable[vm.ℱ (j * p.T)] (vm.opinionZeroSet (j * p.T)) :=
        (VoterModelAbstract.A_stronglyAdapted vm (j * p.T)).measurable
      exact hAm (measurableSet_singleton S)
    have hatomS_filt : ∀ S, @MeasurableSet Ω (vm.ℱ (j * p.T)) (atomS S) := fun S =>
      hs.inter (hAj_meas_F S)
    have hatomS_meas : ∀ S, MeasurableSet (atomS S) := fun S =>
      hfilt_le _ (hatomS_filt S)
    have hpart_S : s = ⋃ S : Finset (VertexSet p), atomS S := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, atomS]
      refine ⟨fun h => ⟨vm.opinionZeroSet (j * p.T) ω, h, rfl⟩, fun ⟨_, ⟨h, _⟩⟩ => h⟩
    have hdisj_S : Pairwise (Function.onFun Disjoint atomS) := by
      intro S₁ S₂ hne
      apply Set.disjoint_left.mpr
      intro ω h1 h2
      exact hne (h1.2.symm.trans h2.2)
    rw [hpart_S,
      MeasureTheory.integral_iUnion_fintype hatomS_meas hdisj_S
        (fun S => hf_int.integrableOn)]
    -- It suffices to show each atom-integral is 0.
    apply Finset.sum_eq_zero
    intro S _
    -- On atomS S, f = boundaryDelta p j S (A((j+1)T) ω).
    have hf_on_atom : ∀ ω ∈ atomS S,
        f ω = boundaryDelta p j S (vm.opinionZeroSet ((j + 1) * p.T) ω) := by
      intro ω hω
      simp only [hf_def]
      rw [hω.2]
    by_cases hcontS : IsContiguousArc p S
    · -- Contiguous case: expand boundaryDelta and apply L100.
      -- Step 1: pointwise rewrite of `f` on atomS S to the per-S' indicator sum.
      have hf_atom_sum : ∀ ω ∈ atomS S,
          f ω = ∑ S' : Finset (VertexSet p),
            boundaryDelta p j S S' *
              (if vm.opinionZeroSet ((j + 1) * p.T) ω = S' then (1 : ℝ) else 0) := by
        intro ω hω
        rw [hf_on_atom ω hω]
        rw [Finset.sum_eq_single (vm.opinionZeroSet ((j + 1) * p.T) ω)]
        · simp
        · intro S' _ hne; rw [if_neg (Ne.symm hne), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Step 2: integrate the sum over atomS S.
      have hint_sum :
          ∫ x in atomS S, f x ∂ vm.μ =
            ∑ S' : Finset (VertexSet p),
              boundaryDelta p j S S' *
                ((vm.μ : Measure _) (atomS S ∩ {ω | vm.opinionZeroSet ((j + 1) * p.T) ω = S'})).toReal := by
        have hAset_meas : ∀ S' : Finset (VertexSet p),
            MeasurableSet {ω : Ω | vm.opinionZeroSet ((j + 1) * p.T) ω = S'} :=
          fun S' => hAj1m (measurableSet_singleton S')
        conv_lhs => rw [setIntegral_congr_fun (hatomS_meas S) (fun ω hω => hf_atom_sum ω hω)]
        rw [MeasureTheory.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro S' _
          rw [MeasureTheory.integral_const_mul]
          congr 1
          rw [show (fun x : Ω => (if vm.opinionZeroSet ((j + 1) * p.T) x = S' then (1 : ℝ) else 0)) =
                Set.indicator {ω | vm.opinionZeroSet ((j + 1) * p.T) ω = S'} (fun _ => (1 : ℝ)) from by
            funext ω; simp [Set.indicator_apply]]
          rw [MeasureTheory.integral_indicator (hAset_meas S')]
          rw [MeasureTheory.setIntegral_const]
          simp [Measure.real, Measure.restrict_apply (hAset_meas S'), Set.inter_comm]
        · intro S' _
          have hsm : StronglyMeasurable
              (fun x : Ω => boundaryDelta p j S S' *
                (if vm.opinionZeroSet ((j + 1) * p.T) x = S' then (1 : ℝ) else 0)) := by
            apply StronglyMeasurable.mul
            · exact stronglyMeasurable_const
            · exact StronglyMeasurable.ite (hAset_meas S')
                stronglyMeasurable_const stronglyMeasurable_const
          refine MeasureTheory.Integrable.of_bound hsm.aestronglyMeasurable
            ((p.z : ℝ) + 1) (Filter.Eventually.of_forall fun ω => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have hbd_le : |boundaryDelta p j S S'| ≤ (p.z : ℝ) := by
            simp only [boundaryDelta, if_pos hcontS]
            have habs := Finset.abs_sum_le_sum_abs
              (fun a : Fin p.z =>
                (if cliqueRestrict p a S' = Finset.univ then (1 : ℝ) else 0) -
                  (if cliqueRestrict p a S' = ∅ then (1 : ℝ) else 0))
              (activeMixed p j S)
            refine habs.trans ?_
            have hterm_le : ∀ a ∈ activeMixed p j S,
                |(if cliqueRestrict p a S' = Finset.univ then (1 : ℝ) else 0) -
                  (if cliqueRestrict p a S' = ∅ then (1 : ℝ) else 0)| ≤ 1 := by
              intro a _
              rcases em (cliqueRestrict p a S' = Finset.univ) with h1 | h1
              · rw [if_pos h1]
                rcases em (cliqueRestrict p a S' = ∅) with h2 | h2
                · rw [if_pos h2]; norm_num
                · rw [if_neg h2]; norm_num
              · rw [if_neg h1]
                rcases em (cliqueRestrict p a S' = ∅) with h2 | h2
                · rw [if_pos h2]; norm_num
                · rw [if_neg h2]; norm_num
            calc ∑ a ∈ activeMixed p j S,
                    |(if cliqueRestrict p a S' = Finset.univ then (1 : ℝ) else 0) -
                      (if cliqueRestrict p a S' = ∅ then (1 : ℝ) else 0)|
                  ≤ ∑ _a ∈ activeMixed p j S, (1 : ℝ) := Finset.sum_le_sum hterm_le
                _ = ((activeMixed p j S).card : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                _ ≤ ((Finset.univ : Finset (Fin p.z)).card : ℝ) := by
                    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
                _ = (p.z : ℝ) := by rw [Finset.card_univ, Fintype.card_fin]
          have hind : |(if vm.opinionZeroSet ((j + 1) * p.T) ω = S' then (1 : ℝ) else 0)| ≤ 1 := by
            split_ifs <;> norm_num
          calc |boundaryDelta p j S S'| *
                |(if vm.opinionZeroSet ((j + 1) * p.T) ω = S' then (1 : ℝ) else 0)|
              ≤ (p.z : ℝ) * 1 :=
                mul_le_mul hbd_le hind (by positivity) (by positivity)
            _ ≤ (p.z : ℝ) + 1 := by linarith
      -- Step 3: rewrite each atom-measure via `multistep_markov_filtration₂`.
      have hatom_meas : ∀ S' : Finset (VertexSet p),
          ((vm.μ : Measure _) (atomS S ∩ {ω | vm.opinionZeroSet ((j + 1) * p.T) ω = S'})).toReal =
            (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S').toReal *
              ((vm.μ : Measure _) (atomS S)).toReal := by
        intro S'
        have hmk := VoterModel.multistep_markov_filtration₂
          (lowerBoundGraph p) vm (j * p.T) p.T S' (atomS S) (hatomS_filt S)
        have htimes : (j + 1) * p.T = j * p.T + p.T := by ring
        rw [htimes]
        have hconstS : ∀ ω ∈ atomS S,
            (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T
              (vm.opinionZeroSet (j * p.T) ω)) S' =
            (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S) S' := by
          intro ω hω; rw [hω.2]
        rw [hmk, setLIntegral_congr_fun (hatomS_meas S) hconstS]
        rw [setLIntegral_const, ENNReal.toReal_mul, mul_comm]
      -- Step 4: combine + apply L100 inside `boundaryDelta`'s sum.
      rw [hint_sum]
      have h_factor :
          ∑ S' : Finset (VertexSet p),
              boundaryDelta p j S S' *
                ((vm.μ : Measure _) (atomS S ∩ {ω | vm.opinionZeroSet ((j + 1) * p.T) ω = S'})).toReal =
            ((vm.μ : Measure _) (atomS S)).toReal *
              ∑ S' : Finset (VertexSet p),
                boundaryDelta p j S S' *
                  (VoterModel.opinionProcess₂ (lowerBoundGraph p)
                    (j * p.T) p.T S S').toReal := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S' _
        rw [hatom_meas S']; ring
      rw [h_factor]
      -- The inner sum is 0 by L100 applied to each anchor in `activeMixed p j S`.
      have h_inner :
          ∑ S' : Finset (VertexSet p),
              boundaryDelta p j S S' *
                (VoterModel.opinionProcess₂ (lowerBoundGraph p)
                  (j * p.T) p.T S S').toReal = 0 := by
        -- Unfold boundaryDelta on contiguous S.
        have hbd_eq : ∀ S' : Finset (VertexSet p),
            boundaryDelta p j S S' =
              ∑ a ∈ activeMixed p j S,
                ((if cliqueRestrict p a S' = Finset.univ then (1 : ℝ) else 0) -
                  (if cliqueRestrict p a S' = ∅ then (1 : ℝ) else 0)) := by
          intro S'
          simp only [boundaryDelta]
          rw [if_pos hcontS]
        -- Distribute multiplication, then swap sums.
        have hexpand : ∀ S' : Finset (VertexSet p),
            boundaryDelta p j S S' *
              (VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T S S').toReal =
            ∑ a ∈ activeMixed p j S,
              ((if cliqueRestrict p a S' = Finset.univ then (1 : ℝ) else 0) -
                (if cliqueRestrict p a S' = ∅ then (1 : ℝ) else 0)) *
              (VoterModel.opinionProcess₂ (lowerBoundGraph p)
                (j * p.T) p.T S S').toReal := by
          intro S'
          rw [hbd_eq S', Finset.sum_mul]
        simp_rw [hexpand]
        rw [Finset.sum_comm]
        -- For each a ∈ activeMixed p j S, the inner sum over S' vanishes by L100.
        apply Finset.sum_eq_zero
        intro a ha
        -- Extract the parity + mixed-seam witnesses from activeMixed.
        simp only [activeMixed, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        obtain ⟨ha_par, h_mixed⟩ := ha
        have hL100 := opinionProcess₂_clique_marginal_balanced_univ_eq_empty
          p j S hcontS a ha_par h_mixed
        -- Goal: ∑_{S'} (1[univ] - 1[∅]) * opP = 0; split as `univ`-sum minus `∅`-sum.
        have hsplit :
            ∑ S' : Finset (VertexSet p),
                ((if cliqueRestrict p a S' = Finset.univ then (1 : ℝ) else 0) -
                  (if cliqueRestrict p a S' = ∅ then (1 : ℝ) else 0)) *
                  (VoterModel.opinionProcess₂ (lowerBoundGraph p)
                    (j * p.T) p.T S S').toReal =
            (∑ S' : Finset (VertexSet p),
                ((@ite ℝ (cliqueRestrict p a S' = (Finset.univ : Finset (CliqueVertex p.k)))
                    (Classical.dec _) 1 0) *
                  (VoterModel.opinionProcess₂ (lowerBoundGraph p)
                    (j * p.T) p.T S S').toReal)) -
              ∑ S' : Finset (VertexSet p),
                ((@ite ℝ (cliqueRestrict p a S' = (∅ : Finset (CliqueVertex p.k)))
                    (Classical.dec _) 1 0) *
                  (VoterModel.opinionProcess₂ (lowerBoundGraph p)
                    (j * p.T) p.T S S').toReal) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro S' _
          ring_nf
        rw [hsplit, hL100, sub_self]
      rw [h_inner, mul_zero]
    · -- Non-contiguous case: integrand is 0 pointwise on atomS S.
      have hf_zero : ∀ ω ∈ atomS S, f ω = 0 := by
        intro ω hω
        rw [hf_on_atom ω hω]
        simp only [boundaryDelta]
        rw [if_neg hcontS]
      rw [setIntegral_congr_fun (hatomS_meas S) hf_zero]
      exact MeasureTheory.integral_zero _ _
  · -- AE strong measurability of (0 : Ω → ℝ) w.r.t. vm.ℱ (j*T).
    exact (stronglyMeasurable_const : StronglyMeasurable[vm.ℱ (j * p.T)]
      (fun _ : Ω => (0 : ℝ))).aestronglyMeasurable

/-- \label{lem:boundary-delta-process-eq-block-count-on-live}

Bridge lemma. On the *live event* `{arcFailTime > j}`, the accumulated boundary-increment
process `boundaryDeltaProcess p vm j` (a.k.a. `W̃_j`) coincides with the block-count
process `blockCount p vm j` (cast to `ℝ`), almost surely.

The pointwise version is unprovable from `arcFailTime > j` alone: the inductive step
needs `opinionProcess₂(jT, T, A_jT(ω), A_(j+1)T(ω)) ≠ 0` to apply the seam-preservation
lemmas, but for measure-zero outliers the joint can be off-support. The a.e. signature
suffices for downstream Azuma applications, and matches paper semantics.

**Proof.** Induction on `j`.
- *Base:* `boundaryDeltaProcess 0 = z/2` by definition; `blockCount 0 = z/2` by
  `blockCount_initial`. Pointwise equal.
- *Step:* assume IH (a.e.). For each `k ≤ j`, let `badStep k` be the (measure-zero) set
  of outcomes where `opP(kT, T, A_kT, A_(k+1)T) = 0`. On the complement of `badUpTo (j+1)`,
  intersected with `{arcFailTime > j+1}`: both `A_jT` and `A_(j+1)T` are contiguous arcs
  (by definition of `arcFailTime`), and `opP ≠ 0` at step `j`. Decompose
  `blockCount(j+1) - blockCount(j)` as `∑_c ([block c ⊆ A_(j+1)T] - [block c ⊆ A_jT])`;
  interior cliques (whose active seam is at consensus in `A_jT`) contribute 0 by
  `opinionProcess₂_seam_subset_preserved`/`_disjoint_preserved`; boundary cliques
  (`c ∈ {a, a+1}` with `a ∈ activeMixed`) give `[cR_a = univ] - [cR_a = ∅]` via the
  block-pair iff lemmas, matching `boundaryDelta`. -/
theorem boundaryDeltaProcess_eq_blockCount_on_live
    (p : Params) {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω)
    (hA₀ : ∀ᵐ ω ∂(vm.μ : Measure Ω), vm.opinionZeroSet 0 ω = halfCutLow p) (j : ℕ) :
    ∀ᵐ ω ∂(vm.μ : Measure _), (j : WithTop ℕ) < arcFailTime p vm ω →
      boundaryDeltaProcess p vm j ω = (blockCount p vm j ω : ℝ) := by
  classical
  -- Auxiliary: arc holds at all times strictly before `arcFailTime`.
  have h_arc_before :
      ∀ (ω : Ω) (n : ℕ), (↑n : WithTop ℕ) < arcFailTime p vm ω →
        IsContiguousArc p (vm.opinionZeroSet (n * p.T) ω) := by
    intro ω n hlt
    by_contra hbad
    have hmem : (↑n : WithTop ℕ) ∈
        {j : WithTop ℕ | j ≠ ⊤ ∧ ¬IsContiguousArc p (vm.opinionZeroSet (j.getD 0 * p.T) ω)} := by
      refine ⟨WithTop.coe_ne_top, ?_⟩
      show ¬IsContiguousArc p (vm.opinionZeroSet (((↑n : WithTop ℕ).getD 0) * p.T) ω)
      have hgetd : ((↑n : WithTop ℕ).getD 0) = n := rfl
      rw [hgetd]
      exact hbad
    have hsInf_le : arcFailTime p vm ω ≤ (↑n : WithTop ℕ) := sInf_le hmem
    exact absurd hsInf_le (not_le.mpr hlt)
  -- Auxiliary: `arcFailTime > j+1 ⟹ arcFailTime > j`.
  have h_live_mono : ∀ (ω : Ω) (k : ℕ),
      ((k + 1 : ℕ) : WithTop ℕ) < arcFailTime p vm ω →
        (k : WithTop ℕ) < arcFailTime p vm ω := by
    intro ω k hlt
    have hle : (k : WithTop ℕ) ≤ ((k + 1 : ℕ) : WithTop ℕ) := by
      exact_mod_cast Nat.le_succ k
    exact lt_of_le_of_lt hle hlt
  -- Bad step at index `k`: outcomes where the one-step PMF assigns 0 mass to the realized
  -- successor.  By `vm.A_markovMarginal`, each such "fiber" has measure 0.  Define `badStep k` as
  -- the union over all (S, S') with opP = 0 of `{A_kT = S} ∩ {A_(k+1)T = S'}`.
  set badStep : ℕ → Set Ω := fun k =>
    ⋃ q ∈ ((Finset.univ : Finset (Finset (VertexSet p) × Finset (VertexSet p))).filter
        (fun q =>
          VoterModel.opinionProcess₂ (lowerBoundGraph p) (k * p.T) p.T q.1 q.2 = 0)),
      ({ω : Ω | vm.opinionZeroSet (k * p.T) ω = q.1} ∩ {ω | vm.opinionZeroSet ((k + 1) * p.T) ω = q.2})
    with hbadStep_def
  have hbadStep_zero : ∀ k, (vm.μ : Measure _) (badStep k) = 0 := by
    intro k
    set goodPairs : Finset (Finset (VertexSet p) × Finset (VertexSet p)) :=
      (Finset.univ.filter (fun q =>
        VoterModel.opinionProcess₂ (lowerBoundGraph p) (k * p.T) p.T q.1 q.2 = 0))
      with hgoodPairs_def
    have h_fiber_zero : ∀ q ∈ goodPairs,
        (vm.μ : Measure _) ({ω : Ω | vm.opinionZeroSet (k * p.T) ω = q.1} ∩
              {ω | vm.opinionZeroSet ((k + 1) * p.T) ω = q.2}) = 0 := by
      intro q hq
      simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hMk := vm.A_markovMarginal (k * p.T) p.T q.1 q.2
      have hidx : k * p.T + p.T = (k + 1) * p.T := by ring
      rw [hidx] at hMk
      rw [hMk, hq, mul_zero]
    have h_sum_zero :
        (∑ q ∈ goodPairs, (vm.μ : Measure _) ({ω : Ω | vm.opinionZeroSet (k * p.T) ω = q.1} ∩
              {ω | vm.opinionZeroSet ((k + 1) * p.T) ω = q.2})) = 0 :=
      Finset.sum_eq_zero h_fiber_zero
    have h_le :
        (vm.μ : Measure _) (badStep k) ≤ ∑ q ∈ goodPairs,
          (vm.μ : Measure _) ({ω : Ω | vm.opinionZeroSet (k * p.T) ω = q.1} ∩
              {ω | vm.opinionZeroSet ((k + 1) * p.T) ω = q.2}) := by
      simp only [hbadStep_def, goodPairs]
      exact measure_biUnion_finset_le _ _
    exact le_antisymm (h_sum_zero ▸ h_le) bot_le
  -- Off `badStep k`: `opP(kT, T, A_kT ω, A_(k+1)T ω) ≠ 0`.
  have h_opP_ne_off_badStep : ∀ k ω, ω ∉ badStep k →
      VoterModel.opinionProcess₂ (lowerBoundGraph p) (k * p.T) p.T
          (vm.opinionZeroSet (k * p.T) ω) (vm.opinionZeroSet ((k + 1) * p.T) ω) ≠ 0 := by
    intro k ω hω h0
    apply hω
    simp only [hbadStep_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, Prod.exists]
    exact ⟨vm.opinionZeroSet (k * p.T) ω, vm.opinionZeroSet ((k + 1) * p.T) ω, h0, rfl, rfl⟩
  -- The set-level key identity: for contig S, S' with `opP(kT, T, S, S') ≠ 0`, the
  -- per-step `boundaryDelta` equals `blockCountSet S' - blockCountSet S`.
  set blockCountSet : Finset (VertexSet p) → ℕ :=
    fun S => (Finset.univ.filter fun i : Fin p.z => block p i ⊆ S).card
    with hblockCountSet_def
  have hbc_to_set : ∀ (k : ℕ) (ω : Ω),
      blockCount p vm k ω = blockCountSet (vm.opinionZeroSet (k * p.T) ω) := by
    intro k ω; rfl
  have hkey : ∀ (k : ℕ) (S S' : Finset (VertexSet p)),
      IsContiguousArc p S → IsContiguousArc p S' →
      VoterModel.opinionProcess₂ (lowerBoundGraph p) (k * p.T) p.T S S' ≠ 0 →
      boundaryDelta p k S S' =
        ((blockCountSet S' : ℝ) - (blockCountSet S : ℝ)) := by
    intro k S S' hcS hcS' hop
    -- Unfold boundaryDelta on contiguous S.
    simp only [boundaryDelta]
    rw [if_pos hcS]
    -- For each c : Fin p.z, set a(c) = activeAnchor (decide (k%2=1)) c.
    -- Define per-c indicator δ(c) := [block c ⊆ S'] - [block c ⊆ S] ∈ {-1, 0, +1}.
    -- Then ∑_c δ(c) = (blockCountSet S' - blockCountSet S).
    have hdiff_eq :
        ((blockCountSet S' : ℝ) - (blockCountSet S : ℝ)) =
        ∑ c : Fin p.z,
          ((if block p c ⊆ S' then (1 : ℝ) else 0) -
            (if block p c ⊆ S then (1 : ℝ) else 0)) := by
      have heq1 : (blockCountSet S' : ℝ) =
          ∑ c : Fin p.z, (if block p c ⊆ S' then (1 : ℝ) else 0) := by
        simp only [hblockCountSet_def]
        rw [Finset.card_filter]
        push_cast
        rfl
      have heq2 : (blockCountSet S : ℝ) =
          ∑ c : Fin p.z, (if block p c ⊆ S then (1 : ℝ) else 0) := by
        simp only [hblockCountSet_def]
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [heq1, heq2, ← Finset.sum_sub_distrib]
    rw [hdiff_eq]
    -- Partition Fin p.z by activeAnchor: c is interior (its anchor's seam is at consensus
    -- in S) ⟹ δ(c) = 0; boundary (anchor in activeMixed) ⟹ δ(c) = (per-anchor summand).
    -- Define `act c := activeAnchor (decide (k % 2 = 1)) c : Fin p.z`.
    set odd : Bool := decide (k % 2 = 1) with hodd_def
    set act : Fin p.z → Fin p.z := fun c => activeAnchor p odd c with hact_def
    have hact_par : ∀ c : Fin p.z, (act c).val % 2 = k % 2 := by
      intro c; exact activeAnchor_parity_jmod2 p k c
    -- Block c ⊆ block (act c) ∪ block (act c + 1).
    have hblockc_sub : ∀ c : Fin p.z,
        block p c ⊆ block p (act c) ∪ block p (act c + 1) := by
      intro c
      have hc_eq : c = act c ∨ c = act c + 1 := by
        have h_iff := activeAnchor_eq_iff_eq_or_succ p odd (act c) c
        have hact_par' : (act c).val % 2 = parityNat odd := by
          simp only [parityNat, hodd_def]
          rcases Nat.mod_two_eq_zero_or_one k with hj | hj
          · simp [hj, hact_par c]
          · simp [hj, hact_par c]
        exact (h_iff hact_par').mp rfl
      rcases hc_eq with hca | hca
      · conv_lhs => rw [hca]
        exact Finset.subset_union_left
      · conv_lhs => rw [hca]
        exact Finset.subset_union_right
    -- block c is nonempty.
    have hblockc_ne : ∀ c : Fin p.z, (block p c).Nonempty := by
      intro c
      have := card_block p c
      exact Finset.card_pos.mp (this ▸ p.hk_pos)
    -- Per-c partition into "consensus seam at act(c) in S" vs. "mixed".
    -- If seam at act(c) is at consensus in S, then by preservation (S → S' via opP ≠ 0),
    -- it's at consensus in S', and δ(c) = 0.
    -- If seam at act(c) is mixed in S, then act(c) ∈ activeMixed p k S, and we'll later
    -- recover the per-anchor summand.
    -- Define per-c indicator δ_c.
    -- Strategy: split the sum over c into:
    --   ∑_{c : act(c) seam at consensus} δ(c) = 0
    --   ∑_{c : act(c) ∈ activeMixed} δ(c) = ∑_{a ∈ activeMixed} (δ at a + δ at a+1)
    -- and show the second equals ∑_{a ∈ activeMixed} ((cR_a S' = univ) - (cR_a S' = ∅)).
    -- Define the predicate "act c seam mixed in S" and split.
    set isMixed : Fin p.z → Prop :=
      fun c => ¬ (block p (act c) ∪ block p (act c + 1) ⊆ S ∨
                  Disjoint (block p (act c) ∪ block p (act c + 1)) S)
      with hisMixed_def
    -- Per-c per-side identity for "interior" c (act c seam at consensus in S).
    have h_interior_zero : ∀ c : Fin p.z, ¬ isMixed c →
        ((if block p c ⊆ S' then (1 : ℝ) else 0) -
          (if block p c ⊆ S then (1 : ℝ) else 0)) = 0 := by
      intro c hnotmixed
      simp only [isMixed, not_not] at hnotmixed
      -- act c seam ⊆ S or disjoint from S.
      rcases hnotmixed with hsub_S | hdisj_S
      · -- Seam ⊆ S, hence (by preservation) seam ⊆ S'.
        have hsub_S' : block p (act c) ∪ block p (act c + 1) ⊆ S' :=
          opinionProcess₂_seam_subset_preserved p (act c) k (hact_par c) S S' hsub_S hop
        have hc_S : block p c ⊆ S := (hblockc_sub c).trans hsub_S
        have hc_S' : block p c ⊆ S' := (hblockc_sub c).trans hsub_S'
        rw [if_pos hc_S, if_pos hc_S', sub_self]
      · -- Seam disjoint from S, hence (by preservation) seam disjoint from S'.
        have hdisj_S' : Disjoint (block p (act c) ∪ block p (act c + 1)) S' :=
          opinionProcess₂_seam_disjoint_preserved p (act c) k (hact_par c) S S' hdisj_S hop
        obtain ⟨v, hv⟩ := hblockc_ne c
        have hv_seam : v ∈ block p (act c) ∪ block p (act c + 1) := hblockc_sub c hv
        have hc_nS : ¬ block p c ⊆ S := fun hc =>
          Finset.disjoint_left.mp hdisj_S hv_seam (hc hv)
        have hc_nS' : ¬ block p c ⊆ S' := fun hc =>
          Finset.disjoint_left.mp hdisj_S' hv_seam (hc hv)
        rw [if_neg hc_nS, if_neg hc_nS', sub_self]
    -- Restrict the sum over c to those with mixed-seam anchor.
    -- Split the sum: ∑_c = ∑_{isMixed c} + ∑_{¬ isMixed c}.
    have hsum_split :
        ∑ c : Fin p.z,
            ((if block p c ⊆ S' then (1 : ℝ) else 0) -
              (if block p c ⊆ S then (1 : ℝ) else 0)) =
        ∑ c ∈ (Finset.univ.filter (fun c => isMixed c)),
            ((if block p c ⊆ S' then (1 : ℝ) else 0) -
              (if block p c ⊆ S then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p.z))
          (fun c => isMixed c)]
      have hzero :
          (∑ c ∈ (Finset.univ.filter (fun c => ¬ isMixed c)),
              ((if block p c ⊆ S' then (1 : ℝ) else 0) -
                (if block p c ⊆ S then (1 : ℝ) else 0))) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact h_interior_zero c hc
      rw [hzero, add_zero]
    rw [hsum_split]
    -- The remaining sum runs over c with `act c` an active mixed anchor.
    -- Auxiliary: `parityNat odd = k % 2`.
    have hparity_odd_eq_kmod2 : parityNat odd = k % 2 := by
      simp only [parityNat, hodd_def]
      rcases Nat.mod_two_eq_zero_or_one k with hj | hj
      · simp [hj]
      · simp [hj]
    -- act a = a when a has parity `k % 2`.
    have hact_self : ∀ a : Fin p.z, a.val % 2 = k % 2 → act a = a := by
      intro a ha_par
      simp only [hact_def, activeAnchor]
      have hpar_a : a.val % 2 = parityNat odd := by rw [hparity_odd_eq_kmod2]; exact ha_par
      simp [hpar_a]
    -- act (a+1) = a when a has parity `k % 2` (since (a+1) has opposite parity).
    have hact_succ : ∀ a : Fin p.z, a.val % 2 = k % 2 → act (a + 1) = a := by
      intro a ha_par
      simp only [hact_def, activeAnchor]
      have hpar_a : a.val % 2 = parityNat odd := by rw [hparity_odd_eq_kmod2]; exact ha_par
      have hpar_a1 : (a + 1).val % 2 ≠ parityNat odd :=
        (parity_add_one_ne_parity_iff p odd a).mpr hpar_a
      simp [hpar_a1]
    -- `c ∈ filter isMixed ↔ act c ∈ activeMixed p k S`.
    have h_isMixed_iff : ∀ c : Fin p.z,
        isMixed c ↔ act c ∈ activeMixed p k S := by
      intro c
      constructor
      · intro hmix
        simp only [activeMixed, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hact_par c, hmix⟩
      · intro ha
        simp only [activeMixed, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ha.2
    -- `MapsTo` for sum_fiberwise.
    have h_mapsTo : ∀ c ∈ (Finset.univ.filter (fun c => isMixed c)), act c ∈ activeMixed p k S := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact (h_isMixed_iff c).mp hc
    -- For each a ∈ activeMixed p k S, the fiber `(filter isMixed univ).filter (act · = a)`
    -- equals `{a, a+1}` (as a Finset). Indeed:
    -- • `act a = a` (parity match) and `isMixed a` (since act a = a, the seam is mixed by ha).
    -- • `act (a+1) = a` and `isMixed (a+1)` (since act (a+1) = a, same seam check).
    -- • For any other c with `act c = a`, the iff `activeAnchor_eq_iff_eq_or_succ` forces
    --   c ∈ {a, a+1}.
    have h_fiber_eq : ∀ a ∈ activeMixed p k S,
        ((Finset.univ : Finset (Fin p.z)).filter (fun c => isMixed c)).filter
          (fun c => act c = a) = ({a, a + 1} : Finset (Fin p.z)) := by
      intro a ha
      have ha_par : a.val % 2 = k % 2 := by
        simp only [activeMixed, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ha.1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                 Finset.mem_singleton]
      constructor
      · rintro ⟨_hmix, hca⟩
        -- act c = a, so by activeAnchor_eq_iff_eq_or_succ: c = a or c = a+1.
        have ha_par' : a.val % 2 = parityNat odd := by
          rw [hparity_odd_eq_kmod2]; exact ha_par
        have h_iff := activeAnchor_eq_iff_eq_or_succ p odd a c
        exact (h_iff ha_par').mp hca
      · rintro (hca_eq | hca_eq)
        · -- c = a.  Need isMixed c (after rewrite) and act c = a.
          rw [hca_eq]
          have hacta : act a = a := hact_self a ha_par
          refine ⟨?_, hacta⟩
          have h_iff := h_isMixed_iff a
          have : act a ∈ activeMixed p k S := by rw [hacta]; exact ha
          exact h_iff.mpr this
        · -- c = a+1.
          rw [hca_eq]
          have hacta1 : act (a + 1) = a := hact_succ a ha_par
          refine ⟨?_, hacta1⟩
          have h_iff := h_isMixed_iff (a + 1)
          have : act (a + 1) ∈ activeMixed p k S := by rw [hacta1]; exact ha
          exact h_iff.mpr this
    -- Apply Finset.sum_fiberwise_of_maps_to.
    have h_fiberwise :
        ∑ c ∈ ((Finset.univ : Finset (Fin p.z)).filter (fun c => isMixed c)),
            ((if block p c ⊆ S' then (1 : ℝ) else 0) -
              (if block p c ⊆ S then (1 : ℝ) else 0)) =
        ∑ a ∈ activeMixed p k S,
          ∑ c ∈ (((Finset.univ : Finset (Fin p.z)).filter (fun c => isMixed c)).filter
            (fun c => act c = a)),
            ((if block p c ⊆ S' then (1 : ℝ) else 0) -
              (if block p c ⊆ S then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_fiberwise_of_maps_to h_mapsTo
        (fun c : Fin p.z =>
          ((if block p c ⊆ S' then (1 : ℝ) else 0) -
            (if block p c ⊆ S then (1 : ℝ) else 0)))]
    rw [h_fiberwise]
    -- Now compute the per-anchor inner sum.
    apply Finset.sum_congr rfl
    intro a ha
    rw [h_fiber_eq a ha]
    -- The fiber {a, a+1} (Finset): a and a+1 are distinct (parity).
    have ha_par : a.val % 2 = k % 2 := by
      simp only [activeMixed, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ha.1
    have h_a_ne_a1 : a ≠ a + 1 := by
      intro he
      have hpar_eq : a.val % 2 = (a + 1).val % 2 := by rw [← he]
      have hpar_ne : (a + 1).val % 2 ≠ a.val % 2 := by
        have hpar_odd : a.val % 2 = parityNat odd := by
          rw [hparity_odd_eq_kmod2]; exact ha_par
        have hpar_a1_ne : (a + 1).val % 2 ≠ parityNat odd :=
          (parity_add_one_ne_parity_iff p odd a).mpr hpar_odd
        rw [hpar_odd]; exact hpar_a1_ne
      exact hpar_ne hpar_eq.symm
    rw [Finset.sum_pair h_a_ne_a1]
    -- Inner sum: δ(a) + δ(a+1).
    -- A_(k+1)T = S' is contig (hcS').  Use block_pair_subset_iff_cliqueRestrict_univ /
    -- not_block_pair_subset_iff_cliqueRestrict_empty_of_contig on S'.
    -- Cases on (block a ⊆ S', block (a+1) ⊆ S').
    -- block_pair_subset_iff_cliqueRestrict_univ p a S' : (ba ∧ ba1) ↔ cR_a = univ.
    -- not_block_pair_subset_iff_cliqueRestrict_empty_of_contig p a S' hcS' :
    --   (¬ba ∧ ¬ba1) ↔ cR_a = ∅.
    -- Need: ([block a ⊆ S'] + [block (a+1) ⊆ S']) - ([block a ⊆ S] + [block (a+1) ⊆ S])
    --     = [cR_a S' = univ] - [cR_a S' = ∅].
    -- On S (which has mixed seam at a): exactly one of (block a ⊆ S, block (a+1) ⊆ S) holds.
    -- This follows from `mixed_active_seam_eq_boundary` indirectly, or directly: S is contig,
    -- so block-aligned, so each block is ⊆ S or disjoint.  By mixed seam, neither both
    -- ⊆ S nor both disjoint.  So exactly one is ⊆ S (the other is disjoint, hence not ⊆).
    -- Hence [block a ⊆ S] + [block (a+1) ⊆ S] = 1.
    have h_mixed_a : ¬ (block p a ∪ block p (a + 1) ⊆ S ∨
                       Disjoint (block p a ∪ block p (a + 1)) S) := by
      simp only [activeMixed, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ha.2
    -- Block-aligned dichotomy for contig S.
    have h_block_dichS : ∀ c : Fin p.z, block p c ⊆ S ∨ Disjoint (block p c) S := by
      intro c
      obtain ⟨b, m, _hm_le, hS_eq⟩ := hcS
      classical
      by_cases hc_in : ∃ i ∈ Finset.range m,
          c = ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩
      · left
        obtain ⟨i, hi_range, hc_eq⟩ := hc_in
        intro v hv
        rw [hS_eq, Finset.mem_biUnion]
        exact ⟨i, hi_range, hc_eq ▸ hv⟩
      · right
        rw [hS_eq, Finset.disjoint_right]
        intro v hv hv_blockc
        rw [Finset.mem_biUnion] at hv
        obtain ⟨i, hi_range, hv_block⟩ := hv
        apply hc_in
        refine ⟨i, hi_range, ?_⟩
        rw [mem_block] at hv_blockc hv_block
        rw [← hv_blockc, hv_block]
    -- Block-aligned dichotomy: block c ⊆ S' ∨ disjoint, since S' is contig.
    have h_block_dichS' : ∀ c : Fin p.z, block p c ⊆ S' ∨ Disjoint (block p c) S' := by
      intro c
      obtain ⟨b, m, _hm_le, hS'_eq⟩ := hcS'
      classical
      by_cases hc_in : ∃ i ∈ Finset.range m,
          c = ⟨(b.val + i) % p.z, Nat.mod_lt _ p.hz_pos⟩
      · left
        obtain ⟨i, hi_range, hc_eq⟩ := hc_in
        intro v hv
        rw [hS'_eq, Finset.mem_biUnion]
        exact ⟨i, hi_range, hc_eq ▸ hv⟩
      · right
        rw [hS'_eq, Finset.disjoint_right]
        intro v hv hv_blockc
        rw [Finset.mem_biUnion] at hv
        obtain ⟨i, hi_range, hv_block⟩ := hv
        apply hc_in
        refine ⟨i, hi_range, ?_⟩
        rw [mem_block] at hv_blockc hv_block
        rw [← hv_blockc, hv_block]
    -- Mixed seam at a in S: neither both ⊆ S nor both disjoint from S; combined with the
    -- per-block dichotomy, exactly one of (block a ⊆ S, block (a+1) ⊆ S) holds.
    have hblock_a_ne : (block p a).Nonempty := by
      have := card_block p a
      exact Finset.card_pos.mp (this ▸ p.hk_pos)
    have hblock_a1_ne : (block p (a + 1)).Nonempty := by
      have := card_block p (a + 1)
      exact Finset.card_pos.mp (this ▸ p.hk_pos)
    -- For each side, derive a tight characterization of which case obtains on S.
    have h_nsub_iff_disj_S : ∀ c : Fin p.z,
        ¬ block p c ⊆ S ↔ Disjoint (block p c) S := by
      intro c
      constructor
      · intro hns
        rcases h_block_dichS c with hin | hdisj
        · exact absurd hin hns
        · exact hdisj
      · intro hdisj hsub
        have hbc : (block p c).Nonempty := by
          have := card_block p c
          exact Finset.card_pos.mp (this ▸ p.hk_pos)
        obtain ⟨v, hv⟩ := hbc
        exact (Finset.disjoint_left.mp hdisj hv) (hsub hv)
    have h_nsub_iff_disj_S' : ∀ c : Fin p.z,
        ¬ block p c ⊆ S' ↔ Disjoint (block p c) S' := by
      intro c
      constructor
      · intro hns
        rcases h_block_dichS' c with hin | hdisj
        · exact absurd hin hns
        · exact hdisj
      · intro hdisj hsub
        have hbc : (block p c).Nonempty := by
          have := card_block p c
          exact Finset.card_pos.mp (this ▸ p.hk_pos)
        obtain ⟨v, hv⟩ := hbc
        exact (Finset.disjoint_left.mp hdisj hv) (hsub hv)
    -- On S: exactly one of (block a ⊆ S, block (a+1) ⊆ S) holds.
    -- Case A: ba ⊆ S, ba1 ⊆ S ⟹ union ⊆ S, contradicts mixed.
    -- Case B: ba ⊄ S, ba1 ⊄ S ⟹ both disjoint ⟹ union disjoint, contradicts mixed.
    -- So exactly one ⊆.
    have h_eq_S : (block p a ⊆ S) ∨ (block p (a + 1) ⊆ S) := by
      by_contra hno
      push Not at hno
      obtain ⟨h_nba, h_nba1⟩ := hno
      apply h_mixed_a
      right
      have hda : Disjoint (block p a) S := (h_nsub_iff_disj_S a).mp h_nba
      have hda1 : Disjoint (block p (a + 1)) S := (h_nsub_iff_disj_S (a + 1)).mp h_nba1
      rw [Finset.disjoint_union_left]
      exact ⟨hda, hda1⟩
    have h_not_both_S : ¬ (block p a ⊆ S ∧ block p (a + 1) ⊆ S) := by
      rintro ⟨h1, h2⟩
      apply h_mixed_a
      left
      exact Finset.union_subset h1 h2
    -- Sum on S: exactly one of [block a ⊆ S], [block (a+1) ⊆ S] is 1, so sum = 1.
    have hsum_S :
        (if block p a ⊆ S then (1 : ℝ) else 0) +
        (if block p (a + 1) ⊆ S then (1 : ℝ) else 0) = 1 := by
      rcases h_eq_S with h1 | h2
      · -- block a ⊆ S
        have h2_n : ¬ block p (a + 1) ⊆ S := fun h => h_not_both_S ⟨h1, h⟩
        rw [if_pos h1, if_neg h2_n]; ring
      · have h1_n : ¬ block p a ⊆ S := fun h => h_not_both_S ⟨h, h2⟩
        rw [if_neg h1_n, if_pos h2]; ring
    -- Now case on (block a ⊆ S', block (a+1) ⊆ S').  Four cases:
    --   (T, T) ⟹ cR_a S' = univ  (and ≠ ∅ since blocks are nonempty)
    --   (F, F) ⟹ cR_a S' = ∅  (via not_block_pair_subset_iff_cliqueRestrict_empty_of_contig)
    --   (T, F) or (F, T) ⟹ cR_a S' ∉ {univ, ∅}
    have h_univ_ne_empty : (Finset.univ : Finset (CliqueVertex p.k)) ≠ ∅ := by
      have h2k_pos : 0 < 2 * p.k := by have := p.hk_pos; omega
      have hnonempty : (Finset.univ : Finset (CliqueVertex p.k)).Nonempty :=
        ⟨⟨0, h2k_pos⟩, Finset.mem_univ _⟩
      exact (Finset.nonempty_iff_ne_empty.mp hnonempty)
    -- Goal: [cR_a S' = univ] - [cR_a S' = ∅] = δ a + δ (a + 1).
    symm
    -- Rearrange to extract the "+1 on S" piece.
    have hgoal_eq :
        ((if block p a ⊆ S' then (1 : ℝ) else 0) -
            (if block p a ⊆ S then (1 : ℝ) else 0)) +
         ((if block p (a + 1) ⊆ S' then (1 : ℝ) else 0) -
            (if block p (a + 1) ⊆ S then (1 : ℝ) else 0)) =
        ((if block p a ⊆ S' then (1 : ℝ) else 0) +
         (if block p (a + 1) ⊆ S' then (1 : ℝ) else 0)) -
        ((if block p a ⊆ S then (1 : ℝ) else 0) +
         (if block p (a + 1) ⊆ S then (1 : ℝ) else 0)) := by ring
    rw [hgoal_eq, hsum_S]
    -- Case on (block a ⊆ S', block (a+1) ⊆ S').
    by_cases hba_S' : block p a ⊆ S'
    · by_cases hba1_S' : block p (a + 1) ⊆ S'
      · -- Both ⊆ S': cR_a S' = univ; and ≠ ∅.
        have h_univ : cliqueRestrict p a S' = Finset.univ :=
          (block_pair_subset_iff_cliqueRestrict_univ p a S').mp ⟨hba_S', hba1_S'⟩
        have h_ne_empty : cliqueRestrict p a S' ≠ ∅ := by
          rw [h_univ]; exact h_univ_ne_empty
        rw [if_pos hba_S', if_pos hba1_S', if_pos h_univ, if_neg h_ne_empty]
        ring
      · -- (T, F): cR_a S' ∉ {univ, ∅}.
        have h_ne_univ : cliqueRestrict p a S' ≠ Finset.univ := by
          intro heq
          have hpair : block p a ⊆ S' ∧ block p (a + 1) ⊆ S' :=
            (block_pair_subset_iff_cliqueRestrict_univ p a S').mpr heq
          exact hba1_S' hpair.2
        have h_ne_empty : cliqueRestrict p a S' ≠ ∅ := by
          intro heq
          have hboth : ¬ block p a ⊆ S' ∧ ¬ block p (a + 1) ⊆ S' :=
            (not_block_pair_subset_iff_cliqueRestrict_empty_of_contig p a S' hcS').mpr heq
          exact hboth.1 hba_S'
        rw [if_pos hba_S', if_neg hba1_S', if_neg h_ne_univ, if_neg h_ne_empty]
        ring
    · by_cases hba1_S' : block p (a + 1) ⊆ S'
      · -- (F, T): cR_a S' ∉ {univ, ∅}.
        have h_ne_univ : cliqueRestrict p a S' ≠ Finset.univ := by
          intro heq
          have hpair : block p a ⊆ S' ∧ block p (a + 1) ⊆ S' :=
            (block_pair_subset_iff_cliqueRestrict_univ p a S').mpr heq
          exact hba_S' hpair.1
        have h_ne_empty : cliqueRestrict p a S' ≠ ∅ := by
          intro heq
          have hboth : ¬ block p a ⊆ S' ∧ ¬ block p (a + 1) ⊆ S' :=
            (not_block_pair_subset_iff_cliqueRestrict_empty_of_contig p a S' hcS').mpr heq
          exact hboth.2 hba1_S'
        rw [if_neg hba_S', if_pos hba1_S', if_neg h_ne_univ, if_neg h_ne_empty]
        ring
      · -- Both ⊄ S': cR_a S' = ∅.
        have h_empty : cliqueRestrict p a S' = ∅ :=
          (not_block_pair_subset_iff_cliqueRestrict_empty_of_contig p a S' hcS').mp
            ⟨hba_S', hba1_S'⟩
        have h_ne_univ : cliqueRestrict p a S' ≠ Finset.univ := by
          rw [h_empty]; exact (Ne.symm h_univ_ne_empty)
        rw [if_neg hba_S', if_neg hba1_S', if_neg h_ne_univ, if_pos h_empty]
        ring
  -- ---- INDUCTION ----
  induction j with
  | zero =>
    filter_upwards [hA₀] with ω hω0 _hlive
    show boundaryDeltaProcess p vm 0 ω = (blockCount p vm 0 ω : ℝ)
    -- LHS: ((p.z / 2 : ℕ) : ℝ) by def.
    -- RHS: ((p.z / 2 : ℕ) : ℝ) by blockCount_initial (a.e. initial condition).
    have hbc0 : blockCount p vm 0 ω = p.z / 2 := blockCount_initial p vm hω0
    show ((p.z / 2 : ℕ) : ℝ) = (blockCount p vm 0 ω : ℝ)
    rw [hbc0]
  | succ j ih =>
    -- IH (a.e.): on `{arcFailTime > j}`, `W̃_j = blockCount j`.
    -- New null set: `badStep j` (μ = 0).
    have hbad_zero : (vm.μ : Measure _) (badStep j) = 0 := hbadStep_zero j
    -- Combine IH with `badStep j` ∈ null.
    filter_upwards [ih, (MeasureTheory.ae_iff (μ := (vm.μ : Measure Ω))
      (p := fun ω => ω ∉ badStep j)).mpr (by
        rw [show {ω | ¬ ω ∉ badStep j} = badStep j from by ext; simp]; exact hbad_zero)]
      with ω ih_ω hnbad hlive
    -- hlive : (j + 1 : WithTop ℕ) < arcFailTime p vm ω
    have hlive_j : (j : WithTop ℕ) < arcFailTime p vm ω := by
      have hcast : ((j + 1 : ℕ) : WithTop ℕ) = ((j : ℕ) + 1 : WithTop ℕ) := by
        push_cast; rfl
      have : ((j + 1 : ℕ) : WithTop ℕ) < arcFailTime p vm ω := hlive
      exact h_live_mono ω j this
    -- A_jT and A_(j+1)T both contig.
    have h_arc_j : IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω) := h_arc_before ω j hlive_j
    have h_arc_j1 : IsContiguousArc p (vm.opinionZeroSet ((j + 1) * p.T) ω) := by
      have : ((j + 1 : ℕ) : WithTop ℕ) < arcFailTime p vm ω := hlive
      exact h_arc_before ω (j + 1) this
    -- opP ≠ 0 at step j (since ω ∉ badStep j).
    have hopP_ne : VoterModel.opinionProcess₂ (lowerBoundGraph p) (j * p.T) p.T
        (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω) ≠ 0 := h_opP_ne_off_badStep j ω hnbad
    -- IH: W̃_j ω = blockCount j ω.
    have ihW : boundaryDeltaProcess p vm j ω = (blockCount p vm j ω : ℝ) := ih_ω hlive_j
    -- Apply hkey at S = A_jT ω, S' = A_(j+1)T ω.
    have hkey_inst := hkey j (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω) h_arc_j h_arc_j1 hopP_ne
    -- Unfold boundaryDeltaProcess at j+1.
    show boundaryDeltaProcess p vm (j + 1) ω = (blockCount p vm (j + 1) ω : ℝ)
    show boundaryDeltaProcess p vm j ω +
        boundaryDelta p j (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω) =
      (blockCount p vm (j + 1) ω : ℝ)
    rw [ihW, hkey_inst, hbc_to_set j ω, hbc_to_set (j + 1) ω]
    ring

/-! ### W̃-process infrastructure

The following six lemmas establish that `boundaryDeltaProcess` (a.k.a. `W̃`) is a
martingale w.r.t. `boundaryFiltration`, with pointwise bounded increments `|ΔW̃| ≤ 2`.
The structure mirrors `stoppedBlockCount_*` but is dramatically simpler: there is no
`arcFailTime` freezing, since `boundaryDelta` is defined to vanish off contiguous arcs. -/

/-- `boundaryDeltaProcess 0 = z/2`: holds by definition (no cases needed). -/
private theorem boundaryDeltaProcess_zero (p : Params) {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω) (ω : Ω) :
    boundaryDeltaProcess p vm 0 ω = ((p.z / 2 : ℕ) : ℝ) := by
  rfl

/-- Adaptedness of `boundaryDeltaProcess` to `boundaryFiltration`.

For each `j`, `boundaryDeltaProcess p vm j` is `(boundaryFiltration p vm).seq j`-strongly
measurable. Proof: induction on `j`; at step `j+1`, the process equals
`W̃_j + boundaryDelta p j (A_{jT}, A_{(j+1)T})`. Both summands are strongly measurable
w.r.t. `vm.ℱ ((j+1) * p.T)`: the first by widening from `j*p.T`, the second since both
`A_{jT}` and `A_{(j+1)T}` are measurable at time `(j+1)*p.T`. -/
private theorem boundaryDeltaProcess_adapted (p : Params) {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω) :
    MeasureTheory.StronglyAdapted (boundaryFiltration p vm) (boundaryDeltaProcess p vm) := by
  classical
  intro j
  show StronglyMeasurable[vm.ℱ (j * p.T)] (boundaryDeltaProcess p vm j)
  induction j with
  | zero =>
    -- boundaryDeltaProcess 0 = const ((p.z / 2 : ℕ) : ℝ)
    have h0 : boundaryDeltaProcess p vm 0 = fun _ : Ω => ((p.z / 2 : ℕ) : ℝ) := by
      funext ω; rfl
    rw [h0]
    exact stronglyMeasurable_const
  | succ j ih =>
    -- boundaryDeltaProcess (j+1) ω = boundaryDeltaProcess j ω + boundaryDelta j (A_jT ω) (A_(j+1)T ω)
    have hexpand : boundaryDeltaProcess p vm (j + 1) =
        fun ω => boundaryDeltaProcess p vm j ω +
          boundaryDelta p j (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω) := by
      funext ω; rfl
    rw [hexpand]
    have hWj : StronglyMeasurable[vm.ℱ ((j + 1) * p.T)] (boundaryDeltaProcess p vm j) :=
      ih.mono (vm.ℱ.mono (Nat.mul_le_mul_right p.T (Nat.le_succ j)))
    -- The boundaryDelta term is measurable from (A_jT, A_(j+1)T), both measurable at (j+1)*T.
    have hAjm : Measurable[vm.ℱ ((j + 1) * p.T)] (vm.opinionZeroSet (j * p.T)) :=
      ((VoterModelAbstract.A_stronglyAdapted vm (j * p.T)).measurable).mono
        (vm.ℱ.mono (Nat.mul_le_mul_right p.T (Nat.le_succ j))) le_rfl
    have hAj1m : Measurable[vm.ℱ ((j + 1) * p.T)] (vm.opinionZeroSet ((j + 1) * p.T)) :=
      (VoterModelAbstract.A_stronglyAdapted vm ((j + 1) * p.T)).measurable
    have hprodm : Measurable[vm.ℱ ((j + 1) * p.T)]
        (fun ω => (vm.opinionZeroSet (j * p.T) ω, vm.opinionZeroSet ((j + 1) * p.T) ω)) :=
      hAjm.prodMk hAj1m
    have hΔm : Measurable[vm.ℱ ((j + 1) * p.T)]
        (fun ω => boundaryDelta p j (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω)) := by
      have : (fun ω => boundaryDelta p j (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω)) =
          (fun st : Finset (VertexSet p) × Finset (VertexSet p) => boundaryDelta p j st.1 st.2) ∘
            (fun ω => (vm.opinionZeroSet (j * p.T) ω, vm.opinionZeroSet ((j + 1) * p.T) ω)) := by
        funext ω; rfl
      rw [this]
      exact Measurable.of_discrete.comp hprodm
    exact hWj.add hΔm.stronglyMeasurable

/-- A pointwise bound: `|boundaryDeltaProcess p vm j ω| ≤ (p.z / 2 : ℕ) + j * p.z`.

Used to derive integrability. By induction on `j`: at the step, `|W̃_{j+1}| ≤ |W̃_j| +
|boundaryDelta| ≤ (z/2 + j·z) + z`, and `(z/2 + j·z) + z ≤ z/2 + (j+1)·z`. -/
private theorem boundaryDeltaProcess_abs_le (p : Params) {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω) (j : ℕ) (ω : Ω) :
    |boundaryDeltaProcess p vm j ω| ≤ ((p.z / 2 : ℕ) : ℝ) + (j : ℝ) * (p.z : ℝ) := by
  classical
  induction j with
  | zero =>
    show |boundaryDeltaProcess p vm 0 ω| ≤ ((p.z / 2 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) * (p.z : ℝ)
    have h0 : boundaryDeltaProcess p vm 0 ω = ((p.z / 2 : ℕ) : ℝ) := rfl
    rw [h0, Nat.cast_zero, zero_mul, add_zero, abs_of_nonneg (by positivity)]
  | succ j ih =>
    have hexp : boundaryDeltaProcess p vm (j + 1) ω =
        boundaryDeltaProcess p vm j ω +
          boundaryDelta p j (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω) := rfl
    rw [hexp]
    -- |boundaryDelta| ≤ p.z (same bound as in L101).
    have hΔ_le : |boundaryDelta p j (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω)| ≤
        (p.z : ℝ) := by
      simp only [boundaryDelta]
      split_ifs with hcont
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm_le : ∀ a ∈ activeMixed p j (vm.opinionZeroSet (j * p.T) ω),
            |(if cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = Finset.univ then (1 : ℝ) else 0) -
              (if cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = ∅ then (1 : ℝ) else 0)| ≤ 1 := by
          intro a _
          rcases em (cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = Finset.univ) with h1 | h1
          · rw [if_pos h1]
            rcases em (cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = ∅) with h2 | h2
            · rw [if_pos h2]; norm_num
            · rw [if_neg h2]; norm_num
          · rw [if_neg h1]
            rcases em (cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = ∅) with h2 | h2
            · rw [if_pos h2]; norm_num
            · rw [if_neg h2]; norm_num
        calc ∑ a ∈ activeMixed p j (vm.opinionZeroSet (j * p.T) ω),
                |(if cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = Finset.univ then (1 : ℝ) else 0) -
                  (if cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = ∅ then (1 : ℝ) else 0)|
              ≤ ∑ _a ∈ activeMixed p j (vm.opinionZeroSet (j * p.T) ω), (1 : ℝ) :=
                Finset.sum_le_sum hterm_le
            _ = ((activeMixed p j (vm.opinionZeroSet (j * p.T) ω)).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ ((Finset.univ : Finset (Fin p.z)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            _ = (p.z : ℝ) := by rw [Finset.card_univ, Fintype.card_fin]
      · simp [abs_zero, Nat.cast_nonneg]
    calc |boundaryDeltaProcess p vm j ω +
            boundaryDelta p j (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω)|
        ≤ |boundaryDeltaProcess p vm j ω| +
            |boundaryDelta p j (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω)| := abs_add_le _ _
      _ ≤ (((p.z / 2 : ℕ) : ℝ) + (j : ℝ) * (p.z : ℝ)) + (p.z : ℝ) := add_le_add ih hΔ_le
      _ = ((p.z / 2 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) * (p.z : ℝ) := by push_cast; ring

/-- Integrability of `boundaryDeltaProcess j`.

`W̃_j` is strongly measurable (by `_adapted`) and pointwise bounded by `z/2 + j·z`
(by `_abs_le`), hence integrable. -/
private theorem boundaryDeltaProcess_integrable (p : Params) {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω) (j : ℕ) :
    MeasureTheory.Integrable (boundaryDeltaProcess p vm j) vm.μ :=
  MeasureTheory.Integrable.of_bound
    (boundaryDeltaProcess_adapted p vm).stronglyMeasurable.aestronglyMeasurable
    (((p.z / 2 : ℕ) : ℝ) + (j : ℝ) * (p.z : ℝ))
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact boundaryDeltaProcess_abs_le p vm j ω)

/-- Conditional expectation step for `boundaryDeltaProcess`.

`E[W̃_{j+1} | ℱ_{jT}] =ᵐ W̃_j`. Proof: `W̃_{j+1} = W̃_j + boundaryDelta j (A_{jT}, A_{(j+1)T})`;
condExp distributes over sums; the W̃_j term passes through `condExp_of_stronglyMeasurable`
(it is adapted and integrable); the boundaryDelta term is 0 a.e. by L101
(`boundaryDelta_condExp_zero`). -/
private theorem boundaryDeltaProcess_condExp (p : Params)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω) (j : ℕ) :
    boundaryDeltaProcess p vm j =ᵐ[(vm.μ : Measure _)]
      (vm.μ : Measure _)[boundaryDeltaProcess p vm (j + 1) | (boundaryFiltration p vm).seq j] := by
  classical
  haveI : IsProbabilityMeasure (vm.μ : Measure Ω) := inferInstance
  -- σ-algebra at time j*T (defeq to (boundaryFiltration p vm).seq j).
  have hfilt_le : (boundaryFiltration p vm).seq j ≤ (inferInstance : MeasurableSpace Ω) :=
    (boundaryFiltration p vm).le j
  -- W̃_j adapted and integrable.
  have hW_sm : StronglyMeasurable[(boundaryFiltration p vm).seq j] (boundaryDeltaProcess p vm j) :=
    boundaryDeltaProcess_adapted p vm j
  have hW_int : Integrable (boundaryDeltaProcess p vm j) vm.μ :=
    boundaryDeltaProcess_integrable p vm j
  -- The boundaryDelta increment is integrable (bounded by p.z, same as in L101).
  set f : Ω → ℝ := fun ω =>
    boundaryDelta p j (vm.opinionZeroSet (j * p.T) ω) (vm.opinionZeroSet ((j + 1) * p.T) ω) with hf_def
  have hAjm : Measurable (vm.opinionZeroSet (j * p.T)) :=
    (VoterModelAbstract.A_stronglyAdapted vm (j * p.T)).measurable.mono (vm.ℱ.le _) le_rfl
  have hAj1m : Measurable (vm.opinionZeroSet ((j + 1) * p.T)) :=
    (VoterModelAbstract.A_stronglyAdapted vm ((j + 1) * p.T)).measurable.mono (vm.ℱ.le _) le_rfl
  have hf_sm : StronglyMeasurable f := by
    have hprodm : Measurable
        (fun ω => (vm.opinionZeroSet (j * p.T) ω, vm.opinionZeroSet ((j + 1) * p.T) ω)) :=
      hAjm.prodMk hAj1m
    have hcomp : Measurable f := by
      have heq : f = (fun st : Finset (VertexSet p) × Finset (VertexSet p) =>
          boundaryDelta p j st.1 st.2) ∘
          (fun ω => (vm.opinionZeroSet (j * p.T) ω, vm.opinionZeroSet ((j + 1) * p.T) ω)) := by
        funext ω; rfl
      rw [heq]
      exact Measurable.of_discrete.comp hprodm
    exact hcomp.stronglyMeasurable
  have hf_bound : ∀ ω, |f ω| ≤ (p.z : ℝ) := by
    intro ω
    simp only [hf_def, boundaryDelta]
    split_ifs with hcont
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ a ∈ activeMixed p j (vm.opinionZeroSet (j * p.T) ω),
          |(if cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = Finset.univ then (1 : ℝ) else 0) -
            (if cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = ∅ then (1 : ℝ) else 0)| ≤ 1 := by
        intro a _
        rcases em (cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = Finset.univ) with h1 | h1
        · rw [if_pos h1]
          rcases em (cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = ∅) with h2 | h2
          · rw [if_pos h2]; norm_num
          · rw [if_neg h2]; norm_num
        · rw [if_neg h1]
          rcases em (cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = ∅) with h2 | h2
          · rw [if_pos h2]; norm_num
          · rw [if_neg h2]; norm_num
      calc ∑ a ∈ activeMixed p j (vm.opinionZeroSet (j * p.T) ω),
              |(if cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = Finset.univ then (1 : ℝ) else 0) -
                (if cliqueRestrict p a (vm.opinionZeroSet ((j + 1) * p.T) ω) = ∅ then (1 : ℝ) else 0)|
            ≤ ∑ _a ∈ activeMixed p j (vm.opinionZeroSet (j * p.T) ω), (1 : ℝ) :=
              Finset.sum_le_sum hterm_le
          _ = ((activeMixed p j (vm.opinionZeroSet (j * p.T) ω)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ((Finset.univ : Finset (Fin p.z)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          _ = (p.z : ℝ) := by rw [Finset.card_univ, Fintype.card_fin]
    · simp [abs_zero, Nat.cast_nonneg]
  have hf_int : Integrable f vm.μ :=
    MeasureTheory.Integrable.of_bound hf_sm.aestronglyMeasurable (p.z : ℝ)
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hf_bound ω)
  -- The definitional expansion: W̃_{j+1} = W̃_j + f.
  have hexpand : boundaryDeltaProcess p vm (j + 1) = boundaryDeltaProcess p vm j + f := by
    funext ω; rfl
  -- condExp distributes over the sum.
  have hadd :
      (vm.μ : Measure _)[boundaryDeltaProcess p vm (j + 1) | (boundaryFiltration p vm).seq j] =ᵐ[(vm.μ : Measure _)]
        (vm.μ : Measure _)[boundaryDeltaProcess p vm j | (boundaryFiltration p vm).seq j] +
        (vm.μ : Measure _)[f | (boundaryFiltration p vm).seq j] := by
    rw [hexpand]
    exact condExp_add hW_int hf_int _
  -- W̃_j is adapted: condExp returns itself.
  have hWcond :
      (vm.μ : Measure _)[boundaryDeltaProcess p vm j | (boundaryFiltration p vm).seq j] =
        boundaryDeltaProcess p vm j :=
    condExp_of_stronglyMeasurable hfilt_le hW_sm hW_int
  -- L101: condExp of boundaryDelta is 0 a.e. (w.r.t. vm.ℱ (j*p.T), defeq to seq j).
  have hΔcond :
      (vm.μ : Measure _)[f | (boundaryFiltration p vm).seq j] =ᵐ[(vm.μ : Measure _)] (0 : Ω → ℝ) := by
    have hL101 := boundaryDelta_condExp_zero p vm j
    -- Goal differs only by the σ-algebra spelling (defeq).
    show (vm.μ : Measure _)[f | vm.ℱ (j * p.T)] =ᵐ[(vm.μ : Measure _)] (0 : Ω → ℝ)
    exact hL101
  -- Combine.
  filter_upwards [hadd, hΔcond] with ω hadd_ω hΔcond_ω
  rw [hadd_ω, Pi.add_apply, hWcond, hΔcond_ω]
  simp

/-- `W̃` is a martingale w.r.t. `boundaryFiltration`. Combines _adapted, _integrable,
and _condExp via `martingale_nat`. -/
private theorem boundaryDeltaProcess_isMartingale (p : Params)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω) :
    MeasureTheory.Martingale (boundaryDeltaProcess p vm) (boundaryFiltration p vm) vm.μ :=
  martingale_nat (boundaryDeltaProcess_adapted p vm) (boundaryDeltaProcess_integrable p vm)
    (boundaryDeltaProcess_condExp p vm)

/-- Pointwise bounded differences `|W̃_i − W̃_{i-1}| ≤ 2`.

By definition `W̃_i = W̃_{i-1} + boundaryDelta (i-1) (A_{(i-1)T}, A_{iT})`, so the difference
equals `boundaryDelta`. On contiguous `S`, the sum is over `activeMixed p (i-1) S ⊆
seamMixedAnchors p S`, which has cardinality `≤ 2` by `arc_anchors_card_le_two`. Each
summand lies in `{-1, 0, 1}`. On non-contiguous `S`, the `boundaryDelta` is 0. -/
private theorem boundaryDeltaProcess_diff_bd (p : Params)
    {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω) (i : ℕ) (hi1 : 1 ≤ i) (ω : Ω) :
    |boundaryDeltaProcess p vm i ω - boundaryDeltaProcess p vm (i - 1) ω| ≤ 2 := by
  classical
  -- Rewrite i = (i-1) + 1 and unfold W̃_i.
  have hsucc : (i - 1) + 1 = i := Nat.succ_pred_eq_of_pos hi1
  -- The difference equals boundaryDelta at index (i-1).
  have hdiff_eq : boundaryDeltaProcess p vm i ω - boundaryDeltaProcess p vm (i - 1) ω =
      boundaryDelta p (i - 1) (vm.opinionZeroSet ((i - 1) * p.T) ω) (vm.opinionZeroSet (((i - 1) + 1) * p.T) ω) := by
    have heq : boundaryDeltaProcess p vm i ω =
        boundaryDeltaProcess p vm ((i - 1) + 1) ω := by rw [hsucc]
    rw [heq]
    show boundaryDeltaProcess p vm (i - 1) ω +
        boundaryDelta p (i - 1) (vm.opinionZeroSet ((i - 1) * p.T) ω) (vm.opinionZeroSet (((i - 1) + 1) * p.T) ω) -
        boundaryDeltaProcess p vm (i - 1) ω =
      boundaryDelta p (i - 1) (vm.opinionZeroSet ((i - 1) * p.T) ω) (vm.opinionZeroSet (((i - 1) + 1) * p.T) ω)
    ring
  rw [hdiff_eq]
  -- Bound boundaryDelta: split on IsContiguousArc.
  set S := vm.opinionZeroSet ((i - 1) * p.T) ω with hS_def
  set S' := vm.opinionZeroSet (((i - 1) + 1) * p.T) ω with hS'_def
  simp only [boundaryDelta]
  split_ifs with hcont
  · -- Contiguous S: ∑ over activeMixed, each summand ∈ [-1, 1], |activeMixed| ≤ 2.
    -- Bridge: activeMixed p (i-1) S ⊆ seamMixedAnchors p S.
    have hsub : activeMixed p (i - 1) S ⊆ seamMixedAnchors p S := by
      intro a ha
      simp only [activeMixed, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨_, h_mixed⟩ := ha
      simp only [seamMixedAnchors, Finset.mem_filter, Finset.mem_univ, true_and]
      -- Convert (a + 1 : Fin p.z) to ⟨(a.val + 1) % p.z, _⟩.
      have hsucc_eq : (a + 1 : Fin p.z) =
          (⟨(a.val + 1) % p.z, Nat.mod_lt _ p.hz_pos⟩ : Fin p.z) := by
        apply Fin.ext
        show (a + 1 : Fin p.z).val = (a.val + 1) % p.z
        rw [Fin.val_add]
        simp
      rw [← hsucc_eq]
      exact h_mixed
    have hcard_le : (activeMixed p (i - 1) S).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (arc_anchors_card_le_two p S hcont)
    -- |∑ ...| ≤ ∑ |...| ≤ ∑ 1 = card ≤ 2.
    have hterm_le : ∀ a ∈ activeMixed p (i - 1) S,
        |(if cliqueRestrict p a S' = Finset.univ then (1 : ℝ) else 0) -
          (if cliqueRestrict p a S' = ∅ then (1 : ℝ) else 0)| ≤ 1 := by
      intro a _
      rcases em (cliqueRestrict p a S' = Finset.univ) with h1 | h1
      · rw [if_pos h1]
        rcases em (cliqueRestrict p a S' = ∅) with h2 | h2
        · rw [if_pos h2]; norm_num
        · rw [if_neg h2]; norm_num
      · rw [if_neg h1]
        rcases em (cliqueRestrict p a S' = ∅) with h2 | h2
        · rw [if_pos h2]; norm_num
        · rw [if_neg h2]; norm_num
    calc |∑ a ∈ activeMixed p (i - 1) S,
            ((if cliqueRestrict p a S' = Finset.univ then (1 : ℝ) else 0) -
              (if cliqueRestrict p a S' = ∅ then (1 : ℝ) else 0))|
        ≤ ∑ a ∈ activeMixed p (i - 1) S,
            |(if cliqueRestrict p a S' = Finset.univ then (1 : ℝ) else 0) -
              (if cliqueRestrict p a S' = ∅ then (1 : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ activeMixed p (i - 1) S, (1 : ℝ) := Finset.sum_le_sum hterm_le
      _ = ((activeMixed p (i - 1) S).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (2 : ℝ) := by exact_mod_cast hcard_le
  · -- Non-contiguous S: boundaryDelta = 0.
    show |(0 : ℝ)| ≤ 2
    norm_num

/-- A.e. variant of `goodArc_blockCount_deviation_sub` for `boundaryDeltaProcess`.

On `{∀ j ≤ N, IsContiguousArc at j·T}`, we have `(N : WithTop ℕ) < arcFailTime`
pointwise, so by `boundaryDeltaProcess_eq_blockCount_on_live` at index `N` (which is
an a.e. statement), `boundaryDeltaProcess N ω = blockCount N ω` a.e. Combined with
`boundaryDeltaProcess_zero` and `blockCount N ∈ {0, z}`, the deviation
`|W̃_N − W̃_0| ≥ z/2` holds a.e. on `goodArc ∩ {bc_N ∈ {0, z}}`.

Stated as `μ((goodArc ∩ {bc_N ∈ {0, z}}) \ {|W̃_N − W̃_0| ≥ z/2}) = 0`. -/
private theorem goodArc_boundaryDeltaProcess_deviation_sub_ae (p : Params)
    {Ω : Type} [MeasurableSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω)
    (hA₀ : ∀ᵐ ω ∂(vm.μ : Measure Ω), vm.opinionZeroSet 0 ω = halfCutLow p) (N : ℕ) :
    (vm.μ : Measure _) (({ω | ∀ j ≤ N, IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)} ∩
            {ω | blockCount p vm N ω = 0 ∨ blockCount p vm N ω = p.z}) \
          {ω | |boundaryDeltaProcess p vm N ω -
                boundaryDeltaProcess p vm 0 ω| ≥ ((p.z / 2 : ℕ) : ℝ)}) = 0 := by
  classical
  -- The L102 null set: {ω | (↑N : WithTop ℕ) < arcFailTime ω ∧ W̃_N ω ≠ blockCount N ω}.
  set L102_bad : Set Ω :=
    {ω : Ω | (↑N : WithTop ℕ) < arcFailTime p vm ω ∧
              boundaryDeltaProcess p vm N ω ≠ (blockCount p vm N ω : ℝ)} with hL102_bad_def
  have hL102_bad_zero : (vm.μ : Measure _) L102_bad = 0 := by
    have hae := boundaryDeltaProcess_eq_blockCount_on_live p vm hA₀ N
    -- Convert ∀ᵐ to measure-of-negation = 0.
    rw [MeasureTheory.ae_iff] at hae
    -- {ω | ¬((↑N : WithTop ℕ) < arcFailTime → W̃_N = bc_N)} = L102_bad.
    have hset_eq : {ω | ¬((↑N : WithTop ℕ) < arcFailTime p vm ω →
        boundaryDeltaProcess p vm N ω = (blockCount p vm N ω : ℝ))} = L102_bad := by
      ext ω
      simp only [hL102_bad_def, Set.mem_setOf_eq, Classical.not_imp]
    rw [hset_eq] at hae
    exact hae
  -- Show: bad set ⊆ L102_bad.
  apply measure_mono_null _ hL102_bad_zero
  intro ω hω
  obtain ⟨⟨hgood, hbc⟩, hndev⟩ := hω
  simp only [Set.mem_setOf_eq] at hgood hbc hndev
  -- From goodArc: derive (↑(N+1) : WithTop ℕ) ≤ arcFailTime (copy of h_lb).
  have h_lb : (↑(N + 1) : WithTop ℕ) ≤ arcFailTime p vm ω := by
    unfold arcFailTime
    apply le_sInf
    intro a ha
    simp only [Set.mem_setOf_eq] at ha
    obtain ⟨ha_ne, ha_fail⟩ := ha
    cases a with
    | top => exact le_top
    | coe n =>
      have hn_gt : N < n := by
        by_contra h
        push Not at h
        exact ha_fail (hgood n h)
      exact Nat.cast_le.mpr (by omega)
  -- Lift to (↑N : WithTop ℕ) < arcFailTime via N < N+1.
  have h_live_N : (↑N : WithTop ℕ) < arcFailTime p vm ω := by
    have h_lt : (↑N : WithTop ℕ) < (↑(N + 1) : WithTop ℕ) := by
      exact_mod_cast Nat.lt_succ_self N
    exact lt_of_lt_of_le h_lt h_lb
  -- Show ω ∈ L102_bad: i.e. the implication fails because W̃_N ω ≠ blockCount N ω.
  refine ⟨h_live_N, ?_⟩
  -- Suppose W̃_N ω = blockCount N ω. Combined with W̃_0 = z/2 and bc_N ∈ {0, z},
  -- derive |W̃_N - W̃_0| ≥ z/2, contradicting hndev.
  intro heq
  apply hndev
  rw [heq, boundaryDeltaProcess_zero p vm ω]
  rcases hbc with h0 | hpz
  · have h0r : (blockCount p vm N ω : ℝ) = 0 := by exact_mod_cast h0
    rw [h0r, zero_sub, abs_neg]
    exact le_abs_self _
  · have hpzr : (blockCount p vm N ω : ℝ) = (p.z : ℝ) := by exact_mod_cast hpz
    rw [hpzr]
    have hdiv : ((p.z / 2 : ℕ) : ℝ) * 2 = (p.z : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel p.hz_even
    rw [show (p.z : ℝ) - ((p.z / 2 : ℕ) : ℝ) = ((p.z / 2 : ℕ) : ℝ) from by linarith]
    exact le_abs_self _

/-- W̃-based variant of `blockCount_martingale_bd`. Drops the static-clique-step hypotheses
(`Γ α hα hαz2 hαT hstep`) — `boundaryDeltaProcess_isMartingale` requires none. The
conclusion uses **a.e.** inclusion (μ of the set-difference is 0). -/
private theorem blockCount_martingale_bd_boundaryDelta (p : Params)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω)
    (hA₀ : ∀ᵐ ω ∂(vm.μ : Measure Ω), vm.opinionZeroSet 0 ω = halfCutLow p) (N : ℕ) :
    ∃ (ℱ : MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace Ω))
      (W : ℕ → Ω → ℝ),
      MeasureTheory.Martingale W ℱ vm.μ ∧
      (∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂(vm.μ : Measure _), |W i ω - W (i - 1) ω| ≤ 2) ∧
      (∀ ω, W 0 ω = (p.z / 2 : ℕ)) ∧
      (vm.μ : Measure _) (({ω | ∀ j ≤ N, IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)} ∩
              {ω | blockCount p vm N ω = 0 ∨ blockCount p vm N ω = p.z}) \
            {ω | |W N ω - W 0 ω| ≥ ((p.z / 2 : ℕ) : ℝ)}) = 0 :=
  ⟨boundaryFiltration p vm, boundaryDeltaProcess p vm,
    boundaryDeltaProcess_isMartingale p vm,
    fun i hi1 _ => Filter.Eventually.of_forall fun ω =>
      boundaryDeltaProcess_diff_bd p vm i hi1 ω,
    fun ω => boundaryDeltaProcess_zero p vm ω,
    goodArc_boundaryDeltaProcess_deviation_sub_ae p vm hA₀ N⟩

/-- Numerical bound: `2 · exp(−(z/2)² / (2 · ∑ 4)) ≤ 0.4902` whenever `1 ≤ N`,
`N < z²/45`, and `z ≥ 20`. The sum simplifies to `8 · N`, so the exponent is
`−(z/2)² / (8 N) = −z²/(32 N)`, and `z²/(32 N) > 45/32`, with
`2 · exp(−45/32) ≤ 2/4.08 < 0.4902`. -/
private theorem azuma_exp_bound (p : Params) (N : ℕ) (hN1 : 1 ≤ N)
    (hN : (N : ℝ) < (p.z : ℝ) ^ 2 / 45) :
    2 * Real.exp (-(p.z / 2 : ℕ) ^ 2 / (2 * ∑ _ ∈ Finset.Icc 1 N, (2 : ℝ) ^ 2)) ≤ 0.4902 := by
  have hcard : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  have hsum : ∑ _ ∈ Finset.Icc 1 N, (2 : ℝ) ^ 2 = 4 * ↑N := by
    simp only [Finset.sum_const, hcard]; ring
  rw [hsum, show (2 : ℝ) * (4 * ↑N) = 8 * ↑N from by ring]
  have hdiv : (p.z / 2 : ℕ) * 2 = p.z := Nat.div_mul_cancel p.hz_even
  have hcast : (↑(p.z / 2 : ℕ) : ℝ) * 2 = ↑p.z := by exact_mod_cast hdiv
  have h_4sq : (4 : ℝ) * ↑(p.z / 2 : ℕ) ^ 2 = ↑p.z ^ 2 := by
    nlinarith [sq_nonneg ((↑(p.z / 2 : ℕ) : ℝ) * 2 - ↑p.z)]
  have h8N : (0 : ℝ) < 8 * ↑N := by positivity
  have h20 : 45 / 32 * (8 * ↑N) ≤ (↑(p.z / 2 : ℕ) : ℝ) ^ 2 := by linarith [h_4sq, hN]
  have h_arg : -(↑(p.z / 2 : ℕ) : ℝ) ^ 2 / (8 * ↑N) ≤ -(45 / 32 : ℝ) := by
    rw [div_le_iff₀ h8N]; linarith
  have h_mono : Real.exp (-(↑(p.z / 2 : ℕ) : ℝ) ^ 2 / (8 * ↑N)) ≤ Real.exp (-(45 / 32 : ℝ)) :=
    Real.exp_le_exp.mpr h_arg
  -- Taylor with 9 terms at `45/32`: `∑_{i<9} (45/32)^i/i! ≈ 4.08056 ≥ 4.08`.
  have h_lower : (4.08 : ℝ) ≤ Real.exp (45 / 32) :=
    le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
             (Real.sum_le_exp_of_nonneg (by norm_num) 9)
  have h_ub : Real.exp (-(45 / 32 : ℝ)) ≤ 0.2451 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 0.2451)]
    norm_num; linarith [h_lower]
  linarith [h_mono, h_ub]

/-- Azuma absorption bound: on the good-arc event, P(blockCount_N ∈ {0,z}) ≤ 0.4902.

Stopped blockCount is a martingale w.r.t. boundary filtration (|ΔW| ≤ 2, W_0 = z/2)
by K_{2k} complement symmetry. Two-sided Azuma (c_i = 2, threshold = z/2):
P(|W_N − z/2| ≥ z/2) ≤ 2 · exp(−z²/(32N)) ≤ 2 · exp(−45/32) ≤ 0.4902. -/
private theorem blockCount_good_azuma_bound (p : Params)
    (hz20 : 20 ≤ p.z)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω)
    (hA₀ : ∀ᵐ ω ∂(vm.μ : Measure Ω), vm.opinionZeroSet 0 ω = halfCutLow p) (N : ℕ)
    (hN : (N : ℝ) < (p.z : ℝ) ^ 2 / 45) :
    ((vm.μ : Measure _) ({ω | ∀ j ≤ N, IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)} ∩
            {ω | blockCount p vm N ω = 0 ∨ blockCount p vm N ω = p.z})).toReal ≤ 0.4902 := by
  -- N = 0: the event is empty since blockCount 0 = z/2 ∉ {0, z}.
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · -- For N=0, blockCount 0 ω = p.z/2 a.e., and z/2 ∉ {0, z} since 4 ≤ z, so the event is null.
    have hz2_ne_zero : p.z / 2 ≠ 0 := by omega
    have hz2_ne_z : p.z / 2 ≠ p.z := by omega
    have hbc0_ae : (vm.μ : Measure _) {ω | blockCount p vm 0 ω ≠ p.z / 2} = 0 := by
      rw [← MeasureTheory.ae_iff]
      filter_upwards [hA₀] with ω hω0
      exact blockCount_initial p vm hω0
    have hnull :
        (vm.μ : Measure _) ({ω : Ω | ∀ j ≤ 0, IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)} ∩
          {ω | blockCount p vm 0 ω = 0 ∨ blockCount p vm 0 ω = p.z}) = 0 := by
      apply measure_mono_null _ hbc0_ae
      rintro ω ⟨_, hbc⟩
      simp only [Set.mem_setOf_eq]
      rcases hbc with h | h <;> omega
    rw [hnull, ENNReal.toReal_zero]; norm_num
  · -- N ≥ 1: apply Azuma + numerical bound.
    -- Use the W̃-based martingale witness (a.e. inclusion of the deviation event).
    obtain ⟨ℱ, W, hmart, hbd, hW0, hsub⟩ :=
      blockCount_martingale_bd_boundaryDelta p vm hA₀ N
    -- Threshold T = (p.z / 2 : ℕ : ℝ).
    set Tthr : ℝ := ((p.z / 2 : ℕ) : ℝ) with hTthr_def
    have hTthr_nn : 0 ≤ Tthr := Nat.cast_nonneg _
    -- One-sided Azuma on W with c_i = 2.
    have h_azuma_pos :
        ((vm.μ : Measure _) {ω | W N ω - W 0 ω ≥ Tthr}).toReal ≤
          Real.exp (- Tthr ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 N, (2 : ℝ) ^ 2)) :=
      azuma_inequality (Y := W) (μ := (vm.μ : Measure Ω)) (ℱ := ℱ) hmart
        (c := fun _ => 2) (n := N) (T := Tthr)
        (fun i hi1 hiN => hbd i hi1 hiN) hTthr_nn
    -- Apply Azuma to (-W): a martingale with the same bounded differences.
    have hmart_neg : MeasureTheory.Martingale (-W) ℱ vm.μ := hmart.neg
    have hbd_neg : ∀ i, 1 ≤ i → i ≤ N →
        ∀ᵐ ω ∂(vm.μ : Measure _), |(-W) i ω - (-W) (i - 1) ω| ≤ 2 := by
      intro i hi1 hiN
      filter_upwards [hbd i hi1 hiN] with ω hω
      have heq : (-W) i ω - (-W) (i - 1) ω = -(W i ω - W (i - 1) ω) := by
        simp [Pi.neg_apply]; ring
      rw [heq, abs_neg]; exact hω
    have h_azuma_neg :
        ((vm.μ : Measure _) {ω | (-W) N ω - (-W) 0 ω ≥ Tthr}).toReal ≤
          Real.exp (- Tthr ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 N, (2 : ℝ) ^ 2)) :=
      azuma_inequality (Y := -W) (μ := (vm.μ : Measure Ω)) (ℱ := ℱ) hmart_neg
        (c := fun _ => 2) (n := N) (T := Tthr)
        (fun i hi1 hiN => hbd_neg i hi1 hiN) hTthr_nn
    -- Two-sided event: {|W N - W 0| ≥ Tthr} ⊆ {W N - W 0 ≥ Tthr} ∪ {-(W N - W 0) ≥ Tthr}.
    have h_two_sub :
        {ω : Ω | |W N ω - W 0 ω| ≥ Tthr} ⊆
          {ω | W N ω - W 0 ω ≥ Tthr} ∪ {ω | (-W) N ω - (-W) 0 ω ≥ Tthr} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
      rcases le_or_gt 0 (W N ω - W 0 ω) with hge | hlt
      · left; rw [abs_of_nonneg hge] at hω; exact hω
      · right; rw [abs_of_neg hlt] at hω
        have hrew : -W N ω - -W 0 ω = -(W N ω - W 0 ω) := by ring
        rw [hrew]; exact hω
    -- Combine: μ{|W_N - W_0| ≥ Tthr} ≤ 2 · exp(...).
    have h_two_bound :
        ((vm.μ : Measure _) {ω | |W N ω - W 0 ω| ≥ Tthr}).toReal ≤
          2 * Real.exp (- Tthr ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 N, (2 : ℝ) ^ 2)) := by
      calc ((vm.μ : Measure _) {ω | |W N ω - W 0 ω| ≥ Tthr}).toReal
          ≤ ((vm.μ : Measure _) ({ω | W N ω - W 0 ω ≥ Tthr} ∪
                    {ω | (-W) N ω - (-W) 0 ω ≥ Tthr})).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h_two_sub)
        _ ≤ (((vm.μ : Measure _) {ω | W N ω - W 0 ω ≥ Tthr}) +
              ((vm.μ : Measure _) {ω | (-W) N ω - (-W) 0 ω ≥ Tthr})).toReal :=
            ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
              (measure_union_le _ _)
        _ = ((vm.μ : Measure _) {ω | W N ω - W 0 ω ≥ Tthr}).toReal +
              ((vm.μ : Measure _) {ω | (-W) N ω - (-W) 0 ω ≥ Tthr}).toReal :=
            ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
        _ ≤ Real.exp (- Tthr ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 N, (2 : ℝ) ^ 2)) +
              Real.exp (- Tthr ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 N, (2 : ℝ) ^ 2)) :=
            add_le_add h_azuma_pos h_azuma_neg
        _ = 2 * Real.exp (- Tthr ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 N, (2 : ℝ) ^ 2)) := by ring
    -- Goal: μ(goodArc ∩ blockCount-bdy) ≤ 0.4902. The witness `hsub` is now a
    -- *measure-zero* set-difference (a.e. inclusion); convert via `ae_le_set` +
    -- `measure_mono_ae`.
    have h_ae_le :
        (({ω : Ω | ∀ j ≤ N, IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)} ∩
          {ω : Ω | blockCount p vm N ω = 0 ∨ blockCount p vm N ω = p.z}) :
            Set Ω) ≤ᵐ[(vm.μ : Measure _)]
        ({ω : Ω | |W N ω - W 0 ω| ≥ Tthr} : Set Ω) := by
      rw [MeasureTheory.ae_le_set]
      exact hsub
    have h_meas_le :
        (vm.μ : Measure _) (({ω : Ω | ∀ j ≤ N, IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)} ∩
              {ω : Ω | blockCount p vm N ω = 0 ∨ blockCount p vm N ω = p.z}) :
                Set Ω) ≤
            (vm.μ : Measure _) ({ω : Ω | |W N ω - W 0 ω| ≥ Tthr} : Set Ω) :=
      MeasureTheory.measure_mono_ae h_ae_le
    calc ((vm.μ : Measure _) ({ω | ∀ j ≤ N, IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)} ∩
                  {ω | blockCount p vm N ω = 0 ∨ blockCount p vm N ω = p.z})).toReal
        ≤ ((vm.μ : Measure _) {ω | |W N ω - W 0 ω| ≥ Tthr}).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) h_meas_le
      _ ≤ 2 * Real.exp (- Tthr ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 N, (2 : ℝ) ^ 2)) := h_two_bound
      _ ≤ 0.4902 := by
            have hexp_eq : - Tthr ^ 2 = -((p.z / 2 : ℕ) : ℝ) ^ 2 := by
              rw [hTthr_def]
            rw [hexp_eq]
            exact azuma_exp_bound p N hN1 hN

/-- Helper (b') — combined Azuma + τ-stopping absorption bound (deferred).

`P(∃ i ≤ N, blockCount i ∈ {0,z}) ≤ 1 − 0.5075` for any `N < z²/45`.

**Proof sketch (deferred):**
- **Contiguous-block invariant**: `A_0 = halfCutLow` is a contiguous arc of `z/2` whole
  blocks. Define `τ` as the first interval `j` where `A_{jT}` is NOT a contiguous arc of
  whole blocks. On `{τ > j}`, at most 2 active K_{2k} cliques in `I_{j+1}` are mixed
  (one seam clique at each arc boundary); all others are homogeneous and trivially absorbed.
- **τ bound**: By `perInterval_absorption_prob` (each mixed clique fails with prob ≤ 2^{-α})
  and union bound over ≤ 2 mixed cliques per interval:
  `P(τ ≤ N) ≤ 2N · 2^{-α} ≤ 2(z²/45)/z³ = 2/(45z) ≤ 1/450`
  (using `(1/2)^α ≤ 1/z³` from `exists_alpha_witness`).
- **Martingale W**: On `{τ > j}`, the stopped block-count `W_j = blockCount j` changes
  by at most ±2 per step (at most 2 seam cliques absorb per interval, each contributing
  ±1). Each seam clique goes ±1 with equal probability by `K_{2k}` symmetry, so W is an
  `(ℱ_{j·T})`-martingale with `W 0 = z/2` and `|ΔW| ≤ 2`.
- **Azuma** (two-sided, c_i = 2, n = N, threshold z/2):
  `P(W_N ∈ {0,z}) ≤ 2 · exp(−(z/2)²/(2·4N)) = 2·exp(−z²/(32N)) ≤ 2·exp(−45/32) ≤ 0.4902`.
- **Combine**: `1/450 + 0.4902 ≤ 0.4925 = 1 − 0.5075`. ✓ -/
theorem blockCount_absorbed_ub (Γ : ℕ) (p : Params)
    (hz20 : 20 ≤ p.z)
    (hTbound : (10 : ℝ) * Γ * p.k * Real.log p.z ≤ (p.T : ℝ))
    (hstep : ∀ (t : ℕ) (T : Finset (CliqueVertex p.k)),
        (1 / 2 : ENNReal) ≤
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T Finset.univ +
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T ∅)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω)
    (hA₀ : ∀ᵐ ω ∂(vm.μ : Measure Ω), vm.opinionZeroSet 0 ω = halfCutLow p) (N : ℕ)
    (hN : (N : ℝ) < (p.z : ℝ) ^ 2 / 45) :
    ((vm.μ : Measure _) {ω | ∃ i ≤ N, blockCount p vm i ω = 0 ∨ blockCount p vm i ω = p.z}).toReal ≤
      1 - 0.5075 := by
  obtain ⟨α, hα, hαz2, hαT⟩ := exists_alpha_witness Γ p hz20 hTbound
  -- Events: goodArc = arc invariant holds for all j ≤ N; arcFails = complement.
  set goodArc : Set Ω := {ω | ∀ j ≤ N, IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)}
  set arcFails : Set Ω := {ω | ∃ j ≤ N, ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)}
  -- GoodE: goodArc ∩ terminal blockCount hits {0,z}.
  set GoodE : Set Ω := goodArc ∩ {ω | blockCount p vm N ω = 0 ∨ blockCount p vm N ω = p.z}
  -- bad event ⊆ᵐ arcFails ∪ GoodE.  On goodArc, {0,z} is absorbing: if bc_i ∈ {0,z}
  -- for some i ≤ N then the process absorbed by i·T, so by a.e. permanence the
  -- minority set is empty at N·T, giving bc_N ∈ {0,z}.
  have hfix := lowerBoundGraph_fixedDegrees p
  have h_decomp : {ω | ∃ i ≤ N, blockCount p vm i ω = 0 ∨ blockCount p vm i ω = p.z}
      ≤ᵐ[(vm.μ : Measure Ω)] (arcFails ∪ GoodE : Set Ω) := by
    filter_upwards
      [TemporalGraph.VoterModelAbstract.ae_minoritySet_empty_of_absorptionTime_le
        (G := (lowerBoundGraph p).withFixed hfix) vm]
      with ω hperm hω
    -- Membership is in applied form; read off the predicate.
    replace hω : ∃ i ≤ N, blockCount p vm i ω = 0 ∨ blockCount p vm i ω = p.z := hω
    by_cases h : ∀ j ≤ N, IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)
    · have hg : ω ∈ goodArc := h
      refine Set.mem_union_right _ (Set.mem_inter hg ?_)
      show blockCount p vm N ω = 0 ∨ blockCount p vm N ω = p.z
      obtain ⟨i, hi, hbc⟩ := hω
      -- bc_i ∈ {0,z} → A(i*T) = ∅ or univ (using arc invariant for bc_i=0).
      have hAi : vm.opinionZeroSet (i * p.T) ω = ∅ ∨ vm.opinionZeroSet (i * p.T) ω = Finset.univ := by
        rcases hbc with hbc0 | hbcz
        · exact Or.inl ((blockCount_arc_zero_iff p (vm.opinionZeroSet (i * p.T) ω) (h i hi)).mp hbc0)
        · exact Or.inr ((blockCount_z_iff p (vm.opinionZeroSet (i * p.T) ω)).mp hbcz)
      -- A = ∅ or univ → minoritySet = ∅ → absorptionTime ω ≤ i*T.
      have hmin_i : VoterModel.minoritySet (lowerBoundGraph p) (i * p.T) (vm.opinionZeroSet (i * p.T) ω) = ∅ :=
        (minoritySet_lowerBoundGraph_eq_empty_iff p (i * p.T) (vm.opinionZeroSet (i * p.T) ω)).mpr hAi
      have habs_le_i : vm.absorptionTime ω ≤ ((i * p.T : ℕ) : ℕ∞) :=
        (TemporalGraph.VoterModelAbstract.absorptionTime_le_coe_iff_exists
          vm ω (i * p.T)).mpr ⟨i * p.T, le_refl _, hmin_i⟩
      -- absorptionTime ω ≤ N*T by transitivity, then a.e. permanence gives minority(N*T) = ∅.
      have hmin_N : VoterModel.minoritySet (lowerBoundGraph p) (N * p.T) (vm.opinionZeroSet (N * p.T) ω) = ∅ :=
        hperm (N * p.T)
          (le_trans habs_le_i (by exact_mod_cast Nat.mul_le_mul_right p.T hi))
      -- minority(N*T) = ∅ → A(N*T) = ∅ or univ → bc_N ∈ {0, z}.
      rcases (minoritySet_lowerBoundGraph_eq_empty_iff p (N * p.T) (vm.opinionZeroSet (N * p.T) ω)).mp hmin_N
          with hAN | hAN
      · left
        show (Finset.univ.filter fun i : Fin p.z => block p i ⊆ vm.opinionZeroSet (N * p.T) ω).card = 0
        rw [hAN, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i' _ hsub
        exact absurd (Finset.subset_empty.mp hsub)
          (Finset.nonempty_iff_ne_empty.mp ⟨(i', ⟨0, p.hk_pos⟩), (mem_block p i' _).mpr rfl⟩)
      · right; exact (blockCount_z_iff p (vm.opinionZeroSet (N * p.T) ω)).mpr hAN
    · refine Set.mem_union_left _ ?_
      show ∃ j ≤ N, ¬IsContiguousArc p (vm.opinionZeroSet (j * p.T) ω)
      push Not at h; exact h
  have h_tau : ((vm.μ : Measure _) arcFails).toReal ≤ 1 / 450 :=
    arc_fail_event_le Γ p hz20 α hα hαz2 hαT hstep vm hA₀ N hN
  have h_azuma : ((vm.μ : Measure _) GoodE).toReal ≤ 0.4902 :=
    blockCount_good_azuma_bound p hz20 vm hA₀ N hN
  -- Combine: μ(E) ≤ μ(arcFails) + μ(GoodE) ≤ 1/450 + 0.4902 ≤ 0.4925 = 1 - 0.5075.
  calc ((vm.μ : Measure _) {ω | ∃ i ≤ N, blockCount p vm i ω = 0 ∨ blockCount p vm i ω = p.z}).toReal
      ≤ ((vm.μ : Measure _) (arcFails ∪ GoodE)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h_decomp)
    _ ≤ (((vm.μ : Measure _) arcFails) + ((vm.μ : Measure _) GoodE)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
            (measure_union_le _ _)
    _ = ((vm.μ : Measure _) arcFails).toReal + ((vm.μ : Measure _) GoodE).toReal :=
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    _ ≤ 1 / 450 + 0.4902 := add_le_add h_tau h_azuma
    _ ≤ 1 - 0.5075 := by norm_num

end TemporalGraph.VoterProcess.LowerBound

end

/-! ### LowerBound.Absorption.Core -/

section

/-! ## Main results

`blockCount_voter_coupling`, `lower_bound_core`,
`lower_bound_absorption_sharp`, and the final
`lower_bound_3regular_voter_absorption`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators


namespace TemporalGraph.VoterProcess.LowerBound

/-- Core probabilistic bound for `lem:lower-bound-absorption`, with the sharp
horizon `T·z²/51` (the paper's statement uses the weaker `T·z²/128`; see
`lower_bound_absorption`).

Given `Γ` from `berenbrink_step_bound_pmf`, `z ≥ 20`, `T ≥ 10·Γ·k·log z`,
and initial state `halfCutLow`, the voter model on `lowerBoundGraph p` does not
absorb within `T·z²/51` steps with probability at least `0.5075`.

**Proof outline (Azuma + τ-stopping):**
1. Let `τ` be the first interval where some mixed K_{2k} clique fails to absorb.
   `P(τ ≤ N) ≤ 2N·2^{-α} ≤ 1/450` (by `perInterval_absorption_prob` + union bound,
   using ≤ 2 mixed cliques per interval and `(1/2)^α ≤ 1/z³`).
2. On `{τ > N}`, `blockCount_stopped` is a martingale with `|ΔW| ≤ 2` and `W 0 = z/2`.
3. By `azuma_inequality` (c_i = 2): `P(|W_N − z/2| ≥ z/2) ≤ 2·exp(−z²/(32N)) ≤ 2·exp(−45/32)`.
4. Combine (via `blockCount_absorbed_ub`): `P(bad) ≤ 0.4925`.
5. `P(T_abs ≥ T·z²/51) ≥ 0.5075 > 1/2`. -/
theorem blockCount_voter_coupling (Γ : ℕ) (p : Params)
    (hz : 4 ≤ p.z) (hz20 : 20 ≤ p.z)
    (hTbound : (10 : ℝ) * Γ * p.k * Real.log p.z ≤ (p.T : ℝ))
    (hstep : ∀ (t : ℕ) (T : Finset (CliqueVertex p.k)),
        (1 / 2 : ENNReal) ≤
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T Finset.univ +
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T ∅)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω)
    (hA₀ : ∀ᵐ ω ∂(vm.μ : Measure Ω), vm.opinionZeroSet 0 ω = halfCutLow p) :
    ((vm.μ : Measure _) {ω | (⌈(p.T : ℝ) * (p.z : ℝ) ^ 2 / 51⌉₊ : ℕ∞) ≤
        vm.absorptionTime ω}).toReal ≥ 0.5075 := by
  -- Abbreviate the survival budget `X = T·z²/51`; the good event is `{⌈X⌉₊ ≤ τ}`,
  -- the bad event its complement `{τ < ⌈X⌉₊}` (here `τ = vm.absorptionTime`).
  set X : ℝ := (p.T : ℝ) * (p.z : ℝ) ^ 2 / 51 with hX_def
  -- Phase 1: choose N = ⌈z²/51⌉ as the slow horizon.
  set N : ℕ := Nat.ceil ((p.z : ℝ) ^ 2 / 51) with hN_def
  have hN_ge : (p.z : ℝ) ^ 2 / 51 ≤ (N : ℝ) := Nat.le_ceil _
  have hpT_nn : (0 : ℝ) ≤ (p.T : ℝ) := by exact_mod_cast Nat.zero_le _
  -- `⌈z²/51⌉ < z²/51 + 1 ≤ z²/45` needs `z² ≥ 45·51/6 = 382.5`; `z ≥ 20` gives `z² ≥ 400`.
  have hN_lt : (N : ℝ) < (p.z : ℝ) ^ 2 / 45 := by
    have hnn : (0 : ℝ) ≤ (p.z : ℝ) ^ 2 / 51 := by positivity
    have hN_bound : (N : ℝ) < (p.z : ℝ) ^ 2 / 51 + 1 := Nat.ceil_lt_add_one hnn
    have hz20R : (20 : ℝ) ≤ (p.z : ℝ) := by exact_mod_cast hz20
    linarith [hz20R, sq_nonneg ((p.z : ℝ) - 20)]
  -- Phase 2: measurability of the bad event `{τ < ⌈X⌉₊}` (ℕ∞ is discrete-measurable).
  have hmeas_bad : MeasurableSet {ω : Ω | vm.absorptionTime ω < (⌈X⌉₊ : ℕ∞)} :=
    (MeasurableSet.of_discrete (s := {x : ℕ∞ | x < (⌈X⌉₊ : ℕ∞)})).preimage
      vm.absorptionTime_measurable
  -- Phase 3: chain of inclusions and probability bound.
  -- Step A: {τ < ⌈X⌉₊} ⊆ {τ < ⌈T·N⌉₊} since X ≤ T·N.
  have hXle : X ≤ (p.T : ℝ) * (N : ℝ) := by
    rw [hX_def]
    have hmul := mul_le_mul_of_nonneg_left hN_ge hpT_nn
    linarith
  have hceil_le : (⌈X⌉₊ : ℕ∞) ≤ (⌈(p.T : ℝ) * (N : ℝ)⌉₊ : ℕ∞) := by
    exact_mod_cast Nat.ceil_mono hXle
  have hsubA : {ω : Ω | vm.absorptionTime ω < (⌈X⌉₊ : ℕ∞)}
      ⊆ {ω : Ω | vm.absorptionTime ω < (⌈(p.T : ℝ) * (N : ℝ)⌉₊ : ℕ∞)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    exact lt_of_lt_of_le hω hceil_le
  -- Step B: {τ < ⌈T·N⌉₊} ⊆ᵐ {∃ i ≤ N, blockCount hits boundary} (a.e. permanence).
  have hsubB := absorptionTime_lt_implies_blockCount_boundary p vm N
  -- Step C: Azuma + τ-bound (deferred to `blockCount_absorbed_ub`).
  have hC := blockCount_absorbed_ub Γ p hz20 hTbound hstep vm hA₀ N hN_lt
  -- Step D: combine to get μ{bad} ≤ 1 − 0.5075.
  have h_voter_bad_le :
      ((vm.μ : Measure _) {ω : Ω | vm.absorptionTime ω < (⌈X⌉₊ : ℕ∞)}).toReal ≤ 1 - 0.5075 :=
    calc ((vm.μ : Measure _) {ω : Ω | vm.absorptionTime ω < (⌈X⌉₊ : ℕ∞)}).toReal
        ≤ ((vm.μ : Measure _) {ω | ∃ i ≤ N,
                      blockCount p vm i ω = 0 ∨ blockCount p vm i ω = p.z}).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _)
            (le_trans (measure_mono hsubA) (measure_mono_ae hsubB))
      _ ≤ 1 - 0.5075 := hC
  -- Final: good event = complement; P(good) = 1 − P(bad) ≥ 0.5075.
  have h_good_compl :
      {ω : Ω | (⌈X⌉₊ : ℕ∞) ≤ vm.absorptionTime ω}
        = {ω : Ω | vm.absorptionTime ω < (⌈X⌉₊ : ℕ∞)}ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_lt]
  rw [h_good_compl]
  rw [MeasureTheory.prob_compl_eq_one_sub hmeas_bad]
  rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  rw [ENNReal.toReal_one]
  linarith

/-- Core lower bound: follows from `blockCount_voter_coupling` and arithmetic. -/
private theorem lower_bound_core (Γ : ℕ) (p : Params)
    (hz20 : 20 ≤ p.z)
    (hTbound : (10 : ℝ) * Γ * p.k * Real.log p.z ≤ (p.T : ℝ))
    (hstep : ∀ (t : ℕ) (T : Finset (CliqueVertex p.k)),
        (1 / 2 : ENNReal) ≤
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T Finset.univ +
          VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T ∅)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω)
    (hA₀ : ∀ᵐ ω ∂(vm.μ : Measure Ω), vm.opinionZeroSet 0 ω = halfCutLow p) :
    ((vm.μ : Measure _) {ω | (⌈(p.T : ℝ) * (p.z : ℝ) ^ 2 / 51⌉₊ : ℕ∞) ≤
        vm.absorptionTime ω}).toReal ≥ 1 / 2 := by
  have h := blockCount_voter_coupling Γ p (by omega) hz20 hTbound hstep vm hA₀
  linarith [show (1 : ℝ) / 2 ≤ (0.5075 : ℝ) from by norm_num]

/-- \label{lem:lower-bound-absorption}

Sharp form of `lem:lower-bound-absorption`, with survival horizon `T·z²/51`
instead of the paper's `T·z²/128` (the paper statement is recovered verbatim in
`lower_bound_absorption` below). Downstream theorems consume this sharper form.

Let `T, k, z ≥ 1` with `z` even and `z ≥ 20`, and suppose
`T ≥ 10 * Γ * k * log z`. Then there exists `s₀ ⊆ V(𝒢^{T,k,z})` such that
with probability at least `1/2`, the standard voter model on `𝒢^{T,k,z}` with
initial state `s₀` does not absorb within time `T * z² / 51` steps.
-/
theorem lower_bound_absorption_sharp :
    ∃ Γ : ℕ, 1 ≤ Γ ∧
    ∀ (p : Params),
    -- z ≥ 20
    20 ≤ p.z →
    -- T ≥ 10 * Γ * k * log z
    (10 : ℝ) * Γ * p.k * Real.log p.z ≤ (p.T : ℝ) →
    -- Conclusion: ∃ s₀, P(T_abs ≥ T·z²/51) ≥ 1/2
    ∃ s₀ : Finset (VertexSet p),
    ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      (vm : TemporalGraph.VoterModelAbstract (lowerBoundGraph p) 2 Ω),
    (∀ᵐ ω ∂(vm.μ : Measure Ω), vm.opinionZeroSet 0 ω = s₀) →
    (((vm.μ : Measure _) {ω | (⌈(p.T : ℝ) * (p.z : ℝ) ^ 2 / 51⌉₊ : ℕ∞) ≤
        vm.absorptionTime ω}).toReal ≥ 1 / 2) := by
  -- Extract Γ and per-round step bound from Berenbrink's PMF theorem.
  obtain ⟨Γ, hΓ_ge1, hstep_all⟩ := berenbrink_step_bound_pmf
  refine ⟨Γ, hΓ_ge1, ?_⟩
  intro p hz20 hTbound
  -- Initial state: first z/2 blocks all hold opinion 0.
  refine ⟨halfCutLow p, ?_⟩
  intro Ω _ _ vm hA₀
  -- Instantiate hstep for the specific k = p.k.
  have hstep : ∀ (t : ℕ) (T : Finset (CliqueVertex p.k)),
      (1 / 2 : ENNReal) ≤
        VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T Finset.univ +
        VoterModel.opinionProcess₂ (staticCliqueGraph p.k) t (Γ * p.k) T ∅ :=
    fun t T => hstep_all p.k p.hk_pos t T
  exact lower_bound_core Γ p hz20 hTbound hstep vm hA₀

/-! ### §1 introduction-level corollaries and §4 main theorem

The following three theorems are the paper's introduction-level statements
(§1) and the main §4 lower-bound theorem. They follow from
`lower_bound_absorption_sharp` via the construction `lowerBoundGraph` with
suitable parameter choices.
-/

/-! ### Helpers for T10 (`lower_bound_3regular_voter_absorption`) -/

end TemporalGraph.VoterProcess.LowerBound

end

/-! ### The product-vertex clique ring -/

section

open MeasureTheory ProbabilityTheory Preorder Finset
open scoped Classical ENNReal
open TemporalGraph.VoterProcess.LowerBound



namespace TemporalVoter

private theorem initial_path {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ} (σ : V → Fin k) :
    ∀ᵐ ω ∂ voterLaw T k σ, ω 0 = σ := by
  let P := voterLaw T k σ
  let u : ↥(Finset.Iic (0 : ℕ)) → V → Fin k := fun _ => σ
  have hmap : P.map (frestrictLe 0) = Measure.dirac u := by
    change (Kernel.traj (X := fun _ => V → Fin k) (stepKernel T k) 0 u).map (frestrictLe 0) = _
    rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
  have he : ∀ᵐ ω ∂ P, frestrictLe 0 ω = u := by
    apply (ae_map_iff (measurable_frestrictLe 0).aemeasurable (MeasurableSet.singleton _)).1
    rw [hmap, ae_dirac_eq]
    rfl
  exact he.mono fun ω hω => congrFun hω (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : ↥(Finset.Iic (0 : ℕ)))

def ringGraph (p : Params) : TemporalVoter.TemporalGraph (VertexSet p) where
  G := (lowerBoundGraph p).snapshot
  d _ := 2 * p.k - 1
  degree_eq := lowerBoundGraph_degree p
  one_le_d _ := by have := p.hk_pos; omega

private theorem ring_vol (p : Params) (S : Finset (VertexSet p)) :
    (ringGraph p).vol S = (S.card : ℝ) * (↑(2 * p.k - 1 : ℕ) : ℝ) := by
  simp [ringGraph, TemporalVoter.TemporalGraph.vol]

private theorem ring_m (p : Params) :
    (ringGraph p).m = (Fintype.card (VertexSet p) : ℝ) * (↑(2 * p.k - 1 : ℕ) : ℝ) / 2 := by
  simp [ringGraph, TemporalVoter.TemporalGraph.m]

private theorem ring_conductance (p : Params) :
    Supplement.windowAvgCond (ringGraph p) (3 * p.T) (1 / (12 * (p.z : ℝ))) := by
  intro a S hvol hm
  let d : ℝ := (2 * p.k - 1 : ℕ)
  have hd : 0 < d := by
    have := p.hk_pos
    change (0 : ℝ) < (↑(2 * p.k - 1 : ℕ) : ℝ)
    exact_mod_cast (show 0 < 2 * p.k - 1 by omega)
  rw [ring_vol] at hvol hm
  rw [ring_m] at hm
  change 0 < (S.card : ℝ) * d at hvol
  change (S.card : ℝ) * d ≤ (Fintype.card (VertexSet p) : ℝ) * d / 2 at hm
  have hnonempty : S.Nonempty := Finset.card_pos.mp (by
    by_contra! h
    have hcard : S.card = 0 := by omega
    simp [hcard] at hvol)
  have hsize : 2 * S.card ≤ Fintype.card (VertexSet p) := by
    have hscaled : (2 * (S.card : ℝ)) * d ≤ (Fintype.card (VertexSet p) : ℝ) * d := by
      linarith only [hm]
    exact_mod_cast (le_of_mul_le_mul_right hscaled hd)
  have hsum := clique_lower_bound_conductance_general p p.hk_pos a S hnonempty hsize
  have hI : Finset.Icc a (a + 3 * p.T - 1) = Finset.Ico a (a + 3 * p.T) := by
    have := p.hT_pos
    ext t
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hcond (t : ℕ) : ((lowerBoundGraph p).snapshot t).setConductance S = condAt (ringGraph p) t S := by
    unfold SimpleGraph.setConductance condAt
    rw [← toFixedDegree_volume (ringGraph p) t S, ← toFixedDegree_cut (ringGraph p) t S]
    rfl
  simp_rw [hI, hcond] at hsum
  have htR : 0 < (p.T : ℝ) := by exact_mod_cast p.hT_pos
  have hzR : 0 < (p.z : ℝ) := by exact_mod_cast p.hz_pos
  have he : 1 / (12 * (p.z : ℝ)) = (1 / (↑(3 * p.T : ℕ) : ℝ)) * ((p.T : ℝ) / (4 * p.z)) := by
    push_cast
    field_simp
    <;> ring
  exact he.le.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

theorem ring_platform_product : ∃ Γ : ℕ, 0 < Γ ∧ ∀ p : Params,
    p.T = 4 * p.z → 20 ≤ p.z → (10 : ℝ) * Γ * p.k * Real.log (p.z : ℝ) ≤ p.T →
    Supplement.windowAvgCond (ringGraph p) (3 * p.T) (1 / (12 * (p.z : ℝ))) ∧
    ∃ x : VertexSet p → Fin 2, (1 / 2 : ℝ≥0∞) ≤ voterLaw (ringGraph p) 2 x
      {ω | ∀ t : ℕ, (t : ℝ) ≤ (p.z : ℝ) ^ 3 / 13 → ¬ IsConsensus (ω t)} := by
  obtain ⟨Γ, hΓ, hAbs⟩ := lower_bound_absorption_sharp
  refine ⟨Γ, hΓ, ?_⟩
  intro p hT hz hbound
  refine ⟨ring_conductance p, ?_⟩
  obtain ⟨S, hS⟩ := hAbs p hz hbound
  let x : VertexSet p → Fin 2 := fun v => if v ∈ S then 0 else 1
  let vm := _root_.VoterModel.ofDeterministicAbstract (lowerBoundGraph p) x
  let μ : Measure (ℕ → VertexSet p → Fin 2) := vm.μ
  have hμ : μ = voterLaw (ringGraph p) 2 x := by
    exact toFixedDegree_voterLaw (ringGraph p) x
  have hInit : ∀ᵐ ω ∂ μ, vm.opinionZeroSet 0 ω = S := by
    rw [hμ]
    filter_upwards [initial_path (ringGraph p) x] with ω hw
    change (Finset.univ.filter fun v => ω 0 v = 0) = S
    rw [hw]
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
    by_cases hv : v ∈ S <;> simp [hv, show (1 : Fin 2) ≠ 0 by decide]
  have hlow :
      (1 / 2 : ℝ≥0∞) ≤ μ {ω | (⌈(p.T : ℝ) * (p.z : ℝ) ^ 2 / 51⌉₊ : ℕ∞) ≤ vm.absorptionTime ω} := by
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num)) (measure_ne_top _ _)).1
    simpa [ENNReal.toReal_div] using hS vm hInit
  have hpos : 0 < (p.z : ℝ) := by exact_mod_cast p.hz_pos
  have hhorizon : (p.z : ℝ) ^ 3 / 13 < (p.T : ℝ) * (p.z : ℝ) ^ 2 / 51 := by
    rw [hT]
    push_cast
    nlinarith only [show 0 < (p.z : ℝ) ^ 3 by positivity]
  refine ⟨x, ?_⟩
  rw [← hμ]
  refine hlow.trans (measure_mono fun ω hω t ht => ?_)
  have hlt : (t : ℕ∞) < (⌈(p.T : ℝ) * (p.z : ℝ) ^ 2 / 51⌉₊ : ℕ∞) := by
    exact_mod_cast Nat.lt_ceil.mpr (ht.trans_lt hhorizon)
  have hh := hlt.trans_le hω
  rw [absorptionTime_eq_consensusTime vm
    (fixedDegrees_neighbor_nonempty (lowerBoundGraph_fixedDegrees p)) ω] at hh
  exact vm.not_isConsensus_of_lt_consensusTime ω t hh

end TemporalVoter

end

/-! ### Relabeling a temporal graph and its trajectories -/

section

namespace PortableRingRelabel

open MeasureTheory ProbabilityTheory TemporalVoter Preorder Finset
open scoped Classical ENNReal



private theorem voterLaw_probability {V : Type} [Fintype V] (T : TemporalGraph V) (k : ℕ)
    (state : V → Fin k) : IsProbabilityMeasure (voterLaw T k state) := by
  unfold voterLaw
  infer_instance

private theorem voterLaw_condExp_step {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (state : V → Fin k) (t : ℕ) (f : (V → Fin k) → ℝ) :
    (voterLaw T k state)[fun ω => f (ω (t + 1)) | Filtration.piLE (X := fun _ : ℕ => V → Fin k) t]
      =ᵐ[voterLaw T k state] fun ω => ∫ y, f y ∂ stepLaw T t (ω t) := by
  have := voterLaw_probability T k state
  have hf : Measurable f := measurable_of_finite _
  have heval : Measurable (fun ω : ℕ → V → Fin k => ω (t + 1)) := measurable_pi_apply _
  have hf_int : Integrable (fun ω => f (ω (t + 1))) (voterLaw T k state) :=
    (Integrable.of_finite (μ := (voterLaw T k state).map _) (f := f)).comp_measurable heval
  have hce := @Kernel.condExp_traj (fun _ => V → Fin k) (fun _ => inferInstance)
    (stepKernel T k) (fun _ => inferInstance) ℝ inferInstance inferInstance inferInstance
    0 t (Nat.zero_le t) (fun _ => state) (fun ω => f (ω (t + 1))) hf_int
  change (voterLaw T k state)[fun ω => f (ω (t + 1)) |
    Filtration.piLE (X := fun _ : ℕ => V → Fin k) t] =ᵐ[voterLaw T k state] _ at hce
  refine hce.trans (ae_of_all _ fun ω => ?_)
  let ρ := Kernel.traj (stepKernel T k) t (frestrictLe t ω)
  have hmap : ρ.map (fun ω => ω (t + 1)) = stepLaw T t (ω t) := by
    change (Kernel.traj (stepKernel T k) t (frestrictLe t ω)).map (fun ω => ω (t + 1)) = _
    rw [← Kernel.map_apply _ heval _ , Kernel.map_traj_succ_self]
    rfl
  have hi := integral_map (μ := ρ) heval.aemeasurable hf.aestronglyMeasurable
  rw [hmap] at hi
  exact hi.symm

private theorem integral_unconditioned_step {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (σ : V → Fin k) (t : ℕ) (g : (V → Fin k) → ℝ) :
    (∫ ω, g (ω (t + 1)) ∂ voterLaw T k σ) =
      ∫ ω, (∫ y, g y ∂ stepLaw T t (ω t)) ∂ voterLaw T k σ := by
  let F := Filtration.piLE (X := fun _ : ℕ => V → Fin k)
  have := voterLaw_probability T k σ
  rw [← integral_condExp (F.le t)]
  exact integral_congr_ae (voterLaw_condExp_step T σ t g)

private theorem initial_path {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ} (σ : V → Fin k) :
    ∀ᵐ ω ∂ voterLaw T k σ, ω 0 = σ := by
  let P := voterLaw T k σ
  let u : ↥(Finset.Iic (0 : ℕ)) → V → Fin k := fun _ => σ
  have hmap : P.map (frestrictLe 0) = Measure.dirac u := by
    change (Kernel.traj (X := fun _ => V → Fin k) (stepKernel T k) 0 u).map (frestrictLe 0) = _
    rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
  have he : ∀ᵐ ω ∂ P, frestrictLe 0 ω = u := by
    apply (ae_map_iff (measurable_frestrictLe 0).aemeasurable (MeasurableSet.singleton _)).1
    rw [hmap, ae_dirac_eq]
    rfl
  exact he.mono fun ω hω => congrFun hω (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : ↥(Finset.Iic (0 : ℕ)))

private def relabelGraph {V W : Type} [Fintype V] [Fintype W] (T : TemporalGraph V) (e : W ≃ V) :
    TemporalGraph W where
  G t := (T.G t).comap e
  d w := T.d (e w)
  degree_eq t w := ((SimpleGraph.Iso.comap e (T.G t)).degree_eq w).symm.trans (T.degree_eq t (e w))
  one_le_d w := T.one_le_d (e w)

private theorem relabel_m {V W : Type} [Fintype V] [Fintype W] (T : TemporalGraph V) (e : W ≃ V) :
    (relabelGraph T e).m = T.m := by
  unfold TemporalGraph.m relabelGraph
  congr 1
  exact e.sum_comp (fun v => (T.d v : ℝ))

private theorem relabel_vol {V W : Type} [Fintype V] [Fintype W] (T : TemporalGraph V)
    (e : W ≃ V) (S : Finset W) :
    (relabelGraph T e).vol S = T.vol (S.map e.toEmbedding) := by
  unfold TemporalGraph.vol relabelGraph
  rw [Finset.sum_map]
  rfl

private theorem relabel_cut {V W : Type} [Fintype V] [Fintype W] (T : TemporalGraph V)
    (e : W ≃ V) (t : ℕ) (S : Finset W) :
    (relabelGraph T e).cut t S = T.cut t (S.map e.toEmbedding) := by
  unfold TemporalGraph.cut SpectralSparsify.Decomp.cutEdges
  congr 1
  apply Finset.card_equiv (Equiv.prodCongr e e)
  intro w
  have hm (x : W) : e x ∈ S.map e.toEmbedding ↔ x ∈ S := by simp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hm]
  rfl

private theorem relabel_windowAvgCond {V W : Type} [Fintype V] [Fintype W] (T : TemporalGraph V)
    (e : W ≃ V) (L : ℕ) (c : ℝ) (h : Supplement.windowAvgCond T L c) :
    Supplement.windowAvgCond (relabelGraph T e) L c := by
  intro a S hvol hm
  rw [relabel_vol] at hvol hm
  rw [relabel_m] at hm
  simpa only [condAt, relabel_cut, relabel_vol] using h a (S.map e.toEmbedding) hvol hm

private theorem uniform_finset_relabel {V W : Type} (e : W ≃ V) (S : Finset W)
    (hS : S.Nonempty) (hmap : (S.map e.toEmbedding).Nonempty) :
    (PMF.uniformOfFinset S hS).map e = PMF.uniformOfFinset (S.map e.toEmbedding) hmap := by
  ext v
  obtain ⟨w, rfl⟩ := e.surjective v
  rw [PMF.map_apply, tsum_eq_single w]
  · simp [PMF.uniformOfFinset_apply]
  · intro j hj
    exact if_neg (fun h => hj (e.injective h).symm)

private theorem relabel_vertexLaw {V W : Type} [Fintype V] [Fintype W] (T : TemporalGraph V)
    (e : W ≃ V) {k : ℕ} (t : ℕ) (x : V → Fin k) (w : W) :
    vertexLaw (relabelGraph T e) t (x ∘ e) w = vertexLaw T t x (e w) := by
  let S := ((relabelGraph T e).G t).neighborFinset w
  let U := (T.G t).neighborFinset (e w)
  have he : S.map e.toEmbedding = U := by
    ext v
    obtain ⟨q, rfl⟩ := e.surjective v
    rw [Finset.mem_map_equiv, e.symm_apply_apply]
    simp only [S, U, SimpleGraph.mem_neighborFinset]
    rfl
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < ((relabelGraph T e).G t).degree w
    rw [(relabelGraph T e).degree_eq]
    exact Nat.zero_lt_of_lt ((relabelGraph T e).one_le_d w)
  have hU : U.Nonempty := he ▸ hS.map (f := e.toEmbedding)
  unfold vertexLaw
  change (PMF.uniformOfFintype Bool).bind (fun c =>
    if c then (if h : S.Nonempty then (PMF.uniformOfFinset S h).map (x ∘ e) else PMF.pure (x (e w)))
    else PMF.pure (x (e w))) = (PMF.uniformOfFintype Bool).bind (fun c =>
    if c then (if h : U.Nonempty then (PMF.uniformOfFinset U h).map x else PMF.pure (x (e w)))
    else PMF.pure (x (e w)))
  simp only [dif_pos hS, dif_pos hU]
  have hmu : (PMF.uniformOfFinset S hS).map e = PMF.uniformOfFinset U hU := by
    simpa only [he] using (uniform_finset_relabel e S hS (hS.map (f := e.toEmbedding)))
  rw [← hmu, PMF.map_comp]

private theorem relabel_stepLaw {V W : Type} [Fintype V] [Fintype W] (T : TemporalGraph V)
    (e : W ≃ V) {k : ℕ} (t : ℕ) (x : V → Fin k) :
    (stepLaw (relabelGraph T e) t (x ∘ e)).map
      (MeasurableEquiv.piCongrLeft (fun _ : V => Fin k) e) = stepLaw T t x := by
  unfold stepLaw
  simp only [relabel_vertexLaw]
  exact Measure.pi_map_piCongrLeft e (fun v => (vertexLaw T t x v).toMeasure)

private theorem relabel_endpoint {V W : Type} [Fintype V] [Fintype W] (T : TemporalGraph V)
    (e : W ≃ V) {k : ℕ} (x : V → Fin k) (t : ℕ) (g : (V → Fin k) → ℝ) :
    (∫ ω, g (ω t ∘ e.symm) ∂ voterLaw (relabelGraph T e) k (x ∘ e)) =
      ∫ ω, g (ω t) ∂ voterLaw T k x := by
  induction t generalizing g with
  | zero =>
      calc
        _ = g x := by
          have h : ∀ᵐ ω ∂ voterLaw (relabelGraph T e) k (x ∘ e), g (ω 0 ∘ e.symm) = g x :=
            (initial_path (relabelGraph T e) (x ∘ e)).mono fun ω hω => by
              simp [hω, Function.comp_def]
          rw [integral_congr_ae h]
          have := voterLaw_probability (relabelGraph T e) k (x ∘ e)
          simp
        _ = _ := by
          have h : ∀ᵐ ω ∂ voterLaw T k x, g x = g (ω 0) :=
            (initial_path T x).mono fun ω hω => by rw [hω]
          rw [← integral_congr_ae h]
          have := voterLaw_probability T k x
          simp
  | succ t ih =>
      rw [integral_unconditioned_step (relabelGraph T e) (x ∘ e) t (fun y => g (y ∘ e.symm)),
        integral_unconditioned_step T x t g]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
        (ih (fun z => ∫ y, g y ∂ stepLaw T t z))
      let f := MeasurableEquiv.piCongrLeft (fun _ : V => Fin k) e
      have hf : Measurable g := measurable_of_countable g
      have he : (ω t ∘ e.symm) ∘ e = ω t := by simp [Function.comp_def]
      have h := relabel_stepLaw T e t (ω t ∘ e.symm)
      rw [he] at h
      rw [← h, integral_map f.measurable.aemeasurable hf.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun y => congrArg g ?_)
      funext v
      obtain ⟨w, rfl⟩ := e.surjective v
      simp only [f, MeasurableEquiv.piCongrLeft_apply_apply, Function.comp_apply,
        e.symm_apply_apply]

private theorem voterLaw_condExp_pair {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (state : V → Fin k) (t : ℕ) (f : (V → Fin k) → (V → Fin k) → ℝ) :
    (voterLaw T k state)[fun ω => f (ω t) (ω (t + 1)) |
      Filtration.piLE (X := fun _ : ℕ => V → Fin k) t]
      =ᵐ[voterLaw T k state] fun ω => ∫ y, f (ω t) y ∂ stepLaw T t (ω t) := by
  have := voterLaw_probability T k state
  let eval (ω : ℕ → V → Fin k) := (ω t, ω (t + 1))
  have heval : Measurable eval := (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  have hi : Integrable f.uncurry ((voterLaw T k state).map eval) := Integrable.of_finite
  have hce := @Kernel.condExp_traj (fun _ => V → Fin k) (fun _ => inferInstance)
    (stepKernel T k) (fun _ => inferInstance) ℝ inferInstance inferInstance inferInstance
    0 t (Nat.zero_le t) (fun _ => state) (f.uncurry ∘ eval) (hi.comp_measurable heval)
  change (voterLaw T k state)[fun ω => f (ω t) (ω (t + 1)) |
    Filtration.piLE (X := fun _ : ℕ => V → Fin k) t] =ᵐ[voterLaw T k state] _ at hce
  refine hce.trans (ae_of_all _ fun ω => ?_)
  let ρ := Kernel.traj (stepKernel T k) t (frestrictLe t ω)
  have hprefixMap : ρ.map (frestrictLe t) = Measure.dirac (frestrictLe t ω) := by
    change (Kernel.traj (stepKernel T k) t (frestrictLe t ω)).map (frestrictLe t) = _
    rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
  have hprefix : ∀ᵐ y ∂ ρ, frestrictLe t y = frestrictLe t ω := by
    apply (ae_map_iff (measurable_frestrictLe t).aemeasurable (MeasurableSet.singleton _)).1
    rw [hprefixMap, ae_dirac_eq]
    rfl
  have hcurr : ∀ᵐ y ∂ ρ, y t = ω t := hprefix.mono fun y hy =>
    congrFun hy (⟨t, Finset.mem_Iic.2 le_rfl⟩ : ↥(Finset.Iic t))
  have hnext : Measurable (fun ω : ℕ → V → Fin k => ω (t + 1)) := measurable_pi_apply _
  have hmap : ρ.map (fun ω => ω (t + 1)) = stepLaw T t (ω t) := by
    change (Kernel.traj (stepKernel T k) t (frestrictLe t ω)).map (fun ω => ω (t + 1)) = _
    rw [← Kernel.map_apply _ hnext _, Kernel.map_traj_succ_self]
    rfl
  have hm : Measurable (f (ω t)) := measurable_of_finite _
  have hmapIntegral := integral_map (μ := ρ) hnext.aemeasurable hm.aestronglyMeasurable
  rw [hmap] at hmapIntegral
  exact (integral_congr_ae (hcurr.mono fun y hy => by
    change f (y t) (y (t + 1)) = f (ω t) (y (t + 1))
    rw [hy])).trans hmapIntegral.symm

private theorem support_vertexLaw {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (t : ℕ) (x : V → Fin k) (v : V) : (vertexLaw T t x v).support ⊆ Set.range x := by
  intro q hq
  unfold vertexLaw at hq
  obtain ⟨b, _, hq⟩ := (PMF.mem_support_bind_iff _ _ q).mp hq
  split_ifs at hq
  · rw [PMF.mem_support_map_iff] at hq
    obtain ⟨w, _, hw⟩ := hq
    exact ⟨w, hw⟩
  · rw [PMF.mem_support_pure_iff] at hq
    exact ⟨v, hq.symm⟩
  · rw [PMF.mem_support_pure_iff] at hq
    exact ⟨v, hq.symm⟩

private theorem stepLaw_no_new_opinions {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (t : ℕ) (x : V → Fin k) : ∀ᵐ y ∂ stepLaw T t x, opinionsPresent y ⊆ opinionsPresent x := by
  have h (v : V) : ∀ᵐ y ∂ stepLaw T t x, y v ∈ Set.range x := by
    have hmp := measurePreserving_eval (μ := fun v => (vertexLaw T t x v).toMeasure) v
    change MeasurePreserving (Function.eval v) (stepLaw T t x) (vertexLaw T t x v).toMeasure at hmp
    refine hmp.quasiMeasurePreserving.ae ?_
    have hp : ∀ᵐ q ∂(vertexLaw T t x v).toMeasure, q ∈ (vertexLaw T t x v).support := by
      rw [← PMF.restrict_toMeasure_support]
      exact ae_restrict_mem (PMF.support_countable _).measurableSet
    exact hp.mono fun _ hq => support_vertexLaw T t x v hq
  filter_upwards [ae_all_iff.2 h] with y hy
  intro q hq
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨w, hw⟩ := hy v
  exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩

private theorem path_opinions_antitone {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (σ : V → Fin k) : ∀ᵐ ω ∂ voterLaw T k σ, Antitone (fun t => opinionsPresent (ω t)) := by
  let P := voterLaw T k σ
  let F := Filtration.piLE (X := fun _ : ℕ => V → Fin k)
  have := voterLaw_probability T k σ
  have hstep (t : ℕ) : ∀ᵐ ω ∂ P, opinionsPresent (ω (t + 1)) ⊆ opinionsPresent (ω t) := by
    let Bad : Set (ℕ → V → Fin k) := {ω | ¬ (opinionsPresent (ω (t + 1)) ⊆ opinionsPresent (ω t))}
    let badWeight (x y : V → Fin k) : ℝ := if opinionsPresent y ⊆ opinionsPresent x then 0 else 1
    let eval (ω : ℕ → V → Fin k) := (ω t, ω (t + 1))
    have hev : Measurable eval := (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
    have hBad : MeasurableSet Bad := hev (MeasurableSet.of_discrete (s := {p : (V → Fin k) × (V → Fin k) |
      ¬ (opinionsPresent p.2 ⊆ opinionsPresent p.1)}))
    have hs (x : V → Fin k) : (∫ y, badWeight x y ∂ stepLaw T t x) = 0 := by
      have he : badWeight x =ᵐ[stepLaw T t x] fun _ => 0 :=
        (stepLaw_no_new_opinions T t x).mono fun _ hb => if_pos hb
      rw [integral_congr_ae he, integral_zero]
    have hzero : (∫ ω, badWeight (ω t) (ω (t + 1)) ∂ P) = 0 := by
      rw [← integral_condExp (F.le t)]
      rw [integral_congr_ae (voterLaw_condExp_pair T σ t badWeight)]
      simp_rw [hs, integral_zero]
    have hBad' (ω : ℕ → V → Fin k) : badWeight (ω t) (ω (t + 1)) =
        Bad.indicator (1 : (ℕ → V → Fin k) → ℝ) ω := by
      by_cases hw : opinionsPresent (ω (t + 1)) ⊆ opinionsPresent (ω t)
      · rw [Set.indicator_of_notMem (s := Bad) (not_not_intro hw)]
        exact if_pos hw
      · rw [Set.indicator_of_mem (s := Bad) hw]
        exact if_neg hw
    simp_rw [hBad'] at hzero
    rw [integral_indicator_one hBad, measureReal_def] at hzero
    rw [ENNReal.toReal_eq_zero_iff] at hzero
    exact ae_iff.2 (hzero.resolve_right (measure_ne_top P Bad))
  exact (ae_all_iff.2 hstep).mono fun ω hω => antitone_nat_of_succ_le hω

private theorem consensus_iff_card_le_one {V : Type} [Fintype V] {k : ℕ} (x : V → Fin k) :
    IsConsensus x ↔ (opinionsPresent x).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  constructor
  · intro hx q r hq hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hr
    exact hx v w
  · intro hx v w
    exact hx (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)

private theorem larger_time_consensus {V : Type} [Fintype V] {k : ℕ} (ω : ℕ → V → Fin k)
    (hω : Antitone (fun t => opinionsPresent (ω t))) {s t : ℕ} (hst : s ≤ t)
    (hs : IsConsensus (ω s)) : IsConsensus (ω t) :=
  (consensus_iff_card_le_one (ω t)).2
    ((Finset.card_le_card (hω hst)).trans ((consensus_iff_card_le_one (ω s)).1 hs))

private theorem consensus_comp_equiv {V W : Type} [Fintype V] [Fintype W]
    {k : ℕ} (e : W ≃ V) (x : V → Fin k) : IsConsensus (x ∘ e) ↔ IsConsensus x := by
  constructor
  · intro h a b
    simpa [Function.comp_def] using h (e.symm a) (e.symm b)
  · intro h a b
    exact h (e a) (e b)

private theorem measurable_nonconsensus_eval {V : Type} [Fintype V] (k t : ℕ) :
    MeasurableSet {ω : ℕ → V → Fin k | ¬IsConsensus (ω t)} :=
  measurable_pi_apply (X := fun _ : ℕ => V → Fin k) t
    (MeasurableSet.of_discrete (s := {y : V → Fin k | ¬IsConsensus y}))

private theorem relabel_nonconsensus_probability {V W : Type} [Fintype V] [Fintype W]
    (T : TemporalGraph V) (e : W ≃ V) {k : ℕ} (x : V → Fin k) (t : ℕ) :
    voterLaw (relabelGraph T e) k (x ∘ e) {ω | ¬ IsConsensus (ω t)} =
      voterLaw T k x {ω | ¬ IsConsensus (ω t)} := by
  let A : Set (V → Fin k) := {y | ¬ IsConsensus y}
  let g : (V → Fin k) → ℝ := A.indicator 1
  let C : Set (ℕ → W → Fin k) := {ω | ¬ IsConsensus (ω t)}
  let D : Set (ℕ → V → Fin k) := {ω | ¬ IsConsensus (ω t)}
  have hC (ω : ℕ → W → Fin k) : g (ω t ∘ e.symm) = C.indicator 1 ω := by
    simp only [g, A, C, Set.indicator_apply, Set.mem_ofPred_eq, consensus_comp_equiv, Pi.one_apply]
  have hD (ω : ℕ → V → Fin k) : g (ω t) = D.indicator 1 ω := by
    simp only [g, A, D, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have he := relabel_endpoint T e x t g
  simp_rw [hC, hD] at he
  rw [integral_indicator_one (measurable_nonconsensus_eval k t),
    integral_indicator_one (measurable_nonconsensus_eval k t), measureReal_def, measureReal_def] at he
  have := voterLaw_probability (relabelGraph T e) k (x ∘ e)
  have := voterLaw_probability T k x
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

private theorem survival_relabel {V W : Type} [Fintype V] [Fintype W] (T : TemporalGraph V)
    (e : W ≃ V) {k : ℕ} (x : V → Fin k) (H : ℝ) (hH : 0 ≤ H) :
    voterLaw T k x {ω | ∀ t : ℕ, (t : ℝ) ≤ H → ¬ IsConsensus (ω t)} ≤
      voterLaw (relabelGraph T e) k (x ∘ e) {ω | ∀ t : ℕ, (t : ℝ) ≤ H → ¬ IsConsensus (ω t)} := by
  let n := ⌊H⌋₊
  let P := voterLaw T k x
  let Q := voterLaw (relabelGraph T e) k (x ∘ e)
  calc
    _ ≤ P {ω | ¬ IsConsensus (ω n)} := by
      apply measure_mono
      intro ω hω
      change ∀ t : ℕ, (t : ℝ) ≤ H → ¬ IsConsensus (ω t) at hω
      exact hω n (Nat.floor_le hH)
    _ = Q {ω | ¬ IsConsensus (ω n)} := (relabel_nonconsensus_probability T e x n).symm
    _ ≤ _ := by
      apply measure_mono_ae
      filter_upwards [path_opinions_antitone (relabelGraph T e) (x ∘ e)] with ω hmono
      intro hω
      change ¬ IsConsensus (ω n) at hω
      change ∀ t : ℕ, (t : ℝ) ≤ H → ¬ IsConsensus (ω t)
      intro t ht hcon
      exact hω (larger_time_consensus ω hmono (Nat.le_floor ht) hcon)

theorem ring_relabel
    (Γ : ℕ)
    (productRing : ∀ k z : ℕ, 0 < k → 2 ∣ z → 20 ≤ z →
      (10 : ℝ) * Γ * k * Real.log (z : ℝ) ≤ 4 * z →
      ∃ T : TemporalGraph (Fin z × Fin k),
        (∀ v, T.d v = 2 * k - 1) ∧ Supplement.windowAvgCond T (12 * z) (1 / (12 * (z : ℝ))) ∧
        ∃ x : Fin z × Fin k → Fin 2, (1 / 2 : ℝ≥0∞) ≤ voterLaw T 2 x
          {ω | ∀ t : ℕ, (t : ℝ) ≤ (z : ℝ) ^ 3 / 13 → ¬ IsConsensus (ω t)}) :
    ∀ k z : ℕ, 0 < k → 2 ∣ z → 20 ≤ z →
      (10 : ℝ) * Γ * k * Real.log (z : ℝ) ≤ 4 * z →
      ∃ T : TemporalGraph (Fin (k * z)),
        (∀ v, T.d v = 2 * k - 1) ∧ Supplement.windowAvgCond T (12 * z) (1 / (12 * (z : ℝ))) ∧
        ∃ x : Fin (k * z) → Fin 2, (1 / 2 : ℝ≥0∞) ≤ voterLaw T 2 x
          {ω | ∀ t : ℕ, (t : ℝ) ≤ (z : ℝ) ^ 3 / 13 → ¬ IsConsensus (ω t)} := by
  intro k z hk hz hbig hmix
  obtain ⟨T, hd, hc, x, hsurvive⟩ := productRing k z hk hz hbig hmix
  let e : Fin (k * z) ≃ Fin z × Fin k := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
  exact ⟨relabelGraph T e, fun w => hd (e w), relabel_windowAvgCond T e _ _ hc, x ∘ e,
    hsurvive.trans (survival_relabel T e x _ (by positivity))⟩

end PortableRingRelabel

end

/-! ### The published clique-ring bound -/

section

open PortableRingRelabel

open scoped ENNReal
open TemporalVoter TemporalVoter.Supplement TemporalGraph.VoterProcess.LowerBound

theorem solution : ∃ Γ : ℕ, 0 < Γ ∧
    ∀ k z : ℕ, 0 < k → 2 ∣ z → 20 ≤ z →
      (10 : ℝ) * Γ * k * Real.log (z : ℝ) ≤ 4 * z →
      ∃ T : TemporalGraph (Fin (k * z)),
        (∀ v, T.d v = 2 * k - 1) ∧ windowAvgCond T (12 * z) (1 / (12 * (z : ℝ))) ∧
        ∃ σ₀ : Fin (k * z) → Fin 2, (1 / 2 : ℝ≥0∞) ≤ voterLaw T 2 σ₀
          {ω | ∀ t : ℕ, (t : ℝ) ≤ (z : ℝ) ^ 3 / 13 → ¬ IsConsensus (ω t)} := by
  obtain ⟨Γ, hΓ, hRing⟩ := TemporalVoter.ring_platform_product
  refine ⟨Γ, hΓ, ring_relabel Γ ?_⟩
  intro k z hk hz hbig hmix
  let p : Params := ⟨4 * z, k, z, by omega, hk, by omega, hz⟩
  have hm : (10 : ℝ) * Γ * p.k * Real.log (p.z : ℝ) ≤ p.T := by
    simpa [p, Nat.cast_mul] using hmix
  obtain ⟨hc, x, hx⟩ := hRing p rfl hbig hm
  refine ⟨TemporalVoter.ringGraph p, fun _ => rfl, ?_, x, hx⟩
  simpa only [p, show 3 * (4 * z) = 12 * z by omega] using hc

end
