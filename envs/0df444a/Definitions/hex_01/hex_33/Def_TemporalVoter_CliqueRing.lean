-- Prove2me | Definitions.hex_01.hex_33.Def_TemporalVoter_CliqueRing
-- name    : TemporalVoter_CliqueRing
-- status  : Definition
-- author  : @holgerdell
-- created : 2026-12-04T12:03:00.601377+00:00
-- url     : https://prove2.me/theorems/0133c749-fc1f-5b26-990e-018656a3c1d3
-- title:
--   Alternating clique ring for the voter model
-- statement:
--   Partition a cycle of even length $z$ into $z$ vertex blocks of size $k$. At any time pair neighboring blocks by one of the two alternating perfect matchings of the cycle. Each pair induces a complete graph on $2k$ vertices. Hold that pairing for $T$ steps and then switch to the other pairing. The resulting temporal graph has $kz$ vertices and each vertex has degree $2k-1$ at every step. The construction uses zero-based block labels and includes its fixed-degree witness, so it can also be used with the platform voter law.
-- source:
--   Rocha Avila, Dell, and Lapinskas, Temporal Conductance and Bounds on the Voter Model for Dynamic Networks, arXiv:2606.13374v2, §4, alternating clique construction, https://arxiv.org/html/2606.13374v2#S4

import Definitions.hex_49.hex_a9.Def_TemporalVoter_Supplement_windowAvgCond
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Init

noncomputable section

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

end TemporalGraphFixedDegree

end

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

theorem lowerBoundGraph_fixedDegrees (p : Params) : FixedDegrees (lowerBoundGraph p) := by
  refine ⟨?_, ?_⟩
  · intro v t₁ t₂
    rw [lowerBoundGraph_degree, lowerBoundGraph_degree]
  · intro v t
    rw [lowerBoundGraph_degree]
    have hk : 0 < p.k := p.hk_pos
    omega

end TemporalGraph.VoterProcess.LowerBound

end

namespace TemporalVoter

open TemporalGraph.VoterProcess.LowerBound

def ringGraph (p : Params) : TemporalVoter.TemporalGraph (VertexSet p) where
  G := (lowerBoundGraph p).snapshot
  d _ := 2 * p.k - 1
  degree_eq := lowerBoundGraph_degree p
  one_le_d _ := by have := p.hk_pos; omega

end TemporalVoter


