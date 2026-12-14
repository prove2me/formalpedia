-- Prove2me | Definitions.hex_af.hex_9a.Def_DSubmissionCubeCubeZeta2
-- name    : DSubmissionCubeCubeZeta2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:20:52.864433+00:00
-- url     : https://prove2.me/theorems/af9a6fab-ee61-55da-949d-8de3e09af2a4
-- title:
--   D module Submission.Cube.CubeZeta
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ba.hex_3b.Def_DSubmissionCubeEdgeOrder2
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.List.Sublists
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Defs

/-!
# Operator-valued edge-rise zeta transform on the Boolean lattice

Source: `research/adaptive_dft/grouped_edge_rise.md`, section "One query per edge".

An edge record `e = (a, b, j) : Edge m` is processed by `step`: row `b` receives
`Q j • (row a)`.  `pass Q L x` processes the list `L` left to right (`List.foldl`).

* `pass_eq_sum_pathCount`: for any list of edges, the output at `W` is
  `∑_X pathCount L X W • wt X W • x X`, where `pathCount L X W` counts the chains from
  `X` to `W` that occur in `L` in increasing order (as sublists), i.e. an input
  contributes along exactly the rising paths, provided the weight `wt` is compatible
  with the edges of `L`.
* `downPass_eq_of_uniqueRising` / `upPass_eq_of_uniqueRising`: for an *arbitrary*
  duplicate-free list of downward (resp. upward) edges with the unique-rising-path
  property, the pass computes the weighted subset sum
  `(Zx)_Y = ∑_{X ⊇ Y} Q_{X \ Y} • x_X` (resp. `(Zᵗx)_X = ∑_{Y ⊆ X} Q_{X \ Y} • x_Y`),
  `Q_R = ∏_{j ∈ R} Q_j` (`qprod`; the `Q_j` pairwise commute).
* `upSchedule m`: all upward edges sorted by `upKey`; `downSchedule m`: all downward
  edges, i.e. the reversed edges in the reversed order.  Both have the
  unique-rising-path property (`uniqueRising_upSchedule`, `uniqueRising_downSchedule`)
  and hence `pass_upSchedule`, `pass_downSchedule`.

Generality: `A` is any monoid acting distributively on an additive commutative monoid
`M` (e.g. `A = Module.End ℂ V` acting on `V`, or `AddMonoid.End M`), `Q : Fin m → A`
pairwise commuting.
-/

namespace Cube

open Finset
open scoped List

variable {m : ℕ}

/-- An edge record `(source, target, symbol)`. -/
abbrev Edge (m : ℕ) := Finset (Fin m) × Finset (Fin m) × Fin m

/-- `s` is a chain of edges from `X` to `W` (consecutive edges are composable). -/
def isChain : Finset (Fin m) → Finset (Fin m) → List (Edge m) → Bool
  | X, W, [] => decide (X = W)
  | X, W, e :: s => decide (e.1 = X) && isChain e.2.1 W s

/-- Number of chains from `X` to `W` that occur in `L` in order (counted as sublists of
`L`, i.e. with their positions). -/
def pathCount (L : List (Edge m)) (X W : Finset (Fin m)) : ℕ :=
  L.sublists'.countP (isChain X W)

lemma pathCount_nil (X W : Finset (Fin m)) : pathCount [] X W = if X = W then 1 else 0 := by
  simp [pathCount, isChain]

lemma pathCount_cons (e : Edge m) (L : List (Edge m)) (X W : Finset (Fin m)) :
    pathCount (e :: L) X W = pathCount L X W + if e.1 = X then pathCount L e.2.1 W else 0 := by
  unfold pathCount
  rw [List.sublists'_cons, List.countP_append, List.countP_map]
  congr 1
  split_ifs with h
  · congr 1; funext s; simp [isChain, h]
  · rw [List.countP_eq_zero]; intro s _; simp [isChain, h]

lemma pathCount_ne_zero_iff {L : List (Edge m)} {X W : Finset (Fin m)} :
    pathCount L X W ≠ 0 ↔ ∃ s, s <+ L ∧ isChain X W s = true := by
  rw [pathCount, ne_eq, List.countP_eq_zero]
  simp [List.mem_sublists']

/-- With a duplicate-free schedule, a unique rising chain is counted once. -/
lemma pathCount_eq_one {L : List (Edge m)} (hL : L.Nodup) {X W : Finset (Fin m)}
    (h : ∃! s, s <+ L ∧ isChain X W s = true) : pathCount L X W = 1 := by
  classical
  obtain ⟨s₀, hs₀, huniq⟩ := h
  unfold pathCount
  rw [List.countP_eq_length_filter]
  have hnd : (L.sublists'.filter (isChain X W)).Nodup :=
    (List.nodup_sublists'.2 hL).filter _
  have hfin : (L.sublists'.filter (isChain X W)).toFinset = {s₀} := by
    ext s
    simp only [List.mem_toFinset, List.mem_filter, List.mem_sublists', Finset.mem_singleton]
    exact ⟨fun h => huniq s h, fun h => h ▸ hs₀⟩
  rw [← List.toFinset_card_of_nodup hnd, hfin, card_singleton]

/-! ## The pass -/

section Pass

variable {A M : Type*} [Monoid A] [AddCommMonoid M] [DistribMulAction A M]

/-- Process one edge `(a, b, j)`: add `Q j • row a` to row `b`. -/
def step (Q : Fin m → A) (e : Edge m) (r : Finset (Fin m) → M) : Finset (Fin m) → M :=
  Function.update r e.2.1 (r e.2.1 + Q e.2.2 • r e.1)

/-- Process the edges of `L` in order. -/
def pass (Q : Fin m → A) (L : List (Edge m)) (x : Finset (Fin m) → M) : Finset (Fin m) → M :=
  L.foldl (fun r e => step Q e r) x

@[simp] lemma pass_nil (Q : Fin m → A) (x : Finset (Fin m) → M) : pass Q [] x = x := rfl
@[simp] lemma pass_cons (Q : Fin m → A) (e : Edge m) (L : List (Edge m))
    (x : Finset (Fin m) → M) : pass Q (e :: L) x = pass Q L (step Q e x) := rfl

lemma step_apply (Q : Fin m → A) (e : Edge m) (r : Finset (Fin m) → M) (X : Finset (Fin m)) :
    step Q e r X = r X + if X = e.2.1 then Q e.2.2 • r e.1 else 0 := by
  unfold step
  by_cases h : X = e.2.1
  · subst h; simp
  · simp [h]

/-- Compatibility of a weight `wt X W` with the edges of `L`: every edge of `L` composes
with every chain made of edges of `L`. -/
def WeightCompat (Q : Fin m → A) (wt : Finset (Fin m) → Finset (Fin m) → A)
    (L : List (Edge m)) : Prop :=
  ∀ e ∈ L, ∀ W (s : List (Edge m)), (∀ e' ∈ s, e' ∈ L) → isChain e.2.1 W s = true →
    wt e.2.1 W * Q e.2.2 = wt e.1 W

/-- **Contributions along rising paths.** For any edge list the pass is the sum over
sources `X` of (number of chains `X → W` occurring in order in `L`) times the weight. -/
theorem pass_eq_sum_pathCount (Q : Fin m → A) (wt : Finset (Fin m) → Finset (Fin m) → A)
    (hw1 : ∀ W, wt W W = 1) (L : List (Edge m)) (hw : WeightCompat Q wt L)
    (x : Finset (Fin m) → M) (W : Finset (Fin m)) :
    pass Q L x W = ∑ X, pathCount L X W • wt X W • x X := by
  classical
  induction L generalizing x with
  | nil =>
    simp only [pass_nil, pathCount_nil, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq' univ W, if_pos (mem_univ W), hw1, one_smul, one_nsmul]
  | cons e L ih =>
    have hw' : WeightCompat Q wt L := fun e' he' W s hs hc =>
      hw e' (List.mem_cons_of_mem _ he') W s (fun e'' h => List.mem_cons_of_mem _ (hs e'' h)) hc
    rw [pass_cons, ih hw']
    have h1 : ∀ X, pathCount L X W • wt X W • step Q e x X =
        pathCount L X W • wt X W • x X +
          if X = e.2.1 then pathCount L e.2.1 W • wt e.2.1 W • Q e.2.2 • x e.1 else 0 := by
      intro X; rw [step_apply]; split_ifs with h <;> simp [h, smul_add, nsmul_add]
    have h2 : ∀ X, pathCount (e :: L) X W • wt X W • x X =
        pathCount L X W • wt X W • x X +
          if e.1 = X then pathCount L e.2.1 W • wt e.1 W • x e.1 else 0 := by
      intro X; rw [pathCount_cons]; split_ifs with h <;> simp [h, add_nsmul]
    simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq, mem_univ,
      if_true]
    congr 1
    by_cases h0 : pathCount L e.2.1 W = 0
    · simp [h0]
    · obtain ⟨s, hs, hc⟩ := pathCount_ne_zero_iff.1 h0
      have := hw e (List.mem_cons_self) W s
        (fun e' h => List.mem_cons_of_mem _ (hs.subset h)) hc
      rw [← this, mul_smul]

end Pass

/-! ## Edge shapes -/

/-- A downward edge `(X, X.erase j, j)` with `j ∈ X`. -/
def IsDownEdge (e : Edge m) : Prop := e.2.2 ∈ e.1 ∧ e.2.1 = e.1.erase e.2.2

/-- An upward edge `(Y, insert i Y, i)` with `i ∉ Y`. -/
def IsUpEdge (e : Edge m) : Prop := e.2.2 ∉ e.1 ∧ e.2.1 = insert e.2.2 e.1

lemma isChain_down_subset {s : List (Edge m)} (hs : ∀ e ∈ s, IsDownEdge e)
    {X W : Finset (Fin m)} (hc : isChain X W s = true) : W ⊆ X := by
  induction s generalizing X with
  | nil => simp [isChain] at hc; exact hc ▸ subset_rfl
  | cons e s ih =>
    simp only [isChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨rfl, hc⟩ := hc
    have h1 := ih (fun e' h => hs e' (List.mem_cons_of_mem _ h)) hc
    rw [(hs e List.mem_cons_self).2] at h1
    exact h1.trans (erase_subset _ _)

lemma isChain_up_subset {s : List (Edge m)} (hs : ∀ e ∈ s, IsUpEdge e)
    {X W : Finset (Fin m)} (hc : isChain X W s = true) : X ⊆ W := by
  induction s generalizing X with
  | nil => simp [isChain] at hc; exact hc ▸ subset_rfl
  | cons e s ih =>
    simp only [isChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨rfl, hc⟩ := hc
    have h1 := ih (fun e' h => hs e' (List.mem_cons_of_mem _ h)) hc
    rw [(hs e List.mem_cons_self).2] at h1
    exact (subset_insert _ _).trans h1

/-! ## Subset products -/

section QProd

variable {A : Type*} [Monoid A]

/-- `Q_R = ∏_{j ∈ R} Q_j` for a pairwise commuting family. -/
def qprod (Q : Fin m → A) (hQ : ∀ i j, Commute (Q i) (Q j)) (R : Finset (Fin m)) : A :=
  R.noncommProd Q (fun i _ j _ _ => hQ i j)

@[simp] lemma qprod_empty (Q : Fin m → A) (hQ : ∀ i j, Commute (Q i) (Q j)) :
    qprod Q hQ ∅ = 1 := noncommProd_empty _ _

lemma qprod_insert (Q : Fin m → A) (hQ : ∀ i j, Commute (Q i) (Q j)) {R : Finset (Fin m)}
    {j : Fin m} (hj : j ∉ R) : qprod Q hQ (insert j R) = qprod Q hQ R * Q j :=
  noncommProd_insert_of_notMem' _ _ _ _ hj

lemma qprod_insert' (Q : Fin m → A) (hQ : ∀ i j, Commute (Q i) (Q j)) {R : Finset (Fin m)}
    {j : Fin m} (hj : j ∉ R) : qprod Q hQ (insert j R) = Q j * qprod Q hQ R :=
  noncommProd_insert_of_notMem _ _ _ _ hj

lemma weightCompat_down {A : Type*} [Monoid A] (Q : Fin m → A)
    (hQ : ∀ i j, Commute (Q i) (Q j)) {L : List (Edge m)} (hL : ∀ e ∈ L, IsDownEdge e) :
    WeightCompat Q (fun X W => qprod Q hQ (X \ W)) L := by
  classical
  intro e he W s hs hc
  obtain ⟨hj, hb⟩ := hL e he
  have hW := isChain_down_subset (fun e' h => hL e' (hs e' h)) hc
  rw [hb] at hW ⊢
  have hjW : e.2.2 ∉ W := fun h => by simpa using hW h
  have : e.1 \ W = insert e.2.2 (e.1.erase e.2.2 \ W) := by
    ext x; simp only [mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; by_cases hx : x = e.2.2 <;> simp_all
    · rintro (rfl | ⟨⟨_, h1⟩, h2⟩) <;> simp_all
  simp only
  rw [this, qprod_insert _ _ (by simp)]

lemma weightCompat_up {A : Type*} [Monoid A] (Q : Fin m → A)
    (hQ : ∀ i j, Commute (Q i) (Q j)) {L : List (Edge m)} (hL : ∀ e ∈ L, IsUpEdge e) :
    WeightCompat Q (fun X W => qprod Q hQ (W \ X)) L := by
  classical
  intro e he W s hs hc
  obtain ⟨hj, hb⟩ := hL e he
  have hW := isChain_up_subset (fun e' h => hL e' (hs e' h)) hc
  rw [hb] at hW ⊢
  have hjW : e.2.2 ∈ W := hW (mem_insert_self _ _)
  have : W \ e.1 = insert e.2.2 (W \ insert e.2.2 e.1) := by
    ext x; simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩; by_cases hx : x = e.2.2 <;> simp_all
    · rintro (rfl | ⟨h1, h2⟩) <;> simp_all
  simp only
  rw [this, qprod_insert _ _ (by simp)]

end QProd

/-! ## Arbitrary schedules with the unique-rising-path property -/

/-- Unique-rising-path property of a list of downward edges. -/
def DownUniqueRising (L : List (Edge m)) : Prop :=
  ∀ X Y : Finset (Fin m), Y ⊆ X → ∃! s, s <+ L ∧ isChain X Y s = true

/-- Unique-rising-path property of a list of upward edges. -/
def UpUniqueRising (L : List (Edge m)) : Prop :=
  ∀ Y X : Finset (Fin m), Y ⊆ X → ∃! s, s <+ L ∧ isChain Y X s = true

section Schedules

variable {A M : Type*} [Monoid A] [AddCommMonoid M] [DistribMulAction A M]

/-- **Operator-valued edge-rise zeta, downward.** Any duplicate-free list of downward
edges with the unique-rising-path property computes
`(Zx)_Y = ∑_{X ⊇ Y} Q_{X \ Y} • x_X`. -/
theorem downPass_eq_of_uniqueRising (Q : Fin m → A) (hQ : ∀ i j, Commute (Q i) (Q j))
    {L : List (Edge m)} (hnd : L.Nodup) (hdown : ∀ e ∈ L, IsDownEdge e)
    (huniq : DownUniqueRising L) (x : Finset (Fin m) → M) (Y : Finset (Fin m)) :
    pass Q L x Y = ∑ X ∈ univ.filter (Y ⊆ ·), qprod Q hQ (X \ Y) • x X := by
  classical
  rw [pass_eq_sum_pathCount Q (fun X W => qprod Q hQ (X \ W)) (by simp) L
    (weightCompat_down Q hQ hdown), Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ => ?_
  split_ifs with h
  · rw [pathCount_eq_one hnd (huniq X Y h), one_nsmul]
  · have : pathCount L X Y = 0 := by
      by_contra h0
      obtain ⟨s, hs, hc⟩ := pathCount_ne_zero_iff.1 h0
      exact h (isChain_down_subset (fun e he => hdown e (hs.subset he)) hc)
    rw [this, zero_nsmul]

/-- **Operator-valued edge-rise zeta, upward.** Any duplicate-free list of upward edges
with the unique-rising-path property computes `(Zᵗx)_X = ∑_{Y ⊆ X} Q_{X \ Y} • x_Y`. -/
theorem upPass_eq_of_uniqueRising (Q : Fin m → A) (hQ : ∀ i j, Commute (Q i) (Q j))
    {L : List (Edge m)} (hnd : L.Nodup) (hup : ∀ e ∈ L, IsUpEdge e)
    (huniq : UpUniqueRising L) (x : Finset (Fin m) → M) (X : Finset (Fin m)) :
    pass Q L x X = ∑ Y ∈ univ.filter (· ⊆ X), qprod Q hQ (X \ Y) • x Y := by
  classical
  rw [pass_eq_sum_pathCount Q (fun Y W => qprod Q hQ (W \ Y)) (by simp) L
    (weightCompat_up Q hQ hup), Finset.sum_filter]
  refine Finset.sum_congr rfl fun Y _ => ?_
  split_ifs with h
  · rw [pathCount_eq_one hnd (huniq Y X h), one_nsmul]
  · have : pathCount L Y X = 0 := by
      by_contra h0
      obtain ⟨s, hs, hc⟩ := pathCount_ne_zero_iff.1 h0
      exact h (isChain_up_subset (fun e he => hup e (hs.subset he)) hc)
    rw [this, zero_nsmul]

end Schedules

/-! ## The prefix-height schedules -/

/-- Edge pairs `(Y, i)` ordered by `upKey` (an injective key, so a linear order). -/
def UpPair (m : ℕ) : Type := Finset (Fin m) × Fin m

instance : Fintype (UpPair m) := inferInstanceAs (Fintype (Finset (Fin m) × Fin m))
instance : DecidableEq (UpPair m) := inferInstanceAs (DecidableEq (Finset (Fin m) × Fin m))

/-- The key of an edge pair. -/
def UpPair.key (e : UpPair m) : Key := upKey e.1 e.2

instance : LinearOrder (UpPair m) :=
  LinearOrder.lift' UpPair.key upKey_injective

lemma UpPair.lt_iff (e e' : UpPair m) : e < e' ↔ e.key < e'.key := Iff.rfl

/-- Constructor for `UpPair`. -/
def UpPair.mk (Y : Finset (Fin m)) (i : Fin m) : UpPair m := (Y, i)

@[simp] lemma UpPair.mk_fst (Y : Finset (Fin m)) (i : Fin m) : (UpPair.mk Y i).1 = Y := rfl
@[simp] lemma UpPair.mk_snd (Y : Finset (Fin m)) (i : Fin m) : (UpPair.mk Y i).2 = i := rfl
@[simp] lemma UpPair.key_mk (Y : Finset (Fin m)) (i : Fin m) :
    (UpPair.mk Y i).key = upKey Y i := rfl
lemma UpPair.eta (p : UpPair m) : UpPair.mk p.1 p.2 = p := rfl

/-- The edge record of an upward pair. -/
def UpPair.toEdge (e : UpPair m) : Edge m := (e.1, insert e.2 e.1, e.2)

lemma UpPair.toEdge_injective : Function.Injective (UpPair.toEdge (m := m)) := by
  rintro ⟨Y, i⟩ ⟨Y', i'⟩ h
  simp only [UpPair.toEdge, Prod.mk.injEq] at h
  rw [h.1, h.2.2]

/-- All upward edges `(Y, i)`, `i ∉ Y`, sorted increasingly by `upKey`. -/
def upPairList (m : ℕ) : List (UpPair m) :=
  (univ.filter (fun e : UpPair m => e.2 ∉ e.1)).sort (· ≤ ·)

/-- The upward schedule: all upward edges in increasing `upKey` order. -/
def upSchedule (m : ℕ) : List (Edge m) := (upPairList m).map UpPair.toEdge

/-- Edge flip `(a, b, j) ↦ (b, a, j)`. -/
def Edge.flip (e : Edge m) : Edge m := (e.2.1, e.1, e.2.2)

@[simp] lemma Edge.flip_flip (e : Edge m) : e.flip.flip = e := rfl

/-- The downward schedule: all downward edges, i.e. the reversed upward edges, in the
reversed order. -/
def downSchedule (m : ℕ) : List (Edge m) := ((upSchedule m).map Edge.flip).reverse

lemma mem_upPairList {e : UpPair m} : e ∈ upPairList m ↔ e.2 ∉ e.1 := by
  simp [upPairList]

lemma upPairList_pairwise : (upPairList m).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

lemma upSchedule_nodup : (upSchedule m).Nodup :=
  (Finset.sort_nodup _ _).map UpPair.toEdge_injective

lemma upSchedule_isUpEdge : ∀ e ∈ upSchedule m, IsUpEdge e := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  exact ⟨mem_upPairList.1 hp, rfl⟩

/-- The pairs along an upward path. -/
def upPairs : Finset (Fin m) → List (Fin m) → List (UpPair m)
  | _, [] => []
  | Y, i :: l => UpPair.mk Y i :: upPairs (insert i Y) l

lemma upKeys_eq_map (Y : Finset (Fin m)) (l : List (Fin m)) :
    upKeys Y l = (upPairs Y l).map UpPair.key := by
  induction l generalizing Y with
  | nil => rfl
  | cons i l ih => rw [upKeys_cons, upPairs, List.map_cons, ih, UpPair.key_mk]

lemma upPairs_mem {Y : Finset (Fin m)} {l : List (Fin m)} (h : IsUpPath Y l) :
    ∀ p ∈ upPairs Y l, p ∈ upPairList m := by
  induction l generalizing Y with
  | nil => simp [upPairs]
  | cons i l ih =>
    intro p hp
    rw [upPairs] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact mem_upPairList.2 h.1
    · exact ih h.2 p hp

lemma upPairs_sublist_iff {Y : Finset (Fin m)} {l : List (Fin m)} (h : IsUpPath Y l) :
    upPairs Y l <+ upPairList m ↔ (upKeys Y l).Pairwise (· < ·) := by
  rw [upKeys_eq_map, List.pairwise_map]
  constructor
  · intro hs; exact upPairList_pairwise.sublist hs
  · intro hp
    exact List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset hp.nodup (upPairs_mem h)) hp upPairList_pairwise

lemma isChain_upPairs {Y : Finset (Fin m)} {l : List (Fin m)} :
    isChain Y (upEnd Y l) ((upPairs Y l).map UpPair.toEdge) = true := by
  induction l generalizing Y with
  | nil => simp [upPairs, isChain]
  | cons i l ih =>
    rw [upPairs, List.map_cons, isChain]
    simpa [UpPair.toEdge] using ih

lemma eq_upPairs_of_isChain {P : List (UpPair m)} (hP : ∀ p ∈ P, p ∈ upPairList m)
    {Y X : Finset (Fin m)} (hc : isChain Y X (P.map UpPair.toEdge) = true) :
    ∃ l, IsUpPath Y l ∧ upEnd Y l = X ∧ P = upPairs Y l := by
  induction P generalizing Y with
  | nil => exact ⟨[], trivial, by simpa [isChain] using hc, rfl⟩
  | cons p P ih =>
    simp only [List.map_cons, isChain, UpPair.toEdge, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨l, hl, he, rfl⟩ := ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)) hc
    exact ⟨p.2 :: l, ⟨mem_upPairList.1 (hP p List.mem_cons_self), hl⟩, he, rfl⟩

lemma upPairs_injective (Y : Finset (Fin m)) : Function.Injective (upPairs Y) := by
  intro l l' h
  induction l generalizing Y l' with
  | nil => cases l' <;> simp_all [upPairs]
  | cons i l ih =>
    cases l' with
    | nil => simp [upPairs] at h
    | cons i' l' =>
      rw [upPairs, upPairs] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      have hi : i = i' := congrArg (fun p : UpPair m => p.2) h1
      subst hi
      rw [ih _ h2]

/-- The prefix-height upward schedule has the unique-rising-path property. -/
theorem uniqueRising_upSchedule : UpUniqueRising (upSchedule m) := by
  unfold UpUniqueRising
  intro Y X hYX
  obtain ⟨l, ⟨hp, he, hc⟩, huniq⟩ := exists_unique_rising_upPath hYX
  refine ⟨(upPairs Y l).map UpPair.toEdge, ⟨((upPairs_sublist_iff hp).2 hc).map _, ?_⟩, ?_⟩
  · rw [← he]; exact isChain_upPairs
  · rintro s ⟨hs, hc'⟩
    obtain ⟨P, hP, rfl⟩ := List.sublist_map_iff.1 hs
    obtain ⟨l', hl', he', rfl⟩ := eq_upPairs_of_isChain (fun p hp => hP.subset hp) hc'
    rw [huniq l' ⟨hl', he', (upPairs_sublist_iff hl').1 hP⟩]

lemma isChain_append_singleton (X W : Finset (Fin m)) (u : List (Edge m)) (e : Edge m) :
    isChain X W (u ++ [e]) = (isChain X e.1 u && decide (e.2.1 = W)) := by
  induction u generalizing X with
  | nil => simp [isChain, eq_comm]
  | cons e' u ih => simp [isChain, ih, Bool.and_assoc]

lemma isChain_flip_reverse (X W : Finset (Fin m)) (s : List (Edge m)) :
    isChain W X (s.reverse.map Edge.flip) = isChain X W s := by
  induction s generalizing X with
  | nil => simp [isChain, eq_comm]
  | cons e s ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      isChain_append_singleton, ih, isChain, Edge.flip]
    simp [Bool.and_comm]

lemma sublist_downSchedule_iff (s : List (Edge m)) :
    s <+ downSchedule m ↔ s.reverse.map Edge.flip <+ upSchedule m := by
  rw [downSchedule, List.sublist_reverse_iff]
  constructor
  · intro h; simpa [List.map_map, Function.comp_def] using h.map Edge.flip
  · intro h; simpa [List.map_map, Function.comp_def] using h.map Edge.flip

lemma downSchedule_nodup : (downSchedule m).Nodup :=
  List.nodup_reverse.2 (upSchedule_nodup.map (fun a b h => by
    simpa using congrArg Edge.flip h))

lemma downSchedule_isDownEdge : ∀ e ∈ downSchedule m, IsDownEdge e := by
  intro e he
  rw [downSchedule, List.mem_reverse, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  obtain ⟨h1, h2⟩ := upSchedule_isUpEdge e' he'
  refine ⟨?_, ?_⟩ <;> simp only [Edge.flip, h2]
  · exact mem_insert_self _ _
  · exact (erase_insert h1).symm

/-- The prefix-height downward schedule has the unique-rising-path property. -/
theorem uniqueRising_downSchedule : DownUniqueRising (downSchedule m) := by
  unfold DownUniqueRising
  intro X Y hYX
  obtain ⟨s, ⟨hs, hc⟩, hu⟩ := uniqueRising_upSchedule (m := m) Y X hYX
  refine ⟨s.reverse.map Edge.flip, ⟨?_, ?_⟩, ?_⟩
  · rw [sublist_downSchedule_iff]
    simpa [List.map_reverse, List.map_map, Function.comp_def] using hs
  · rw [← isChain_flip_reverse]
    simpa [List.map_reverse, List.map_map, Function.comp_def] using hc
  · rintro t ⟨ht, htc⟩
    rw [sublist_downSchedule_iff] at ht
    rw [← isChain_flip_reverse] at htc
    have := hu _ ⟨ht, htc⟩
    rw [← this]
    simp [List.map_reverse, List.map_map, Function.comp_def]

section Main

variable {A M : Type*} [Monoid A] [AddCommMonoid M] [DistribMulAction A M]

/-- **Ascending pass** with the prefix-height order:
`(Zᵗx)_X = ∑_{Y ⊆ X} Q_{X \ Y} • x_Y`. -/
theorem pass_upSchedule (Q : Fin m → A) (hQ : ∀ i j, Commute (Q i) (Q j))
    (x : Finset (Fin m) → M) (X : Finset (Fin m)) :
    pass Q (upSchedule m) x X = ∑ Y ∈ univ.filter (· ⊆ X), qprod Q hQ (X \ Y) • x Y :=
  upPass_eq_of_uniqueRising Q hQ upSchedule_nodup upSchedule_isUpEdge
    uniqueRising_upSchedule x X

/-- **Descending pass** with the reversed prefix-height order:
`(Zx)_Y = ∑_{X ⊇ Y} Q_{X \ Y} • x_X`. -/
theorem pass_downSchedule (Q : Fin m → A) (hQ : ∀ i j, Commute (Q i) (Q j))
    (x : Finset (Fin m) → M) (Y : Finset (Fin m)) :
    pass Q (downSchedule m) x Y = ∑ X ∈ univ.filter (Y ⊆ ·), qprod Q hQ (X \ Y) • x X :=
  downPass_eq_of_uniqueRising Q hQ downSchedule_nodup downSchedule_isDownEdge
    uniqueRising_downSchedule x Y

end Main

end Cube


