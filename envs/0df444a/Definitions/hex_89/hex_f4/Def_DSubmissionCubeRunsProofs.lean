-- Prove2me | Definitions.hex_89.hex_f4.Def_DSubmissionCubeRunsProofs
-- name    : DSubmissionCubeRunsProofs
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:14:25.693398+00:00
-- url     : https://prove2.me/theorems/89f4be13-b66d-5824-ab83-6b8d0bca53f2
-- title:
--   D module Submission.Cube.RunsProofs
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_32.hex_d6.Def_DSubmissionCubeScheduleProofs2
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

set_option autoImplicit false

/-!
# Local runs of the prefix-height schedule

Source: `research/adaptive_dft/grouped_edge_rise.md`, section "Counting and building the
runs".  Proofs of the run statements of `Submission/Cube/Schedule.lean`, with the exact
skeleton statements, under the names `runs_le_range_proof`, `runs_down_proof`,
`total_runs_proof`.

* Per vertex: the incident edges of `S` in the global order have primary label
  `h_i = H_i - |S| + [i ∈ S]`, `H_i = 2|S ∩ [0,i)| - i`; the pair `(h_i, p_i)` (encoded as
  `t = 2h + p`) determines the orientation, the list is sorted by `t`, and `t` ranges over
  an interval of length `2 (max H - min H + 2)`.
* Over the cube (elementary reflection principle): with `f_m(c) = #{S : max_i H_i ≥ c}`
  and `g_m(c) = #{S : H_m ≥ c}`, `f_m(c) = g_m(c) + g_m(c+1)` for `c ≥ 1`
  (`fcount_eq`, by induction on `m` splitting on the first symbol), and
  `∑_S H_m² = m 2^m` (`sum_walk_sq`), so by Cauchy–Schwarz
  `∑_S runs(S) ≤ 8 ∑_S |H_m| + 4·2^m ≤ 2^m (8 ⌊√m⌋ + 12)`.
-/

namespace Cube.RunsProofs

open Finset

/-! ## Runs of a list -/

section ListRuns

variable {α : Type*} [DecidableEq α]

/-- Number of maximal constant blocks of a list. -/
def nruns : List α → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: l => nruns (b :: l) + if a = b then 0 else 1

lemma nruns_cons (a : α) (l : List α) :
    nruns (a :: l) = nruns l + if l.head? = some a then 0 else 1 := by
  cases l with
  | nil => simp [nruns]
  | cons b l => simp [nruns, eq_comm]

lemma length_destutter' (a : α) (l : List α) :
    (l.destutter' (· ≠ ·) a).length = nruns (a :: l) := by
  induction l generalizing a with
  | nil => simp [List.destutter'_nil, nruns]
  | cons b l ih =>
    rw [List.destutter'_cons]
    by_cases h : a = b
    · subst h
      rw [if_neg (fun h => h rfl), ih]
      simp [nruns]
    · rw [if_pos h, List.length_cons, ih]
      simp [nruns, h]

lemma length_destutter (l : List α) : (l.destutter (· ≠ ·)).length = nruns l := by
  cases l with
  | nil => rfl
  | cons a l => rw [List.destutter_cons', length_destutter']

lemma nruns_map_le {β : Type*} [DecidableEq β] (g : α → β) (l : List α) :
    nruns (l.map g) ≤ nruns l := by
  induction l with
  | nil => simp [nruns]
  | cons a l ih =>
    rw [List.map_cons, nruns_cons, nruns_cons, List.head?_map]
    split_ifs with h1 h2 h2 <;> try omega
    exfalso; apply h1; rw [h2]; rfl

lemma nruns_map_inj {β : Type*} [DecidableEq β] {g : α → β} (hg : Function.Injective g)
    (l : List α) : nruns (l.map g) = nruns l := by
  induction l with
  | nil => simp [nruns]
  | cons a l ih =>
    rw [List.map_cons, nruns_cons, nruns_cons, List.head?_map, ih]
    congr 1
    cases l.head? with
    | none => simp
    | some b => simp [hg.eq_iff]

lemma nruns_append_singleton (l : List α) (a : α) :
    nruns (l ++ [a]) = nruns l + if l.getLast? = some a then 0 else 1 := by
  induction l with
  | nil => simp [nruns]
  | cons b l ih =>
    rw [List.cons_append, nruns_cons, ih, nruns_cons]
    cases l with
    | nil => simp [eq_comm]
    | cons c l =>
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons, Option.some.injEq]
      split_ifs <;> omega

lemma nruns_reverse (l : List α) : nruns l.reverse = nruns l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, nruns_append_singleton, ih, nruns_cons, List.getLast?_reverse]

lemma nruns_le_card {β : Type*} [LinearOrder β] (l : List β) (h : l.Pairwise (· ≤ ·)) :
    nruns l ≤ l.toFinset.card := by
  induction l with
  | nil => simp [nruns]
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [nruns_cons, List.toFinset_cons]
    split_ifs with hh
    · have ha : a ∈ l := List.mem_of_mem_head? hh
      rw [insert_eq_of_mem (List.mem_toFinset.2 ha)]
      simpa using ih h.2
    · have ha : a ∉ l := by
        intro ha
        cases l with
        | nil => simp at ha
        | cons b t =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          rcases List.mem_cons.1 ha with rfl | ha'
          · exact hh rfl
          · have h1 := h.1 b List.mem_cons_self
            have h2 := (List.pairwise_cons.1 h.2).1 a ha'
            exact hh (le_antisymm h2 h1)
      rw [card_insert_of_notMem (by simpa using ha)]
      have := ih h.2
      omega

end ListRuns

lemma filterMap_two {α : Type*} (l : List α) (c1 c2 : α → Prop) [DecidablePred c1]
    [DecidablePred c2] :
    l.filterMap (fun a => if c1 a then some true else if c2 a then some false else none) =
      (l.filter (fun a => decide (c1 a ∨ c2 a))).map (fun a => decide (c1 a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.filter_cons]
    by_cases h1 : c1 a
    · simp [h1, ih]
    · by_cases h2 : c2 a <;> simp [h1, h2, ih]

/-! ## Per-vertex bound -/

variable {m : ℕ}

lemma walk_eq (S : Finset (Fin m)) (i : ℕ) : Schedule.walk m S i = 2 * (Cube.below S i : ℤ) - i :=
  rfl

lemma walk_mem (S : Finset (Fin m)) {i : ℕ} (hi : i ≤ m) :
    Schedule.walkMin m S ≤ Schedule.walk m S i ∧ Schedule.walk m S i ≤ Schedule.walkMax m S := by
  have hmem : Schedule.walk m S i ∈ (range (m + 1)).image (Schedule.walk m S) :=
    mem_image.2 ⟨i, mem_range.2 (by omega), rfl⟩
  exact ⟨min'_le _ _ hmem, le_max' _ _ hmem⟩

/-- Primary/secondary label of an upward pair, as `t = 2h + p`. -/
def tKey (p : Finset (Fin m) × Fin m) : ℤ := 2 * Cube.hKey p.1 p.2 + ((p.2 : ℕ) % 2 : ℕ)

lemma tKey_le_of_lt {p q : Finset (Fin m) × Fin m} (h : Cube.upKey p.1 p.2 < Cube.upKey q.1 q.2) :
    tKey p ≤ tKey q := by
  simp only [Cube.upKey, Prod.Lex.toLex_lt_toLex, Cube.pKey] at h
  unfold tKey
  have hp : (p.2 : ℕ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hq : (q.2 : ℕ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rcases h with h | ⟨h1, h | ⟨h2, -⟩⟩ <;> omega

/-- Orientation is a function of `t` at a fixed vertex. -/
def orientOf (n : ℕ) (t : ℤ) : Bool := decide ((t / 2 + n - t % 2) % 2 = 0)

lemma orientOf_eq (n : ℕ) (X : ℤ) (p : ℕ) (hp : p < 2) :
    orientOf n (2 * X + p) = decide ((X + n - p) % 2 = 0) := by
  unfold orientOf
  rw [show (2 * X + (p : ℤ)) / 2 = X by omega, show (2 * X + (p : ℤ)) % 2 = p by omega]

lemma incident_facts (S : Finset (Fin m)) {p : Finset (Fin m) × Fin m} (hp : p.2 ∉ p.1)
    (hinc : p.1 = S ∨ insert p.2 p.1 = S) :
    decide (p.1 = S) = orientOf S.card (tKey p) ∧
      2 * (Schedule.walkMin m S - S.card) ≤ tKey p ∧
        tKey p ≤ 2 * (Schedule.walkMax m S - S.card + 1) + 1 := by
  obtain ⟨Y, i⟩ := p
  simp only at hp hinc ⊢
  have hw := walk_mem S (i := i) i.isLt.le
  rw [walk_eq] at hw
  unfold tKey
  rw [orientOf_eq _ _ _ (Nat.mod_lt _ (by norm_num))]
  unfold Cube.hKey
  simp only
  rcases hinc with rfl | rfl
  · simp only [decide_true]
    refine ⟨?_, ?_, ?_⟩
    · symm; rw [decide_eq_true_iff]; omega
    · omega
    · omega
  · have hne : Y ≠ insert i Y := fun h => hp (h ▸ mem_insert_self _ _)
    have hb : Cube.below (insert i Y) i = Cube.below Y i := Cube.below_insert_of_le le_rfl
    have hc : (insert i Y).card = Y.card + 1 := card_insert_of_notMem hp
    rw [hb] at hw
    rw [hc]
    simp only [hne, decide_false]
    refine ⟨?_, ?_, ?_⟩
    · symm; rw [decide_eq_false_iff_not]; omega
    · push_cast; omega
    · push_cast; omega

/-- The upward pair list restricted to edges incident to `S`, and the orientation list. -/
lemma incident_eq (S : Finset (Fin m)) :
    Schedule.incident (Schedule.upEdges m) S =
      ((ScheduleProofs.keySorted m).filter
        (fun p => decide (p.1 = S ∨ insert p.2 p.1 = S))).map (fun p => decide (p.1 = S)) := by
  rw [Schedule.incident, ScheduleProofs.upEdges_eq, List.filterMap_map]
  have : (Schedule.orient S ∘ fun p : Finset (Fin m) × Fin m =>
      (⟨p.1, p.2, true⟩ : Algebra.Edge (Fin m))) =
      fun p => if p.1 = S then some true else if insert p.2 p.1 = S then some false
        else none := by
    funext p; simp [Schedule.orient, Algebra.Edge.dst]
  rw [this, filterMap_two]

theorem runs_le_range_proof (S : Finset (Fin m)) :
    (Schedule.runs (Schedule.upEdges m) S : ℤ) ≤
      2 * (Schedule.walkMax m S - Schedule.walkMin m S + 2) := by
  set L := (ScheduleProofs.keySorted m).filter
    (fun p => decide (p.1 = S ∨ insert p.2 p.1 = S))
  have hL : ∀ p ∈ L, p.2 ∉ p.1 ∧ (p.1 = S ∨ insert p.2 p.1 = S) := by
    intro p hp
    rw [List.mem_filter] at hp
    exact ⟨ScheduleProofs.mem_keySorted.1 hp.1, by simpa using hp.2⟩
  have hks : (ScheduleProofs.keySorted m).Pairwise
      (fun p q => Cube.upKey p.1 p.2 < Cube.upKey q.1 q.2) := by
    have h := upPairList_pairwise (m := m)
    rw [← ScheduleProofs.keySorted_eq] at h
    exact h
  have hsorted : L.Pairwise (fun p q => Cube.upKey p.1 p.2 < Cube.upKey q.1 q.2) :=
    hks.sublist List.filter_sublist
  have hmap : L.map (fun p => decide (p.1 = S)) =
      (L.map tKey).map (orientOf S.card) := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    exact (incident_facts S (hL p hp).1 (hL p hp).2).1
  have h1 : Schedule.runs (Schedule.upEdges m) S ≤ (L.map tKey).toFinset.card := by
    rw [Schedule.runs, length_destutter, incident_eq, hmap]
    refine (nruns_map_le _ _).trans (nruns_le_card _ ?_)
    rw [List.pairwise_map]
    exact hsorted.imp fun h => tKey_le_of_lt h
  have h2 : (L.map tKey).toFinset ⊆ Icc (2 * (Schedule.walkMin m S - S.card))
      (2 * (Schedule.walkMax m S - S.card + 1) + 1) := by
    intro t ht
    simp only [List.mem_toFinset, List.mem_map] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    obtain ⟨-, h1, h2⟩ := incident_facts S (hL p hp).1 (hL p hp).2
    exact mem_Icc.2 ⟨h1, h2⟩
  have h3 := card_le_card h2
  rw [Int.card_Icc] at h3
  have hmm : Schedule.walkMin m S ≤ Schedule.walkMax m S := min'_le_max' _ _
  have : ((2 * (Schedule.walkMax m S - S.card + 1) + 1 + 1 -
      2 * (Schedule.walkMin m S - S.card)).toNat : ℤ) =
      2 * (Schedule.walkMax m S - Schedule.walkMin m S + 2) := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  have h4 : (Schedule.runs (Schedule.upEdges m) S : ℤ) ≤
      ((2 * (Schedule.walkMax m S - S.card + 1) + 1 + 1 -
        2 * (Schedule.walkMin m S - S.card)).toNat : ℤ) := by
    exact_mod_cast h1.trans h3
  rw [this] at h4
  exact h4

/-! ## Reversal -/

theorem runs_down_proof (S : Finset (Fin m)) :
    Schedule.runs (Schedule.downEdges m) S = Schedule.runs (Schedule.upEdges m) S := by
  have hor : ∀ e ∈ Schedule.upEdges m,
      Schedule.orient S (Schedule.Edge.flip e) = (Schedule.orient S e).map not := by
    intro e he
    have hv := ScheduleProofs.upEdges_valid_proof e he
    have hu := ScheduleProofs.upEdges_up_proof e he
    have hd := ScheduleProofs.flip_dst hv
    have hne : e.src ≠ e.dst := by
      unfold Algebra.Edge.Valid at hv
      unfold Algebra.Edge.dst
      simp only [hu, if_true] at hv ⊢
      exact fun h => hv (h ▸ mem_insert_self _ _)
    unfold Schedule.orient
    rw [hd]
    have hs : (Schedule.Edge.flip e).src = e.dst := rfl
    rw [hs]
    by_cases h1 : e.src = S <;> by_cases h2 : e.dst = S
    · exact absurd (h1.trans h2.symm) hne
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [Schedule.runs, Schedule.runs, length_destutter, length_destutter, Schedule.incident,
    Schedule.incident, Schedule.downEdges, List.filterMap_map, List.filterMap_reverse,
    nruns_reverse]
  rw [List.filterMap_congr (fun e he => by simpa using hor e he), ← List.map_filterMap,
    nruns_map_inj (fun a b h => by simpa using h)]

/-! ## The prefix walk over the cube -/

lemma below_le_self (S : Finset (Fin m)) (i : ℕ) : Cube.below S i ≤ i := by
  unfold Cube.below
  calc (S.filter fun y : Fin m => (y : ℕ) < i).card ≤ (range i).card :=
        card_le_card_of_injOn (fun y => (y : ℕ)) (fun y hy => by
          simp only [coe_filter, Set.mem_setOf_eq] at hy; simpa using hy.2)
          (fun a _ b _ h => Fin.ext h)
    _ = i := card_range i

lemma walk_abs_le (S : Finset (Fin m)) (i : ℕ) : |Schedule.walk m S i| ≤ i := by
  rw [walk_eq]; have := below_le_self S i; rw [abs_le]; constructor <;> omega

lemma walk_zero (S : Finset (Fin m)) : Schedule.walk m S 0 = 0 := by
  rw [walk_eq]; unfold Cube.below; simp

lemma below_compl (S : Finset (Fin m)) {i : ℕ} (hi : i ≤ m) :
    Cube.below Sᶜ i + Cube.below S i = i := by
  unfold Cube.below
  have h := card_filter_add_card_filter_not (s := univ.filter fun y : Fin m => (y : ℕ) < i)
    (fun y => y ∈ S)
  rw [filter_filter, filter_filter] at h
  have e1 : univ.filter (fun y : Fin m => (y : ℕ) < i ∧ y ∈ S) =
      S.filter fun y : Fin m => (y : ℕ) < i := by ext; simp [and_comm]
  have e2 : univ.filter (fun y : Fin m => (y : ℕ) < i ∧ y ∉ S) =
      Sᶜ.filter fun y : Fin m => (y : ℕ) < i := by ext; simp [and_comm]
  rw [e1, e2, Fin.card_filter_val_lt, min_eq_right hi] at h
  omega

lemma walk_compl (S : Finset (Fin m)) {i : ℕ} (hi : i ≤ m) :
    Schedule.walk m Sᶜ i = - Schedule.walk m S i := by
  rw [walk_eq, walk_eq]; have := below_compl S hi; omega

/-- `max_i H_i ≥ c`. -/
def Reach (m : ℕ) (S : Finset (Fin m)) (c : ℤ) : Prop := ∃ i ∈ range (m + 1), c ≤ Schedule.walk m S i

instance (S : Finset (Fin m)) (c : ℤ) : Decidable (Reach m S c) := by
  unfold Reach; infer_instance

/-- `f_m(c) = #{S : max_i H_i ≥ c}`. -/
def fcount (m : ℕ) (c : ℤ) : ℕ := ∑ S : Finset (Fin m), if Reach m S c then 1 else 0

/-- `g_m(c) = #{S : H_m ≥ c}`. -/
def gcount (m : ℕ) (c : ℤ) : ℕ := ∑ S : Finset (Fin m), if c ≤ Schedule.walk m S m then 1 else 0

/-! ### Splitting on the first symbol -/

lemma sum_powerset_map {α β γ : Type*} [DecidableEq β] [AddCommMonoid γ] (s : Finset α)
    (e : α ↪ β) (f : Finset β → γ) :
    ∑ u ∈ (s.map e).powerset, f u = ∑ t ∈ s.powerset, f (t.map e) := by
  classical
  have himg : s.powerset.image (fun t => t.map e) = (s.map e).powerset := by
    ext u
    simp only [mem_image, mem_powerset]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact map_subset_map.2 ht
    · intro hu
      refine ⟨s.filter (fun x => e x ∈ u), filter_subset _ _, ?_⟩
      ext y
      simp only [mem_map, mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, hx, rfl⟩ := mem_map.1 (hu hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
  rw [← himg, sum_image (fun a _ b _ h => Finset.map_injective e h)]

lemma sum_finset_succ {β : Type*} [AddCommMonoid β] (F : Finset (Fin (m + 1)) → β) :
    ∑ S, F S = ∑ S : Finset (Fin m),
      (F (S.map (Fin.succEmb m)) + F (insert 0 (S.map (Fin.succEmb m)))) := by
  have huniv : (univ : Finset (Fin (m + 1))) = insert 0 (univ.map (Fin.succEmb m)) := by
    ext x; cases x using Fin.cases <;> simp
  have h0 : (0 : Fin (m + 1)) ∉ univ.map (Fin.succEmb m) := by simp
  rw [← Finset.powerset_univ, huniv, Finset.sum_powerset_insert h0, sum_powerset_map,
    sum_powerset_map, Finset.powerset_univ, ← Finset.sum_add_distrib]

lemma below_map (S : Finset (Fin m)) (j : ℕ) :
    Cube.below (S.map (Fin.succEmb m)) (j + 1) = Cube.below S j := by
  unfold Cube.below
  rw [Finset.filter_map, card_map]
  congr 1
  apply filter_congr
  intro y _
  simp

lemma below_insert_zero (S : Finset (Fin m)) (j : ℕ) :
    Cube.below (insert 0 (S.map (Fin.succEmb m))) (j + 1) = Cube.below S j + 1 := by
  rw [Cube.below_insert_of_lt (by simp) (by simp), below_map]

lemma walk_map (S : Finset (Fin m)) (j : ℕ) :
    Schedule.walk (m + 1) (S.map (Fin.succEmb m)) (j + 1) = Schedule.walk m S j - 1 := by
  rw [walk_eq, walk_eq, below_map]; push_cast; ring

lemma walk_insert_zero (S : Finset (Fin m)) (j : ℕ) :
    Schedule.walk (m + 1) (insert 0 (S.map (Fin.succEmb m))) (j + 1) =
      Schedule.walk m S j + 1 := by
  rw [walk_eq, walk_eq, below_insert_zero]; push_cast; ring

lemma reach_succ_iff {S' : Finset (Fin (m + 1))} {S : Finset (Fin m)} {c d : ℤ}
    (hw : ∀ j, Schedule.walk (m + 1) S' (j + 1) = Schedule.walk m S j + d) :
    Reach (m + 1) S' c ↔ c ≤ 0 ∨ Reach m S (c - d) := by
  unfold Reach
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | zero => left; simpa [walk_zero] using h
    | succ j =>
      right
      refine ⟨j, mem_range.2 (by simpa using hi), ?_⟩
      rw [hw] at h; omega
  · rintro (h | ⟨j, hj, h⟩)
    · exact ⟨0, by simp, by rw [walk_zero]; exact h⟩
    · refine ⟨j + 1, mem_range.2 (by simpa using hj), ?_⟩
      rw [hw]; omega

lemma fcount_succ (c : ℤ) (hc : 1 ≤ c) :
    fcount (m + 1) c = fcount m (c + 1) + fcount m (c - 1) := by
  unfold fcount
  rw [sum_finset_succ, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [if_congr (reach_succ_iff (d := -1) (fun j => by rw [walk_map]; ring)) rfl rfl,
    if_congr (reach_succ_iff (d := 1) (fun j => walk_insert_zero S j)) rfl rfl]
  have : ¬ c ≤ 0 := by omega
  simp only [this, false_or, sub_neg_eq_add]

lemma gcount_succ (c : ℤ) : gcount (m + 1) c = gcount m (c + 1) + gcount m (c - 1) := by
  unfold gcount
  rw [sum_finset_succ, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [walk_map, walk_insert_zero]
  congr 1 <;> apply if_congr _ rfl rfl <;> constructor <;> intro h <;> omega

lemma fcount_zero : fcount m 0 = 2 ^ m := by
  unfold fcount
  rw [Finset.sum_eq_card_nsmul (b := 1) (fun S _ => if_pos ⟨0, by simp, by rw [walk_zero]⟩)]
  simp [Fintype.card_finset]

lemma sum_compl_eq {β : Type*} [AddCommMonoid β] (F : Finset (Fin m) → β) :
    ∑ S, F Sᶜ = ∑ S, F S :=
  Fintype.sum_bijective _ compl_bijective _ _ (fun _ => rfl)

lemma gcount_zero_add_one : gcount m 0 + gcount m 1 = 2 ^ m := by
  unfold gcount
  rw [← sum_compl_eq (fun S => if (1 : ℤ) ≤ Schedule.walk m S m then 1 else 0)]
  simp only [walk_compl _ le_rfl]
  rw [← Finset.sum_add_distrib]
  have : ∀ S : Finset (Fin m), ((if (0 : ℤ) ≤ Schedule.walk m S m then 1 else 0) +
      if (1 : ℤ) ≤ -Schedule.walk m S m then 1 else 0) = 1 := by
    intro S; split_ifs <;> omega
  simp only [this, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul,
    mul_one]

/-- **Reflection principle**: `f_m(c) = g_m(c) + g_m(c+1)` for `c ≥ 1`. -/
theorem fcount_eq : ∀ (m : ℕ) (c : ℤ), 1 ≤ c → fcount m c = gcount m c + gcount m (c + 1) := by
  intro m
  induction m with
  | zero =>
    intro c hc
    have hf : fcount 0 c = 0 := by
      unfold fcount
      refine sum_eq_zero fun S _ => if_neg ?_
      rintro ⟨i, hi, h⟩
      have hi0 : i = 0 := by simpa using hi
      subst hi0; rw [walk_zero] at h; omega
    have hg : ∀ c : ℤ, 1 ≤ c → gcount 0 c = 0 := by
      intro c hc
      unfold gcount
      refine sum_eq_zero fun S _ => if_neg ?_
      rw [walk_zero]; omega
    rw [hf, hg c hc, hg (c + 1) (by omega)]
  | succ m ih =>
    intro c hc
    rw [fcount_succ c hc, gcount_succ, gcount_succ, ih (c + 1) (by omega)]
    have h2 : fcount m (c - 1) = gcount m (c - 1) + gcount m c := by
      rcases eq_or_lt_of_le hc with rfl | h
      · rw [show (1 : ℤ) - 1 = 0 by norm_num, fcount_zero, gcount_zero_add_one]
      · rw [ih (c - 1) (by omega), sub_add_cancel]
    rw [h2, show c + 1 + 1 = c + 2 by ring, show c + 1 - 1 = c by ring]
    omega

lemma gcount_mono (c : ℤ) : gcount m (c + 1) ≤ gcount m c := by
  unfold gcount
  refine sum_le_sum fun S _ => ?_
  split_ifs <;> omega

/-- `∑_S H_m² = m 2^m`. -/
theorem sum_walk_sq : ∀ m : ℕ, ∑ S : Finset (Fin m), Schedule.walk m S m ^ 2 = m * 2 ^ m := by
  intro m
  induction m with
  | zero => simp [walk_zero]
  | succ m ih =>
    rw [sum_finset_succ]
    simp only [walk_map, walk_insert_zero]
    have : ∀ S : Finset (Fin m), (Schedule.walk m S m - 1) ^ 2 + (Schedule.walk m S m + 1) ^ 2 =
        2 * Schedule.walk m S m ^ 2 + 2 := by intro S; ring
    simp only [this, sum_add_distrib, ← mul_sum, ih, sum_const, card_univ, Fintype.card_finset,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

/-- `∑_S |H_m| ≤ 2^m (⌊√m⌋ + 1)` by Cauchy–Schwarz. -/
theorem sum_abs_walk_le (m : ℕ) :
    ∑ S : Finset (Fin m), |Schedule.walk m S m| ≤ 2 ^ m * (Nat.sqrt m + 1) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Finset (Fin m)))
    (fun S => |Schedule.walk m S m|) (fun _ => (1 : ℤ))
  simp only [mul_one, sq_abs, one_pow, sum_const, card_univ, Fintype.card_finset,
    Fintype.card_fin, nsmul_eq_mul, sum_walk_sq] at cs
  have hs : (m : ℤ) < (Nat.sqrt m + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' m
  have hpos : (0 : ℤ) < 2 ^ m := by positivity
  have : (∑ S : Finset (Fin m), |Schedule.walk m S m|) ^ 2 < (2 ^ m * (Nat.sqrt m + 1)) ^ 2 := by
    calc _ ≤ (m : ℤ) * 2 ^ m * 2 ^ m := by push_cast at cs; linarith
      _ < (Nat.sqrt m + 1) ^ 2 * 2 ^ m * 2 ^ m := by
          apply mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hs hpos) hpos
      _ = _ := by ring
  exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) this).le

/-- Levels `1 ≤ c ≤ m` reached from above / below. -/
def upLevels (S : Finset (Fin m)) : ℕ := ((Icc (1 : ℤ) m).filter fun c => Reach m S c).card

lemma walkMax_le (S : Finset (Fin m)) : Schedule.walkMax m S ≤ upLevels S := by
  obtain ⟨i, hi, he⟩ := mem_image.1 (max'_mem ((range (m + 1)).image (Schedule.walk m S))
    (by simp))
  rw [Schedule.walkMax, ← he]
  rcases le_or_gt (Schedule.walk m S i) 0 with h | h
  · exact h.trans (Nat.cast_nonneg _)
  · have hle : Schedule.walk m S i ≤ m := by
      have := walk_abs_le S i; rw [abs_le] at this; simp at hi; omega
    have hsub : Icc 1 (Schedule.walk m S i) ⊆ (Icc (1 : ℤ) m).filter fun c => Reach m S c := by
      intro c hc
      rw [mem_Icc] at hc
      exact mem_filter.2 ⟨mem_Icc.2 ⟨hc.1, hc.2.trans hle⟩, ⟨i, hi, hc.2⟩⟩
    have := card_le_card hsub
    rw [Int.card_Icc] at this
    unfold upLevels
    have h' : ((Schedule.walk m S i + 1 - 1).toNat : ℤ) = Schedule.walk m S i := by
      rw [add_sub_cancel_right, Int.toNat_of_nonneg h.le]
    rw [← h']; exact_mod_cast this

lemma neg_walkMin_le (S : Finset (Fin m)) : -Schedule.walkMin m S ≤ upLevels Sᶜ := by
  have h := walkMax_le Sᶜ
  have : Schedule.walkMax m Sᶜ = -Schedule.walkMin m S := by
    have himg : (range (m + 1)).image (Schedule.walk m Sᶜ) =
        ((range (m + 1)).image (Schedule.walk m S)).image (fun z => -z) := by
      rw [image_image]
      refine image_congr fun i hi => ?_
      simp only [Function.comp_apply]
      exact walk_compl S (by simp at hi; omega)
    unfold Schedule.walkMax Schedule.walkMin
    simp only [himg]
    apply le_antisymm
    · apply max'_le
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
      exact neg_le_neg (min'_le _ _ hw)
    · apply le_max'
      exact mem_image.2 ⟨_, min'_mem _ _, rfl⟩
  rw [this] at h; exact h

lemma sum_upLevels : (∑ S : Finset (Fin m), (upLevels S : ℤ)) ≤
    2 * ∑ S : Finset (Fin m), |Schedule.walk m S m| := by
  have h1 : (∑ S : Finset (Fin m), (upLevels S : ℤ)) = ∑ c ∈ Icc (1 : ℤ) m, (fcount m c : ℤ) := by
    unfold upLevels fcount
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  have h2 : ∀ c ∈ Icc (1 : ℤ) m, (fcount m c : ℤ) ≤ 2 * gcount m c := by
    intro c hc
    rw [fcount_eq m c (mem_Icc.1 hc).1]
    have := gcount_mono (m := m) c
    push_cast; omega
  have h3 : (∑ c ∈ Icc (1 : ℤ) m, (gcount m c : ℤ)) ≤ ∑ S : Finset (Fin m), |Schedule.walk m S m| := by
    unfold gcount
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    refine sum_le_sum fun S _ => ?_
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Icc (1 : ℤ) m).filter (fun c => c ≤ Schedule.walk m S m) ⊆
        Icc 1 |Schedule.walk m S m| := by
      intro c hc
      simp only [mem_filter, mem_Icc] at hc
      exact mem_Icc.2 ⟨hc.1.1, hc.2.trans (le_abs_self _)⟩
    have := card_le_card hsub
    rw [Int.card_Icc, add_sub_cancel_right, ] at this
    have h' : ((|Schedule.walk m S m|).toNat : ℤ) = |Schedule.walk m S m| :=
      Int.toNat_of_nonneg (abs_nonneg _)
    rw [← h']; exact_mod_cast this
  rw [h1]
  calc (∑ c ∈ Icc (1 : ℤ) m, (fcount m c : ℤ)) ≤ ∑ c ∈ Icc (1 : ℤ) m, 2 * (gcount m c : ℤ) :=
        sum_le_sum h2
    _ = 2 * ∑ c ∈ Icc (1 : ℤ) m, (gcount m c : ℤ) := by rw [mul_sum]
    _ ≤ _ := by linarith

/-- **Total runs over the cube.** -/
theorem total_runs_proof :
    ∑ S : Finset (Fin m), Schedule.runs (Schedule.upEdges m) S ≤
      2 ^ m * (8 * Nat.sqrt m + 12) := by
  have hloc : ∀ S : Finset (Fin m), (Schedule.runs (Schedule.upEdges m) S : ℤ) ≤
      2 * ((upLevels S : ℤ) + upLevels Sᶜ + 2) := by
    intro S
    have := runs_le_range_proof S
    have := walkMax_le S
    have := neg_walkMin_le S
    linarith
  have hsum : (∑ S : Finset (Fin m), (Schedule.runs (Schedule.upEdges m) S : ℤ)) ≤
      ∑ S : Finset (Fin m), 2 * ((upLevels S : ℤ) + upLevels Sᶜ + 2) := sum_le_sum fun S _ => hloc S
  have hc : (∑ S : Finset (Fin m), (upLevels Sᶜ : ℤ)) = ∑ S : Finset (Fin m), (upLevels S : ℤ) :=
    sum_compl_eq (fun S => (upLevels S : ℤ))
  simp only [mul_add, sum_add_distrib, ← mul_sum, hc, sum_const, card_univ, Fintype.card_finset,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hu := sum_upLevels (m := m)
  have ha := sum_abs_walk_le m
  have : (∑ S : Finset (Fin m), (Schedule.runs (Schedule.upEdges m) S : ℤ)) ≤
      2 ^ m * (8 * Nat.sqrt m + 12) := by
    push_cast at hsum ⊢; nlinarith
  exact_mod_cast this

end Cube.RunsProofs


