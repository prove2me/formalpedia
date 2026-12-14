-- Prove2me | Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
-- name    : DSubmissionMultiscalePlanCanList
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:47:42.010654+00:00
-- url     : https://prove2.me/theorems/6fa5b365-e644-5de6-aee9-0148f1cb8f2f
-- title:
--   D module Submission.Multiscale.PlanCanList
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b6.hex_cc.Def_DSubmissionCompilerLayout
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false

/-! # Lists as tapes in the `Can`/`Bench` framework

Generic infrastructure for the multiscale planner tables (research note
`notes/multiscale-planner-can.md`, "Lists without list primitives").

The planner tables are Lean `List`s built with `filter`, `map`, `flatMap`, `filterMap`,
`dedup` and `find?`/`findIdx?`/`idxOf`. A RAM has no list primitive, so each table becomes
the tape `ofList z L` of its elements. This file gives

1. **pure normal forms** (section `Pure`): every such list is `((range N).filter P).map g`
   for a decidable index predicate `P` and an index map `g`
   (`filterMap_eq_map_filter`, `flatMap_filterMap_range`, `flatMap_filter_map_range`,
   `filter_eq_filter_range`, `dedup_eq_filter_range`); searches are `find?` over a range
   (`findIdx?_eq_find?_range`, `idxOf_eq_find?_range`); the tape of a filtered range is a
   `Tape.tab` over the kept indices (`ofList_filter_map`, `kept_spec`, `kept_rank`);
2. **`Dry`-layer derivations** (section `Derivations`): given derivations of a word
   `pv i j` deciding `P i j` and of `g i j` on the scan bench `b.scan n`, the tape of
   `((range (n i)).filter (P i)).map (g i)` (`filter_dry`, an append-copy loop, `O(n²)`
   steps), the count (`count_grain`) and the first hit encoded as `(found, index)`
   (`find_dry`, `findD_grain`). `Makes`-layer corollaries take a `Study` (`filter_makes`,
   `count_digit`, `find_makes`);
3. a closed demo: the tape of `(List.range N).filter (· % 3 = 0)` (`demo_program`).
-/

namespace Multiscale.PlanCanList
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty

/-! ## Pure list normal forms -/

section Pure
variable {α β : Type*}

/-- The tape of a list; reads past the end give `z`. -/
def ofList (z : α) (L : List α) : Tape α := Tape.tab L.length fun e => L.getD e z

theorem tab_congr {n : ℕ} {f g : ℕ → α} (h : ∀ e, e < n → f e = g e) :
    Tape.tab n f = Tape.tab n g := by
  unfold Tape.tab; congr 1; funext i; exact h i.1 i.2

@[simp] theorem ofList_len (z : α) (L : List α) : (ofList z L).len = L.length := rfl

theorem getD_of_le {L : List α} {e : ℕ} (z : α) (h : L.length ≤ e) : L.getD e z = z := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem ofList_look (z : α) (L : List α) (e : ℕ) : (ofList z L).look e z = L.getD e z := by
  rw [ofList, Tape.look_tab]; split_ifs with h
  · rfl
  · exact (getD_of_le z (by omega)).symm

theorem ofList_nil (z : α) : ofList z ([] : List α) = Tape.tab 0 fun _ => z :=
  tab_congr fun _ h => absurd h (Nat.not_lt_zero _)

/-- Appending one element: copy the old tape and write the new last entry. -/
theorem ofList_concat (z : α) (L : List α) (x : α) :
    ofList z (L ++ [x]) = Tape.tab (L.length+1) fun e =>
      if (if e < L.length then 1 else 0) = 0 then x else (ofList z L).look e z := by
  rw [show ofList z (L ++ [x]) = Tape.tab (L.length+1) fun e => (L ++ [x]).getD e z by
    simp [ofList]]
  refine tab_congr fun e he => ?_
  rw [ofList_look]
  by_cases h : e < L.length
  · rw [if_pos h, if_neg one_ne_zero, DigitArith.getD_append_left _ _ _ h]
  · obtain rfl : e = L.length := by omega
    rw [if_neg h, if_pos rfl]
    simpa using DigitArith.getD_append_right L [x] z 0

theorem filter_range_succ (P : ℕ → Bool) (j : ℕ) :
    (List.range (j+1)).filter P = (List.range j).filter P ++ if P j then [j] else [] := by
  rw [List.range_succ, List.filter_append]; cases h : P j <;> simp [h]

theorem map_filter_range_succ (P : ℕ → Bool) (g : ℕ → α) (j : ℕ) :
    ((List.range (j+1)).filter P).map g =
      if P j then ((List.range j).filter P).map g ++ [g j] else ((List.range j).filter P).map g := by
  rw [filter_range_succ]; cases h : P j <;> simp [h]

theorem countP_range_succ (P : ℕ → Bool) (j : ℕ) :
    (List.range (j+1)).countP P = (List.range j).countP P + if P j then 1 else 0 := by
  rw [List.range_succ, List.countP_append]; cases h : P j <;> simp [h]

theorem countP_range_le (P : ℕ → Bool) (j : ℕ) : (List.range j).countP P ≤ j := by
  simpa using List.countP_le_length (p := P) (l := List.range j)

theorem countP_range_mono (P : ℕ → Bool) {a b : ℕ} (h : a ≤ b) :
    (List.range a).countP P ≤ (List.range b).countP P := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [countP_range_succ]; omega

theorem length_filter_range (N : ℕ) (P : ℕ → Bool) :
    ((List.range N).filter P).length = (List.range N).countP P :=
  List.countP_eq_length_filter.symm

/-- The `e`-th kept index of `range N` under `P` (0 past the end). -/
def kept (N : ℕ) (P : ℕ → Bool) (e : ℕ) : ℕ := ((List.range N).filter P).getD e 0

theorem getD_map {L : List α} (g : α → β) (z : β) (d : α) {e : ℕ} (h : e < L.length) :
    (L.map g).getD e z = g (L.getD e d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- **The tape of a filtered, mapped range** is a `Tape.tab` over the kept indices. -/
theorem ofList_filter_map (z : α) (N : ℕ) (P : ℕ → Bool) (g : ℕ → α) :
    ofList z (((List.range N).filter P).map g) =
      Tape.tab ((List.range N).countP P) fun e => g (kept N P e) := by
  unfold ofList
  rw [List.length_map, length_filter_range]
  exact tab_congr fun e he => getD_map g z 0 (by rwa [length_filter_range])

/-- A mapped range (no filter) is a plain `Tape.tab`, i.e. `arrayG`/`arrayM` directly. -/
theorem ofList_map_range (z : α) (N : ℕ) (g : ℕ → α) :
    ofList z ((List.range N).map g) = Tape.tab N g := by
  unfold ofList
  rw [List.length_map, List.length_range]
  exact tab_congr fun e he => by
    rw [getD_map g z 0 (by simpa using he)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_range he]

theorem kept_succ_of_lt (N : ℕ) (P : ℕ → Bool) {e : ℕ} (he : e < (List.range N).countP P) :
    kept (N+1) P e = kept N P e := by
  unfold kept; rw [filter_range_succ]
  exact DigitArith.getD_append_left _ _ _ (by rwa [length_filter_range])

theorem kept_succ_last (N : ℕ) (P : ℕ → Bool) (hP : P N = true) :
    kept (N+1) P ((List.range N).countP P) = N := by
  unfold kept; rw [filter_range_succ, if_pos hP, ← length_filter_range]
  simpa using DigitArith.getD_append_right ((List.range N).filter P) [N] 0 0

/-- The `e`-th kept index is a kept index below `N` with exactly `e` kept indices below it. -/
theorem kept_spec (N : ℕ) (P : ℕ → Bool) (e : ℕ) (he : e < (List.range N).countP P) :
    kept N P e < N ∧ P (kept N P e) = true ∧ (List.range (kept N P e)).countP P = e := by
  induction N generalizing e with
  | zero => simp at he
  | succ N ih =>
    rw [countP_range_succ] at he
    rcases Nat.lt_or_ge e ((List.range N).countP P) with h | h
    · rw [kept_succ_of_lt N P h]
      obtain ⟨h1, h2, h3⟩ := ih e h
      exact ⟨by omega, h2, h3⟩
    · cases hPN : P N with
      | false => simp [hPN] at he; omega
      | true =>
        simp only [hPN, if_true] at he
        obtain rfl : e = (List.range N).countP P := by omega
        rw [kept_succ_last N P hPN]
        exact ⟨by omega, hPN, rfl⟩

/-- Conversely a kept index `i` is the `rank i`-th kept index. -/
theorem kept_rank (N : ℕ) (P : ℕ → Bool) {i : ℕ} (hi : i < N) (hP : P i = true) :
    kept N P ((List.range i).countP P) = i := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_or_ge i N with h | h
    · have h1 := countP_range_succ P i
      rw [if_pos hP] at h1
      have h2 := countP_range_mono P (by omega : i + 1 ≤ N)
      rw [kept_succ_of_lt N P (by omega), ih h]
    · obtain rfl : i = N := by omega
      exact kept_succ_last _ P hP

theorem map_getD_range (L : List α) (d : α) :
    (List.range L.length).map (fun i => L.getD i d) = L :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- A filter of a stored list is a filter of its index range. -/
theorem filter_eq_filter_range (L : List α) (d : α) (p : α → Bool) :
    L.filter p = ((List.range L.length).filter fun i => p (L.getD i d)).map fun i => L.getD i d := by
  conv_lhs => rw [← map_getD_range L d]
  rw [List.filter_map]; rfl

/-- `filterMap` is `filter` then `map`. -/
theorem filterMap_eq_map_filter (f : α → Option β) (z : β) (l : List α) :
    l.filterMap f = (l.filter fun x => (f x).isSome).map fun x => (f x).getD z := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : f x <;> simp [List.filterMap_cons, List.filter_cons, h, ih]

theorem map_filter_eq_filterMap (p : α → Bool) (g : α → β) (l : List α) :
    (l.filter p).map g = l.filterMap fun x => if p x then some (g x) else none := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [List.filter_cons, List.filterMap_cons, h, ih]

/-- **`flatMap` with a fixed-length inner range** is one `filterMap` over the product range,
with outer index `k / M` and inner index `k % M`. -/
theorem flatMap_filterMap_range (l : List α) (d : α) (M : ℕ) (h : α → ℕ → Option β) :
    l.flatMap (fun x => (List.range M).filterMap (h x)) =
      (List.range (l.length * M)).filterMap fun k => h (l.getD (k / M) d) (k % M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · induction l with
    | nil => rfl
    | cons x l ih => simpa using ih
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm _ M, List.range_add,
      List.filterMap_append, List.filterMap_map]
    congr 1
    · refine List.filterMap_congr fun k hk => ?_
      have hk : k < M := List.mem_range.1 hk
      simp [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
    · refine List.filterMap_congr fun k _ => ?_
      have e1 : (M + k) / M = k / M + 1 := by rw [Nat.add_comm, Nat.add_div_right _ hM]
      simp [e1, Nat.add_mod_left]

/-- `flatMap` of filtered, mapped inner ranges of fixed length `M` is a filter/map of the
product range `range (l.length * M)`. -/
theorem flatMap_filter_map_range (l : List α) (d : α) (M : ℕ) (p : α → ℕ → Bool)
    (g : α → ℕ → β) :
    l.flatMap (fun x => ((List.range M).filter (p x)).map (g x)) =
      ((List.range (l.length * M)).filter fun k => p (l.getD (k / M) d) (k % M)).map
        fun k => g (l.getD (k / M) d) (k % M) := by
  simp only [map_filter_eq_filterMap]
  exact flatMap_filterMap_range l d M fun x i => if p x i then some (g x i) else none

section Dedup

/-- "No later index carries the same value": Mathlib's `dedup = pwFilter (≠)` keeps the
*last* occurrence of each value. -/
def lastOcc (l : List α) (d : α) (i : ℕ) : Prop :=
  ∀ j, i < j → j < l.length → l.getD j d ≠ l.getD i d

theorem lastOcc_succ (a : α) (l : List α) (d : α) (i : ℕ) :
    lastOcc (a :: l) d (i+1) ↔ lastOcc l d i := by
  constructor
  · intro h j h1 h2
    simpa using h (j+1) (by omega) (by simp; omega)
  · intro h j h1 h2
    obtain ⟨j, rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
    simpa using h j (by omega) (by simp at h2; omega)

theorem lastOcc_zero (a : α) (l : List α) (d : α) : lastOcc (a :: l) d 0 ↔ a ∉ l := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro h ⟨j, hj, rfl⟩
    have := h (j+1) (by omega) (by simp; omega)
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
  · intro h j h1 h2 heq
    obtain ⟨j, rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
    have hj : j < l.length := by simp at h2; omega
    exact h ⟨j, hj, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using heq⟩

variable [DecidableEq α]

/-- The `lastOcc` test as a count, which is what a RAM loop computes. -/
theorem lastOcc_iff_count (l : List α) (d : α) (i : ℕ) :
    lastOcc l d i ↔ (List.range l.length).countP
      (fun j => decide (i < j) && decide (l.getD j d = l.getD i d)) = 0 := by
  rw [List.countP_eq_zero]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq, not_and]
  exact ⟨fun h j hj hij => h j hij hj, fun h j hij hj => h j hj hij⟩

instance (l : List α) (d : α) : DecidablePred (lastOcc l d) :=
  fun i => decidable_of_iff _ (lastOcc_iff_count l d i).symm

/-- **`dedup` as a filter of indices**: keep index `i` iff no later index has an equal value. -/
theorem dedup_eq_filter_range (l : List α) (d : α) :
    l.dedup = ((List.range l.length).filter fun i => decide (lastOcc l d i)).map
      fun i => l.getD i d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have e1 : (List.range l.length).filter ((fun i => decide (lastOcc (a :: l) d i)) ∘ Nat.succ) =
        (List.range l.length).filter fun i => decide (lastOcc l d i) :=
      List.filter_congr fun i _ => by
        simp only [Function.comp_apply, Nat.succ_eq_add_one]
        exact decide_eq_decide.2 (lastOcc_succ a l d i)
    rw [e1]
    by_cases ha : a ∈ l
    · rw [List.dedup_cons_of_mem ha, if_neg (by simpa using (lastOcc_zero a l d).not.2 (by simpa using ha)),
        ih, List.map_map]
      rfl
    · rw [List.dedup_cons_of_notMem ha, if_pos (decide_eq_true ((lastOcc_zero a l d).2 ha)),
        ih, List.map_cons, List.map_map]
      rfl

end Dedup

/-- `findIdx?` of a stored list is a `find?` over its index range. -/
theorem findIdx?_eq_find?_range (q : α → Bool) (l : List α) (d : α) :
    l.findIdx? q = (List.range l.length).find? fun i => q (l.getD i d) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.findIdx?_cons, ih, List.length_cons, List.range_succ_eq_map, List.find?_cons,
      List.find?_map]
    simp only [Function.comp_def, List.getD_cons_succ, List.getD_cons_zero]
    cases q x <;> rfl

theorem idxOf_eq_find?_range [BEq α] (x : α) (l : List α) (d : α) :
    l.idxOf x = ((List.range l.length).find? fun i => l.getD i d == x).getD l.length := by
  rw [List.idxOf, List.findIdx_eq_getD_findIdx?, findIdx?_eq_find?_range _ _ d]

/-- `Option ℕ` as a pair of words `(found, index)`. -/
def optEnc : Option ℕ → ℕ × ℕ
  | none => (0, 0)
  | some k => (1, k)

theorem find?_range_succ (P : ℕ → Bool) (j : ℕ) :
    (List.range (j+1)).find? P = ((List.range j).find? P).or (if P j then some j else none) := by
  rw [List.range_succ, List.find?_append]; cases h : P j <;> simp [h]

theorem optEnc_find_succ (P : ℕ → Bool) (j : ℕ) :
    optEnc ((List.range (j+1)).find? P) =
      if (optEnc ((List.range j).find? P)).1 = 0 then (if P j then (1, j) else (0, 0))
      else optEnc ((List.range j).find? P) := by
  rw [find?_range_succ]
  cases (List.range j).find? P <;> cases P j <;> simp [optEnc]

theorem optEnc_find_fst_le (P : ℕ → Bool) (j : ℕ) : (optEnc ((List.range j).find? P)).1 ≤ 1 := by
  cases (List.range j).find? P <;> simp [optEnc]

theorem optEnc_find_snd_lt (P : ℕ → Bool) (j : ℕ) : (optEnc ((List.range j).find? P)).2 ≤ j := by
  cases h : (List.range j).find? P with
  | none => simp [optEnc]
  | some k => exact (List.mem_range.1 (List.mem_of_find?_eq_some h)).le

theorem find?_getD_eq (P : ℕ → Bool) (N : ℕ) :
    ((List.range N).find? P).getD N =
      if (optEnc ((List.range N).find? P)).1 = 0 then N else (optEnc ((List.range N).find? P)).2 := by
  cases (List.range N).find? P <;> simp [optEnc]

end Pure

/-! ## Derivations in the `Dry` layer -/

noncomputable section Derivations
universe U
variable {m : Bool} {ι : Type U} {b : Bench m ι} {S n : ι → ℕ} {t : Ty}
open Bench

/-- The filter loop state after `j` steps. -/
def filterState (P : ι → ℕ → Bool) (g : ι → ℕ → T t) (i : ι) (j : ℕ) : T (a t) :=
  ofList t.blank (((List.range j).filter (P i)).map (g i))

theorem filterState_len (P : ι → ℕ → Bool) (g : ι → ℕ → T t) (i : ι) (j : ℕ) :
    (filterState P g i j).len ≤ j := by
  simpa [filterState] using List.length_filter_le (P i) (List.range j)

theorem filterState_succ (P : ι → ℕ → Bool) (v : ℕ) (g : ι → ℕ → T t) (i : ι) (j : ℕ)
    (hP : P i j = true ↔ v ≠ 0) :
    filterState P g i (j+1) = if v = 0 then filterState P g i j else
      Tape.tab ((filterState P g i j).len + 1) fun e =>
        if (if e < (filterState P g i j).len then 1 else 0) = 0 then g i j
        else (filterState P g i j).look e t.blank := by
  unfold filterState
  rw [map_filter_range_succ]
  by_cases hz : v = 0
  · have : P i j = false := by
      cases h : P i j
      · rfl
      · exact absurd (hP.1 h) (by simp [hz])
    rw [if_pos hz, this]; rfl
  · rw [if_neg hz, if_pos (hP.2 hz), ofList_concat]; rfl

/-- A bench over `During n` read by the loop body (`b.climbs`) sees the scan bench. -/
theorem climbs_scan (b : Bench m ι) (n : ι → ℕ) (hn : Small b.size n) (t : Ty)
    (x : ι → ℕ → T t) : (b.climbs n t x).Instant (b.scan n) fun e => e :=
  Instant.select (f := fun e : During n => e) (Instant.climbs b n x)
    (show (b.climbs n t x).Nick During.j from ⟨Can.fst Can.second, hn.during⟩).close

/-- **Generic filter.** If the word `pv i j` decides `P i j` and `g i j` is derivable on the
scan bench, then the tape of `((range (n i)).filter (P i)).map (g i)` is derivable, at cost
polynomial in `S` (an append-copy loop of `n i` steps, each copying at most `n i` entries). -/
theorem filter_dry (hn : b.Grain S n) (hk : Small S n) (P : ι → ℕ → Bool) (pv : During n → ℕ)
    (g : ι → ℕ → T t)
    (hpv : (b.scan n).Dry (fun d => S d.i) w pv)
    (hP : ∀ d : During n, P d.i d.j = true ↔ pv d ≠ 0)
    (hg : (b.scan n).Dry (fun d => S d.i) t fun d => g d.i d.j) :
    b.Dry S (a t) fun i => ofList t.blank (((List.range (n i)).filter (P i)).map (g i)) := by
  let F := filterState P g
  have hs : (b.scan fun _ => 0).Moves (fun _ => 0) t fun _ => t.blank :=
    ⟨Code.blank _ _, 0, 0, fun d => absurd d.hj (Nat.not_lt_zero _)⟩
  have hb0 : b.Moves (fun _ => 0) (a t) fun i => F i 0 :=
    (arrayNow (t := t) (Nick.wc 0) (fun _ _ => t.blank) hs).congr fun i =>
      (ofList_nil t.blank).symm
  let c := b.climbs n (a t) F
  have isc : c.Instant (b.scan n) fun e => e := climbs_scan b n hn.small (a t) F
  have tok : c.Moves (fun _ => 0) (a t) fun e => F e.i e.j := tokenNow (t := a t) b n F
  have hsz : Small c.size fun e => n e.i := hn.small.reindex During.i
  have hle : ∀ e : During n, (F e.i e.j).len + 1 ≤ n e.i := fun e => by
    have h1 : (F e.i e.j).len ≤ e.j := filterState_len P g e.i e.j
    have := e.hj; omega
  have lenN : c.Nick fun e => (F e.i e.j).len :=
    ⟨Moves.len tok (hsz.mono fun e => by have := hle e; omega),
      hsz.mono fun e => by have := hle e; omega⟩
  have lenG := lenN.grain fun e => S e.i
  have len1G : c.Grain (fun e => S e.i) fun e => (F e.i e.j).len + 1 := lenG.add (Grain.wc 1)
  have hk1 : Small (fun e : During n => S e.i) fun e => (F e.i e.j).len + 1 :=
    (hk.reindex During.i).mono hle
  let c2 := c.scan fun e => (F e.i e.j).len + 1
  have i2 : c2.Instant c During.i := Instant.scan c _
  have gc : c.Dry (fun e => S e.i) t fun e => g e.i e.j := Dry.transfer hg isc
  have pc : c.Dry (fun e => S e.i) w fun e => pv e := Dry.transfer hpv isc
  have g2 := Dry.transfer gc i2
  have cmp2 := Grain.cmp (chopG len1G)
    (Grain.transfer (S := fun e : During n => S e.i) (f := During.i) lenG i2)
  have look2 := Dry.look (Moves.dunes (Moves.transfer tok i2) _) (chopG len1G).dry
  have ent := Dry.branch cmp2.dry g2 look2
  have newT := arrayG len1G hk1 (fun e e' => if (if e' < (F e.i e.j).len then 1 else 0) = 0
    then g e.i e.j else (F e.i e.j).look e' t.blank) ent
  have step := Dry.branch pc (Moves.dunes tok _) newT
  have hstep : c.Dry (fun e => S e.i) (a t) fun e => F e.i (e.j+1) :=
    step.congr fun e => (filterState_succ P (pv e) g e.i e.j (hP e)).symm
  exact cycleG hn hk F (Moves.dunes hb0 S) hstep

/-- `filter_dry` in the kept-index form `Tape.tab count (g ∘ kept)`. -/
theorem filter_kept_dry (hn : b.Grain S n) (hk : Small S n) (P : ι → ℕ → Bool) (pv : During n → ℕ)
    (g : ι → ℕ → T t)
    (hpv : (b.scan n).Dry (fun d => S d.i) w pv)
    (hP : ∀ d : During n, P d.i d.j = true ↔ pv d ≠ 0)
    (hg : (b.scan n).Dry (fun d => S d.i) t fun d => g d.i d.j) :
    b.Dry S (a t) fun i => Tape.tab ((List.range (n i)).countP (P i)) fun e =>
      g i (kept (n i) (P i) e) :=
  (filter_dry hn hk P pv g hpv hP hg).congr fun _ => ofList_filter_map _ _ _ _

/-- **Generic count** `countP` over `range (n i)`. -/
theorem count_grain (hn : b.Grain S n) (hk : Small S n) (P : ι → ℕ → Bool) (pv : During n → ℕ)
    (hpv : (b.scan n).Dry (fun d => S d.i) w pv)
    (hP : ∀ d : During n, P d.i d.j = true ↔ pv d ≠ 0) :
    b.Grain S fun i => (List.range (n i)).countP (P i) := by
  let F : ι → ℕ → T w := fun i j => (List.range j).countP (P i)
  let c := b.climbs n w F
  have isc : c.Instant (b.scan n) fun e => e := climbs_scan b n hn.small w F
  have tok : c.Moves (fun _ => 0) w fun e => F e.i e.j := tokenNow (t := w) b n F
  have hsz : Small c.size fun e => n e.i := hn.small.reindex During.i
  have tokN : c.Nick fun e => F e.i e.j :=
    ⟨tok, hsz.mono fun e => (countP_range_le _ _).trans e.hj.le⟩
  have pc : c.Dry (fun e => S e.i) w fun e => pv e := Dry.transfer hpv isc
  have inc : c.Grain (fun e => S e.i) fun e => if pv e = 0 then 0 else 1 :=
    ⟨Dry.branch pc (Dry.wc 0) (Dry.wc 1), (Small.const _ 1).mono fun e => by split <;> omega⟩
  have step := (tokN.grain fun e => S e.i).add inc
  have hstep : c.Dry (fun e => S e.i) w fun e => F e.i (e.j+1) :=
    step.dry.congr fun e => by
      simp only [F, countP_range_succ]
      by_cases hz : pv e = 0
      · have : P e.i e.j = false := by
          cases h : P e.i e.j
          · rfl
          · exact absurd ((hP e).1 h) (by simp [hz])
        simp [hz, this]
      · simp [hz, (hP e).2 hz]
  exact ⟨cycleG hn hk F ((Dry.wc 0).congr fun _ => rfl) hstep,
    hn.small.mono fun i => countP_range_le _ _⟩

/-- **Generic bounded search**: the first `j < n i` with `P i j`, encoded `(found, index)`. -/
theorem find_dry (hn : b.Grain S n) (hk : Small S n) (P : ι → ℕ → Bool) (pv : During n → ℕ)
    (hpv : (b.scan n).Dry (fun d => S d.i) w pv)
    (hP : ∀ d : During n, P d.i d.j = true ↔ pv d ≠ 0) :
    b.Dry S (p w w) fun i => optEnc ((List.range (n i)).find? (P i)) := by
  let F : ι → ℕ → T (p w w) := fun i j => optEnc ((List.range j).find? (P i))
  let c := b.climbs n (p w w) F
  have isc : c.Instant (b.scan n) fun e => e := climbs_scan b n hn.small (p w w) F
  have tok : c.Moves (fun _ => 0) (p w w) fun e => F e.i e.j := tokenNow (t := p w w) b n F
  have cj : c.Moves (fun _ => 0) w During.j := Can.fst Can.second
  have pc : c.Dry (fun e => S e.i) w fun e => pv e := Dry.transfer hpv isc
  have newv : c.Dry (fun e => S e.i) (p w w) fun e => if pv e = 0 then (0, 0) else (1, e.j) :=
    Dry.branch pc ((Dry.wc 0).pair (Dry.wc 0)) ((Dry.wc 1).pair (Moves.dunes cj _))
  have step := Dry.branch (Dry.fst (Moves.dunes tok _)) newv (Moves.dunes tok _)
  have hstep : c.Dry (fun e => S e.i) (p w w) fun e => F e.i (e.j+1) :=
    step.congr fun e => by
      simp only [F, optEnc_find_succ]
      by_cases hz : pv e = 0
      · have : P e.i e.j = false := by
          cases h : P e.i e.j
          · rfl
          · exact absurd ((hP e).1 h) (by simp [hz])
        simp [hz, this]
      · simp [hz, (hP e).2 hz]
  exact cycleG hn hk F ((Dry.wc 0).pair (Dry.wc 0) |>.congr fun _ => rfl) hstep

/-- The search result as one word: the first hit, or `n i` if there is none
(the `idxOf`/`findIdx` convention). -/
theorem findD_grain (hn : b.Grain S n) (hk : Small S n) (P : ι → ℕ → Bool) (pv : During n → ℕ)
    (hpv : (b.scan n).Dry (fun d => S d.i) w pv)
    (hP : ∀ d : During n, P d.i d.j = true ↔ pv d ≠ 0) :
    b.Grain S fun i => ((List.range (n i)).find? (P i)).getD (n i) := by
  have h := find_dry hn hk P pv hpv hP
  refine ⟨(Dry.branch (Dry.fst h) hn.dry (Dry.snd h)).congr fun i => (find?_getD_eq _ _).symm,
    hn.small.mono fun i => ?_⟩
  cases hf : (List.range (n i)).find? (P i) with
  | none => simp
  | some k => exact (List.mem_range.1 (List.mem_of_find?_eq_some hf)).le

/-! ### `Makes`-layer corollaries (ambient measure `S = b.size`, predicate as a `Study`) -/

theorem filter_makes (hn : b.Digit n) (P : ι → ℕ → Bool) (g : ι → ℕ → T t)
    (hP : (b.scan n).Study fun d => P d.i d.j = true)
    (hg : (b.scan n).Makes t fun d => g d.i d.j) :
    b.Makes (a t) fun i => ofList t.blank (((List.range (n i)).filter (P i)).map (g i)) :=
  let ⟨pv, hpv, hiff⟩ := hP
  filter_dry (S := b.size) ⟨hn.run, hn.small⟩ hn.small P pv g hpv.run hiff hg

theorem count_digit (hn : b.Digit n) (P : ι → ℕ → Bool)
    (hP : (b.scan n).Study fun d => P d.i d.j = true) :
    b.Digit fun i => (List.range (n i)).countP (P i) :=
  let ⟨pv, hpv, hiff⟩ := hP
  let h := count_grain (S := b.size) ⟨hn.run, hn.small⟩ hn.small P pv hpv.run hiff
  ⟨h.dry, h.small⟩

theorem find_makes (hn : b.Digit n) (P : ι → ℕ → Bool)
    (hP : (b.scan n).Study fun d => P d.i d.j = true) :
    b.Makes (p w w) fun i => optEnc ((List.range (n i)).find? (P i)) :=
  let ⟨pv, hpv, hiff⟩ := hP
  find_dry (S := b.size) ⟨hn.run, hn.small⟩ hn.small P pv hpv.run hiff

theorem findD_digit (hn : b.Digit n) (P : ι → ℕ → Bool)
    (hP : (b.scan n).Study fun d => P d.i d.j = true) :
    b.Digit fun i => ((List.range (n i)).find? (P i)).getD (n i) :=
  let ⟨pv, hpv, hiff⟩ := hP
  let h := findD_grain (S := b.size) ⟨hn.run, hn.small⟩ hn.small P pv hpv.run hiff
  ⟨h.dry, h.small⟩

end Derivations

/-! ## Demo: the tape of `(List.range N).filter (· % 3 = 0)` -/

section Demo
open Bench

/-- The bench whose input word is `N` itself (ambient measure `N`). -/
abbrev demoBench : Bench false ℕ := ⟨fun N => N, w, fun N => N⟩

theorem demo_dry : demoBench.Dry (fun N => N) (a w) fun N =>
    ofList 0 ((List.range N).filter fun i => i % 3 = 0) := by
  have hn : demoBench.Grain (fun N => N) fun N => N := ⟨Moves.dunes (envNow demoBench) _, Small.self _⟩
  have j := chopG hn
  have pvG := Grain.cmp (j.residue (Grain.wc 3)) (Grain.wc 1)
  have h := filter_dry (t := w) hn (Small.self _) (fun _ i => decide (i % 3 = 0)) _ (fun _ i => i)
    pvG.dry (fun d => by split <;> simp <;> omega) j.dry
  exact h.congr fun N => by simp only [List.map_id']; rfl

/-- **Closed demo.** One fixed RAM program computes the tape of
`(List.range N).filter (· % 3 = 0)` from `N`, with polynomial work and peak. -/
theorem demo_program : ∃ (prog : Prog false w (a w)) (C d e : ℕ), ∀ N : ℕ,
    (run prog N).OK (ofList 0 ((List.range N).filter fun i => i % 3 = 0))
      (C * ((N+2)^d + 1)) ((N+2)^e) := by
  obtain ⟨d, h⟩ := demo_dry
  obtain ⟨prog, C, e, hh⟩ := h.unfold_bound
  exact ⟨prog, C, d, e, hh⟩

end Demo

end Multiscale.PlanCanList


