-- Prove2me | solution 1 for PolyTimeMBLG.Monotone.Alg.chooseOut_crucial
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:38:55.221633+00:00
-- url     : https://prove2.me/submissions/8a3d5c71-eeff-4346-a43b-32931e2244e6

import Mathlib
import Definitions.hex_56.hex_f6.Def_PolyTimeMBLG_Monotone_MinCountGenerator

namespace PolyTimeMBLG.Monotone.Alg.SEMAux
open PolyTimeMBLG.Monotone.Alg

theorem setBit_eq_set (x : List Bool) (j : ℕ) (b : Bool) (hj : j < x.length) :
    setBit x j b = x.set j b := by
  rw [List.set_eq_take_append_cons_drop, if_pos hj]; rfl

theorem setBit_ofFn {n : ℕ} (x : Fin n → Bool) (j : Fin n) (b : Bool) :
    setBit (List.ofFn x) j b = List.ofFn (Function.update x j b) := by
  rw [setBit_eq_set _ _ _ (by simp)]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_set, List.getElem_ofFn, Function.update]
    by_cases h : j.val = i
    · subst h; simp
    · rw [if_neg h, dif_neg]; intro h'; exact h (by rw [← h'])

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    (List.ofFn x).getD j false = x j := by
  simp

theorem mem_ups_ofFn {n : ℕ} (x : Fin n → Bool) (y : List Bool) :
    y ∈ ups (List.ofFn x) ↔ ∃ j : Fin n, x j = false ∧ y = List.ofFn (Function.update x j true) := by
  unfold ups
  simp only [List.mem_map, List.mem_filter, List.mem_range, List.length_ofFn, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  constructor
  · rintro ⟨j, ⟨hj, hx⟩, rfl⟩
    refine ⟨⟨j, hj⟩, ?_, ?_⟩
    · have := getD_ofFn x ⟨j, hj⟩; simp only at this; rw [← this]; exact hx
    · exact setBit_ofFn x ⟨j, hj⟩ true
  · rintro ⟨j, hx, rfl⟩
    refine ⟨j, ⟨j.2, ?_⟩, setBit_ofFn x j true⟩
    rw [getD_ofFn]; exact hx

theorem mem_downs_ofFn {n : ℕ} (x : Fin n → Bool) (y : List Bool) :
    y ∈ downs (List.ofFn x) ↔ ∃ j : Fin n, x j = true ∧ y = List.ofFn (Function.update x j false) := by
  unfold downs
  simp only [List.mem_map, List.mem_filter, List.mem_range, List.length_ofFn]
  constructor
  · rintro ⟨j, ⟨hj, hx⟩, rfl⟩
    refine ⟨⟨j, hj⟩, ?_, ?_⟩
    · have := getD_ofFn x ⟨j, hj⟩; simp only at this; rw [← this]; exact hx
    · exact setBit_ofFn x ⟨j, hj⟩ false
  · rintro ⟨j, hx, rfl⟩
    refine ⟨j, ⟨j.2, ?_⟩, setBit_ofFn x j false⟩
    rw [getD_ofFn]; exact hx

theorem length_of_mem_ups (x y : List Bool) (h : y ∈ ups x) : y.length = x.length := by
  unfold ups at h
  simp only [List.mem_map, List.mem_filter, List.mem_range] at h
  obtain ⟨j, ⟨hj, _⟩, rfl⟩ := h
  rw [setBit_eq_set _ _ _ hj, List.length_set]

theorem length_of_mem_downs (x y : List Bool) (h : y ∈ downs x) : y.length = x.length := by
  unfold downs at h
  simp only [List.mem_map, List.mem_filter, List.mem_range] at h
  obtain ⟨j, ⟨hj, _⟩, rfl⟩ := h
  rw [setBit_eq_set _ _ _ hj, List.length_set]


theorem mem_map_ofFn {n : ℕ} (S : List (Fin n → Bool)) (a : Fin n → Bool) :
    List.ofFn a ∈ S.map List.ofFn ↔ a ∈ S := by
  simp only [List.mem_map, List.ofFn_inj, exists_eq_right]

theorem pickMin_mem_or (hist : List (List Bool)) (d : List Bool) (c : List (List Bool)) :
    pickMin hist d c ∈ c ∨ pickMin hist d c = d := by
  unfold pickMin
  cases h : c.find? (fun y => c.all (fun z => decide (hist.count y ≤ hist.count z))) with
  | none => right; rfl
  | some y => left; exact List.mem_of_find?_eq_some h

theorem pickMin_spec (hist : List (List Bool)) (d : List Bool) (c : List (List Bool))
    (hc : c ≠ []) :
    pickMin hist d c ∈ c ∧ ∀ z ∈ c, hist.count (pickMin hist d c) ≤ hist.count z := by
  classical
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil c hc
  obtain ⟨y, hy, hmin⟩ := c.toFinset.exists_min_image (fun z => hist.count z)
    ⟨a, List.mem_toFinset.2 ha⟩
  unfold pickMin
  cases h : c.find? (fun y => c.all (fun z => decide (hist.count y ≤ hist.count z))) with
  | none =>
    exfalso
    rw [List.find?_eq_none] at h
    have := h y (List.mem_toFinset.1 hy)
    simp only [List.all_eq_true, decide_eq_true_eq] at this
    exact this (fun z hz => hmin z (List.mem_toFinset.2 hz))
  | some w =>
    simp only [Option.getD_some]
    refine ⟨List.mem_of_find?_eq_some h, ?_⟩
    have := List.find?_some h
    simp only [List.all_eq_true, decide_eq_true_eq] at this
    exact this

theorem length_mem_maxCands {n : ℕ} (S : List (Fin n → Bool)) (y : List Bool)
    (h : y ∈ maxCands n (S.map List.ofFn)) : y.length = n := by
  unfold maxCands at h
  rw [List.mem_filter] at h
  rcases List.mem_cons.1 h.1 with h1 | h1
  · rw [h1, List.length_replicate]
  · obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 h1
    obtain ⟨x', _, rfl⟩ := List.mem_map.1 hx
    rw [length_of_mem_downs _ _ hy, List.length_ofFn]

theorem length_mem_safeCands {n : ℕ} (S : List (Fin n → Bool)) (y : List Bool)
    (h : y ∈ safeCands (S.map List.ofFn)) : y.length = n := by
  unfold safeCands at h
  rw [List.mem_filter] at h
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 h.1
  obtain ⟨x', _, rfl⟩ := List.mem_map.1 hx
  rw [length_of_mem_ups _ _ hy, List.length_ofFn]

theorem chooseOut_length' {n : ℕ} (S : List (Fin n → Bool)) (hist : List (List Bool)) :
    (chooseOut n (S.map List.ofFn) hist).length = n := by
  unfold chooseOut
  split_ifs with h
  · rcases pickMin_mem_or hist (List.replicate n true) (maxCands n (S.map List.ofFn)) with h1 | h1
    · exact length_mem_maxCands S _ h1
    · rw [h1, List.length_replicate]
  · cases hc : safeCands (S.map List.ofFn) with
    | nil => rw [hc] at h; simp at h
    | cons a l =>
      have : a ∈ safeCands (S.map List.ofFn) := by rw [hc]; simp
      simp only [List.headD_cons]
      exact length_mem_safeCands S a this


theorem le_update_true {n : ℕ} (x : Fin n → Bool) (j : Fin n) : x ≤ Function.update x j true := by
  intro i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem chooseOut_safe' {n : ℕ} (S : List (Fin n → Bool)) (hist : List (List Bool))
    (h : (safeCands (S.map List.ofFn)).isEmpty = false) :
    ∃ y : Fin n → Bool, chooseOut n (S.map List.ofFn) hist = List.ofFn y ∧ y ∉ S ∧
      ∃ x ∈ S, x ≤ y := by
  unfold chooseOut
  rw [if_neg (by rw [h]; simp)]
  cases hc : safeCands (S.map List.ofFn) with
  | nil => rw [hc] at h; simp at h
  | cons a l =>
    have ha : a ∈ safeCands (S.map List.ofFn) := by rw [hc]; simp
    simp only [List.headD_cons]
    unfold safeCands at ha
    rw [List.mem_filter] at ha
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 ha.1
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, _, rfl⟩ := (mem_ups_ofFn x' _).1 hy
    refine ⟨_, rfl, ?_, x', hx', le_update_true x' j⟩
    intro hmem
    have := ha.2
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
    exact this ((mem_map_ofFn S _).2 hmem)

/-- closure under upper covers. -/
theorem ups_closed {n : ℕ} (S : List (Fin n → Bool))
    (h : (safeCands (S.map List.ofFn)).isEmpty = true) :
    ∀ x ∈ S, ∀ j, x j = false → Function.update x j true ∈ S := by
  intro x hx j hj
  by_contra hne
  have hmem : List.ofFn (Function.update x j true) ∈ safeCands (S.map List.ofFn) := by
    unfold safeCands
    rw [List.mem_filter]
    refine ⟨List.mem_flatMap.2 ⟨List.ofFn x, (mem_map_ofFn S x).2 hx,
      (mem_ups_ofFn x _).2 ⟨j, hj, rfl⟩⟩, ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    rwa [mem_map_ofFn]
  rw [List.isEmpty_iff] at h
  rw [h] at hmem
  simp at hmem

theorem up_closed {n : ℕ} (S : List (Fin n → Bool))
    (hc : ∀ x ∈ S, ∀ j, x j = false → Function.update x j true ∈ S) :
    ∀ x ∈ S, ∀ y, x ≤ y → y ∈ S := by
  classical
  suffices H : ∀ k, ∀ x ∈ S, ∀ y, x ≤ y →
      (Finset.univ.filter (fun i => x i ≠ y i)).card = k → y ∈ S by
    intro x hx y hxy; exact H _ x hx y hxy rfl
  intro k
  induction k with
  | zero =>
    intro x hx y hxy hk
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hk
    have : x = y := funext fun i => by simpa using hk (Finset.mem_univ i)
    rwa [← this]
  | succ k ih =>
    intro x hx y hxy hk
    obtain ⟨j, hj⟩ : ∃ j, j ∈ Finset.univ.filter (fun i => x i ≠ y i) := by
      apply Finset.card_pos.1; omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hxj : x j = false := by
      have := hxy j
      cases hx' : x j <;> cases hy' : y j <;> simp_all <;> exact absurd this (by simp)
    have hyj : y j = true := by
      cases hy' : y j <;> simp_all
    apply ih (Function.update x j true) (hc x hx j hxj) y
    · intro i
      by_cases hi : i = j
      · subst hi; simp [hyj]
      · rw [Function.update_of_ne hi]; exact hxy i
    · have hsub : Finset.univ.filter (fun i => Function.update x j true i ≠ y i) =
          (Finset.univ.filter (fun i => x i ≠ y i)).erase j := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hi : i = j
        · subst hi; simp [hyj]
        · simp [hi]
      rw [hsub, Finset.card_erase_of_mem (by simpa using hj)]; omega


theorem lt_exists {n : ℕ} {w z : Fin n → Bool} (h : w < z) : ∃ j, w j = false ∧ z j = true := by
  by_contra hne
  push Not at hne
  apply h.ne
  funext i
  have := h.le i
  revert this
  cases hw : w i <;> cases hz : z i <;> simp_all [Bool.le_iff_imp]

theorem lt_update {n : ℕ} (w : Fin n → Bool) (j : Fin n) (hj : w j = false) :
    w < Function.update w j true := by
  refine lt_of_le_of_ne (le_update_true w j) ?_
  intro h
  have := congrFun h j
  simp [hj] at this

theorem mem_maxCands {n : ℕ} (S : List (Fin n → Bool)) (w : Fin n → Bool) (hw : w ∉ S)
    (hmax : ∀ z, w < z → z ∈ S) : List.ofFn w ∈ maxCands n (S.map List.ofFn) := by
  unfold maxCands
  rw [List.mem_filter]
  constructor
  · by_cases hall : ∀ i, w i = true
    · have : w = fun _ => true := funext hall
      subst this
      simp
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hj' : w j = false := by simpa using hj
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.2 ⟨List.ofFn (Function.update w j true),
        (mem_map_ofFn S _).2 (hmax _ (lt_update w j hj')), ?_⟩
      rw [mem_downs_ofFn]
      refine ⟨j, by simp, ?_⟩
      rw [Function.update_idem, ← hj']
      simp
  · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      List.all_eq_true, decide_eq_true_eq]
    refine ⟨by rwa [mem_map_ofFn], ?_⟩
    intro z hz
    obtain ⟨j, hj, rfl⟩ := (mem_ups_ofFn w z).1 hz
    rw [mem_map_ofFn]
    exact hmax _ (lt_update w j hj)

theorem exists_maximal {n : ℕ} (S : List (Fin n → Bool)) (hy : ∃ y, y ∉ S) :
    ∃ w, w ∉ S ∧ ∀ z, w < z → z ∈ S := by
  classical
  obtain ⟨y, hy⟩ := hy
  obtain ⟨w, hwU, hmax⟩ := (Finset.univ.filter (fun v : Fin n → Bool => v ∉ S)).exists_max_image
    (fun v => (Finset.univ.filter (fun i => v i = true)).card) ⟨y, by simpa using hy⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwU hmax
  refine ⟨w, hwU, fun z hz => ?_⟩
  by_contra hzS
  have h1 := hmax z hzS
  obtain ⟨j, hwj, hzj⟩ := lt_exists hz
  have : (Finset.univ.filter (fun i => w i = true)) ⊂ (Finset.univ.filter (fun i => z i = true)) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨j, by simpa using hzj, by simp [hwj]⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := hz.le i
      rw [hi] at this
      revert this
      cases z i <;> simp [Bool.le_iff_imp]
  have := Finset.card_lt_card this
  omega

theorem chooseOut_crucial' {n : ℕ} (S : List (Fin n → Bool)) (hist : List (List Bool))
    (h : (safeCands (S.map List.ofFn)).isEmpty = true) :
    (∀ x ∈ S, ∀ y, x ≤ y → y ∈ S) ∧
    ((∃ y, y ∉ S) → ∃ o : Fin n → Bool, chooseOut n (S.map List.ofFn) hist = List.ofFn o ∧
      o ∉ S ∧ (∀ z, o < z → z ∈ S) ∧
      ∀ w, w ∉ S → (∀ z, w < z → z ∈ S) →
        hist.count (List.ofFn o) ≤ hist.count (List.ofFn w)) := by
  have hcl := ups_closed S h
  have hup := up_closed S hcl
  refine ⟨hup, fun hy => ?_⟩
  obtain ⟨w0, hw0, hmax0⟩ := exists_maximal S hy
  have hne : maxCands n (S.map List.ofFn) ≠ [] :=
    List.ne_nil_of_mem (mem_maxCands S w0 hw0 hmax0)
  obtain ⟨hmem, hmin⟩ := pickMin_spec hist (List.replicate n true) _ hne
  have hout : chooseOut n (S.map List.ofFn) hist =
      pickMin hist (List.replicate n true) (maxCands n (S.map List.ofFn)) := by
    unfold chooseOut; rw [if_pos h]
  rw [hout]
  generalize pickMin hist (List.replicate n true) (maxCands n (S.map List.ofFn)) = P at hmem hmin ⊢
  have hmem' := hmem
  unfold maxCands at hmem'
  rw [List.mem_filter] at hmem'
  obtain ⟨o, ho⟩ : ∃ o : Fin n → Bool, P = List.ofFn o := by
    rcases List.mem_cons.1 hmem'.1 with h1 | h1
    · exact ⟨fun _ => true, by rw [h1]; simp⟩
    · obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 h1
      obtain ⟨x', _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, _, h2⟩ := (mem_downs_ofFn x' _).1 hy
      exact ⟨_, h2⟩
  subst ho
  have h2 := hmem'.2
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
    List.all_eq_true, decide_eq_true_eq, mem_map_ofFn] at h2
  refine ⟨o, rfl, h2.1, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, hoj, hzj⟩ := lt_exists hz
    have hu : Function.update o j true ∈ S := by
      have := h2.2 (List.ofFn (Function.update o j true)) ((mem_ups_ofFn o _).2 ⟨j, hoj, rfl⟩)
      rwa [mem_map_ofFn] at this
    apply hup _ hu
    intro i
    by_cases hi : i = j
    · subst hi; simp [hzj]
    · rw [Function.update_of_ne hi]; exact hz.le i
  · intro w hw hwmax
    exact hmin _ (mem_maxCands S w hw hwmax)

end PolyTimeMBLG.Monotone.Alg.SEMAux

open PolyTimeMBLG.Monotone.Alg

theorem solution {n : ℕ} (S : List (Fin n → Bool)) (hist : List (List Bool))
    (h : (safeCands (S.map List.ofFn)).isEmpty = true) :
    (∀ x ∈ S, ∀ y, x ≤ y → y ∈ S) ∧
    ((∃ y, y ∉ S) → ∃ o : Fin n → Bool, chooseOut n (S.map List.ofFn) hist = List.ofFn o ∧
      o ∉ S ∧ (∀ z, o < z → z ∈ S) ∧
      ∀ w, w ∉ S → (∀ z, w < z → z ∈ S) →
        hist.count (List.ofFn o) ≤ hist.count (List.ofFn w)) :=
  PolyTimeMBLG.Monotone.Alg.SEMAux.chooseOut_crucial' S hist h
