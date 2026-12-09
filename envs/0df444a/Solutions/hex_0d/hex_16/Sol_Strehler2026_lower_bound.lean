-- Prove2me | solution 1 for Strehler2026.lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T09:31:02.568515+00:00
-- url     : https://prove2.me/submissions/a8595bcf-9698-455a-bbb1-65e1eff096ae

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

lemma cross_eq' (A B : Multiset ℕ) : cross A B = (A.map fun u : ℕ => (B.map fun v : ℕ => Int.sign ((u : ℤ) - (v : ℤ))).sum).sum := by
  simp [cross, Multiset.map_map]

lemma cross_add_right' (A B C : Multiset ℕ) : cross A (B + C) = cross A B + cross A C := by
  simp only [cross_eq', Multiset.map_add, Multiset.sum_add, ← Multiset.sum_map_add]

lemma cross_add_left' (A B C : Multiset ℕ) : cross (A + B) C = cross A C + cross B C := by
  simp only [cross_eq', Multiset.map_add, Multiset.sum_add]

lemma sumSgn_append_diff (pre X Y : Position) (h : X.sum = Y.sum) :
    sumSgn (pre ++ X) - sumSgn (pre ++ Y) = sumSgn X - sumSgn Y := by
  induction pre with
  | nil => simp
  | cons P pre ih =>
    simp only [List.cons_append, sumSgn, List.sum_append, h]
    linarith

lemma cross_pair (a b c d : ℕ) : cross {a, b} {c, d} =
    Int.sign ((a:ℤ) - c) + Int.sign ((a:ℤ) - d) + Int.sign ((b:ℤ) - c) + Int.sign ((b:ℤ) - d) := by
  simp [cross_eq']; ring

lemma sign_ite (a b : ℕ) : Int.sign ((a:ℤ) - b) = if a < b then -1 else if a = b then 0 else 1 := by
  split_ifs with h1 h2
  · rw [Int.sign_eq_neg_one_iff_neg]; omega
  · subst h2; simp
  · rw [Int.sign_eq_one_iff_pos]; omega

lemma psi_diff (pre post : Position) (x y z w : ℕ) :
    Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) -
      Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post) =
    ((2 * Int.sign ((y:ℤ) - x) + Int.sign ((y:ℤ) - w) - Int.sign ((x:ℤ) - w)
      + Int.sign ((z:ℤ) - x) - Int.sign ((z:ℤ) - y) : ℤ) : ℚ) / 2 := by
  have hsum : (({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post).sum =
      (({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post).sum := by
    simp only [List.sum_cons, Multiset.insert_eq_cons]
    rw [← add_assoc, ← add_assoc]; congr 1
    simp only [Multiset.cons_add, Multiset.singleton_add, Multiset.cons_swap]
  have key := sumSgn_append_diff pre _ _ hsum
  unfold Psi
  rw [← sub_div]
  congr 1
  rw [← Int.cast_sub, key]
  congr 1
  simp only [sumSgn, List.sum_cons, cross_add_right']
  have e1 : cross {y, z} post.sum + cross {x, w} post.sum = cross {x, z} post.sum + cross {y, w} post.sum := by
    rw [← cross_add_left', ← cross_add_left']; congr 1
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add, Multiset.cons_swap]
  rw [cross_pair, cross_pair]
  have : Int.sign ((x:ℤ) - y) = - Int.sign ((y:ℤ) - x) := by
    rw [← Int.sign_neg]; ring_nf
  rw [this]
  linarith

lemma bracket_lam (x y o : ℕ) (hyx : y < x) :
    ((Int.sign ((y:ℤ) - o) - Int.sign ((x:ℤ) - o) : ℤ) : ℚ) = 2 * lam x y o - 2 := by
  unfold lam
  rw [sign_ite, sign_ite]
  split_ifs <;> push_cast <;> (try norm_num) <;> omega

lemma bracket_lam' (x y o : ℕ) (hyx : y < x) :
    ((Int.sign ((o:ℤ) - x) - Int.sign ((o:ℤ) - y) : ℤ) : ℚ) = 2 * lam x y o - 2 := by
  unfold lam
  rw [sign_ite, sign_ite]
  split_ifs <;> push_cast <;> (try norm_num) <;> omega

lemma bracket_nonneg (x y o : ℕ) (hxy : x < y) :
    (0 : ℤ) ≤ Int.sign ((y:ℤ) - o) - Int.sign ((x:ℤ) - o) := by
  rw [sign_ite, sign_ite]
  split_ifs <;> omega

lemma bracket_nonneg' (x y o : ℕ) (hxy : x < y) :
    (0 : ℤ) ≤ Int.sign ((o:ℤ) - x) - Int.sign ((o:ℤ) - y) := by
  rw [sign_ite, sign_ite]
  split_ifs <;> omega


lemma start_succ (n : ℕ) : start (n+1) = ({n+1, n+1} : Multiset ℕ) :: start n := by
  unfold start
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.sub_zero]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_add_right]

lemma goal_succ (n : ℕ) : goal (n+1) = ({1, 1} : Multiset ℕ) :: (goal n).map (Multiset.map (· + 1)) := by
  unfold goal
  rw [List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

lemma mem_start_sum (n v : ℕ) (hv : v ∈ (start n).sum) : 1 ≤ v ∧ v ≤ n := by
  induction n with
  | zero => simp [start] at hv
  | succ n ih =>
    rw [start_succ, List.sum_cons, Multiset.mem_add] at hv
    rcases hv with hv | hv
    · simp at hv; omega
    · have := ih hv; omega

lemma card_start_sum (n : ℕ) : Multiset.card (start n).sum = 2 * n := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [start_succ, List.sum_cons, Multiset.card_add, ih]; simp; ring

lemma cross_eq (A B : Multiset ℕ) : cross A B = (A.map fun u : ℕ => (B.map fun v : ℕ => Int.sign ((u : ℤ) - (v : ℤ))).sum).sum := by
  simp [cross, Multiset.map_map]

lemma cross_const (c : ℕ) (B : Multiset ℕ) (s : ℤ) (h : ∀ v ∈ B, Int.sign ((c:ℤ) - v) = s) :
    cross {c, c} B = 2 * s * Multiset.card B := by
  rw [cross_eq]
  simp
  rw [Multiset.map_congr rfl h]; simp; ring

lemma sumSgn_start (n : ℕ) : sumSgn (start n) = 2 * n * (n - 1) := by
  induction n with
  | zero => simp [start, sumSgn]
  | succ n ih =>
    rw [start_succ, sumSgn, ih, cross_const (n+1) _ 1, card_start_sum]
    · push_cast; ring
    · intro v hv
      have := mem_start_sum n v hv
      rw [Int.sign_eq_one_iff_pos]; omega

lemma cross_shift (A B : Multiset ℕ) :
    cross (A.map (· + 1)) (B.map (· + 1)) = cross A B := by
  rw [cross_eq, cross_eq, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro u _
  simp only [Function.comp, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro v _
  push_cast; ring_nf

lemma sum_map_shift (L : List (Multiset ℕ)) :
    (L.map (Multiset.map (· + 1))).sum = (L.sum).map (· + 1) := by
  induction L with
  | nil => simp
  | cons A L ih => simp [ih, Multiset.map_add]

lemma sumSgn_shift (L : List (Multiset ℕ)) :
    sumSgn (L.map (Multiset.map (· + 1))) = sumSgn L := by
  induction L with
  | nil => simp [sumSgn]
  | cons A L ih =>
    simp only [List.map_cons, sumSgn, ih, sum_map_shift, cross_shift]

lemma goal_eq_map (n : ℕ) : goal n = (start n).reverse := by
  unfold goal start
  apply List.ext_getElem <;> simp
  intro i h1
  congr 2 <;> omega

lemma mem_goal_sum (n v : ℕ) (hv : v ∈ (goal n).sum) : 1 ≤ v ∧ v ≤ n := by
  rw [goal_eq_map] at hv
  rw [List.sum_reverse] at hv
  exact mem_start_sum n v hv

lemma card_goal_sum (n : ℕ) : Multiset.card (goal n).sum = 2 * n := by
  rw [goal_eq_map, List.sum_reverse, card_start_sum]

lemma sumSgn_goal (n : ℕ) : sumSgn (goal n) = -(2 * n * (n - 1)) := by
  induction n with
  | zero => simp [goal, sumSgn]
  | succ n ih =>
    rw [goal_succ, sumSgn, sumSgn_shift, ih, sum_map_shift, cross_const 1 _ (-1)]
    · rw [Multiset.card_map, card_goal_sum]; push_cast; ring
    · intro v hv
      rw [Multiset.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      have := mem_goal_sum n w hw
      rw [Int.sign_eq_neg_one_iff_neg]; omega


lemma isHom_pair (a b : ℕ) : IsHom ({a, b} : Multiset ℕ) ↔ a = b := by
  constructor
  · rintro ⟨c, hc⟩
    have ha : a ∈ ({c, c} : Multiset ℕ) := by rw [← hc]; simp
    have hb : b ∈ ({c, c} : Multiset ℕ) := by rw [← hc]; simp
    simp at ha hb; omega
  · rintro rfl; exact ⟨a, rfl⟩

lemma ind_le_lam (x y o : ℕ) (hyx : y < x) :
    ((if x = o then 1 else 0 : ℕ) : ℚ) + ((if y = o then 1 else 0 : ℕ) : ℚ) ≤ 2 * lam x y o := by
  unfold lam
  split_ifs <;> push_cast <;> (try norm_num) <;> omega

lemma events_le (x y z w : ℕ) : events {x, z} {y, w} {y, z} {x, w} ≤ 4 := by
  unfold events; split_ifs <;> omega

lemma events_eq (x y z w : ℕ) : (events {x, z} {y, w} {y, z} {x, w} : ℚ) =
    ((if x = z then 1 else 0 : ℕ) : ℚ) + ((if y = z then 1 else 0 : ℕ) : ℚ) +
    (((if x = w then 1 else 0 : ℕ) : ℚ) + ((if y = w then 1 else 0 : ℕ) : ℚ)) := by
  unfold events
  simp only [isHom_pair]
  push_cast
  split_ifs <;> norm_num

lemma defect (pre post : Position) (x y z w : ℕ) :
    (events {x, z} {y, w} {y, z} {x, w} : ℚ) / 2 ≤ 3 + (Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) - Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post)) := by
  rw [psi_diff]
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have h1 := bracket_nonneg x y w hlt
    have h2 := bracket_nonneg' x y z hlt
    have h3 : Int.sign ((y:ℤ) - x) = 1 := by rw [Int.sign_eq_one_iff_pos]; omega
    rw [h3]
    have h4 : (2 : ℤ) ≤ 2 * 1 + Int.sign ((y:ℤ) - w) - Int.sign ((x:ℤ) - w) + Int.sign ((z:ℤ) - x) - Int.sign ((z:ℤ) - y) := by linarith
    have h5 : (2 : ℚ) ≤ ((2 * 1 + Int.sign ((y:ℤ) - w) - Int.sign ((x:ℤ) - w) + Int.sign ((z:ℤ) - x) - Int.sign ((z:ℤ) - y) : ℤ) : ℚ) := by exact_mod_cast h4
    have h6 : (events {x, z} {y, w} {y, z} {x, w} : ℚ) ≤ 4 := by exact_mod_cast events_le x y z w
    generalize ((2 * 1 + Int.sign ((y:ℤ) - w) - Int.sign ((x:ℤ) - w) + Int.sign ((z:ℤ) - x) - Int.sign ((z:ℤ) - y) : ℤ) : ℚ) = A at h5 ⊢
    generalize (events {x, z} {y, w} {y, z} {x, w} : ℚ) = E at h6 ⊢
    linarith
  · subst heq
    have h6 : (events {x, z} {x, w} {x, z} {x, w} : ℚ) ≤ 4 := by exact_mod_cast events_le x x z w
    have h0 : (2 * Int.sign ((x:ℤ) - x) + Int.sign ((x:ℤ) - w) - Int.sign ((x:ℤ) - w) + Int.sign ((z:ℤ) - x) - Int.sign ((z:ℤ) - x) : ℤ) = 0 := by simp
    rw [h0]
    generalize (events {x, z} {x, w} {x, z} {x, w} : ℚ) = E at h6 ⊢
    push_cast
    linarith
  · have h1 := bracket_lam x y w hgt
    have h2 := bracket_lam' x y z hgt
    have h3 : Int.sign ((y:ℤ) - x) = -1 := by rw [Int.sign_eq_neg_one_iff_neg]; omega
    have hz := ind_le_lam x y z hgt
    have hw := ind_le_lam x y w hgt
    rw [events_eq]
    push_cast at h1 h2 hz hw ⊢
    rw [h3]; push_cast
    linarith

/-! ## Touch criterion -/

/-- Pile `i` must be touched on any run from `p` to `r`. -/
def MustTouch (p r : Position) (i : ℕ) : Prop :=
  p.getD i 0 ≠ r.getD i 0 ∨ (p.take i).sum ≠ (r.take i).sum ∨
    (p.take (i+1)).sum ≠ (r.take (i+1)).sum

lemma getD_mid (pre post : Position) (A B A' B' : Multiset ℕ) (i : ℕ)
    (h1 : i ≠ pre.length) (h2 : i ≠ pre.length + 1) :
    (pre ++ A :: B :: post).getD i 0 = (pre ++ A' :: B' :: post).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rcases lt_or_ge i pre.length with h | h
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_append_right h]
    obtain ⟨m, hm⟩ : ∃ m, i - pre.length = m + 2 := ⟨i - pre.length - 2, by omega⟩
    rw [hm]; simp

lemma take_sum_mid (pre post : Position) (A B A' B' : Multiset ℕ) (hAB : A + B = A' + B')
    (t : ℕ) (ht : t ≠ pre.length + 1) :
    ((pre ++ A :: B :: post).take t).sum = ((pre ++ A' :: B' :: post).take t).sum := by
  simp only [List.take_append, List.sum_append]
  congr 1
  rcases le_or_gt t pre.length with h | h
  · have : t - pre.length = 0 := by omega
    rw [this]; simp
  · obtain ⟨m, hm⟩ : ∃ m, t - pre.length = m + 2 := ⟨t - pre.length - 2, by omega⟩
    rw [hm]; simp only [List.take_succ_cons, List.sum_cons]
    rw [← add_assoc, ← add_assoc, hAB]

lemma mustTouch_transfer (pre post : Position) (A B A' B' : Multiset ℕ) (hAB : A + B = A' + B')
    (r : Position) (i : ℕ) (h1 : i ≠ pre.length) (h2 : i ≠ pre.length + 1) :
    MustTouch (pre ++ A :: B :: post) r i → MustTouch (pre ++ A' :: B' :: post) r i := by
  unfold MustTouch
  rw [getD_mid pre post A B A' B' i h1 h2, take_sum_mid pre post A B A' B' hAB i (by omega),
    take_sum_mid pre post A B A' B' hAB (i+1) (by omega)]
  exact id

lemma pair_swap_sum (x y z w : ℕ) :
    ({x, z} : Multiset ℕ) + {y, w} = ({y, z} : Multiset ℕ) + {x, w} := by
  simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add, Multiset.cons_swap]

lemma getD_at (pre post : Position) (A B : Multiset ℕ) :
    (pre ++ A :: B :: post).getD pre.length 0 = A := by
  simp [List.getD_eq_getElem?_getD]

lemma getD_at1 (pre post : Position) (A B : Multiset ℕ) :
    (pre ++ A :: B :: post).getD (pre.length + 1) 0 = B := by
  simp [List.getD_eq_getElem?_getD]

lemma card_le_two (U : Finset ℕ) (j : ℕ) (P : ℕ → Prop) [DecidablePred P] (a b : Prop) [Decidable a] [Decidable b]
    (ha : j ∈ U → ¬ P j → a) (hb : j + 1 ∈ U → ¬ P (j+1) → b)
    (hP : ∀ i ∈ U, i ≠ j → i ≠ j + 1 → P i) :
    U.card ≤ (U.filter P).card + (if a then 1 else 0) + (if b then 1 else 0) := by
  rw [← Finset.card_filter_add_card_filter_not (s := U) (p := P)]
  have hsub : U.filter (fun i => ¬ P i) ⊆ (if a then {j} else ∅) ∪ (if b then {j+1} else ∅) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hiU, hiP⟩ := hi
    by_cases hij : i = j
    · subst hij; have := ha hiU hiP; simp [this]
    · by_cases hij1 : i = j + 1
      · subst hij1; have := hb hiU hiP; simp [this]
      · exact absurd (hP i hiU hij hij1) hiP
  have := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (if a then {j} else (∅ : Finset ℕ)) (if b then {j+1} else ∅)
  have e1 : (if a then {j} else (∅ : Finset ℕ)).card = if a then 1 else 0 := by split_ifs <;> simp
  have e2 : (if b then {j+1} else (∅ : Finset ℕ)).card = if b then 1 else 0 := by split_ifs <;> simp
  omega

open Classical in
lemma main_ineq (k : ℕ) (p r : Position) (h : ReachIn k p r) :
    ∀ U V : Finset ℕ, (∀ i ∈ U, MustTouch p r i ∧ IsHom (p.getD i 0)) →
      (∀ i ∈ V, MustTouch p r i ∧ IsHom (r.getD i 0)) →
      Psi p - Psi r + ((U.card + V.card : ℕ) : ℚ) / 2 ≤ 3 * k := by
  induction h with
  | refl p =>
    intro U V hU hV
    have hU0 : U = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      rcases (hU i hi).1 with h | h | h <;> exact h rfl
    have hV0 : V = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      rcases (hV i hi).1 with h | h | h <;> exact h rfl
    subst hU0; subst hV0; simp
  | @step k p q r hm hr ih =>
    intro U V hU hV
    obtain ⟨pre, post, x, y, z, w, hxy, rfl, rfl⟩ := hm
    set j := pre.length with hj
    have hsum := pair_swap_sum x y z w
    let U' := U.filter (fun i => i ≠ j ∧ i ≠ j + 1)
    let V' := V.filter (fun i => MustTouch (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) r i)
    have hU' : ∀ i ∈ U', MustTouch (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) r i ∧
        IsHom ((pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post).getD i 0) := by
      intro i hi
      simp only [U', Finset.mem_filter] at hi
      obtain ⟨hiU, h1, h2⟩ := hi
      obtain ⟨hc, hh⟩ := hU i hiU
      refine ⟨mustTouch_transfer pre post _ _ _ _ hsum r i h1 h2 hc, ?_⟩
      rw [getD_mid pre post _ _ ({x, z} : Multiset ℕ) ({y, w} : Multiset ℕ) i h1 h2]; exact hh
    have hV' : ∀ i ∈ V', MustTouch (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) r i ∧
        IsHom (r.getD i 0) := by
      intro i hi
      simp only [V', Finset.mem_filter] at hi
      exact ⟨hi.2, (hV i hi.1).2⟩
    have hih := ih U' V' hU' hV'
    have hdef := defect pre post x y z w
    have hUc : U.card ≤ U'.card + (if IsHom ({x, z} : Multiset ℕ) then 1 else 0) +
        (if IsHom ({y, w} : Multiset ℕ) then 1 else 0) := by
      apply card_le_two U j
      · intro hjU _
        have := (hU j hjU).2; rwa [hj, getD_at] at this
      · intro hjU _
        have := (hU (j+1) hjU).2; rwa [hj, getD_at1] at this
      · intro i _ h1 h2; exact ⟨h1, h2⟩
    have hVc : V.card ≤ V'.card + (if IsHom ({y, z} : Multiset ℕ) then 1 else 0) +
        (if IsHom ({x, w} : Multiset ℕ) then 1 else 0) := by
      apply card_le_two V j
      · intro hjV hn
        have hr' := (hV j hjV).2
        unfold MustTouch at hn
        push Not at hn
        rw [← hn.1, hj, getD_at] at hr'; exact hr'
      · intro hjV hn
        have hr' := (hV (j+1) hjV).2
        unfold MustTouch at hn
        push Not at hn
        rw [← hn.1, hj, getD_at1] at hr'; exact hr'
      · intro i hi h1 h2
        exact mustTouch_transfer pre post _ _ _ _ hsum r i h1 h2 (hV i hi).1
    have hev : (events {x, z} {y, w} {y, z} {x, w} : ℚ) =
        (((if IsHom ({x, z} : Multiset ℕ) then 1 else 0) + (if IsHom ({y, w} : Multiset ℕ) then 1 else 0) +
        ((if IsHom ({y, z} : Multiset ℕ) then 1 else 0) + (if IsHom ({x, w} : Multiset ℕ) then 1 else 0)) : ℕ) : ℚ) := by
      unfold events; push_cast; ring
    rw [hev] at hdef
    have hc : ((U.card + V.card : ℕ) : ℚ) ≤ ((U'.card + V'.card : ℕ) : ℚ) +
        (((if IsHom ({x, z} : Multiset ℕ) then 1 else 0) + (if IsHom ({y, w} : Multiset ℕ) then 1 else 0) +
        ((if IsHom ({y, z} : Multiset ℕ) then 1 else 0) + (if IsHom ({x, w} : Multiset ℕ) then 1 else 0)) : ℕ) : ℚ) := by
      rw [← Nat.cast_add]; exact_mod_cast (by omega)
    push_cast at hih ⊢
    generalize (((if IsHom ({x, z} : Multiset ℕ) then 1 else 0) + (if IsHom ({y, w} : Multiset ℕ) then 1 else 0) +
        ((if IsHom ({y, z} : Multiset ℕ) then 1 else 0) + (if IsHom ({x, w} : Multiset ℕ) then 1 else 0)) : ℕ) : ℚ) = E at hdef hc
    push_cast at hc
    linarith

/-! ## Start and goal -/

lemma start_getD (n i : ℕ) (hi : i < n) : (start n).getD i 0 = {n - i, n - i} := by
  simp [start, List.getD_eq_getElem?_getD, hi]

lemma goal_getD (n i : ℕ) (hi : i < n) : (goal n).getD i 0 = {i + 1, i + 1} := by
  simp [goal, List.getD_eq_getElem?_getD, hi]

lemma mem_goal_take_sum (n i v : ℕ) (hv : v ∈ ((goal n).take i).sum) : v ≤ i := by
  unfold goal at hv
  rw [← List.map_take, List.take_range] at hv
  have hmi : min i n ≤ i := min_le_left _ _
  generalize min i n = m at hv hmi
  suffices ∀ m v, v ∈ ((List.range m).map fun i => ({i + 1, i + 1} : Multiset ℕ)).sum → v ≤ m by
    exact le_trans (this m v hv) hmi
  intro m
  induction m with
  | zero => intro v hv; simp at hv
  | succ m ih =>
    intro v hv
    rw [List.range_succ, List.map_append, List.sum_append, Multiset.mem_add] at hv
    rcases hv with hv | hv
    · have := ih v hv; omega
    · simp at hv; omega

lemma mustTouch_start_goal (n i : ℕ) (hn : 2 ≤ n) (hi : i < n) :
    MustTouch (start n) (goal n) i := by
  unfold MustTouch
  by_cases hm : n - i = i + 1
  · right; left
    intro heq
    have hi1 : 1 ≤ i := by omega
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hmem : n' + 1 ∈ ((start (n'+1)).take (i'+1)).sum := by
      rw [start_succ]; simp
    rw [heq] at hmem
    have := mem_goal_take_sum _ _ _ hmem
    omega
  · left
    rw [start_getD n i hi, goal_getD n i hi]
    intro heq
    have : n - i ∈ ({i + 1, i + 1} : Multiset ℕ) := by rw [← heq]; simp
    simp at this; omega

end Strehler2026

open Strehler2026 in
theorem solution (n k : ℕ) (hn : 2 ≤ n) (h : ReachIn k (start n) (goal n)) :
    n * (2 * n - 1) ≤ 3 * k := by
  have key := main_ineq k _ _ h (Finset.range n) (Finset.range n)
    (fun i hi => ⟨mustTouch_start_goal n i hn (Finset.mem_range.mp hi),
      by rw [start_getD n i (Finset.mem_range.mp hi)]; exact ⟨_, rfl⟩⟩)
    (fun i hi => ⟨mustTouch_start_goal n i hn (Finset.mem_range.mp hi),
      by rw [goal_getD n i (Finset.mem_range.mp hi)]; exact ⟨_, rfl⟩⟩)
  have hs : Psi (start n) = n * ((n : ℚ) - 1) := by unfold Psi; rw [sumSgn_start]; push_cast; ring
  have hg : Psi (goal n) = -(n * ((n : ℚ) - 1)) := by unfold Psi; rw [sumSgn_goal]; push_cast; ring
  rw [hs, hg, Finset.card_range] at key
  have : ((n * (2 * n - 1) : ℕ) : ℚ) ≤ ((3 * k : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast at key ⊢; linarith
  exact_mod_cast this
