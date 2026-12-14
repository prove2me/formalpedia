-- Prove2me | solution 1 for Prove2MeAlexanderssonFussCatalanSimpleRoots.constant_boundary
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:52.162119+00:00
-- url     : https://prove2.me/submissions/14328180-5ab7-4a8a-90fa-6656541bdac5

import Definitions.hex_5b.hex_eb.Def_Prove2MeAlexanderssonFussCatalanSimpleRoots

open Prove2MeAlexanderssonFussCatalanSimpleRoots
open scoped BigOperators Classical

-- The letters of a compressed word stand for E and NE respectively.
private def expand : List Bool → List Bool
  | [] => []
  | false :: w => false :: expand w
  | true :: w => true :: false :: expand w

private lemma expand_inj : Function.Injective expand := by
  intro v w
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => simp
    | cons x w => cases x <;> simp [expand]
  | cons x v ih =>
    cases w with
    | nil => cases x <;> simp [expand]
    | cons y w =>
      cases x <;> cases y <;> simp [expand] <;> exact fun h => ih h

private lemma expand_counts (w : List Bool) :
    (expand w).count true = w.count true ∧ (expand w).count false = w.length := by
  induction w with
  | nil => simp [expand]
  | cons x w ih => cases x <;> simp [expand, ih.1, ih.2]

private lemma counts (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => simp
  | cons x w ih => cases x <;> simp <;> omega

private lemma occ_cons (p : List Bool) (a : Bool) (w : List Bool) :
    occurrences p (a :: w) = occurrences p w +
      if (a :: w).take p.length = p then 1 else 0 := by
  unfold occurrences
  by_cases h : p.length ≤ w.length + 1
  · rw [List.length_cons, show w.length + 1 + 1 - p.length =
        w.length + 1 - p.length + 1 by omega, List.range_succ_eq_map]
    simp only [List.filter_cons, List.filter_map, Function.comp_def, List.drop_succ_cons,
      List.drop_zero, decide_eq_true_eq]
    split <;> simp
  · have hne : (a :: w).take p.length ≠ p := by
      intro he
      have := congrArg List.length he
      simp only [List.length_take, List.length_cons] at this
      omega
    simp [hne, Nat.sub_eq_zero_of_le (show w.length + 1 + 1 ≤ p.length by omega),
      Nat.sub_eq_zero_of_le (show w.length + 1 ≤ p.length by omega)]

private lemma peaks_le (w : List Bool) : occurrences [true,false] w ≤ w.count true := by
  induction w with
  | nil => simp [occurrences]
  | cons a w ih =>
    rw [occ_cons]
    cases a <;> simp
    · exact ih
    · split <;> omega

private lemma of_peaks : ∀ w : List Bool, occurrences [true,false] w = w.count true →
    ∃ u, expand u = w
  | [], _ => ⟨[], rfl⟩
  | false :: w, h => by
    rw [occ_cons] at h
    simp at h
    obtain ⟨u, hu⟩ := of_peaks w h
    exact ⟨false :: u, by simp [expand, hu]⟩
  | [true], h => by simp [occurrences] at h
  | true :: true :: w, h => by
    have hl := peaks_le (true :: w)
    rw [occ_cons] at h
    simp at h hl
    omega
  | true :: false :: w, h => by
    rw [occ_cons, occ_cons] at h
    simp at h
    obtain ⟨u, hu⟩ := of_peaks w h
    exact ⟨true :: u, by simp [expand, hu]⟩

private lemma expand_occ (w : List Bool) :
    occurrences [true,false] (expand w) = w.count true ∧
    occurrences [true,true,false] (expand w) = 0 := by
  induction w with
  | nil => simp [expand, occurrences]
  | cons a w ih =>
    cases a <;> simp [expand, occ_cons, ih.1, ih.2]

-- Height after a prefix; the uncompressed word uses parameter m+1.
private def height (m : ℕ) (w : List Bool) : ℤ :=
  (m : ℤ) * w.count true - w.length

private lemma height_append (m : ℕ) (u v : List Bool) :
    height m (u ++ v) = height m u + height m v := by
  simp only [height, List.count_append, List.length_append, Nat.cast_add]
  ring

private def valid (m : ℕ) (z : ℤ) (w : List Bool) : Prop :=
  ∀ j ≤ w.length, 0 ≤ z + height m (w.take j)

private lemma valid_cons (m : ℕ) (z : ℤ) (a : Bool) (w : List Bool) :
    valid m z (a :: w) ↔ 0 ≤ z ∧ valid m (z + height m [a]) w := by
  have hc (v : List Bool) : height m (a :: v) = height m [a] + height m v :=
    height_append m [a] v
  constructor
  · intro h
    refine ⟨by simpa [height] using h 0 (Nat.zero_le _), ?_⟩
    intro j hj
    simpa only [List.take_succ_cons, hc (w.take j), add_assoc] using
      h (j+1) (Nat.succ_le_succ hj)
  · rintro ⟨hz, hw⟩ (_|j) hj
    · simpa [height] using hz
    · simpa only [List.take_succ_cons, hc (w.take j), add_assoc] using
        hw j (Nat.le_of_succ_le_succ hj)

private lemma valid_expand (m : ℕ) (w : List Bool) (z : ℤ) :
    valid (m+1) z (expand w) ↔ valid m z w := by
  induction w generalizing z with
  | nil => simp [expand, valid, height]
  | cons a w ih =>
    cases a with
    | false => simp [expand, valid_cons, ih, height]
    | true =>
      rw [expand, valid_cons, valid_cons, ih, valid_cons]
      have he : z + height (m+1) [true] + height (m+1) [false] = z + height m [true] := by
        simp [height]
        ring
      rw [he]
      have hz : 0 ≤ z → 0 ≤ z + height (m+1) [true] := by
        simp [height]
        omega
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hz h.1, h.2⟩⟩

private lemma dyck_expand (m n : ℕ) (w : List Bool) :
    IsDyck m n (expand w) ↔
      w.count true = n ∧ w.length = m*n ∧ valid m 0 w := by
  rw [IsDyck, (expand_counts w).1, (expand_counts w).2, ← valid_expand]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  unfold valid
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [zero_add, height, ← counts ((expand w).take j), Nat.cast_add, Nat.cast_add,
    Nat.cast_one, add_mul, one_mul, sub_nonneg, add_le_add_iff_right]
  norm_cast

-- After the extra E has been appended, test only proper prefixes.
private def good (m : ℕ) (w : List Bool) : Prop :=
  ∀ j < w.length, 0 ≤ height m (w.take j)

private lemma good_snoc (m : ℕ) (w : List Bool) (a : Bool) :
    good m (w ++ [a]) ↔ valid m 0 w := by
  simp only [good, valid, List.length_append, List.length_singleton, Nat.lt_succ_iff, zero_add]
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [List.take_append_of_le_length hj]

-- A prefix of a rotation either stays in the old suffix or wraps around.
private lemma height_rotate (m : ℕ) (w : List Bool) {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) :
    height m ((w.rotate i).take j) + height m (w.take i) =
      if i+j < w.length then height m (w.take (i+j))
      else height m w + height m (w.take (i+j-w.length)) := by
  rw [List.rotate_eq_drop_append_take hi.le]
  split
  · rw [List.take_append_of_le_length (by rw [List.length_drop]; omega),
        List.take_add, height_append, add_comm]
  · have hl : (w.drop i).length ≤ j := by rw [List.length_drop]; omega
    rw [List.take_append, List.take_of_length_le hl, List.take_take, List.length_drop,
        min_eq_left (by omega), show j - (w.length-i) = i+j-w.length by omega,
        height_append]
    have hs := height_append m (w.take i) (w.drop i)
    rw [List.take_append_drop] at hs
    omega

private lemma good_rotate_iff (m : ℕ) (w : List Bool) (h : height m w = -1)
    (i : ℕ) (hi : i < w.length) :
    good m (w.rotate i) ↔
      (∀ k < w.length, height m (w.take i) ≤ height m (w.take k)) ∧
      (∀ k < i, height m (w.take i) < height m (w.take k)) := by
  unfold good
  rw [List.length_rotate]
  constructor
  · intro hg
    have hbefore (k : ℕ) (hk : k < i) : height m (w.take i) < height m (w.take k) := by
      have hj : w.length-i+k < w.length := by omega
      have he := height_rotate m w hi hj
      rw [if_neg (by omega), show i+(w.length-i+k)-w.length = k by omega] at he
      have := hg _ hj
      omega
    refine ⟨?_, hbefore⟩
    intro k hk
    rcases lt_or_ge k i with hki|hki
    · exact (hbefore k hki).le
    · have hj : k-i < w.length := by omega
      have he := height_rotate m w hi hj
      rw [Nat.add_sub_of_le hki, if_pos hk] at he
      have := hg _ hj
      omega
  · rintro ⟨hmin, hfirst⟩ j hj
    have he := height_rotate m w hi hj
    split at he
    · next hlt => have := hmin _ hlt; omega
    · have := hfirst (i+j-w.length) (by omega)
      omega

private lemma unique_cut (m : ℕ) (w : List Bool) (h : height m w = -1) (hl : 0 < w.length) :
    ∃! i, i ∈ Finset.range w.length ∧ good m (w.rotate i) := by
  obtain ⟨a, ha, hmin⟩ := (Finset.range w.length).exists_min_image
    (fun i => height m (w.take i)) ⟨0, Finset.mem_range.mpr hl⟩
  have he : ∃ i, height m (w.take i) = height m (w.take a) := ⟨a, rfl⟩
  let i := Nat.find he
  have hi : i < w.length := lt_of_le_of_lt (Nat.find_min' he rfl) (Finset.mem_range.mp ha)
  have hlow (k : ℕ) (hk : k < w.length) : height m (w.take i) ≤ height m (w.take k) :=
    (Nat.find_spec he).le.trans (hmin k (Finset.mem_range.mpr hk))
  refine ⟨i, ⟨Finset.mem_range.mpr hi, (good_rotate_iff m w h i hi).mpr ⟨hlow, ?_⟩⟩, ?_⟩
  · intro k hk
    apply lt_of_le_of_ne (hlow k (hk.trans hi))
    exact fun heq => Nat.find_min he hk (heq.symm.trans (Nat.find_spec he))
  · rintro j ⟨hj, hg⟩
    obtain ⟨hle, hlt⟩ := (good_rotate_iff m w h j (Finset.mem_range.mp hj)).mp hg
    have heq := (hle i hi).antisymm (hlow j (Finset.mem_range.mp hj))
    exact le_antisymm (le_of_not_gt fun hij => (hlt i hij).ne heq)
      (Nat.find_min' he (heq.trans (Nat.find_spec he)))

private def ofLength (L : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin L → Bool)).image List.ofFn

private lemma mem_ofLength {L : ℕ} {w : List Bool} :
    w ∈ ofLength L ↔ w.length = L := by
  rw [ofLength, Finset.mem_image]
  constructor
  · rintro ⟨a, _, rfl⟩
    exact List.length_ofFn
  · rintro rfl
    exact ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

private def wordSet (L n : ℕ) : Finset (List Bool) :=
  (ofLength L).filter fun w => w.count true = n

private lemma mem_wordSet {L n : ℕ} {w : List Bool} :
    w ∈ wordSet L n ↔ w.length = L ∧ w.count true = n := by
  simp only [wordSet, Finset.mem_filter, mem_ofLength]

private lemma count_ofFn {L : ℕ} (a : Fin L → Bool) :
    (List.ofFn a).count true = (Finset.univ.filter fun i => a i = true).card := by
  rw [Finset.card_filter]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp [add_comm]

private lemma card_wordSet (L n : ℕ) : (wordSet L n).card = L.choose n := by
  rw [wordSet, ofLength, Finset.filter_image,
    Finset.card_image_of_injective _ List.ofFn_injective]
  have hcard : ((Finset.univ : Finset (Fin L)).powersetCard n).card = L.choose n := by
    simp
  refine Eq.trans ?_ hcard
  refine Finset.card_bij (fun a _ => Finset.univ.filter fun i => a i = true) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (count_ofFn a).symm.trans (Finset.mem_filter.mp ha).2⟩
  · intro a _ b _ he
    funext i
    have hi := Finset.ext_iff.mp he i
    simpa using hi
  · intro s hs
    let a : Fin L → Bool := fun i => decide (i ∈ s)
    have he : (Finset.univ.filter fun i => a i = true) = s := by ext; simp [a]
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
    rw [count_ofFn, he]
    exact (Finset.mem_powersetCard.mp hs).2

private lemma rotate_mem {L n : ℕ} {w : List Bool} (hw : w ∈ wordSet L n) (i : ℕ) :
    w.rotate i ∈ wordSet L n := by
  obtain ⟨hl, hc⟩ := mem_wordSet.mp hw
  exact mem_wordSet.mpr ⟨(List.length_rotate w i).trans hl, ((w.rotate_perm i).count_eq true).trans hc⟩

private lemma sum_rotate (L n i : ℕ) (hi : i < L) (f : List Bool → ℕ) :
    (∑ w ∈ wordSet L n, f (w.rotate i)) = ∑ w ∈ wordSet L n, f w := by
  refine Finset.sum_bij' (fun w _ => w.rotate i) (fun w _ => w.rotate (L-i))
    (fun _ hw => rotate_mem hw _) (fun _ hw => rotate_mem hw _) ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    rw [List.rotate_rotate, Nat.add_sub_of_le hi.le, ← (mem_wordSet.mp hw).1, List.rotate_length]
  · intro w hw
    rw [List.rotate_rotate, Nat.sub_add_cancel hi.le, ← (mem_wordSet.mp hw).1, List.rotate_length]

private lemma total_height {m n : ℕ} {w : List Bool} (hw : w ∈ wordSet (m*n+1) n) :
    height m w = -1 := by
  obtain ⟨hl, hc⟩ := mem_wordSet.mp hw
  rw [height, hl, hc]
  push_cast
  ring

-- Count pairs (word, cut) in the two orders.
private lemma cycle_count (m n : ℕ) :
    (m*n+1) * ((wordSet (m*n+1) n).filter (good m)).card = (m*n+1).choose n := by
  let L := m*n+1
  let f : List Bool → ℕ := fun w => if good m w then 1 else 0
  have hone (w : List Bool) (hw : w ∈ wordSet L n) :
      (∑ i ∈ Finset.range L, f (w.rotate i)) = 1 := by
    have hl := (mem_wordSet.mp hw).1
    have hcut := unique_cut m w (total_height hw) (by rw [hl]; exact Nat.succ_pos _)
    rw [hl] at hcut
    unfold f
    rw [← Finset.card_filter, Finset.card_eq_one_iff_existsUnique]
    simpa only [Finset.mem_filter] using hcut
  calc
    _ = ∑ _i ∈ Finset.range L, ∑ w ∈ wordSet L n, f w := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.card_filter]
    _ = ∑ i ∈ Finset.range L, ∑ w ∈ wordSet L n, f (w.rotate i) := by
      exact Finset.sum_congr rfl fun i hi => (sum_rotate L n i (Finset.mem_range.mp hi) f).symm
    _ = ∑ _w ∈ wordSet L n, (1 : ℕ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl hone
    _ = _ := by simp [card_wordSet, L]

private noncomputable def compressed (m n : ℕ) : Finset (List Bool) :=
  (wordSet (m*n) n).filter (valid m 0)

private lemma pad_count (m n : ℕ) (hm : 1 ≤ m) :
    (compressed m n).card = ((wordSet (m*n+1) n).filter (good m)).card := by
  refine Finset.card_bij (fun w _ => w ++ [false]) ?_
    (fun _ _ _ _ he => List.append_cancel_right he) ?_
  · intro w hw
    obtain ⟨hw, hv⟩ := Finset.mem_filter.mp hw
    obtain ⟨hl, hc⟩ := mem_wordSet.mp hw
    exact Finset.mem_filter.mpr ⟨mem_wordSet.mpr (by simp [hl, hc]), (good_snoc ..).mpr hv⟩
  · intro w hw
    obtain ⟨hw, hg⟩ := Finset.mem_filter.mp hw
    have hh := total_height hw
    obtain ⟨hl, hc⟩ := mem_wordSet.mp hw
    rcases List.eq_nil_or_concat w with rfl|⟨u, a, he⟩
    · simp at hl
    rw [List.concat_eq_append] at he
    subst w
    have hv := (good_snoc m u a).mp hg
    have hu : 0 ≤ height m u := by simpa using hv u.length le_rfl
    rw [height_append] at hh
    cases a with
    | false =>
      simp at hl hc
      exact ⟨u, Finset.mem_filter.mpr ⟨mem_wordSet.mpr ⟨hl, hc⟩, hv⟩, rfl⟩
    | true =>
      have ht : 0 ≤ height m [true] := by simp [height]; omega
      omega

private noncomputable def selected (m n : ℕ) : Finset (List Bool) :=
  (ofLength (n+m*n)).filter fun w => IsDyck m n w ∧ occurrences [true,false] w = n

private lemma selected_count (m n : ℕ) : (compressed m n).card = (selected m n).card := by
  refine Finset.card_bij (fun w _ => expand w) ?_ (fun _ _ _ _ he => expand_inj he) ?_
  · intro w hw
    obtain ⟨hw, hv⟩ := Finset.mem_filter.mp hw
    obtain ⟨hl, hc⟩ := mem_wordSet.mp hw
    have hd := (dyck_expand m n w).mpr ⟨hc, hl, hv⟩
    refine Finset.mem_filter.mpr ⟨mem_ofLength.mpr ?_, hd, (expand_occ w).1.trans hc⟩
    rw [← counts, hd.1, hd.2.1, add_comm]
  · intro w hw
    obtain ⟨_, hd, ho⟩ := Finset.mem_filter.mp hw
    obtain ⟨u, rfl⟩ := of_peaks w (ho.trans hd.1.symm)
    obtain ⟨hc, hl, hv⟩ := (dyck_expand m n u).mp hd
    exact ⟨u, Finset.mem_filter.mpr ⟨mem_wordSet.mpr ⟨hl, hc⟩, hv⟩, rfl⟩

private lemma enumerator_selected (m n : ℕ) :
    enumerator m n n = Polynomial.C ((selected m n).card : ℝ) := by
  rw [selected, ofLength, Finset.filter_image,
    Finset.card_image_of_injective _ List.ofFn_injective, map_natCast, ← Finset.sum_boole]
  unfold enumerator
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  split
  · next h =>
    obtain ⟨u, hu⟩ := of_peaks _ (h.2.trans h.1.1.symm)
    rw [← hu, (expand_occ u).2, pow_zero]
  · rfl

theorem solution (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    enumerator m n n = Polynomial.C (((m*n+1).choose n : ℝ)/(m*n+1)) := by
  rw [enumerator_selected, ← selected_count, pad_count m n hm]
  congr 1
  apply (eq_div_iff (by positivity : (m : ℝ)*n+1 ≠ 0)).mpr
  rw [mul_comm]
  exact_mod_cast cycle_count m n
