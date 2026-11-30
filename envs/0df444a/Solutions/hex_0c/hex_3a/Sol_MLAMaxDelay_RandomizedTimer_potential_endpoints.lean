-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.potential_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:18.7062+00:00
-- url     : https://prove2.me/submissions/8ddfce02-35be-43c7-9c5c-c482926a673d

import Theorems.hex_62.hex_7d.Thm_MLAMaxDelay_RandomizedTimer_interval_bounds
import Theorems.hex_cd.hex_c3.Thm_MLAMaxDelay_RandomizedTimer_connected_cut_inequalities
import Theorems.hex_ad.hex_05.Thm_MLAMaxDelay_RandomizedTimer_greedy_nested
import Theorems.hex_20.hex_d9.Thm_MLAMaxDelay_RandomizedTimer_rc_greedy_props
import Theorems.hex_88.hex_40.Thm_MLAMaxDelay_RandomizedTimer_rc_busy_block_cost_ge
import Theorems.hex_1f.hex_f5.Thm_MLAMaxDelay_RandomizedTimer_partition_optimum
import Theorems.hex_3e.hex_6f.Thm_MLAMaxDelay_RandomizedTimer_rc_optimum_restrict_le

open MeasureTheory MLAMaxDelay.RandomizedTimer Filter Topology

namespace RC_INT

variable {V : Type} [Fintype V] [DecidableEq V]

lemma C_nonneg (T : WeightedTree V) (I : Input V) (i j : ℕ) : 0 ≤ intervalC T I i j := by
  unfold intervalC kappa spatialWeight
  exact Finset.sum_nonneg (fun v hv => T.nonneg v (Finset.ne_of_mem_erase hv))

lemma H_mono (T : WeightedTree V) (I : Input V) {θ θ' : ℝ} (h : θ ≤ θ') (i j : ℕ) :
    intervalH T I θ i j ≤ intervalH T I θ' i j := by
  unfold intervalH
  have := C_nonneg T I i j
  nlinarith

lemma connected_mono (T : WeightedTree V) (I : Input V) {θ θ' : ℝ} (h : θ ≤ θ') {i j : ℕ}
    (hc : Connected T I θ i j) : Connected T I θ' i j :=
  fun r hr => (hc r hr).trans (H_mono T I h i r)

lemma takeWhile_congr' {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.takeWhile p = l.takeWhile q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.takeWhile_cons]
    rw [h x (by simp)]
    rw [takeWhile_congr' p q l (fun y hy => h y (by simp [hy]))]

def Test (T : WeightedTree V) (I : Input V) (θ : ℝ) (i r : ℕ) : Prop :=
  epochTime I r - epochTime I i ≤ intervalH T I θ i r

lemma greedyFrom_congr (T : WeightedTree V) (I : Input V) (θ θ' : ℝ) (n : ℕ)
    (h : ∀ i r, i < n → r < n → (Test T I θ i r ↔ Test T I θ' i r)) :
    ∀ fuel i, greedyFrom T I θ n fuel i = greedyFrom T I θ' n fuel i
  | 0, i => by simp [greedyFrom]
  | fuel+1, i => by
    rw [greedyFrom, greedyFrom]
    split_ifs with hi
    · classical
      have hk : (List.range (n-i)).takeWhile (fun q => decide (Connected T I θ i (i+q+1))) =
          (List.range (n-i)).takeWhile (fun q => decide (Connected T I θ' i (i+q+1))) := by
        apply takeWhile_congr'
        intro q hq
        rw [List.mem_range] at hq
        rw [decide_eq_decide]
        constructor
        · intro hc r hr
          have := Finset.mem_Ioo.1 hr
          exact (h i r (by omega) (by omega)).1 (hc r hr)
        · intro hc r hr
          have := Finset.mem_Ioo.1 hr
          exact (h i r (by omega) (by omega)).2 (hc r hr)
      rw [hk]
      simp only [greedyFrom_congr T I θ θ' n h fuel]
    · rfl

lemma part_bounds : ∀ (i j : ℕ) (L : List EpochBlock), PartitionsInterval i j L →
    ∀ b ∈ L, i ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ j
  | i, j, [], _, b, hb => by simp at hb
  | i, j, c :: rest, h, b, hb => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    rcases List.mem_cons.1 hb with rfl | hb
    · omega
    · have := part_bounds c.2 j rest h4 b hb; omega

lemma sc_append (T : WeightedTree V) (I : Input V) (θ : ℝ) :
    ∀ (l1 l2 : List EpochBlock), StrictCuts T I θ (l1 ++ l2) →
      StrictCuts T I θ l1 ∧ StrictCuts T I θ l2
  | [], l2, h => ⟨trivial, h⟩
  | [b], l2, h => by
      refine ⟨trivial, ?_⟩
      cases l2 with
      | nil => trivial
      | cons c l2 => exact h.2
  | b :: c :: l1, l2, h => by
      have := sc_append T I θ (c :: l1) l2 h.2
      exact ⟨⟨h.1, this.1⟩, this.2⟩

lemma sc_flatten (T : WeightedTree V) (I : Input V) (θ : ℝ) :
    ∀ (G : List (List EpochBlock)), StrictCuts T I θ G.flatten → ∀ g ∈ G, StrictCuts T I θ g
  | [], _, g, hg => by simp at hg
  | g0 :: G, h, g, hg => by
    rw [List.flatten_cons] at h
    have := sc_append T I θ g0 G.flatten h
    rcases List.mem_cons.1 hg with rfl | hg
    · exact this.1
    · exact sc_flatten T I θ G this.2 g hg

lemma weak_of_strict (T : WeightedTree V) (I : Input V) (a b : ℝ) (hab : a < b) :
    ∀ g : List EpochBlock, (∀ θ, a ≤ θ → θ < b → StrictCuts T I θ g) → WeakCuts T I b g
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: g, h => by
    refine ⟨?_, weak_of_strict T I a b hab (y :: g) (fun θ h1 h2 => (h θ h1 h2).2)⟩
    by_contra hne
    rw [not_le] at hne
    set X := epochTime I y.1 - epochTime I x.1 with hX
    set C := intervalC T I x.1 x.2 with hCdef
    set H := intervalH T I b x.1 x.2 with hHdef
    have hC := C_nonneg T I x.1 x.2
    set δ := min (b - a) ((H - X) / (C + 1)) with hδ
    have hδpos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have hδ1 : δ ≤ b - a := min_le_left _ _
    have hδ2 : δ ≤ (H - X) / (C + 1) := min_le_right _ _
    have hs : intervalH T I (b - δ) x.1 x.2 < X := (h (b - δ) (by linarith) (by linarith)).1
    have hH : intervalH T I (b - δ) x.1 x.2 = H - δ * C := by
      simp only [hHdef, hCdef]; unfold intervalH; ring
    rw [hH] at hs
    have h3 : δ * C ≤ (H - X) / (C + 1) * C := mul_le_mul_of_nonneg_right hδ2 hC
    have h4 : (H - X) / (C + 1) * C < H - X := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

lemma sum_le_of_idx : ∀ (l1 l2 : List ℝ), l1.length = l2.length →
    (∀ k (h1 : k < l1.length) (h2 : k < l2.length), l1[k] ≤ l2[k]) → l1.sum ≤ l2.sum
  | [], [], _, _ => le_rfl
  | x :: l1, y :: l2, hl, h => by
    simp only [List.sum_cons]
    exact add_le_add (h 0 (by simp) (by simp))
      (sum_le_of_idx l1 l2 (by simpa using hl)
        (fun k h1 h2 => h (k+1) (by simpa using h1) (by simpa using h2)))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- Jump inequality at the right endpoint of a constancy interval. -/
lemma jump (T : WeightedTree V) (I : Input V) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hconst : ∀ θ, a ≤ θ → θ < b → greedyPartition T I θ = greedyPartition T I a) :
    ((greedyPartition T I a).map (fun x => intervalH T I b x.1 x.2)).sum ≤
      ((greedyPartition T I b).map (fun x => intervalH T I b x.1 x.2)).sum := by
  obtain ⟨G, hflat, hlen, hG⟩ := greedy_nested T I a b ha hab.le hb
  have hPa := rc_greedy_props T I a
  have hPb := rc_greedy_props T I b
  have strict : ∀ θ, a ≤ θ → θ < b → StrictCuts T I θ (greedyPartition T I a) := by
    intro θ h1 h2
    rw [← hconst θ h1 h2]
    exact (rc_greedy_props T I θ).2
  rw [← hflat, List.map_flatten, List.sum_flatten, List.map_map]
  apply sum_le_of_idx
  · simp [hlen]
  · intro k h1 h2
    simp only [List.length_map] at h1 h2
    simp only [List.getElem_map, Function.comp]
    obtain ⟨-, hpart⟩ := hG ⟨k, h1⟩
    have hget : (greedyPartition T I b)[k]?.getD (0,0) = (greedyPartition T I b)[k] := by
      rw [List.getElem?_eq_getElem h2]; rfl
    simp only [hget] at hpart
    have hmem := List.getElem_mem h2
    have hbd := part_bounds 0 (epochs I).length _ hPb.1.1 _ hmem
    have hb0 : 0 ≤ b := ha.trans hab.le
    refine (connected_cut_inequalities T I b hb0 hb _ _ hbd.2.1 hbd.2.2).2.2 G[k] ⟨hpart, ?_, ?_⟩
    · intro x hx
      have hxa : x ∈ greedyPartition T I a := by
        rw [← hflat]; exact List.mem_flatten.2 ⟨G[k], List.getElem_mem h1, hx⟩
      exact connected_mono T I hab.le (hPa.1.2.1 x hxa)
    · apply weak_of_strict T I a b hab
      intro θ h1' h2'
      exact sc_flatten T I θ G (by rw [hflat]; exact strict θ h1' h2') G[k] (List.getElem_mem h1)

end RC_INT

namespace RC_INT

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def QP (T : WeightedTree V) (I : Input V) (P : List EpochBlock) (x : ℝ) : ℝ :=
  (P.map (fun b => intervalH T I x b.1 b.2)).sum

noncomputable def AP (T : WeightedTree V) (I : Input V) (P : List EpochBlock) (x : ℝ) : ℝ :=
  (P.map (fun b => intervalD T I b.1 b.2 + x * intervalC T I b.1 b.2)).sum

noncomputable def sD (T : WeightedTree V) (I : Input V) (P : List EpochBlock) : ℝ :=
  (P.map (fun b => intervalD T I b.1 b.2)).sum

noncomputable def sC (T : WeightedTree V) (I : Input V) (P : List EpochBlock) : ℝ :=
  (P.map (fun b => intervalC T I b.1 b.2)).sum

lemma QP_eq (T : WeightedTree V) (I : Input V) (P : List EpochBlock) (x : ℝ) :
    QP T I P x = sD T I P - sC T I P + x * sC T I P := by
  induction P with
  | nil => simp [QP, sD, sC]
  | cons b P ih =>
    simp only [QP, sD, sC, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; unfold intervalH; ring

lemma AP_eq (T : WeightedTree V) (I : Input V) (P : List EpochBlock) (x : ℝ) :
    AP T I P x = sD T I P + x * sC T I P := by
  induction P with
  | nil => simp [AP, sD, sC]
  | cons b P ih =>
    simp only [AP, sD, sC, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

lemma ftc (T : WeightedTree V) (I : Input V) (P : List EpochBlock) (a b : ℝ) :
    ∫ x in a..b, Real.exp x * AP T I P x = Real.exp b * QP T I P b - Real.exp a * QP T I P a := by
  simp only [AP_eq, QP_eq]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.exp x * (sD T I P - sC T I P + x * sC T I P))
  · intro x _
    have h1 : HasDerivAt (fun y => sD T I P - sC T I P + y * sC T I P) (sC T I P) x := by
      simpa using ((hasDerivAt_id x).mul_const (sC T I P)).const_add (sD T I P - sC T I P)
    have h2 := (Real.hasDerivAt_exp x).mul h1
    exact h2.congr_deriv (by ring)
  · exact (by fun_prop : Continuous (fun x => Real.exp x * (sD T I P + x * sC T I P))).intervalIntegrable _ _

noncomputable def Fn (T : WeightedTree V) (I : Input V) (θ : ℝ) : ℝ :=
  Real.exp θ * AP T I (greedyPartition T I θ) θ

noncomputable def Q (T : WeightedTree V) (I : Input V) (θ : ℝ) : ℝ :=
  QP T I (greedyPartition T I θ) θ

def Good (T : WeightedTree V) (I : Input V) (a b : ℝ) : Prop :=
  IntervalIntegrable (Fn T I) volume a b ∧
    ∫ x in a..b, Fn T I x ≤ Real.exp b * Q T I b - Real.exp a * Q T I a

lemma good_base (T : WeightedTree V) (I : Input V) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hconst : ∀ θ, a ≤ θ → θ < b → greedyPartition T I θ = greedyPartition T I a) :
    Good T I a b := by
  set Pa := greedyPartition T I a with hPa
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → Fn T I x = Real.exp x * AP T I Pa x := by
    filter_upwards [Measure.ae_ne volume b] with x hxb hx
    rw [Set.uIoc_of_le hab.le] at hx
    unfold Fn
    rw [hconst x hx.1.le (lt_of_le_of_ne hx.2 hxb)]
  have hcont : Continuous (fun x => Real.exp x * AP T I Pa x) := by
    simp only [AP_eq]; fun_prop
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff]
    have h1 : IntegrableOn (fun x => Real.exp x * AP T I Pa x) (Set.uIoc a b) volume :=
      (intervalIntegrable_iff.1 (hcont.intervalIntegrable a b))
    refine h1.congr_fun_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact hae.mono (fun x hx hm => (hx hm).symm)
  · rw [intervalIntegral.integral_congr_ae hae, ftc]
    have hj := jump T I a b ha hab hb hconst
    have : QP T I Pa b ≤ Q T I b := hj
    have hQa : Q T I a = QP T I Pa a := rfl
    rw [hQa]
    have := mul_le_mul_of_nonneg_left this (Real.exp_pos b).le
    linarith

lemma good_trans (T : WeightedTree V) (I : Input V) (a b c : ℝ) (h1 : Good T I a c)
    (h2 : Good T I c b) : Good T I a b := by
  refine ⟨h1.1.trans h2.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1]
  linarith [h1.2, h2.2]

noncomputable def zpt (T : WeightedTree V) (I : Input V) (i r : ℕ) : ℝ :=
  (epochTime I r - epochTime I i - intervalD T I i r + intervalC T I i r) / intervalC T I i r

noncomputable def Zs (T : WeightedTree V) (I : Input V) : Finset ℝ :=
  ((Finset.range (epochs I).length) ×ˢ (Finset.range (epochs I).length)).image
    (fun p => zpt T I p.1 p.2)

lemma test_stable (T : WeightedTree V) (I : Input V) (a b θ : ℝ) (haθ : a ≤ θ) (hθb : θ < b)
    (i r : ℕ) (hz : ¬ (a < zpt T I i r ∧ zpt T I i r < b)) :
    Test T I θ i r ↔ Test T I a i r := by
  constructor
  · intro ht
    by_contra hna
    unfold Test intervalH at ht hna
    rw [not_le] at hna
    have hC := C_nonneg T I i r
    rcases hC.lt_or_eq with hC | hC
    · apply hz
      unfold zpt
      constructor
      · rw [lt_div_iff₀ hC]; linarith
      · refine lt_of_le_of_lt ?_ hθb
        rw [div_le_iff₀ hC]; linarith
    · rw [← hC] at ht hna; linarith
  · intro ht
    exact ht.trans (H_mono T I haθ i r)

lemma greedy_const (T : WeightedTree V) (I : Input V) (a b : ℝ)
    (hz : ∀ z ∈ Zs T I, ¬ (a < z ∧ z < b)) :
    ∀ θ, a ≤ θ → θ < b → greedyPartition T I θ = greedyPartition T I a := by
  intro θ h1 h2
  have key : ∀ i r, i < (epochs I).length → r < (epochs I).length →
      (Test T I θ i r ↔ Test T I a i r) := by
    intro i r hi hr
    apply test_stable T I a b θ h1 h2
    apply hz
    have hm : (i, r) ∈ (Finset.range (epochs I).length) ×ˢ (Finset.range (epochs I).length) :=
      Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hr⟩
    unfold Zs
    exact Finset.mem_image.2 ⟨(i, r), hm, rfl⟩
  exact greedyFrom_congr T I θ a (epochs I).length key (epochs I).length 0

lemma good_ind (T : WeightedTree V) (I : Input V) : ∀ N : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    ((Zs T I).filter (fun z => a < z ∧ z < b)).card ≤ N → Good T I a b := by
  intro N
  induction N with
  | zero =>
    intro a b ha hab hb hN
    rcases hab.lt_or_eq with hab | rfl
    · apply good_base T I a b ha hab hb
      apply greedy_const
      intro z hz hzab
      have : z ∈ (Zs T I).filter (fun z => a < z ∧ z < b) := Finset.mem_filter.2 ⟨hz, hzab⟩
      have h0 := Finset.card_eq_zero.1 (Nat.le_zero.1 hN)
      rw [h0] at this; simp at this
    · refine ⟨IntervalIntegrable.refl, ?_⟩
      simp
  | succ N ih =>
    intro a b ha hab hb hN
    by_cases hne : ((Zs T I).filter (fun z => a < z ∧ z < b)) = ∅
    · exact ih a b ha hab hb (by rw [hne]; simp)
    · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hc' := (Finset.mem_filter.1 hc).2
      have hlt1 : ((Zs T I).filter (fun z => a < z ∧ z < c)).card <
          ((Zs T I).filter (fun z => a < z ∧ z < b)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨c, hc, by simp⟩
        · intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, hz.2.1, hz.2.2.trans hc'.2⟩
      have hlt2 : ((Zs T I).filter (fun z => c < z ∧ z < b)).card <
          ((Zs T I).filter (fun z => a < z ∧ z < b)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨c, hc, by simp⟩
        · intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, hc'.1.trans hz.2.1, hz.2.2⟩
      exact good_trans T I a b c
        (ih a c ha hc'.1.le (hc'.2.le.trans hb) (by omega))
        (ih c b (ha.trans hc'.1.le) hc'.2.le hb (by omega))

end RC_INT


namespace RC_INT

variable {V : Type} [Fintype V] [DecidableEq V]

lemma potential_eq (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ : 0 ≤ θ) :
    potential T I θ = Q T (positiveInput T I) θ := by
  have h := (rc_busy_block_cost_ge T I θ hθ).2.2.1
  unfold potential Q QP
  dsimp only at h ⊢
  rw [h, List.map_map]
  rfl

lemma Q0_nonneg (T : WeightedTree V) (I : Input V) : 0 ≤ Q T I 0 := by
  unfold Q QP
  apply List.sum_nonneg
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have hbd := part_bounds 0 _ _ (rc_greedy_props T I 0).1.1 x hx
  have := (interval_bounds T I x.1 x.2 hbd.2.1 hbd.2.2).1
  unfold intervalH; linarith

lemma Q1_le (T : WeightedTree V) (I : Input V) : Q T I 1 ≤ intervalD T I 0 (epochs I).length := by
  rcases Nat.eq_zero_or_pos (epochs I).length with hn | hn
  · have h0 : greedyPartition T I 1 = [] := by
      unfold greedyPartition; rw [hn]; simp [greedyFrom]
    unfold Q QP; rw [h0]; simp only [List.map_nil, List.sum_nil]
    exact ENNReal.toReal_nonneg
  · have := (connected_cut_inequalities T I 1 zero_le_one le_rfl 0 _ hn le_rfl).2.2 _
      (rc_greedy_props T I 1).1
    have h1 : intervalH T I 1 0 (epochs I).length = intervalD T I 0 (epochs I).length := by
      unfold intervalH; ring
    unfold Q QP; linarith

lemma left_pt (T : WeightedTree V) (I : Input V) (z : ℝ) (hz : 0 < z) :
    ∃ a, 0 ≤ a ∧ a < z ∧ ∀ w ∈ Zs T I, ¬ (a < w ∧ w < z) := by
  classical
  set S := insert (0:ℝ) ((Zs T I).filter (· < z)) with hS
  have hne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.max' hne, Finset.le_max' _ _ (Finset.mem_insert_self _ _), ?_, ?_⟩
  · have := Finset.max'_mem S hne
    rcases Finset.mem_insert.1 this with h | h
    · rw [h]; exact hz
    · exact (Finset.mem_filter.1 h).2
  · rintro w hw ⟨h1, h2⟩
    have : w ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hw, h2⟩)
    exact absurd (Finset.le_max' _ _ this) (not_le.2 h1)

lemma right_pt (T : WeightedTree V) (I : Input V) (z : ℝ) (hz : z < 1) :
    ∃ b, z < b ∧ b ≤ 1 ∧ ∀ w ∈ Zs T I, ¬ (z < w ∧ w < b) := by
  classical
  set S := insert (1:ℝ) ((Zs T I).filter (z < ·)) with hS
  have hne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hne, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _), ?_⟩
  · have := Finset.min'_mem S hne
    rcases Finset.mem_insert.1 this with h | h
    · rw [h]; exact hz
    · exact (Finset.mem_filter.1 h).2
  · rintro w hw ⟨h1, h2⟩
    have : w ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hw, h1⟩)
    exact absurd (Finset.min'_le _ _ this) (not_le.2 h2)

lemma QP_cont (T : WeightedTree V) (I : Input V) (P : List EpochBlock) :
    Continuous (fun x => QP T I P x) := by
  have : (fun x => QP T I P x) = fun x => sD T I P - sC T I P + x * sC T I P :=
    funext (QP_eq T I P)
  rw [this]; fun_prop

lemma left_lim (T : WeightedTree V) (I : Input V) (z : ℝ) (hz : 0 < z) :
    ∃ a, 0 ≤ a ∧ a < z ∧
      (∀ θ, a ≤ θ → θ < z → greedyPartition T (positiveInput T I) θ =
        greedyPartition T (positiveInput T I) a) ∧
      HasLeftPotentialLimit T I z
        (QP T (positiveInput T I) (greedyPartition T (positiveInput T I) a) z) := by
  obtain ⟨a, ha, haz, hZ⟩ := left_pt T (positiveInput T I) z hz
  have hconst := greedy_const T (positiveInput T I) a z hZ
  refine ⟨a, ha, haz, hconst, ?_⟩
  set g := fun x => QP T (positiveInput T I) (greedyPartition T (positiveInput T I) a) x
  have ht : Tendsto g (𝓝[<] z) (𝓝 (g z)) :=
    ((QP_cont _ _ _).tendsto z).mono_left nhdsWithin_le_nhds
  have heq : g =ᶠ[𝓝[<] z] potential T I := by
    filter_upwards [Ioo_mem_nhdsLT haz] with θ hθ
    rw [potential_eq T I θ (ha.trans hθ.1.le)]
    unfold Q
    rw [hconst θ hθ.1.le hθ.2]
  exact ht.congr' heq

lemma right_lim (T : WeightedTree V) (I : Input V) (z : ℝ) (hz0 : 0 ≤ z) (hz : z < 1) :
    HasRightPotentialLimit T I z (Q T (positiveInput T I) z) := by
  obtain ⟨b, hzb, hb, hZ⟩ := right_pt T (positiveInput T I) z hz
  have hconst := greedy_const T (positiveInput T I) z b hZ
  set g := fun x => QP T (positiveInput T I) (greedyPartition T (positiveInput T I) z) x
  have ht : Tendsto g (𝓝[>] z) (𝓝 (g z)) :=
    ((QP_cont _ _ _).tendsto z).mono_left nhdsWithin_le_nhds
  have heq : g =ᶠ[𝓝[>] z] potential T I := by
    filter_upwards [Ioo_mem_nhdsGT hzb] with θ hθ
    rw [potential_eq T I θ (hz0.trans hθ.1.le)]
    unfold Q
    rw [hconst θ hθ.1.le hθ.2]
  exact ht.congr' heq

lemma intervalRequests_full (I : Input V) :
    intervalRequests I 0 (epochs I).length = I.requests := by
  classical
  unfold intervalRequests
  ext r
  simp only [Finset.mem_filter, List.drop_zero, Nat.sub_zero, List.take_length,
    and_iff_left_iff_imp]
  intro hr
  unfold epochs
  rw [Finset.mem_sort]
  exact Finset.mem_image_of_mem _ hr

lemma restrict_full (I : Input V) (A : Finset ℕ) (h : A = I.requests) :
    restrictInput I A = I := by
  subst h
  cases I
  simp [restrictInput]

lemma intervalD_full (T : WeightedTree V) (I : Input V) :
    intervalD T I 0 (epochs I).length = optimumReal T I := by
  unfold intervalD
  rw [restrict_full I _ (intervalRequests_full I)]

end RC_INT

open RC_INT in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (hI : I.requests.Nonempty) :
    ∃ qzero qone : ℝ, HasRightPotentialLimit T I 0 qzero ∧
      HasLeftPotentialLimit T I 1 qone ∧ 0 ≤ qzero ∧ qone ≤ optimumReal T I := by
  obtain ⟨a, ha, ha1, hconst, hL⟩ := left_lim T I 1 one_pos
  refine ⟨_, _, right_lim T I 0 le_rfl one_pos, hL, Q0_nonneg T _, ?_⟩
  have hj := jump T (positiveInput T I) a 1 ha ha1 le_rfl hconst
  have h1 := Q1_le T (positiveInput T I)
  rw [intervalD_full] at h1
  have h2 : optimumReal T (positiveInput T I) ≤ optimumReal T I := by
    unfold optimumReal
    exact ENNReal.toReal_mono (partition_optimum T I).2.1 (rc_optimum_restrict_le T I _)
  have h3 : Q T (positiveInput T I) 1 =
      ((greedyPartition T (positiveInput T I) 1).map
        (fun x => intervalH T (positiveInput T I) 1 x.1 x.2)).sum := rfl
  unfold QP
  linarith
