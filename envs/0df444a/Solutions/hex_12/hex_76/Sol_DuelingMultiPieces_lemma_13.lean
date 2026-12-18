-- Prove2me | solution 1 for DuelingMultiPieces.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:06:40.318508+00:00
-- url     : https://prove2.me/submissions/bea00594-6890-4c50-91bc-5449ca72a165

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_e2.hex_7a.Def_DuelingMultiPieces_SpikedDensities

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

lemma cutPt_zero {k : ℕ} (x : Fin k → ℝ) : cutPt x 0 = 0 := by simp [cutPt]

lemma cutPt_of_gt {k : ℕ} (x : Fin k → ℝ) {i : ℕ} (h : k < i) : cutPt x i = 1 := by
  unfold cutPt; rw [dif_neg (by omega), dif_neg (by omega)]

lemma cutPt_succ_le {k : ℕ} (x : CutVec k) (i : ℕ) : cutPt x.1 i ≤ cutPt x.1 (i + 1) := by
  obtain ⟨hmono, hmem⟩ := x.2
  unfold cutPt
  rw [dif_neg (Nat.succ_ne_zero i)]
  by_cases h0 : i = 0
  · subst h0; simp only [dite_true]
    split_ifs with h
    · exact (hmem _).1
    · norm_num
  · rw [dif_neg h0]
    by_cases hi : i + 1 ≤ k
    · rw [dif_pos hi, dif_pos (by omega)]
      apply hmono
      simp only [Fin.mk_le_mk]; omega
    · rw [dif_neg hi]
      split_ifs with h
      · exact (hmem _).2
      · rfl

lemma cutPt_mono {k : ℕ} (x : CutVec k) : Monotone (cutPt x.1) :=
  monotone_nat_of_le_succ (cutPt_succ_le x)

lemma cutPt_mem {k : ℕ} (x : CutVec k) (i : ℕ) : cutPt x.1 i ∈ Icc (0 : ℝ) 1 := by
  unfold cutPt
  split_ifs
  · simp
  · exact x.2.2 _
  · simp

/-- The alternating piece is a.e. equal to the union of half-open intervals. -/
lemma altPiece_ae_eq {k : ℕ} (x : CutVec k) (j : Fin 2) :
    (altPiece x.1 j : Set ℝ) =ᵐ[volume]
      (⋃ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = (j : ℕ)),
        Ioc (cutPt x.1 i) (cutPt x.1 (i + 1)) : Set ℝ) := by
  have hfin : (⋃ i ∈ Finset.range (k + 2), ({cutPt x.1 i} : Set ℝ)).Countable :=
    Set.Countable.biUnion (Finset.countable_toSet _) (fun _ _ => countable_singleton _)
  have hnull : volume (⋃ i ∈ Finset.range (k + 2), ({cutPt x.1 i} : Set ℝ)) = 0 :=
    hfin.measure_zero _
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null _ hnull
    intro t ht
    simp only [altPiece, mem_sdiff, mem_iUnion, mem_Icc, Finset.mem_filter, Finset.mem_range,
      mem_Ioc, exists_prop, not_exists, not_and] at ht
    obtain ⟨⟨i, hik, hij, h1, h2⟩, hn⟩ := ht
    simp only [mem_iUnion, mem_singleton_iff, Finset.mem_range, exists_prop]
    refine ⟨i, by omega, ?_⟩
    by_contra hne
    exact hn i ⟨by omega, hij⟩ (lt_of_le_of_ne h1 (Ne.symm hne)) h2
  · apply measure_mono_null _ (measure_empty (μ := volume))
    intro t ht
    simp only [altPiece, mem_sdiff, mem_iUnion, mem_Icc, Finset.mem_filter, Finset.mem_range,
      mem_Ioc, exists_prop, not_exists, not_and] at ht
    obtain ⟨⟨i, ⟨hik, hij⟩, h1, h2⟩, hn⟩ := ht
    exact absurd (hn i (by omega) hij h1.le) (not_not.2 h2)

lemma pairwise_disjoint_Ioc {k : ℕ} (x : CutVec k) (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint (fun i => Ioc (cutPt x.1 i) (cutPt x.1 (i + 1))) := by
  intro i _ i' _ hii'
  rcases lt_or_gt_of_ne hii' with h | h
  · exact Set.Ioc_disjoint_Ioc_of_le (cutPt_mono x (by omega))
  · exact (Set.Ioc_disjoint_Ioc_of_le (cutPt_mono x (by omega))).symm

/-- Integral of an integrable-on-`[0,1]` function over a bin of the alternating partition. -/
lemma integral_altPiece {k : ℕ} (x : CutVec k) (j : Fin 2) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    ∫ t in altPiece x.1 j, v t =
      ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = (j : ℕ)),
        ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), v t := by
  rw [setIntegral_congr_set (altPiece_ae_eq x j)]
  rw [integral_biUnion_finset _ (fun i _ => measurableSet_Ioc) (pairwise_disjoint_Ioc x _)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_of_le (cutPt_succ_le x i)]
  · intro i _
    apply hv.mono_set
    intro t ht
    exact ⟨le_trans (cutPt_mem x i).1 ht.1.le, le_trans ht.2 (cutPt_mem x (i + 1)).2⟩

lemma intervalIntegrable_cut {k : ℕ} (x : CutVec k) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) (i : ℕ) :
    IntervalIntegrable v volume (cutPt x.1 i) (cutPt x.1 (i + 1)) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (cutPt_succ_le x i)]
  apply hv.mono_set
  exact Icc_subset_Icc (cutPt_mem x i).1 (cutPt_mem x (i + 1)).2

/-- The two bins of the alternating partition split the integral over `[0,1]`. -/
lemma integral_altPiece_add {k : ℕ} (x : CutVec k) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    (∫ t in altPiece x.1 0, v t) + (∫ t in altPiece x.1 1, v t) =
      ∫ t in Icc (0 : ℝ) 1, v t := by
  rw [integral_altPiece x 0 v hv, integral_altPiece x 1 v hv]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1))
    (fun i => i % 2 = ((0 : Fin 2) : ℕ)) (fun i => ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), v t)
  have hfilt : (Finset.range (k + 1)).filter (fun i => ¬ i % 2 = ((0 : Fin 2) : ℕ)) =
      (Finset.range (k + 1)).filter (fun i => i % 2 = ((1 : Fin 2) : ℕ)) := by
    apply Finset.filter_congr
    intro i _
    simp only [Fin.val_zero, Fin.val_one]
    omega
  rw [hfilt] at hsplit
  rw [hsplit, intervalIntegral.sum_integral_adjacent_intervals
    (fun i _ => intervalIntegrable_cut x v hv i)]
  rw [cutPt_zero, cutPt_of_gt _ (by omega), intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

lemma pieceValue_add {k : ℕ} (x : CutVec k) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece x.1 0) + pieceValue v (altPiece x.1 1) =
      ∫ t in Icc (0 : ℝ) 1, v t :=
  integral_altPiece_add x v hv

lemma altPiece_subset {k : ℕ} (x : CutVec k) (j : Fin 2) :
    altPiece x.1 j ⊆ Icc (0 : ℝ) 1 := by
  intro t ht
  simp only [altPiece, mem_iUnion, mem_Icc] at ht
  obtain ⟨i, _, _, h1, h2⟩ := ht
  exact ⟨le_trans (cutPt_mem x i).1 h1, le_trans h2 (cutPt_mem x (i + 1)).2⟩

lemma altPiece_measurable {k : ℕ} (x : CutVec k) (j : Fin 2) :
    MeasurableSet (altPiece x.1 j) := by
  unfold altPiece
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => measurableSet_Icc

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

/-! ### Counting parities -/

lemma card_even_range (n : ℕ) :
    ((Finset.range n).filter (fun i => i % 2 = 0)).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

lemma card_odd_range (n : ℕ) :
    ((Finset.range n).filter (fun i => i % 2 = 1)).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

/-! ### Geometry of the spiked construction -/

lemma half_cast (k : ℕ) (hk : 2 ≤ k) : (1 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by
  exact_mod_cast (show 1 ≤ k / 2 by omega)

lemma highLen_pos (k : ℕ) : 0 < highLen k := by
  unfold highLen; positivity

lemma numHigh_mul_highLen (k : ℕ) :
    (numHigh k : ℝ) * highLen k = (2 * ((k / 2 : ℕ) : ℝ) + 2) / (6 * ((k / 2 : ℕ) : ℝ) + 3) := by
  unfold numHigh highLen
  have : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by positivity
  push_cast
  field_simp
  ring

lemma one_sub_numHigh_mul (k : ℕ) :
    1 - (numHigh k : ℝ) * highLen k = (4 * ((k / 2 : ℕ) : ℝ) + 1) / (6 * ((k / 2 : ℕ) : ℝ) + 3) := by
  rw [numHigh_mul_highLen]
  have : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by positivity
  field_simp
  ring

lemma lowLen_pos (k : ℕ) (hk : 1 ≤ k) : 0 < lowLen k := by
  unfold lowLen
  rw [one_sub_numHigh_mul]
  have : (0 : ℝ) < ((k + 1) / 2 : ℕ) := by exact_mod_cast (show 0 < (k + 1) / 2 by omega)
  unfold numLow
  positivity

lemma lowValue_eq (k : ℕ) :
    lowValue k = 3 * ((k / 2 : ℕ) : ℝ) / (4 * ((k / 2 : ℕ) : ℝ) + 1) := by
  unfold lowValue
  rw [one_sub_numHigh_mul]
  have h0 : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by positivity
  have e : 1 - 3 / 2 * ((numHigh k : ℝ) * highLen k) =
      3 * ((k / 2 : ℕ) : ℝ) / (6 * ((k / 2 : ℕ) : ℝ) + 3) := by
    rw [numHigh_mul_highLen]; field_simp; ring
  rw [e]
  field_simp

lemma lowValue_lt (k : ℕ) : lowValue k < 3 / 4 := by
  rw [lowValue_eq]
  have h0 : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma lowValue_gt (k : ℕ) (hk : 2 ≤ k) : 1 / 2 < lowValue k := by
  rw [lowValue_eq]
  have h1 := half_cast k hk
  rw [lt_div_iff₀ (by positivity)]
  linarith

lemma intervalStart_succ (k i : ℕ) :
    intervalStart k (i + 1) = intervalStart k i + (if i % 2 = 0 then highLen k else lowLen k) := by
  unfold intervalStart
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    have h3 : (2 * m + 1) / 2 = m := by omega
    have h4 : 2 * m / 2 = m := by omega
    rw [if_pos (by omega)]
    simp only [h1, h2, h4]
    push_cast; ring
  · have h1 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
    have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h4 : (2 * m + 1) / 2 = m := by omega
    rw [if_neg (by omega), h1, h2, h4]
    push_cast; ring

lemma intervalStart_zero (k : ℕ) : intervalStart k 0 = 0 := by simp [intervalStart]

lemma intervalStart_last (k : ℕ) (hk : 1 ≤ k) : intervalStart k (k + 1) = 1 := by
  have hL : (numLow k : ℝ) ≠ 0 := by
    unfold numLow; exact_mod_cast (show (k + 1) / 2 ≠ 0 by omega)
  have key : (numHigh k : ℝ) * highLen k + (numLow k : ℝ) * lowLen k = 1 := by
    unfold lowLen; field_simp; ring
  unfold intervalStart
  rw [← key]
  unfold numHigh numLow
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h1 : (2 * m + 1 + 1) / 2 = 2 * m / 2 + 1 := by omega
    have h2 : (2 * m + 1) / 2 = (2 * m + 1) / 2 := rfl
    rw [h1]
    all_goals (push_cast; ring)
  · have h1 : (2 * m + 1 + 1 + 1) / 2 = (2 * m + 1) / 2 + 1 := by omega
    rw [h1]
    all_goals (push_cast; ring)

lemma intervalStart_strictMono (k : ℕ) (hk : 1 ≤ k) : StrictMono (intervalStart k) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [intervalStart_succ]
  split_ifs
  · linarith [highLen_pos k]
  · linarith [lowLen_pos k hk]

lemma intervalStart_mono (k : ℕ) (hk : 1 ≤ k) : Monotone (intervalStart k) :=
  (intervalStart_strictMono k hk).monotone

lemma intervalStart_mem (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i ≤ k + 1) :
    intervalStart k i ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← intervalStart_zero k]; exact intervalStart_mono k hk (Nat.zero_le _)
  · rw [← intervalStart_last k hk]; exact intervalStart_mono k hk hi

/-- On `[s_i, s_{i+1})`, `x` is in the high region iff `i` is even. -/
lemma inHigh_iff (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i ≤ k) (x : ℝ)
    (hx1 : intervalStart k i ≤ x) (hx2 : x < intervalStart k (i + 1)) :
    InHigh k x ↔ i % 2 = 0 := by
  constructor
  · rintro ⟨i', hi', hev, h1, h2⟩
    have h2' : x < intervalStart k (i' + 1) := by
      rw [intervalStart_succ, if_pos hev]; exact h2
    have hsm := intervalStart_strictMono k hk
    have : i = i' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hsm.monotone (show i + 1 ≤ i' by omega); linarith
      · have := hsm.monotone (show i' + 1 ≤ i by omega); linarith
    subst this; exact hev
  · intro hev
    refine ⟨i, hi, hev, hx1, ?_⟩
    rw [intervalStart_succ, if_pos hev] at hx2; exact hx2

lemma sigma0_eq (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i ≤ k) (x : ℝ)
    (hx1 : intervalStart k i ≤ x) (hx2 : x < intervalStart k (i + 1)) :
    sigma0 k x = if i % 2 = 0 then 3 / 2 else lowValue k := by
  unfold sigma0
  by_cases h : i % 2 = 0
  · rw [if_pos ((inHigh_iff k hk i hi x hx1 hx2).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((inHigh_iff k hk i hi x hx1 hx2).1 h')), if_neg h]

/-- Interval integral of a function that is constant on `(a, b)`. -/
lemma integral_const_on_Ioo (f : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b)
    (hf : ∀ x, a < x → x < b → f x = c) : ∫ t in a..b, f t = c * (b - a) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (g := fun _ => c)
      (fun x hx => hf x hx.1 hx.2)]
  simp [hab, mul_comm]

/-- Interval integral of a function that is constant on `[a, b)`. -/
lemma integral_const_on_Ico (f : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b)
    (hf : ∀ x, a ≤ x → x < b → f x = c) : ∫ t in a..b, f t = c * (b - a) :=
  integral_const_on_Ioo f a b c hab (fun x h1 h2 => hf x h1.le h2)

lemma integral_sigma0_piece (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i ≤ k) (a b : ℝ)
    (ha : intervalStart k i ≤ a) (hab : a ≤ b) (hb : b ≤ intervalStart k (i + 1)) :
    ∫ t in a..b, sigma0 k t = (if i % 2 = 0 then 3 / 2 else lowValue k) * (b - a) :=
  integral_const_on_Ico _ a b _ hab
    (fun x hx1 hx2 => sigma0_eq k hk i hi x (ha.trans hx1) (lt_of_lt_of_le hx2 hb))

/-! ### Measurability and integrability -/

lemma measurableSet_inHigh (k : ℕ) : MeasurableSet {x : ℝ | InHigh k x} := by
  have : {x : ℝ | InHigh k x} =
      ⋃ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = 0),
        Ico (intervalStart k i) (intervalStart k i + highLen k) := by
    ext x
    simp only [InHigh, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range, mem_Ico,
      exists_prop]
    constructor
    · rintro ⟨i, h1, h2, h3, h4⟩; exact ⟨i, ⟨by omega, h2⟩, h3, h4⟩
    · rintro ⟨i, ⟨h1, h2⟩, h3, h4⟩; exact ⟨i, by omega, h2, h3, h4⟩
  rw [this]
  exact Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ico)

lemma measurable_sigma0 (k : ℕ) : Measurable (sigma0 k) := by
  unfold sigma0
  exact Measurable.ite (measurableSet_inHigh k) measurable_const measurable_const

lemma measurable_sigmaSpike (k : ℕ) (w z : ℝ) : Measurable (sigmaSpike k w z) := by
  unfold sigmaSpike
  have hm : Measurable (fun x : ℝ => x / highLen k) := measurable_id.div_const _
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const
    (measurable_sigma0 k))
  · exact (measurableSet_Ioi.preimage hm).inter (measurableSet_Iic.preimage hm)
  · exact (measurableSet_Ioi.preimage hm).inter (measurableSet_Iio.preimage hm)

lemma integrableOn_of_bdd (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M) :
    IntegrableOn f (Icc (0 : ℝ) 1) := by
  refine Measure.integrableOn_of_bounded (M := M) (by simp) hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hM x)

lemma abs_sigma0_le (k : ℕ) (x : ℝ) : |sigma0 k x| ≤ 2 := by
  have h1 := lowValue_lt k
  have h2 : 0 ≤ lowValue k := by rw [lowValue_eq]; positivity
  unfold sigma0
  split_ifs
  · norm_num [abs_of_pos]
  · rw [abs_of_nonneg h2]; linarith

lemma abs_sigmaSpike_le (k : ℕ) (w z x : ℝ) : |sigmaSpike k w z x| ≤ 2 := by
  unfold sigmaSpike
  split_ifs
  · norm_num
  · norm_num
  · exact abs_sigma0_le k x

lemma integrableOn_sigma0 (k : ℕ) : IntegrableOn (sigma0 k) (Icc (0 : ℝ) 1) :=
  integrableOn_of_bdd _ (measurable_sigma0 k) 2 (abs_sigma0_le k)

lemma integrableOn_sigmaSpike (k : ℕ) (w z : ℝ) :
    IntegrableOn (sigmaSpike k w z) (Icc (0 : ℝ) 1) :=
  integrableOn_of_bdd _ (measurable_sigmaSpike k w z) 2 (abs_sigmaSpike_le k w z)

lemma intervalIntegrable_of_bdd (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_iff).2 ?_
  refine Measure.integrableOn_of_bounded (M := M) ?_ hf.aestronglyMeasurable ?_
  · exact (measure_mono Set.uIoc_subset_uIcc).trans_lt (by simp) |>.ne
  · exact Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hM x)

lemma ii_sigma0 (k : ℕ) (a b : ℝ) : IntervalIntegrable (sigma0 k) volume a b :=
  intervalIntegrable_of_bdd _ (measurable_sigma0 k) 2 (abs_sigma0_le k) a b

lemma ii_sigmaSpike (k : ℕ) (w z a b : ℝ) : IntervalIntegrable (sigmaSpike k w z) volume a b :=
  intervalIntegrable_of_bdd _ (measurable_sigmaSpike k w z) 2 (abs_sigmaSpike_le k w z) a b

/-! ### Total value -/

lemma sum_parity (n : ℕ) (A B : ℝ) :
    ∑ i ∈ Finset.range n, (if i % 2 = 0 then A else B) = ((n + 1) / 2 : ℕ) * A + (n / 2 : ℕ) * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : n % 2 = 0
    · rw [if_pos h]
      have h1 : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      rw [h1, h2]; push_cast; ring
    · rw [if_neg h]
      have h1 : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [h1, h2]; push_cast; ring

lemma integral_sigma0_total (k : ℕ) (hk : 1 ≤ k) : ∫ t in (0 : ℝ)..1, sigma0 k t = 1 := by
  have hse : ∫ t in (0 : ℝ)..1, sigma0 k t =
      ∫ t in intervalStart k 0..intervalStart k (k + 1), sigma0 k t := by
    rw [intervalStart_zero, intervalStart_last k hk]
  rw [hse, ← intervalIntegral.sum_integral_adjacent_intervals (fun i _ => ii_sigma0 k _ _)]
  have : ∀ i ∈ Finset.range (k + 1), ∫ t in intervalStart k i..intervalStart k (i + 1), sigma0 k t
      = if i % 2 = 0 then 3 / 2 * highLen k else lowValue k * lowLen k := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [integral_sigma0_piece k hk i (by omega) _ _ le_rfl
      ((intervalStart_mono k hk) (Nat.le_succ i)) le_rfl, intervalStart_succ]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl this, sum_parity]
  have hk2 : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
  rw [hk2]
  have hL : (1 : ℝ) - (numHigh k : ℝ) * highLen k ≠ 0 := by
    rw [one_sub_numHigh_mul]; positivity
  have hnL : (((k + 1) / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show (k + 1) / 2 ≠ 0 by omega)
  unfold lowValue lowLen numLow
  unfold numHigh at hL ⊢
  field_simp
  push_cast
  ring

lemma integral_Icc_eq_interval (f : ℝ → ℝ) :
    ∫ t in Icc (0 : ℝ) 1, f t = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

lemma highLen_lower (k : ℕ) (hk : 2 ≤ k) : 4 / (9 * (k : ℝ)) ≤ highLen k := by
  unfold highLen
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (((k / 2 : ℕ) : ℝ)) * 2 ≤ k := by exact_mod_cast (Nat.div_mul_le_self k 2)
  have h0 : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma highLen_le (k : ℕ) (hk : 2 ≤ k) : highLen k ≤ 2 / 9 := by
  unfold highLen
  have := half_cast k hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

/-! ### Counting cuts below a point -/

section Count

variable {k : ℕ} (x : CutVec k)

/-- Number of cuts strictly below `t`. -/
noncomputable def ncut (t : ℝ) : ℕ := (Finset.univ.filter (fun i : Fin k => x.1 i < t)).card

lemma lt_ncut {t : ℝ} (i : Fin k) (h : x.1 i < t) : i.val < ncut x t := by
  unfold ncut
  have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun i : Fin k => x.1 i < t) := by
    intro i' hi'
    simp only [Finset.mem_Iic] at hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_le_of_lt (x.2.1 hi') h
  have := Finset.card_le_card hsub
  rw [Fin.card_Iic] at this
  omega

lemma ncut_le {t : ℝ} (i : Fin k) (h : t ≤ x.1 i) : ncut x t ≤ i.val := by
  unfold ncut
  have hsub : Finset.univ.filter (fun i : Fin k => x.1 i < t) ⊆ Finset.Iio i := by
    intro i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    simp only [Finset.mem_Iio]
    by_contra hc
    push Not at hc
    have := x.2.1 hc
    linarith
  have := Finset.card_le_card hsub
  rwa [Fin.card_Iio] at this

lemma ncut_le_k (t : ℝ) : ncut x t ≤ k := by
  unfold ncut
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma ncut_mono {t t' : ℝ} (h : t ≤ t') : ncut x t ≤ ncut x t' := by
  unfold ncut
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  linarith

lemma ncut_lt_of {t t' : ℝ} (i : Fin k) (h1 : t ≤ x.1 i) (h2 : x.1 i < t') :
    ncut x t < ncut x t' := by
  unfold ncut
  apply Finset.card_lt_card
  refine ⟨fun j hj => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    linarith
  · have := hsub (show i ∈ Finset.univ.filter (fun i : Fin k => x.1 i < t') by simp [h2])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    linarith

lemma cutPt_ncut_le (t : ℝ) (ht : 0 ≤ t) : cutPt x.1 (ncut x t) ≤ t := by
  by_cases h0 : ncut x t = 0
  · rw [h0, cutPt_zero]; exact ht
  · have hk := ncut_le_k x t
    unfold cutPt
    rw [dif_neg h0, dif_pos hk]
    by_contra hc
    push Not at hc
    have := ncut_le x ⟨ncut x t - 1, by omega⟩ hc.le
    simp at this
    omega

lemma le_cutPt_ncut_succ (t : ℝ) (ht : t ≤ 1) : t ≤ cutPt x.1 (ncut x t + 1) := by
  by_cases hk : ncut x t + 1 ≤ k
  · unfold cutPt
    rw [dif_neg (by omega), dif_pos hk]
    by_contra hc
    push Not at hc
    have := lt_ncut x ⟨ncut x t + 1 - 1, by omega⟩ hc
    simp at this
  · rw [cutPt_of_gt x.1 (by omega)]; exact ht

/-- A region with no cut in its interior lies in a single slot. -/
lemma pure_slot (p q : ℝ) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hpure : ∀ i : Fin k, ¬ (p < x.1 i ∧ x.1 i < q)) :
    cutPt x.1 (ncut x q) ≤ p ∧ q ≤ cutPt x.1 (ncut x q + 1) := by
  refine ⟨?_, le_cutPt_ncut_succ x q hq⟩
  by_cases h0 : ncut x q = 0
  · rw [h0, cutPt_zero]; exact hp
  · have hk := ncut_le_k x q
    unfold cutPt
    rw [dif_neg h0, dif_pos hk]
    have hlt : x.1 ⟨ncut x q - 1, by omega⟩ < q := by
      by_contra hc
      push Not at hc
      have := ncut_le x ⟨ncut x q - 1, by omega⟩ hc
      simp at this
      omega
    by_contra hc
    push Not at hc
    exact hpure _ ⟨hc, hlt⟩

end Count

/-- **Parity counting** (the core of Lemma 11). Along regions `1, …, k`, a region either
contains a cut (`n` increases) or is whole, in which case the parity of its slot is forced
(`(n i + i) % 2 = c`). Then at least `k - 1` cuts are needed. -/
lemma count_lemma (k c : ℕ) (n : ℕ → ℕ) (hmono : ∀ i < k, n i ≤ n (i + 1))
    (hstep : ∀ i, i < k → (n i + 1 ≤ n (i + 1) ∨ (n (i + 1) + (i + 1)) % 2 = c)) :
    n 0 + k ≤ n k + 1 := by
  have key : ∀ i ≤ k, n 0 + i ≤ n i ∨ (n i + 1 = n 0 + i ∧ (n 0 + 1 + c) % 2 = 0) := by
    intro i hi
    induction i with
    | zero => left; omega
    | succ i ih =>
      have ih := ih (by omega)
      have hm := hmono i (by omega)
      rcases hstep i (by omega) with h | h <;> omega
  rcases key k le_rfl with h | h <;> omega

/-! ### The spike difference `σ_{w;z} - σ_0` -/

section SpikeDiff

variable (k : ℕ) (w z : ℝ)

/-- `D = σ_{w;z} − σ_0`. -/
noncomputable def sD (t : ℝ) : ℝ := sigmaSpike k w z t - sigma0 k t

lemma ii_sD (a b : ℝ) : IntervalIntegrable (sD k w z) volume a b :=
  (ii_sigmaSpike k w z a b).sub (ii_sigma0 k a b)

lemma sD_zero (hk : 1 ≤ k) (hw0 : 0 < w) (t : ℝ)
    (h : t ≤ (z - w) * highLen k ∨ (z + w) * highLen k ≤ t) : sD k w z t = 0 := by
  have hℓ := highLen_pos k
  have hwl := mul_pos hw0 hℓ
  unfold sD sigmaSpike
  have h1 : ¬ (z - w < t / highLen k ∧ t / highLen k ≤ z) := by
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · rw [lt_div_iff₀ hℓ] at h1; linarith
    · rw [div_le_iff₀ hℓ] at h2
      nlinarith
  have h2 : ¬ (z < t / highLen k ∧ t / highLen k < z + w) := by
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · rw [lt_div_iff₀ hℓ] at h1
      have : z - w < z := by
        by_contra hc; push Not at hc
        rw [div_lt_iff₀ hℓ] at h2; nlinarith
      nlinarith
    · rw [div_lt_iff₀ hℓ] at h2; linarith
  simp only [h1, h2, if_false, sub_self]

lemma sigma0_first (hk : 1 ≤ k) (t : ℝ) (h0 : 0 ≤ t) (h1 : t < highLen k) : sigma0 k t = 3 / 2 := by
  have := sigma0_eq k hk 0 (Nat.zero_le _) t (by rw [intervalStart_zero]; exact h0)
    (by rw [intervalStart_succ, intervalStart_zero]; simpa using h1)
  simpa using this

lemma sD_left (hk : 1 ≤ k) (hz : z ≤ 11 / 12) (hzw : 0 < z - w) (t : ℝ)
    (h1 : (z - w) * highLen k < t) (h2 : t ≤ z * highLen k) : sD k w z t = 1 / 2 := by
  have hℓ := highLen_pos k
  unfold sD sigmaSpike
  have c1 : z - w < t / highLen k ∧ t / highLen k ≤ z :=
    ⟨by rw [lt_div_iff₀ hℓ]; linarith, by rw [div_le_iff₀ hℓ]; linarith⟩
  rw [if_pos c1, sigma0_first k hk t (by nlinarith) (by nlinarith)]
  norm_num

lemma sD_right (hk : 1 ≤ k) (hzw : z + w < 1) (hw : 0 < w) (hz0 : 0 < z) (t : ℝ)
    (h1 : z * highLen k < t) (h2 : t < (z + w) * highLen k) : sD k w z t = -1 / 2 := by
  have hℓ := highLen_pos k
  unfold sD sigmaSpike
  have c1 : ¬ (z - w < t / highLen k ∧ t / highLen k ≤ z) := by
    rintro ⟨_, h⟩; rw [div_le_iff₀ hℓ] at h; linarith
  have c2 : z < t / highLen k ∧ t / highLen k < z + w :=
    ⟨by rw [lt_div_iff₀ hℓ]; linarith, by rw [div_lt_iff₀ hℓ]; linarith⟩
  rw [if_neg c1, if_pos c2, sigma0_first k hk t (by nlinarith) (by nlinarith)]
  norm_num

/-- `G(t) = ∫_0^t (σ_{w;z} − σ_0)`. -/
noncomputable def sG (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, sD k w z s

lemma sG_sub (c d : ℝ) : ∫ s in c..d, sD k w z s = sG k w z d - sG k w z c := by
  unfold sG
  rw [intervalIntegral.integral_interval_sub_left (ii_sD k w z 0 d) (ii_sD k w z 0 c)]

variable (hk : 1 ≤ k) (hz : z ∈ Icc (5 / 6 : ℝ) (11 / 12)) (hw : w ∈ Ioc (0 : ℝ) (1 / 48))
include hk hz hw

lemma sG_low (t : ℝ) (h0 : 0 ≤ t) (h : t ≤ (z - w) * highLen k) : sG k w z t = 0 := by
  unfold sG
  rw [integral_const_on_Ioo _ 0 t 0 h0 (fun s _ hs => sD_zero k w z hk hw.1 s (Or.inl (by linarith)))]
  ring

lemma sG_mid1 (t : ℝ) (h1 : (z - w) * highLen k ≤ t) (h2 : t ≤ z * highLen k) :
    sG k w z t = (t - (z - w) * highLen k) / 2 := by
  have hℓ := highLen_pos k
  have ha0 : 0 ≤ (z - w) * highLen k := by
    apply mul_nonneg _ hℓ.le; linarith [hz.1, hw.2]
  have := sG_sub k w z ((z - w) * highLen k) t
  rw [sG_low k w z hk hz hw _ ha0 le_rfl, sub_zero] at this
  rw [← this, integral_const_on_Ioo _ _ t (1 / 2) h1 (fun s hs1 hs2 =>
    sD_left k w z hk hz.2 (by linarith [hz.1, hw.2]) s hs1 (by linarith))]
  ring

lemma sG_mid2 (t : ℝ) (h1 : z * highLen k ≤ t) (h2 : t ≤ (z + w) * highLen k) :
    sG k w z t = w * highLen k / 2 - (t - z * highLen k) / 2 := by
  have hℓ := highLen_pos k
  have hzl := sG_mid1 k w z hk hz hw (z * highLen k) (by nlinarith [hw.1]) le_rfl
  have := sG_sub k w z (z * highLen k) t
  have hint : ∫ s in z * highLen k..t, sD k w z s = -1 / 2 * (t - z * highLen k) :=
    integral_const_on_Ioo _ _ t (-1 / 2) h1 (fun s hs1 hs2 =>
      sD_right k w z hk (by linarith [hz.2, hw.2]) hw.1 (by linarith [hz.1]) s hs1 (by linarith))
  rw [hint, hzl] at this
  linarith

lemma sG_high (t : ℝ) (h : (z + w) * highLen k ≤ t) : sG k w z t = 0 := by
  have hℓ := highLen_pos k
  have hb := sG_mid2 k w z hk hz hw ((z + w) * highLen k) (by nlinarith [hw.1]) le_rfl
  have := sG_sub k w z ((z + w) * highLen k) t
  rw [integral_const_on_Ioo _ _ t 0 h (fun s hs1 _ => sD_zero k w z hk hw.1 s (Or.inr hs1.le))] at this
  linarith

lemma sG_nonneg (t : ℝ) (h0 : 0 ≤ t) : 0 ≤ sG k w z t := by
  have hℓ := highLen_pos k
  rcases le_total t ((z - w) * highLen k) with h | h
  · rw [sG_low k w z hk hz hw t h0 h]
  rcases le_total t (z * highLen k) with h' | h'
  · rw [sG_mid1 k w z hk hz hw t h h']; linarith
  rcases le_total t ((z + w) * highLen k) with h'' | h''
  · rw [sG_mid2 k w z hk hz hw t h' h'']; nlinarith
  · rw [sG_high k w z hk hz hw t h'']

lemma sG_out (t : ℝ) (h0 : 0 ≤ t)
    (h : t ≤ (z - w) * highLen k ∨ (z + w) * highLen k ≤ t) : sG k w z t = 0 := by
  rcases h with h | h
  · exact sG_low k w z hk hz hw t h0 h
  · exact sG_high k w z hk hz hw t h

end SpikeDiff

/-! ### Slot sums -/

section Slots

/-- Indicator of the high-value region. -/
noncomputable def indH (k : ℕ) (t : ℝ) : ℝ := by
  classical
  exact if InHigh k t then 1 else 0

lemma measurable_indH (k : ℕ) : Measurable (indH k) := by
  unfold indH
  exact Measurable.ite (measurableSet_inHigh k) measurable_const measurable_const

lemma indH_nonneg (k : ℕ) (t : ℝ) : 0 ≤ indH k t := by
  unfold indH; split_ifs <;> norm_num

lemma indH_le_one (k : ℕ) (t : ℝ) : indH k t ≤ 1 := by
  unfold indH; split_ifs <;> norm_num

lemma ii_indH (k : ℕ) (a b : ℝ) : IntervalIntegrable (indH k) volume a b :=
  intervalIntegrable_of_bdd _ (measurable_indH k) 1
    (fun t => by rw [abs_of_nonneg (indH_nonneg k t)]; exact indH_le_one k t) a b

lemma sigma0_split (k : ℕ) (t : ℝ) :
    sigma0 k t = lowValue k + (3 / 2 - lowValue k) * indH k t := by
  unfold sigma0 indH
  split_ifs <;> ring

lemma int_sigma0_split (k : ℕ) (a b : ℝ) :
    ∫ t in a..b, sigma0 k t = lowValue k * (b - a) + (3 / 2 - lowValue k) * ∫ t in a..b, indH k t := by
  simp_rw [sigma0_split k]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((ii_indH k a b).const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul]
  simp [smul_eq_mul]; ring

lemma int_mono_sub (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hii : ∀ a b, IntervalIntegrable f volume a b) {c p q d : ℝ} (hcp : c ≤ p) (hpq : p ≤ q)
    (hqd : q ≤ d) : ∫ t in p..q, f t ≤ ∫ t in c..d, f t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii c p) (hii p d),
    ← intervalIntegral.integral_add_adjacent_intervals (hii p q) (hii q d)]
  have h1 : 0 ≤ ∫ t in c..p, f t := intervalIntegral.integral_nonneg hcp (fun t _ => hf t)
  have h2 : 0 ≤ ∫ t in q..d, f t := intervalIntegral.integral_nonneg hqd (fun t _ => hf t)
  linarith

lemma int_indH_region (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i ≤ k) :
    ∫ t in intervalStart k i..intervalStart k (i + 1), indH k t =
      if i % 2 = 0 then highLen k else 0 := by
  have hlt := intervalStart_strictMono k hk (Nat.lt_succ_self i)
  have hsucc := intervalStart_succ k i
  rw [integral_const_on_Ico _ _ _ (if i % 2 = 0 then 1 else 0) hlt.le (fun t h1 h2 => by
    unfold indH
    have := inHigh_iff k hk i hi t h1 h2
    by_cases hp : i % 2 = 0
    · rw [if_pos (this.2 hp), if_pos hp]
    · rw [if_neg (fun h => hp (this.1 h)), if_neg hp])]
  rw [hsucc]
  split_ifs <;> ring

/-- The bin filter. -/
def bfilt (k : ℕ) (j : Fin 2) : Finset ℕ := (Finset.range (k + 1)).filter (fun i => i % 2 = (j : ℕ))

variable {k : ℕ} (x : CutVec k)

lemma pv_sum (j : Fin 2) (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece x.1 j) =
      ∑ i ∈ bfilt k j, ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), v t :=
  integral_altPiece x j v hv

lemma len_sum (j : Fin 2) :
    pieceValue (fun _ => 1) (altPiece x.1 j) = ∑ i ∈ bfilt k j, (cutPt x.1 (i + 1) - cutPt x.1 i) := by
  rw [pv_sum x j _ (integrableOn_const (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  simp

lemma v0_sum (j : Fin 2) :
    pieceValue (sigma0 k) (altPiece x.1 j) =
      lowValue k * pieceValue (fun _ => 1) (altPiece x.1 j) +
        (3 / 2 - lowValue k) * ∑ i ∈ bfilt k j, ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), indH k t := by
  rw [pv_sum x j _ (integrableOn_sigma0 k), len_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [int_sigma0_split]

lemma spike_sum (w z : ℝ) (j : Fin 2) :
    pieceValue (sigmaSpike k w z) (altPiece x.1 j) - pieceValue (sigma0 k) (altPiece x.1 j) =
      ∑ i ∈ bfilt k j, (sG k w z (cutPt x.1 (i + 1)) - sG k w z (cutPt x.1 i)) := by
  rw [pv_sum x j _ (integrableOn_sigmaSpike k w z), pv_sum x j _ (integrableOn_sigma0 k),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sG_sub, ← intervalIntegral.integral_sub (ii_sigmaSpike k w z _ _) (ii_sigma0 k _ _)]
  rfl

end Slots

/-! ### The two arithmetic bounds -/

lemma alpha_bound (k : ℕ) (hk : 2 ≤ k) (Bv H V : ℝ) (hV : V ≤ 1 / 2)
    (hVeq : V = lowValue k * Bv + (3 / 2 - lowValue k) * H) (hH : 39 / 48 * highLen k ≤ H) :
    Bv ≤ 2 / 3 - 1 / (6 * (k : ℝ)) := by
  set m : ℝ := ((k / 2 : ℕ) : ℝ) with hm
  have hm1 : 1 ≤ m := half_cast k hk
  have hmk : 2 * m ≤ k := by
    rw [hm]; exact_mod_cast (show 2 * (k / 2) ≤ k by omega)
  have hlam : lowValue k = 3 * m / (4 * m + 1) := lowValue_eq k
  have hℓ : highLen k = 1 / (3 * (m + 1 / 2)) := rfl
  have e1 : (3 / 2 - lowValue k) * highLen k = 1 / (4 * m + 1) := by
    rw [hlam, hℓ]; field_simp; ring
  have hpos : 0 ≤ 3 / 2 - lowValue k := by linarith [lowValue_lt k]
  have h2 : (3 / 2 - lowValue k) * (39 / 48 * highLen k) ≤ (3 / 2 - lowValue k) * H :=
    mul_le_mul_of_nonneg_left hH hpos
  have h3 : (3 / 2 - lowValue k) * (39 / 48 * highLen k) = 39 / 48 * (1 / (4 * m + 1)) := by
    rw [← e1]; ring
  have h4 : lowValue k * Bv ≤ 1 / 2 - 39 / 48 * (1 / (4 * m + 1)) := by linarith
  rw [hlam] at h4
  have h5 : Bv * (3 * m) ≤ 2 * m - 5 / 16 := by
    have hpos' : (0 : ℝ) < 4 * m + 1 := by linarith
    have : 3 * m / (4 * m + 1) * Bv * (4 * m + 1) ≤ (1 / 2 - 39 / 48 * (1 / (4 * m + 1))) * (4 * m + 1) :=
      mul_le_mul_of_nonneg_right h4 hpos'.le
    have e2 : 3 * m / (4 * m + 1) * Bv * (4 * m + 1) = Bv * (3 * m) := by field_simp
    have e3 : (1 / 2 - 39 / 48 * (1 / (4 * m + 1))) * (4 * m + 1) = 2 * m - 5 / 16 := by
      field_simp; ring
    linarith
  have hkr : (0 : ℝ) < k := by linarith
  have hB : Bv ≤ (2 * m - 5 / 16) / (3 * m) := by rw [le_div_iff₀ (by linarith)]; linarith
  have e5 : (2 * m - 5 / 16) / (3 * m) = 2 / 3 - 5 / (48 * m) := by field_simp; ring
  have : 1 / (6 * (k : ℝ)) ≤ 5 / (48 * m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

lemma beta_bound (k : ℕ) (hk : 2 ≤ k) (La Ha V Bv : ℝ) (hV : 1 / 2 ≤ V)
    (hVeq : V = lowValue k * La + (3 / 2 - lowValue k) * Ha) (hL : lowLen k ≤ La - Ha)
    (hsum : La + Bv = 1) : Bv ≤ 2 / 3 - 1 / (6 * (k : ℝ)) := by
  set m : ℝ := ((k / 2 : ℕ) : ℝ) with hm
  set nL : ℝ := (((k + 1) / 2 : ℕ) : ℝ) with hnL
  have hm1 : 1 ≤ m := half_cast k hk
  have hnL1 : 1 ≤ nL := by rw [hnL]; exact_mod_cast (show 1 ≤ (k + 1) / 2 by omega)
  have hnLk : nL ≤ k := by rw [hnL]; exact_mod_cast (show (k + 1) / 2 ≤ k by omega)
  have hlam : lowValue k = 3 * m / (4 * m + 1) := lowValue_eq k
  have hll : lowLen k = (4 * m + 1) / (6 * m + 3) / nL := by
    unfold lowLen; rw [one_sub_numHigh_mul]; rfl
  have e1 : (3 / 2 - lowValue k) * lowLen k = 1 / (2 * nL) := by
    rw [hlam, hll]; field_simp; ring
  have hpos : 0 ≤ 3 / 2 - lowValue k := by linarith [lowValue_lt k]
  have h2 : (3 / 2 - lowValue k) * Ha ≤ (3 / 2 - lowValue k) * (La - lowLen k) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos
  have h3 : 1 / 2 ≤ 3 / 2 * La - 1 / (2 * nL) := by
    have : (3 / 2 - lowValue k) * (La - lowLen k) = (3 / 2 - lowValue k) * La - 1 / (2 * nL) := by
      rw [← e1]; ring
    nlinarith
  have hkr : (0 : ℝ) < k := by linarith
  have h4 : 1 / (6 * (k : ℝ)) ≤ 1 / (3 * nL) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h5 : 1 / (2 * nL) = 3 / 2 * (1 / (3 * nL)) := by field_simp
  linarith

/-! ### Lemma 13 -/

lemma cutPt_out {k : ℕ} (x : CutVec k) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hno : ∀ q : Fin k, a < x.1 q → b ≤ x.1 q) (i : ℕ) :
    cutPt x.1 i ≤ a ∨ b ≤ cutPt x.1 i := by
  unfold cutPt
  split_ifs with h0 h1
  · left; exact ha
  · by_cases h : a < x.1 ⟨i - 1, by omega⟩
    · right; exact hno _ h
    · left; push Not at h; exact h
  · right; exact hb

lemma pv_add_rev' {k : ℕ} (x : CutVec k) (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1))
    (j : Fin 2) : pieceValue v (altPiece x.1 j) + pieceValue v (altPiece x.1 j.rev) =
      ∫ t in Icc (0 : ℝ) 1, v t := by
  have h := pieceValue_add x v hv
  fin_cases j
  · simpa using h
  · simp only [Fin.mk_one, Fin.isValue]
    rw [show (1 : Fin 2).rev = 0 from rfl]; linarith

lemma indH_first (k : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t < highLen k) : indH k t = 1 := by
  unfold indH
  rw [if_pos ⟨0, Nat.zero_le _, rfl, by rw [intervalStart_zero]; exact h0,
    by rw [intervalStart_zero]; linarith⟩]

theorem lemma_13' (k : ℕ) (hk : 2 ≤ k) (z w : ℝ) (hz : z ∈ Icc (5 / 6 : ℝ) (11 / 12))
    (hw : w ∈ Ioc (0 : ℝ) (1 / 48)) (x : CutVec k) (j : Fin 2) (hx : Distinguishes k w z x j) :
    pieceValue (fun _ => 1) (altPiece x.1 j) ≤ 2 / 3 - 1 / (6 * (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hℓ := highLen_pos k
  have hℓ29 := highLen_le k hk
  set ℓ := highLen k with hℓdef
  set a := (z - w) * ℓ with hadef
  set b := (z + w) * ℓ with hbdef
  have ha0 : 0 ≤ a := mul_nonneg (by linarith [hz.1, hw.2]) hℓ.le
  have hbl : b < ℓ := by
    have : z + w < 1 := by linarith [hz.2, hw.2]
    rw [hbdef]; nlinarith
  have hb1 : b ≤ 1 := by linarith
  have ha39 : 39 / 48 * ℓ ≤ a := by
    have : 39 / 48 ≤ z - w := by linarith [hz.1, hw.2]
    rw [hadef]; nlinarith
  obtain ⟨d1, d2, d3⟩ := hx
  -- totals
  have tot0 : ∀ j' : Fin 2, pieceValue (sigma0 k) (altPiece x.1 j') +
      pieceValue (sigma0 k) (altPiece x.1 j'.rev) = 1 := by
    intro j'
    rw [pv_add_rev' x _ (integrableOn_sigma0 k), integral_Icc_eq_interval,
      integral_sigma0_total k hk1]
  have totS : ∀ j' : Fin 2, pieceValue (sigmaSpike k w z) (altPiece x.1 j') +
      pieceValue (sigmaSpike k w z) (altPiece x.1 j'.rev) = 1 := by
    intro j'
    rw [pv_add_rev' x _ (integrableOn_sigmaSpike k w z), integral_Icc_eq_interval]
    have e : ∀ t, sigmaSpike k w z t = sigma0 k t + sD k w z t := fun t => by unfold sD; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (ii_sigma0 k 0 1) (ii_sD k w z 0 1),
      integral_sigma0_total k hk1]
    have : sG k w z 1 = 0 := sG_high k w z hk1 hz hw 1 hb1
    unfold sG at this
    rw [this]; ring
  have totL : ∀ j' : Fin 2, pieceValue (fun _ => (1 : ℝ)) (altPiece x.1 j') +
      pieceValue (fun _ => (1 : ℝ)) (altPiece x.1 j'.rev) = 1 := by
    intro j'
    rw [pv_add_rev' x _ (integrableOn_const (by simp))]
    simp
  -- step 1: a cut in the spike
  have hspike : ∃ q : Fin k, a < x.1 q ∧ x.1 q < b := by
    by_contra hno
    push Not at hno
    have hG : ∀ i, sG k w z (cutPt x.1 i) = 0 := fun i =>
      sG_out k w z hk1 hz hw _ (cutPt_mem x i).1 (cutPt_out x a b ha0 hb1 hno i)
    have heq : ∀ j' : Fin 2, pieceValue (sigmaSpike k w z) (altPiece x.1 j') =
        pieceValue (sigma0 k) (altPiece x.1 j') := by
      intro j'
      have := spike_sum x w z j'
      simp only [hG, sub_self, Finset.sum_const_zero] at this
      linarith
    rw [heq, heq] at d1
    rw [heq, heq] at d3
    rcases d3 with h | h <;> linarith
  obtain ⟨q, hq1, hq2⟩ := hspike
  set c0 := ncut x ℓ with hc0def
  have hc0 : 1 ≤ c0 := by have := lt_ncut x q (show x.1 q < ℓ by linarith); omega
  -- the two bounds
  by_contra hbig
  push Not at hbig
  have V0B : pieceValue (sigma0 k) (altPiece x.1 j) ≤ 1 / 2 := by linarith [tot0 j]
  have V0A : 1 / 2 ≤ pieceValue (sigma0 k) (altPiece x.1 j.rev) := by linarith [tot0 j]
  have noAlpha : ¬ (39 / 48 * ℓ ≤ ∑ i ∈ bfilt k j,
      ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), indH k t) := fun h =>
    absurd (alpha_bound k hk _ _ _ V0B (v0_sum x j) h) (not_le.2 hbig)
  have noBeta : ¬ (lowLen k ≤ pieceValue (fun _ => (1 : ℝ)) (altPiece x.1 j.rev) -
      ∑ i ∈ bfilt k j.rev, ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), indH k t) := fun h =>
    absurd (beta_bound k hk _ _ _ _ V0A (v0_sum x j.rev) h (by linarith [totL j]))
      (not_le.2 hbig)
  -- slot containment
  have slotH : ∀ (j' : Fin 2) (m : ℕ), m ≤ k → m % 2 = (j' : ℕ) → ∀ p r : ℝ,
      cutPt x.1 m ≤ p → p ≤ r → r ≤ cutPt x.1 (m + 1) →
        ∫ t in p..r, indH k t ≤ ∑ i ∈ bfilt k j', ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), indH k t := by
    intro j' m hm hmj p r h1 h2 h3
    have hmem : m ∈ bfilt k j' := by
      unfold bfilt; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hmj⟩
    refine le_trans (int_mono_sub _ (indH_nonneg k) (ii_indH k) h1 h2 h3) ?_
    exact Finset.single_le_sum (f := fun i => ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), indH k t)
      (fun i _ => intervalIntegral.integral_nonneg (cutPt_succ_le x i)
        (fun t _ => indH_nonneg k t)) hmem
  have slotL : ∀ (j' : Fin 2) (m : ℕ), m ≤ k → m % 2 = (j' : ℕ) → ∀ p r : ℝ,
      cutPt x.1 m ≤ p → p ≤ r → r ≤ cutPt x.1 (m + 1) →
        ∫ t in p..r, (1 - indH k t) ≤ pieceValue (fun _ => (1 : ℝ)) (altPiece x.1 j') -
          ∑ i ∈ bfilt k j', ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), indH k t := by
    intro j' m hm hmj p r h1 h2 h3
    have hmem : m ∈ bfilt k j' := by
      unfold bfilt; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hmj⟩
    have hii : ∀ c d : ℝ, IntervalIntegrable (fun t => 1 - indH k t) volume c d :=
      fun c d => intervalIntegrable_const.sub (ii_indH k c d)
    have hterm : ∀ i, (cutPt x.1 (i + 1) - cutPt x.1 i) -
        ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), indH k t =
          ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), (1 - indH k t) := by
      intro i
      rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_indH k _ _)]
      simp
    rw [len_sum, ← Finset.sum_sub_distrib]
    simp_rw [hterm]
    refine le_trans (int_mono_sub _ (fun t => by linarith [indH_le_one k t]) hii h1 h2 h3) ?_
    exact Finset.single_le_sum (f := fun i => ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), (1 - indH k t))
      (fun i _ => intervalIntegral.integral_nonneg (cutPt_succ_le x i)
        (fun t _ => by linarith [indH_le_one k t])) hmem
  rcases Nat.lt_or_ge c0 2 with hc | hc
  · -- exactly one cut below `ℓ`: it is the spike cut, and Bob's piece contains `[0, a]`
    have hq0 : q.val = 0 := by have := lt_ncut x q (show x.1 q < ℓ by linarith); omega
    have hx1 : ℓ ≤ x.1 ⟨1, by omega⟩ := by
      by_contra h
      push Not at h
      have := lt_ncut x ⟨1, by omega⟩ h
      simp only at this
      omega
    have c1eq : cutPt x.1 1 = x.1 q := by
      have : q = ⟨0, by omega⟩ := Fin.ext hq0
      rw [this]; simp [cutPt, hk1]
    have c2eq : cutPt x.1 2 = x.1 ⟨1, by omega⟩ := by
      unfold cutPt; rw [dif_neg (by omega), dif_pos hk]
    have c2ge : ∀ i, 2 ≤ i → ℓ ≤ cutPt x.1 i := fun i hi => by
      rw [← c2eq] at hx1; exact hx1.trans (cutPt_mono x hi)
    have Gpos : 0 ≤ pieceValue (sigmaSpike k w z) (altPiece x.1 0) -
        pieceValue (sigma0 k) (altPiece x.1 0) := by
      rw [spike_sum x w z 0]
      apply Finset.sum_nonneg
      intro i hi
      unfold bfilt at hi
      simp only [Finset.mem_filter, Finset.mem_range, Fin.val_zero] at hi
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        rw [cutPt_zero, sG_low k w z hk1 hz hw 0 le_rfl ha0, zero_add, c1eq]
        linarith [sG_nonneg k w z hk1 hz hw (x.1 q) (by linarith)]
      · have h2 : 2 ≤ i := by omega
        rw [sG_high k w z hk1 hz hw _ ((c2ge i h2).trans' hbl.le),
          sG_high k w z hk1 hz hw _ ((c2ge (i + 1) (by omega)).trans' hbl.le)]
        simp
    have hj0 : j = 0 := by
      by_contra hj
      have hj1 : j = 1 := by
        fin_cases j
        · exact absurd rfl hj
        · rfl
      subst hj1
      have e1 := totS 1
      have e2 := tot0 1
      rw [show (1 : Fin 2).rev = 0 from rfl] at e1 e2 d1 d2 d3
      rcases d3 with h | h <;> linarith
    subst hj0
    apply noAlpha
    have hs := slotH 0 0 (by omega) rfl 0 a (by rw [cutPt_zero]) ha0 (by rw [c1eq]; linarith)
    have hint : ∫ t in (0 : ℝ)..a, indH k t = a := by
      rw [integral_const_on_Ico _ 0 a 1 ha0 (fun t h1 h2 => indH_first k t h1 (by linarith))]
      ring
    linarith
  · -- at least two cuts below `ℓ`: parity counting on the regions `I_1, …, I_k`
    have hmono : ∀ i < k, ncut x (intervalStart k (i + 1)) ≤ ncut x (intervalStart k (i + 1 + 1)) :=
      fun i _ => ncut_mono x (intervalStart_mono k hk1 (by omega))
    have hstep : ∀ i, i < k → (ncut x (intervalStart k (i + 1)) + 1 ≤
        ncut x (intervalStart k (i + 1 + 1)) ∨
        (ncut x (intervalStart k (i + 1 + 1)) + (i + 1)) % 2 = ((j : ℕ) + 1) % 2) := by
      intro i hi
      by_cases hcut : ∃ q' : Fin k, intervalStart k (i + 1) < x.1 q' ∧
          x.1 q' < intervalStart k (i + 1 + 1)
      · left
        obtain ⟨q', h1, h2⟩ := hcut
        exact ncut_lt_of x q' h1.le h2
      · right
        have hmem1 := intervalStart_mem k hk1 (i + 1) (by omega)
        have hmem2 := intervalStart_mem k hk1 (i + 1 + 1) (by omega)
        obtain ⟨hs1, hs2⟩ := pure_slot x _ _ hmem1.1 hmem2.2 (fun q' hq' => hcut ⟨q', hq'⟩)
        set m := ncut x (intervalStart k (i + 1 + 1)) with hmdef
        have hm : m ≤ k := ncut_le_k x _
        have hlt := intervalStart_strictMono k hk1 (Nat.lt_succ_self (i + 1))
        have hjv := j.isLt
        rcases Nat.mod_two_eq_zero_or_one (i + 1) with hpar | hpar
        · -- a high-value region: it must not lie in Bob's piece
          have hne : m % 2 ≠ (j : ℕ) := by
            intro hmj
            apply noAlpha
            have := slotH j m hm hmj _ _ hs1 hlt.le hs2
            rw [int_indH_region k hk1 (i + 1) (by omega), if_pos hpar] at this
            linarith
          omega
        · -- a low-value region: it must not lie in Alice's piece
          have hne : m % 2 ≠ (j.rev : ℕ) := by
            intro hmj
            apply noBeta
            have := slotL j.rev m hm hmj _ _ hs1 hlt.le hs2
            have hreg : ∫ t in intervalStart k (i + 1)..intervalStart k (i + 1 + 1), (1 - indH k t) =
                lowLen k := by
              rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_indH k _ _),
                int_indH_region k hk1 (i + 1) (by omega), if_neg (by omega),
                intervalStart_succ k (i + 1), if_neg (by omega)]
              simp
            linarith
          rw [Fin.val_rev] at hne
          omega
    have key := count_lemma k (((j : ℕ) + 1) % 2) (fun i => ncut x (intervalStart k (i + 1)))
      hmono hstep
    have h1 : intervalStart k (0 + 1) = ℓ := by
      rw [intervalStart_succ, intervalStart_zero]; simp [hℓdef]
    simp only [h1] at key
    have := ncut_le_k x (intervalStart k (k + 1))
    omega

end Aux

end DuelingMultiPieces

open DuelingMultiPieces MeasureTheory Set in
theorem solution (k : ℕ) (hk : 2 ≤ k) (z w : ℝ) (hz : z ∈ Icc (5 / 6 : ℝ) (11 / 12))
    (hw : w ∈ Ioc (0 : ℝ) (1 / 48)) (x : CutVec k) (j : Fin 2) (hx : Distinguishes k w z x j) :
    pieceValue (fun _ => 1) (altPiece x.1 j) ≤ 2 / 3 - 1 / (6 * (k : ℝ)) :=
  DuelingMultiPieces.Aux.lemma_13' k hk z w hz hw x j hx
