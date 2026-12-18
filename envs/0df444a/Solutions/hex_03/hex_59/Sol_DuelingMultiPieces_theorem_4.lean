-- Prove2me | solution 1 for DuelingMultiPieces.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:32:53.93517+00:00
-- url     : https://prove2.me/submissions/60cf87e9-7d2e-4cf2-b602-50759043f2ab

import Theorems.hex_d3.hex_d7.Thm_DuelingMultiPieces_proposition_6
import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_e2.hex_7a.Def_DuelingMultiPieces_SpikedDensities
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame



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

/-! ### Densities: interval values -/

/-- `V(a,b) = ∫_a^b v`. -/
noncomputable def ival (v : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, v t

section Dens

variable {δ Δ : ℝ} {v : ℝ → ℝ}

lemma dens_ii (hv : IsDensity δ Δ v) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable v volume a b := by
  apply (hv.1.mono_set _).intervalIntegrable
  exact uIcc_subset_Icc ha hb

lemma ival_add (hv : IsDensity δ Δ v) {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) : ival v a b + ival v b c = ival v a c :=
  intervalIntegral.integral_add_adjacent_intervals (dens_ii hv ha hb) (dens_ii hv hb hc)

lemma ival_lower (hv : IsDensity δ Δ v) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : δ * (b - a) ≤ ival v a b := by
  unfold ival
  have : ∫ t in a..b, δ = δ * (b - a) := by simp [mul_comm]
  rw [← this]
  apply intervalIntegral.integral_mono_on hab (by simp) (dens_ii hv ha hb)
  intro t ht
  exact (hv.2.1 t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).1

lemma ival_upper (hv : IsDensity δ Δ v) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : ival v a b ≤ Δ * (b - a) := by
  unfold ival
  have : ∫ t in a..b, Δ = Δ * (b - a) := by simp [mul_comm]
  rw [← this]
  apply intervalIntegral.integral_mono_on hab (dens_ii hv ha hb) (by simp)
  intro t ht
  exact (hv.2.1 t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).2

lemma ival_total (hv : IsDensity δ Δ v) : ival v 0 1 = 1 := by
  unfold ival
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact hv.2.2

lemma ival_self (a : ℝ) : ival v a a = 0 := by simp [ival]

lemma dens_delta_le_one (hv : IsDensity δ Δ v) : δ ≤ 1 := by
  have := ival_lower hv (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [ival_total hv] at this; linarith

lemma dens_one_le_Delta (hv : IsDensity δ Δ v) : 1 ≤ Δ := by
  have := ival_upper hv (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [ival_total hv] at this; linarith

lemma ival_nonneg (hv : IsDensity δ Δ v) (hδ : 0 < δ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : 0 ≤ ival v a b := by
  have := ival_lower hv ha hb hab; nlinarith

/-- Strict monotonicity in the right endpoint, quantitative form. -/
lemma ival_mono_right (hv : IsDensity δ Δ v) {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hbc : b ≤ c) :
    ival v a b + δ * (c - b) ≤ ival v a c := by
  rw [← ival_add hv ha hb hc]
  have := ival_lower hv hb hc hbc
  linarith

end Dens

/-! ### Two-cut partitions -/

/-- The 2-cut vector `(a, b)`, clamped into `0 ≤ a ≤ b ≤ 1`. -/
noncomputable def mk2 (a b : ℝ) : CutVec 2 :=
  ⟨![max 0 (min a 1), max (max 0 (min a 1)) (min b 1)], by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simp⟩

lemma mk2_cutPt (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    cutPt (mk2 a b).1 0 = 0 ∧ cutPt (mk2 a b).1 1 = a ∧ cutPt (mk2 a b).1 2 = b ∧
      cutPt (mk2 a b).1 3 = 1 := by
  refine ⟨cutPt_zero _, ?_, ?_, cutPt_of_gt _ (by norm_num)⟩
  · simp [cutPt, mk2, min_eq_left (hab.trans hb), max_eq_right ha]
  · simp [cutPt, mk2, min_eq_left (hab.trans hb), max_eq_right ha, min_eq_left hb,
      max_eq_right hab]

/-- Values of the two bins of `mk2 a b`. -/
lemma pv_mk2 {δ Δ : ℝ} {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    pieceValue v (altPiece (mk2 a b).1 1) = ival v a b ∧
      pieceValue v (altPiece (mk2 a b).1 0) = 1 - ival v a b := by
  obtain ⟨h0, h1, h2, h3⟩ := mk2_cutPt a b ha hab hb
  have hs := pieceValue_add (mk2 a b) v hv.1
  rw [hv.2.2] at hs
  have hb1 : pieceValue v (altPiece (mk2 a b).1 1) = ival v a b := by
    unfold pieceValue
    rw [integral_altPiece (mk2 a b) 1 v hv.1]
    have : (Finset.range (2 + 1)).filter (fun i => i % 2 = ((1 : Fin 2) : ℕ)) = {1} := by decide
    rw [this, Finset.sum_singleton, h1, h2]; rfl
  refine ⟨hb1, ?_⟩
  linarith

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

/-- A cut vector from a monotone sequence `c` with `c 0 = 0`, `c (k+1) = 1`. -/
def mkCut (k : ℕ) (c : ℕ → ℝ) (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (k + 1) = 1) :
    CutVec k :=
  ⟨fun m => c (m + 1), fun m m' h => hc (by simp only [Fin.le_def] at h; omega),
    fun m => ⟨by rw [← h0]; exact hc (Nat.zero_le _), by rw [← h1]; exact hc (by omega)⟩⟩

lemma cutPt_mkCut (k : ℕ) (c : ℕ → ℝ) (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (k + 1) = 1)
    (i : ℕ) (hi : i ≤ k + 1) : cutPt (mkCut k c hc h0 h1).1 i = c i := by
  unfold cutPt mkCut
  split_ifs with h h'
  · subst h; exact h0.symm
  · simp only; congr 1; omega
  · have : i = k + 1 := by omega
    subst this; exact h1.symm

/-- Integral over a bin of `mkCut`. -/
lemma integral_mkCut (k : ℕ) (c : ℕ → ℝ) (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (k + 1) = 1)
    (j : Fin 2) (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece (mkCut k c hc h0 h1).1 j) =
      ∑ i ∈ Finset.range (k + 1), if i % 2 = (j : ℕ) then ∫ t in c i..c (i + 1), v t else 0 := by
  unfold pieceValue
  rw [integral_altPiece _ j v hv, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [cutPt_mkCut k c hc h0 h1 i (by omega), cutPt_mkCut k c hc h0 h1 (i + 1) (by omega)]

lemma pv_add_rev {k : ℕ} (x : CutVec k) (j : Fin 2) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece x.1 j) + pieceValue v (altPiece x.1 j.rev) =
      ∫ t in Icc (0 : ℝ) 1, v t := by
  fin_cases j
  · exact pieceValue_add x v hv
  · rw [add_comm]; exact pieceValue_add x v hv

lemma integrableOn_one : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (0 : ℝ) 1) :=
  integrableOn_const (by simp) (by simp)

lemma pv_one_add {k : ℕ} (x : CutVec k) (j : Fin 2) :
    pieceValue (fun _ => 1) (altPiece x.1 j) + pieceValue (fun _ => 1) (altPiece x.1 j.rev) = 1 := by
  rw [pv_add_rev x j _ integrableOn_one]; simp

lemma pv_one_nonneg (S : Set ℝ) : 0 ≤ pieceValue (fun _ => 1) S := by
  unfold pieceValue; exact integral_nonneg (fun _ => zero_le_one)

lemma pv_one_le {k : ℕ} (x : CutVec k) (j : Fin 2) :
    pieceValue (fun _ => 1) (altPiece x.1 j) ≤ 1 := by
  have := pv_one_add x j
  have := pv_one_nonneg (altPiece x.1 j.rev)
  linarith

lemma bdd_stack_one (k : ℕ) (vB : ℝ → ℝ) :
    BddAbove {u : ℝ | ∃ (a : (kCutGame k).Act) (j : Fin 2),
      pieceValue vB ((kCutGame k).pieces a j) ≤ pieceValue vB ((kCutGame k).pieces a j.rev) ∧
        u = pieceValue (fun _ => 1) ((kCutGame k).pieces a j)} := by
  refine ⟨1, ?_⟩
  rintro u ⟨a, j, _, rfl⟩
  exact pv_one_le a j

/-- `∫_S v ≤ M ∫_S 1` when `v ≤ M` on `[0,1] ⊇ S`. -/
lemma pv_le_mul {k : ℕ} (x : CutVec k) (j : Fin 2) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) (M : ℝ) (hM : ∀ t ∈ Icc (0 : ℝ) 1, v t ≤ M) :
    pieceValue v (altPiece x.1 j) ≤ M * pieceValue (fun _ => 1) (altPiece x.1 j) := by
  unfold pieceValue
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hv.mono_set (altPiece_subset x j))
    (integrableOn_const (measure_ne_top_of_subset (altPiece_subset x j) (by simp)) (by simp))
    (altPiece_measurable x j)
  intro t ht
  simpa using hM t (altPiece_subset x j ht)

/-- Peel the first three terms of a sum over `range (n + 3)`. -/
lemma sum_range_three (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 3), f i = f 0 + f 1 + f 2 + ∑ i ∈ Finset.range n, f (i + 3) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  ring

lemma sigmaSpike_eq_sigma0 (k : ℕ) (w z : ℝ) (hzw : z + w < 1) (t : ℝ) (ht : highLen k ≤ t) :
    sigmaSpike k w z t = sigma0 k t := by
  have hl := highLen_pos k
  have : 1 ≤ t / highLen k := by rw [le_div_iff₀ hl]; linarith
  unfold sigmaSpike
  rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2])]

lemma arith_l9 (w ℓ K : ℝ) (hK : 0 < K) (hw : 0 ≤ w) (hl : 4 / (9 * K) ≤ ℓ) :
    2 / 3 + 4 * w / (27 * K) ≤ 2 / 3 + w * ℓ / 3 := by
  have e : 4 * w / (27 * K) = w * (4 / (9 * K)) / 3 := by field_simp; ring
  have := mul_le_mul_of_nonneg_left hl hw
  rw [e]; linarith

end Aux

open Aux in
theorem lemma_9' (k : ℕ) (hk : 2 ≤ k) :
    stackValue (kCutGame k) (fun _ => 1) (sigma0 k) = 2 / 3 ∧
      ∀ z w : ℝ, z ∈ Icc (5 / 6 : ℝ) (11 / 12) → w ∈ Ioc (0 : ℝ) (1 / 48) →
        2 / 3 + 4 * w / (27 * (k : ℝ)) ≤ stackValue (kCutGame k) (fun _ => 1) (sigmaSpike k w z) := by
  have hk1 : 1 ≤ k := by omega
  have hl := highLen_pos k
  set ℓ := highLen k with hℓ
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hhalf : ((n + 2) / 2 : ℕ) = n / 2 + 1 := by omega
  -- `(n/2 + 3/2) ℓ = 1/3`
  have hℓeq : ((n / 2 : ℕ) + 3 / 2 : ℝ) * ℓ = 1 / 3 := by
    rw [hℓ]; unfold highLen; rw [hhalf]; push_cast; field_simp; ring
  have htot := integral_sigma0_total (n + 2) hk1
  have hσ0 : ∫ t in Icc (0 : ℝ) 1, sigma0 (n + 2) t = 1 := by
    rw [integral_Icc_eq_interval]; exact htot
  have hstart : ∀ i, intervalStart (n + 2) (i + 1) =
      intervalStart (n + 2) i + (if i % 2 = 0 then ℓ else lowLen (n + 2)) :=
    fun i => intervalStart_succ _ i
  have hs0 := intervalStart_zero (n + 2)
  have hs1 : intervalStart (n + 2) 1 = ℓ := by rw [hstart 0, hs0]; simp
  have hmono := intervalStart_mono (n + 2) hk1
  have hlast := intervalStart_last (n + 2) hk1
  have hLpos := lowLen_pos (n + 2) hk1
  constructor
  · -- the unspiked density
    apply IsGreatest.csSup_eq
    constructor
    · -- the witness: first cut at ℓ/2, others at the interval boundaries
      let c : ℕ → ℝ := fun i => if i = 1 then ℓ / 2 else intervalStart (n + 2) i
      have hc : Monotone c := by
        apply monotone_nat_of_le_succ
        intro i
        simp only [c]
        rcases Nat.lt_trichotomy i 1 with h | h | h
        · have : i = 0 := by omega
          subst this; simp [hs0]; positivity
        · subst h; simp only [if_true, show (1 + 1 = 1) = False by simp, if_false]
          have := hmono (show 1 ≤ 2 by norm_num); rw [hs1] at this; linarith
        · rw [if_neg (by omega), if_neg (by omega)]; exact hmono (Nat.le_succ i)
      have hc0 : c 0 = 0 := by simp [c, hs0]
      have hc1 : c (n + 2 + 1) = 1 := by simp only [c]; rw [if_neg (by omega)]; exact hlast
      refine ⟨mkCut (n + 2) c hc hc0 hc1, 1, ?_, ?_⟩
      · -- Bob is indifferent
        show pieceValue (sigma0 (n + 2)) (altPiece (mkCut (n + 2) c hc hc0 hc1).1 1) ≤
          pieceValue (sigma0 (n + 2)) (altPiece (mkCut (n + 2) c hc hc0 hc1).1 (1 : Fin 2).rev)
        have hsum := pv_add_rev (mkCut (n + 2) c hc hc0 hc1) 1 _ (integrableOn_sigma0 (n + 2))
        rw [hσ0] at hsum
        have h0 : pieceValue (sigma0 (n + 2)) (altPiece (mkCut (n + 2) c hc hc0 hc1).1 0) = 1 / 2 := by
          rw [integral_mkCut _ c hc hc0 hc1 0 _ (integrableOn_sigma0 _), sum_range_three]
          have hterm : ∀ i, i < n → (if (i + 3) % 2 = ((0 : Fin 2) : ℕ) then
              ∫ t in c (i + 3)..c (i + 3 + 1), sigma0 (n + 2) t else 0) =
              if i % 2 = 0 then 0 else 3 / 2 * ℓ := by
            intro i hin
            have e1 : c (i + 3) = intervalStart (n + 2) (i + 3) := by
              simp only [c]; rw [if_neg (by omega)]
            have e2 : c (i + 3 + 1) = intervalStart (n + 2) (i + 3 + 1) := by
              simp only [c]; rw [if_neg (by omega)]
            rw [e1, e2, Fin.val_zero]
            by_cases h1 : i % 2 = 0
            · rw [if_neg (by omega), if_pos h1]
            · rw [if_pos (by omega), if_neg h1]
              rw [integral_sigma0_piece (n + 2) hk1 (i + 3) (by omega) _ _ le_rfl
                (hmono (Nat.le_succ _)) le_rfl, if_pos (by omega), hstart, if_pos (by omega)]; ring
          rw [Finset.sum_congr rfl (fun i hi => hterm i (Finset.mem_range.1 hi)), sum_parity]
          simp only [c, Fin.val_zero]
          norm_num
          rw [hs0, integral_sigma0_piece (n + 2) hk1 0 (by omega) 0 (ℓ / 2) (by rw [hs0])
            (by positivity) (by rw [hs1]; linarith), integral_sigma0_piece (n + 2) hk1 2 (by omega)
            _ _ le_rfl (hmono (Nat.le_succ _)) le_rfl, hstart 2]
          norm_num
          linear_combination (3 / 2 : ℝ) * hℓeq
        have : (1 : Fin 2).rev = 0 := rfl
        rw [this, h0]; rw [this, h0] at hsum; linarith
      · -- Alice's value is 2/3
        show 2 / 3 = pieceValue (fun _ => 1) (altPiece (mkCut (n + 2) c hc hc0 hc1).1 1)
        have hsum := pv_one_add (mkCut (n + 2) c hc hc0 hc1) 0
        have h0 : pieceValue (fun _ => (1 : ℝ)) (altPiece (mkCut (n + 2) c hc hc0 hc1).1 0) = 1 / 3 := by
          rw [integral_mkCut _ c hc hc0 hc1 0 _ integrableOn_one, sum_range_three]
          have hterm : ∀ i, (if (i + 3) % 2 = ((0 : Fin 2) : ℕ) then
              ∫ t in c (i + 3)..c (i + 3 + 1), (1 : ℝ) else 0) =
              if i % 2 = 0 then 0 else ℓ := by
            intro i
            have e1 : c (i + 3) = intervalStart (n + 2) (i + 3) := by
              simp only [c]; rw [if_neg (by omega)]
            have e2 : c (i + 3 + 1) = intervalStart (n + 2) (i + 3 + 1) := by
              simp only [c]; rw [if_neg (by omega)]
            rw [e1, e2, Fin.val_zero]
            by_cases h1 : i % 2 = 0
            · rw [if_neg (by omega), if_pos h1]
            · rw [if_pos (by omega), if_neg h1]
              simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
              rw [hstart, if_pos (by omega)]; ring
          rw [Finset.sum_congr rfl (fun i _ => hterm i), sum_parity]
          simp only [c, Fin.val_zero]
          norm_num
          rw [hstart 2, hs0]; norm_num
          linear_combination hℓeq
        have : (0 : Fin 2).rev = 1 := rfl
        rw [this, h0] at hsum; linarith
    · -- upper bound
      rintro u ⟨x, j, hj, rfl⟩
      show pieceValue (fun _ => 1) (altPiece x.1 j) ≤ 2 / 3
      have hs := pv_add_rev x j _ (integrableOn_sigma0 (n + 2))
      rw [hσ0] at hs
      have h1 := pv_one_add x j
      have h2 := pv_le_mul x j.rev _ (integrableOn_sigma0 (n + 2)) (3 / 2) (fun t _ => by
        have := lowValue_lt (n + 2)
        unfold sigma0; split_ifs <;> linarith)
      have hj' : pieceValue (sigma0 (n + 2)) (altPiece x.1 j) ≤
          pieceValue (sigma0 (n + 2)) (altPiece x.1 j.rev) := hj
      linarith
  · -- the spiked density
    rintro z w ⟨hz1, hz2⟩ ⟨hw1, hw2⟩
    have hzw : z + w < 1 := by linarith
    set rem := (z - 1 / 2 + w / 3) * ℓ with hrem
    have hrem0 : 0 ≤ rem := by rw [hrem]; apply mul_nonneg _ hl.le; linarith
    have hremℓ : rem ≤ ℓ := by
      rw [hrem]; nlinarith
    have hs2 : intervalStart (n + 2) 2 = ℓ + lowLen (n + 2) := by
      rw [hstart 1, hs1]; simp
    have hs3 : intervalStart (n + 2) 3 = intervalStart (n + 2) 2 + ℓ := by
      rw [hstart 2]; simp
    let c : ℕ → ℝ := fun i => if i = 1 then z * ℓ else if i = 2 then intervalStart (n + 2) 2 + rem
      else intervalStart (n + 2) i
    have hc : Monotone c := by
      have cv0 : c 0 = 0 := by simp [c, hs0]
      have cv1 : c 1 = z * ℓ := by simp [c]
      have cv2 : c 2 = intervalStart (n + 2) 2 + rem := by simp [c]
      have cv3 : ∀ i, 3 ≤ i → c i = intervalStart (n + 2) i := by
        intro i hi; simp only [c]; rw [if_neg (by omega), if_neg (by omega)]
      apply monotone_nat_of_le_succ
      intro i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h | h
      · subst h; rw [cv0, cv1]; positivity
      · subst h; rw [cv1, cv2, hs2]; nlinarith
      · subst h; rw [cv2, cv3 3 le_rfl, hs3]; linarith
      · rw [cv3 i h, cv3 (i + 1) (by omega)]; exact hmono (Nat.le_succ i)
    have hc0 : c 0 = 0 := by simp [c, hs0]
    have hc1 : c (n + 2 + 1) = 1 := by
      simp only [c]; rw [if_neg (by omega), if_neg (by omega)]; exact hlast
    set x := mkCut (n + 2) c hc hc0 hc1
    have hint := integrableOn_sigmaSpike (n + 2) w z
    -- σSpike on the first high interval
    have hfirst : ∫ t in (0 : ℝ)..z * ℓ, sigmaSpike (n + 2) w z t = 3 / 2 * z * ℓ + w * ℓ / 2 := by
      have hzw0 : 0 ≤ (z - w) * ℓ := by apply mul_nonneg _ hl.le; linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (z - w) * ℓ)
        (ii_sigmaSpike _ _ _ _ _) (ii_sigmaSpike _ _ _ _ _)]
      rw [integral_const_on_Ioo _ 0 ((z - w) * ℓ) (3 / 2) hzw0 (fun t h1 h2 => by
        have : t / ℓ < z - w := by rw [div_lt_iff₀ hl]; linarith
        unfold sigmaSpike
        rw [if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.1])]
        rw [sigma0_eq (n + 2) hk1 0 (by omega) t (by rw [hs0]; linarith)
          (by rw [hs1]; nlinarith)]; simp)]
      rw [integral_const_on_Ioo _ ((z - w) * ℓ) (z * ℓ) 2 (by nlinarith) (fun t h1 h2 => by
        have : z - w < t / ℓ := by rw [lt_div_iff₀ hl]; linarith
        have : t / ℓ ≤ z := by rw [div_le_iff₀ hl]; linarith
        unfold sigmaSpike; rw [if_pos ⟨by assumption, by assumption⟩])]
      ring
    have hfirst' : ∫ t in (0 : ℝ)..ℓ, sigmaSpike (n + 2) w z t = 3 / 2 * ℓ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := z * ℓ)
        (ii_sigmaSpike _ _ _ _ _) (ii_sigmaSpike _ _ _ _ _), hfirst]
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (z + w) * ℓ)
        (ii_sigmaSpike _ _ _ _ _) (ii_sigmaSpike _ _ _ _ _)]
      rw [integral_const_on_Ioo _ (z * ℓ) ((z + w) * ℓ) 1 (by nlinarith) (fun t h1 h2 => by
        have : z < t / ℓ := by rw [lt_div_iff₀ hl]; linarith
        have : t / ℓ < z + w := by rw [div_lt_iff₀ hl]; linarith
        unfold sigmaSpike
        rw [if_neg (by intro h; linarith [h.2]), if_pos ⟨by assumption, by assumption⟩])]
      rw [integral_const_on_Ioo _ ((z + w) * ℓ) ℓ (3 / 2) (by nlinarith) (fun t h1 h2 => by
        have : z + w < t / ℓ := by rw [lt_div_iff₀ hl]; linarith
        unfold sigmaSpike
        rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2])]
        rw [sigma0_eq (n + 2) hk1 0 (by omega) t (by rw [hs0]; nlinarith)
          (by rw [hs1]; linarith)]; simp)]
      ring
    -- total value of σSpike is 1
    have htotS : ∫ t in Icc (0 : ℝ) 1, sigmaSpike (n + 2) w z t = 1 := by
      rw [integral_Icc_eq_interval, ← intervalIntegral.integral_add_adjacent_intervals (b := ℓ)
        (ii_sigmaSpike _ _ _ _ _) (ii_sigmaSpike _ _ _ _ _), hfirst']
      have hrest : ∫ t in ℓ..1, sigmaSpike (n + 2) w z t = ∫ t in ℓ..1, sigma0 (n + 2) t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith [highLen_le (n + 2) hk])] at ht
        exact sigmaSpike_eq_sigma0 _ w z hzw t ht.1
      have h0ℓ : ∫ t in (0 : ℝ)..ℓ, sigma0 (n + 2) t = 3 / 2 * ℓ := by
        rw [integral_sigma0_piece (n + 2) hk1 0 (by omega) 0 ℓ (by rw [hs0]) hl.le
          (by rw [hs1])]; simp
      rw [hrest]
      have := intervalIntegral.integral_add_adjacent_intervals (b := ℓ)
        (ii_sigma0 (n + 2) 0 ℓ) (ii_sigma0 (n + 2) ℓ 1)
      rw [htot, h0ℓ] at this
      linarith
    -- Bob's value of bin 0
    have hB0 : pieceValue (sigmaSpike (n + 2) w z) (altPiece x.1 0) = 1 / 2 := by
      rw [integral_mkCut _ c hc hc0 hc1 0 _ hint, sum_range_three]
      have hterm : ∀ i, i < n → (if (i + 3) % 2 = ((0 : Fin 2) : ℕ) then
          ∫ t in c (i + 3)..c (i + 3 + 1), sigmaSpike (n + 2) w z t else 0) =
          if i % 2 = 0 then 0 else 3 / 2 * ℓ := by
        intro i hin
        have e1 : c (i + 3) = intervalStart (n + 2) (i + 3) := by
          simp only [c]; rw [if_neg (by omega), if_neg (by omega)]
        have e2 : c (i + 3 + 1) = intervalStart (n + 2) (i + 3 + 1) := by
          simp only [c]; rw [if_neg (by omega), if_neg (by omega)]
        rw [e1, e2, Fin.val_zero]
        by_cases h1 : i % 2 = 0
        · rw [if_neg (by omega), if_pos h1]
        · rw [if_pos (by omega), if_neg h1]
          have hge : ℓ ≤ intervalStart (n + 2) (i + 3) := by
            rw [← hs1]; exact hmono (by omega)
          rw [intervalIntegral.integral_congr (g := sigma0 (n + 2)) (fun t ht => by
            rw [Set.uIcc_of_le (hmono (Nat.le_succ _))] at ht
            exact sigmaSpike_eq_sigma0 _ w z hzw t (hge.trans ht.1))]
          rw [integral_sigma0_piece (n + 2) hk1 (i + 3) (by omega) _ _ le_rfl
            (hmono (Nat.le_succ _)) le_rfl, if_pos (by omega), hstart, if_pos (by omega)]; ring
      rw [Finset.sum_congr rfl (fun i hi => hterm i (Finset.mem_range.1 hi)), sum_parity]
      simp only [c, Fin.val_zero]
      norm_num
      rw [hs0, hfirst]
      have hge : ℓ ≤ intervalStart (n + 2) 2 + rem := by rw [hs2]; linarith
      rw [intervalIntegral.integral_congr (g := sigma0 (n + 2)) (fun t ht => by
        rw [Set.uIcc_of_le (by rw [hs3]; linarith)] at ht
        exact sigmaSpike_eq_sigma0 _ w z hzw t (hge.trans ht.1))]
      rw [integral_sigma0_piece (n + 2) hk1 2 (by omega) _ _ (by linarith)
        (by rw [hs3]; linarith) (by rw [hs3]), hs3]
      norm_num
      rw [hrem]
      linear_combination (3 / 2 : ℝ) * hℓeq
    -- Alice's value of bin 1
    have hA0 : pieceValue (fun _ => (1 : ℝ)) (altPiece x.1 0) = 1 / 3 - w * ℓ / 3 := by
      rw [integral_mkCut _ c hc hc0 hc1 0 _ integrableOn_one, sum_range_three]
      have hterm : ∀ i, (if (i + 3) % 2 = ((0 : Fin 2) : ℕ) then
          ∫ t in c (i + 3)..c (i + 3 + 1), (1 : ℝ) else 0) =
          if i % 2 = 0 then 0 else ℓ := by
        intro i
        have e1 : c (i + 3) = intervalStart (n + 2) (i + 3) := by
          simp only [c]; rw [if_neg (by omega), if_neg (by omega)]
        have e2 : c (i + 3 + 1) = intervalStart (n + 2) (i + 3 + 1) := by
          simp only [c]; rw [if_neg (by omega), if_neg (by omega)]
        rw [e1, e2, Fin.val_zero]
        by_cases h1 : i % 2 = 0
        · rw [if_neg (by omega), if_pos h1]
        · rw [if_pos (by omega), if_neg h1]
          simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
          rw [hstart, if_pos (by omega)]; ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), sum_parity]
      simp only [c, Fin.val_zero]
      norm_num
      rw [hs3, hrem, hs0]
      linear_combination hℓeq
    have hmem : 2 / 3 + w * ℓ / 3 ∈ {u : ℝ | ∃ (a : (kCutGame (n + 2)).Act) (j : Fin 2),
        pieceValue (sigmaSpike (n + 2) w z) ((kCutGame (n + 2)).pieces a j) ≤
          pieceValue (sigmaSpike (n + 2) w z) ((kCutGame (n + 2)).pieces a j.rev) ∧
        u = pieceValue (fun _ => 1) ((kCutGame (n + 2)).pieces a j)} := by
      refine ⟨x, 1, ?_, ?_⟩
      · show pieceValue (sigmaSpike (n + 2) w z) (altPiece x.1 1) ≤
          pieceValue (sigmaSpike (n + 2) w z) (altPiece x.1 (1 : Fin 2).rev)
        have hsum := pv_add_rev x 0 _ hint
        rw [htotS, hB0] at hsum
        have : (0 : Fin 2).rev = 1 := rfl
        have h1' : (1 : Fin 2).rev = 0 := rfl
        rw [this] at hsum; rw [h1', hB0]; linarith
      · show 2 / 3 + w * ℓ / 3 = pieceValue (fun _ => 1) (altPiece x.1 1)
        have hsum := pv_one_add x 0
        have e : (0 : Fin 2).rev = 1 := rfl
        rw [e] at hsum
        rw [hA0] at hsum
        have : pieceValue (fun _ => (1 : ℝ)) (altPiece x.1 1) = 2 / 3 + w * ℓ / 3 := by
          linear_combination hsum
        exact this.symm
    have hle := le_csSup (bdd_stack_one (n + 2) (sigmaSpike (n + 2) w z)) hmem
    have hlow := highLen_lower (n + 2) hk
    have key := arith_l9 w ℓ ((n + 2 : ℕ) : ℝ) (by positivity) hw1.le hlow
    refine key.trans ?_
    unfold stackValue
    exact hle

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

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

section Trans

lemma stack_set_nonempty' (k : ℕ) (vA vB : ℝ → ℝ) :
    {u : ℝ | ∃ (a : (kCutGame k).Act) (j : Fin 2),
      pieceValue vB ((kCutGame k).pieces a j) ≤ pieceValue vB ((kCutGame k).pieces a j.rev) ∧
        u = pieceValue vA ((kCutGame k).pieces a j)}.Nonempty := by
  let a : (kCutGame k).Act := ⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  by_cases h : pieceValue vB ((kCutGame k).pieces a 0) ≤ pieceValue vB ((kCutGame k).pieces a 1)
  · exact ⟨_, a, 0, h, rfl⟩
  · exact ⟨_, a, 1, (lt_of_not_ge h).le, rfl⟩

lemma le_stackValue' {k : ℕ} (vA vB : ℝ → ℝ) (hvA : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ vA t)
    (hvAi : IntegrableOn vA (Icc (0 : ℝ) 1)) (htot : ∫ t in Icc (0 : ℝ) 1, vA t = 1)
    (x : CutVec k) (j : Fin 2)
    (hx : pieceValue vB (altPiece x.1 j) ≤ pieceValue vB (altPiece x.1 j.rev)) :
    pieceValue vA (altPiece x.1 j) ≤ stackValue (kCutGame k) vA vB := by
  unfold stackValue
  refine le_csSup ⟨1, ?_⟩ ⟨x, j, hx, rfl⟩
  rintro u ⟨a, j', _, rfl⟩
  have h := pieceValue_add a vA hvAi
  rw [htot] at h
  have h0 : 0 ≤ pieceValue vA (altPiece a.1 0) := by
    unfold pieceValue
    exact setIntegral_nonneg (altPiece_measurable a 0) (fun t ht => hvA t (altPiece_subset a 0 ht))
  have h1 : 0 ≤ pieceValue vA (altPiece a.1 1) := by
    unfold pieceValue
    exact setIntegral_nonneg (altPiece_measurable a 1) (fun t ht => hvA t (altPiece_subset a 1 ht))
  change pieceValue vA (altPiece a.1 j') ≤ 1
  fin_cases j' <;> simp <;> linarith

variable {δ Δ : ℝ} {vA : ℝ → ℝ}

/-- Alice's density, extended by `0` outside `[0,1]`. -/
noncomputable def vext (vA : ℝ → ℝ) : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator vA

/-- Alice's cumulative value `Φ(t) = ∫_0^t v_A`. -/
noncomputable def Phi (vA : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, vext vA s

lemma vext_integrable (hv : IsDensity δ Δ vA) : Integrable (vext vA) := by
  unfold vext
  exact (integrable_indicator_iff measurableSet_Icc).2 hv.1

lemma vext_nonneg (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (t : ℝ) : 0 ≤ vext vA t := by
  unfold vext indicator
  split_ifs with h
  · exact hδ.le.trans (hv.2.1 t h).1
  · rfl

lemma Phi_continuous (hv : IsDensity δ Δ vA) : Continuous (Phi vA) := by
  unfold Phi
  exact intervalIntegral.continuous_primitive
    (fun a b => (vext_integrable hv).intervalIntegrable) 0

lemma Phi_eq (hv : IsDensity δ Δ vA) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Phi vA t = ival vA 0 t := by
  unfold Phi ival
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  unfold vext
  rw [indicator_of_mem (show s ∈ Icc (0 : ℝ) 1 from ⟨hs.1, hs.2.trans ht.2⟩)]

lemma Phi_sub (hv : IsDensity δ Δ vA) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : Phi vA b - Phi vA a = ival vA a b := by
  rw [Phi_eq hv ha, Phi_eq hv hb, ← ival_add hv ⟨le_rfl, zero_le_one⟩ ha hb]; ring

lemma Phi_zero : Phi vA 0 = 0 := by simp [Phi]

lemma Phi_one (hv : IsDensity δ Δ vA) : Phi vA 1 = 1 := by
  rw [Phi_eq hv ⟨zero_le_one, le_rfl⟩, ival_total hv]

lemma Phi_mono (hv : IsDensity δ Δ vA) (hδ : 0 < δ) : Monotone (Phi vA) := by
  intro a b hab
  unfold Phi
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((vext_integrable hv).intervalIntegrable (a := 0) (b := a))
    ((vext_integrable hv).intervalIntegrable (a := a) (b := b))]
  have : 0 ≤ ∫ s in a..b, vext vA s :=
    intervalIntegral.integral_nonneg (μ := volume) hab (fun t _ => vext_nonneg hv hδ t)
  linarith

lemma Phi_strict (hv : IsDensity δ Δ vA) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : Phi vA a + δ * (b - a) ≤ Phi vA b := by
  have := Phi_sub hv ha hb
  have := ival_lower hv ha hb hab
  linarith

lemma Phi_mem (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Phi vA t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← Phi_zero (vA := vA)]; exact Phi_mono hv hδ ht.1
  · rw [← Phi_one hv]; exact Phi_mono hv hδ ht.2

/-- The pushforward of `v_A · dx` on `[a,b]` under `Φ` is Lebesgue measure on `[Φ a, Φ b]`. -/
lemma map_Phi (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ((volume.restrict (Icc a b)).withDensity (fun s => ENNReal.ofReal (vext vA s))).map (Phi vA) =
      volume.restrict (Icc (Phi vA a) (Phi vA b)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (Phi vA a) (Phi vA b))) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  symm
  apply Measure.ext_of_Iic
  intro y
  have hPm : Measurable (Phi vA) := (Phi_continuous hv).measurable
  rw [Measure.map_apply hPm measurableSet_Iic, withDensity_apply _ (hPm measurableSet_Iic),
    Measure.restrict_restrict (hPm measurableSet_Iic), Measure.restrict_apply measurableSet_Iic]
  have hcont := Phi_continuous (vA := vA) hv
  -- the integral of `v_A` over a subinterval
  have hint : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
      ∫⁻ s in Icc c d, ENNReal.ofReal (vext vA s) = ENNReal.ofReal (Phi vA d - Phi vA c) := by
    intro c d hc hcd hd
    rw [← ofReal_integral_eq_lintegral_ofReal ((vext_integrable hv).integrableOn)
      (Filter.Eventually.of_forall (fun t => vext_nonneg hv hδ t))]
    congr 1
    unfold Phi
    rw [intervalIntegral.integral_interval_sub_left
      ((vext_integrable hv).intervalIntegrable) ((vext_integrable hv).intervalIntegrable),
      intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
  rcases lt_or_ge y (Phi vA a) with hy | hy
  · -- nothing below `y`
    have h1 : Iic y ∩ Icc (Phi vA a) (Phi vA b) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_empty_iff_false, iff_false]
      intro ⟨h2, ⟨h1, _⟩⟩; linarith
    have h2 : Phi vA ⁻¹' Iic y ∩ Icc a b = ∅ := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_empty_iff_false,
        iff_false]
      intro ⟨h1, h2, _⟩
      have := Phi_mono hv hδ h2; linarith
    rw [h1, h2]; simp
  rcases le_or_gt (Phi vA b) y with hy' | hy'
  · -- everything below `y`
    have h1 : Iic y ∩ Icc (Phi vA a) (Phi vA b) = Icc (Phi vA a) (Phi vA b) := by
      ext t; simp only [mem_inter_iff, mem_Icc, mem_Iic]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨h.2.trans hy', h⟩
    have h2 : Phi vA ⁻¹' Iic y ∩ Icc a b = Icc a b := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨(Phi_mono hv hδ h.2).trans hy', h⟩
    rw [h1, h2, hint a b le_rfl hab le_rfl, Real.volume_Icc]
  · -- `y = Φ t` for some `t ∈ [a, b]`
    obtain ⟨t, ⟨hat, htb⟩, hty⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hy, hy'.le⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hat, htb.trans hb.2⟩
    have h1 : Iic y ∩ Icc (Phi vA a) (Phi vA b) = Icc (Phi vA a) y := by
      ext s; simp only [mem_inter_iff, mem_Icc, mem_Iic]
      constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h => ⟨h.2, ⟨h.1, h.2.trans hy'.le⟩⟩
    have h2 : Phi vA ⁻¹' Iic y ∩ Icc a b = Icc a t := by
      ext s; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h2, ?_⟩
        by_contra hc
        push Not at hc
        have := Phi_strict hv htI ⟨ha.1.trans h2, h3.trans hb.2⟩ hc.le
        have : 0 < δ * (s - t) := mul_pos hδ (by linarith)
        linarith
      · rintro ⟨h1, h2⟩
        exact ⟨hty ▸ Phi_mono hv hδ h2, h1, h2.trans htb⟩
    rw [h1, h2, hint a t le_rfl hat htb, Real.volume_Icc, hty]

/-- **Change of variables along `Φ`.** -/
lemma transport_integral (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (g : ℝ → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : ∀ u, |g u| ≤ M) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) :
    ∫ s in a..b, g (Phi vA s) * vA s = ∫ u in Phi vA a..Phi vA b, g u := by
  have hPm : Measurable (Phi vA) := (Phi_continuous hv).measurable
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (Phi_mono hv hδ hab),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    ← map_Phi hv hδ ha hb hab, integral_map hPm.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (vext_nonneg hv hδ s)]
    unfold vext; rw [indicator_of_mem hsI]; ring
  · exact ((vext_integrable hv).aestronglyMeasurable.aemeasurable.ennreal_ofReal).restrict
  · exact Filter.Eventually.of_forall (fun s => ENNReal.ofReal_lt_top)

/-! ### Transporting cut vectors -/

/-- Transported Bob density `v_B = (σ ∘ Φ) · v_A`. -/
noncomputable def tdens (vA σ : ℝ → ℝ) (s : ℝ) : ℝ := σ (Phi vA s) * vA s

/-- The transported cut vector `Φ ∘ x`. -/
noncomputable def tcut (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {k : ℕ} (x : CutVec k) : CutVec k :=
  ⟨fun i => Phi vA (x.1 i), fun _ _ h => Phi_mono hv hδ (x.2.1 h), fun i => Phi_mem hv hδ (x.2.2 i)⟩

lemma cutPt_tcut (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {k : ℕ} (x : CutVec k) (i : ℕ) :
    cutPt (tcut hv hδ x).1 i = Phi vA (cutPt x.1 i) := by
  unfold cutPt
  split_ifs with h0 h1
  · exact Phi_zero.symm
  · rfl
  · exact (Phi_one hv).symm

lemma tdens_integrableOn (hv : IsDensity δ Δ vA) (σ : ℝ → ℝ) (hσ : Measurable σ) (M : ℝ)
    (hM : ∀ u, |σ u| ≤ M) : IntegrableOn (tdens vA σ) (Icc (0 : ℝ) 1) := by
  unfold tdens
  refine Integrable.bdd_mul (c := M) hv.1 ?_ (Filter.Eventually.of_forall (fun s => by
    rw [Real.norm_eq_abs]; exact hM _))
  exact (hσ.comp (Phi_continuous hv).measurable).aestronglyMeasurable

lemma pv_tdens (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (σ : ℝ → ℝ) (hσ : Measurable σ) (M : ℝ)
    (hM : ∀ u, |σ u| ≤ M) {k : ℕ} (x : CutVec k) (j : Fin 2) :
    pieceValue (tdens vA σ) (altPiece x.1 j) = pieceValue σ (altPiece (tcut hv hδ x).1 j) := by
  have hσi : IntegrableOn σ (Icc (0 : ℝ) 1) :=
    Measure.integrableOn_of_bounded (M := M) (by simp) hσ.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => by rw [Real.norm_eq_abs]; exact hM u))
  unfold pieceValue
  rw [integral_altPiece x j _ (tdens_integrableOn hv σ hσ M hM),
    integral_altPiece (tcut hv hδ x) j _ hσi]
  apply Finset.sum_congr rfl
  intro i _
  rw [cutPt_tcut, cutPt_tcut]
  exact transport_integral hv hδ σ hσ M hM (cutPt_mem x i) (cutPt_mem x (i + 1)) (cutPt_succ_le x i)

lemma pv_alice (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {k : ℕ} (x : CutVec k) (j : Fin 2) :
    pieceValue vA (altPiece x.1 j) = pieceValue (fun _ => 1) (altPiece (tcut hv hδ x).1 j) := by
  have := pv_tdens hv hδ (fun _ => 1) measurable_const 1 (fun _ => by simp) x j
  rw [← this]
  unfold tdens pieceValue
  simp

/-- Every cut vector is a transported one. -/
lemma tcut_surj (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {k : ℕ} (y : CutVec k) :
    ∃ x : CutVec k, tcut hv hδ x = y := by
  have hex : ∀ i : Fin k, ∃ p ∈ Icc (0 : ℝ) 1, Phi vA p = y.1 i := by
    intro i
    obtain ⟨p, hp, hpy⟩ := intermediate_value_Icc zero_le_one (Phi_continuous hv).continuousOn
      (show y.1 i ∈ Icc (Phi vA 0) (Phi vA 1) by rw [Phi_zero, Phi_one hv]; exact y.2.2 i)
    exact ⟨p, hp, hpy⟩
  choose p hp hpy using hex
  refine ⟨⟨p, fun i i' hii' => ?_, hp⟩, ?_⟩
  · by_contra hc
    push Not at hc
    have := Phi_strict hv (hp i') (hp i) hc.le
    have : 0 < δ * (p i - p i') := mul_pos hδ (by linarith)
    have := y.2.1 hii'
    rw [← hpy i, ← hpy i'] at this
    linarith
  · apply Subtype.ext
    funext i
    exact hpy i

lemma tdens_isDensity (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (σ : ℝ → ℝ) (hσ : Measurable σ)
    (M : ℝ) (hM : ∀ u, |σ u| ≤ M) (m m' : ℝ) (hm : 0 ≤ m)
    (hσb : ∀ u ∈ Icc (0 : ℝ) 1, m ≤ σ u ∧ σ u ≤ m') (htot : ∫ u in (0 : ℝ)..1, σ u = 1) :
    IsDensity (δ * m) (Δ * m') (tdens vA σ) := by
  refine ⟨tdens_integrableOn hv σ hσ M hM, fun s hs => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hσb _ (Phi_mem hv hδ hs)
    obtain ⟨h3, h4⟩ := hv.2.1 s hs
    unfold tdens
    have hm' : 0 ≤ m' := hm.trans (h1.trans h2)
    constructor
    · rw [mul_comm δ m]; exact mul_le_mul h1 h3 hδ.le (hm.trans h1)
    · rw [mul_comm Δ m']; exact mul_le_mul h2 h4 (hδ.le.trans h3) hm'
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have := transport_integral hv hδ σ hσ M hM ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      zero_le_one
    rw [Phi_zero, Phi_one hv] at this
    unfold tdens
    rw [this, htot]

lemma stack_tdens_ge (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (σ : ℝ → ℝ) (hσ : Measurable σ)
    (M : ℝ) (hM : ∀ u, |σ u| ≤ M) (k : ℕ) :
    stackValue (kCutGame k) (fun _ => 1) σ ≤ stackValue (kCutGame k) vA (tdens vA σ) := by
  apply csSup_le (stack_set_nonempty' k _ _)
  rintro u ⟨y, j, hj, rfl⟩
  obtain ⟨x, rfl⟩ := tcut_surj hv hδ y
  have hfeas : pieceValue (tdens vA σ) (altPiece x.1 j) ≤ pieceValue (tdens vA σ) (altPiece x.1 j.rev) := by
    rw [pv_tdens hv hδ σ hσ M hM, pv_tdens hv hδ σ hσ M hM]; exact hj
  have := le_stackValue' vA (tdens vA σ) (fun t ht => hδ.le.trans (hv.2.1 t ht).1) hv.1 hv.2.2 x j hfeas
  rw [pv_alice hv hδ] at this
  exact this

end Trans

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

lemma integral_sigmaSpike_total (k : ℕ) (hk : 2 ≤ k) (z w : ℝ) (hz : z ∈ Icc (5 / 6 : ℝ) (11 / 12))
    (hw : w ∈ Ioc (0 : ℝ) (1 / 48)) : ∫ t in (0 : ℝ)..1, sigmaSpike k w z t = 1 := by
  have hk1 : 1 ≤ k := by omega
  have e : ∀ t, sigmaSpike k w z t = sigma0 k t + sD k w z t := fun t => by unfold sD; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (ii_sigma0 k 0 1) (ii_sD k w z 0 1),
    integral_sigma0_total k hk1]
  have hℓ29 := highLen_le k hk
  have hℓ := highLen_pos k
  have : sG k w z 1 = 0 := sG_high k w z hk1 hz hw 1 (by
    have : z + w ≤ 1 := by linarith [hz.2, hw.2]
    nlinarith)
  unfold sG at this
  rw [this]; ring

/-- A distinguishing partition has a cut inside the spike. -/
lemma dist_spike (k : ℕ) (hk : 2 ≤ k) (z w : ℝ) (hz : z ∈ Icc (5 / 6 : ℝ) (11 / 12))
    (hw : w ∈ Ioc (0 : ℝ) (1 / 48)) (x : CutVec k) (j : Fin 2) (hx : Distinguishes k w z x j) :
    ∃ q : Fin k, (z - w) * highLen k < x.1 q ∧ x.1 q < (z + w) * highLen k := by
  have hk1 : 1 ≤ k := by omega
  have hℓ := highLen_pos k
  have hℓ29 := highLen_le k hk
  have ha0 : 0 ≤ (z - w) * highLen k := mul_nonneg (by linarith [hz.1, hw.2]) hℓ.le
  have hb1 : (z + w) * highLen k ≤ 1 := by
    have : z + w ≤ 1 := by linarith [hz.2, hw.2]
    nlinarith
  obtain ⟨d1, d2, d3⟩ := hx
  by_contra hno
  push Not at hno
  have hG : ∀ i, sG k w z (cutPt x.1 i) = 0 := fun i =>
    sG_out k w z hk1 hz hw _ (cutPt_mem x i).1 (cutPt_out x _ _ ha0 hb1 hno i)
  have heq : ∀ j' : Fin 2, pieceValue (sigmaSpike k w z) (altPiece x.1 j') =
      pieceValue (sigma0 k) (altPiece x.1 j') := by
    intro j'
    have := spike_sum x w z j'
    simp only [hG, sub_self, Finset.sum_const_zero] at this
    linarith
  rw [heq, heq] at d1
  rw [heq, heq] at d3
  rcases d3 with h | h <;> linarith

/-- Two Bob strategies that agree on the play of the first produce the same play. -/
lemma history_eq_of (G : CakeGame) (SA : AliceStrategy G) (SB SB' : BobStrategy G) (T n : ℕ)
    (h : ∀ t < n, SB' T (history G SA SB T t) (aliceAct G SA SB T t) = bobBin G SA SB T t) :
    ∀ t ≤ n, history G SA SB' T t = history G SA SB T t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih := ih (by omega)
    simp only [history]
    rw [ih]
    have := h t (by omega)
    unfold aliceAct bobBin at this
    rw [this]
    rfl

lemma play_eq_of (G : CakeGame) (SA : AliceStrategy G) (SB SB' : BobStrategy G) (T n : ℕ)
    (h : ∀ t < n, SB' T (history G SA SB T t) (aliceAct G SA SB T t) = bobBin G SA SB T t)
    (t : ℕ) (ht : t < n) :
    aliceAct G SA SB' T t = aliceAct G SA SB T t ∧ bobBin G SA SB' T t = bobBin G SA SB T t := by
  have hh := history_eq_of G SA SB SB' T n h t ht.le
  have ha : aliceAct G SA SB' T t = aliceAct G SA SB T t := by
    unfold aliceAct; rw [hh]
  refine ⟨ha, ?_⟩
  unfold bobBin
  rw [ha, hh]
  exact h t ht

section P3

variable {δ Δ : ℝ} {vA : ℝ → ℝ}

/-- `σ_0`-Bob, acting on transported cuts (myopic, ties to bin `0`). -/
noncomputable def SB0 (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (k : ℕ) : BobStrategy (kCutGame k) := by
  classical
  exact fun _ _ (x : CutVec k) =>
    if pieceValue (sigma0 k) (altPiece (tcut hv hδ x).1 1) ≤
      pieceValue (sigma0 k) (altPiece (tcut hv hδ x).1 0) then 0 else 1

/-- `σ_{w;z}`-Bob copying `σ_0`-Bob whenever he weakly agrees. -/
noncomputable def SBz (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (k : ℕ) (w z : ℝ) :
    BobStrategy (kCutGame k) := by
  classical
  exact fun T h (x : CutVec k) =>
    if pieceValue (sigmaSpike k w z) (altPiece (tcut hv hδ x).1 (SB0 hv hδ k T h x).rev) ≤
      pieceValue (sigmaSpike k w z) (altPiece (tcut hv hδ x).1 (SB0 hv hδ k T h x))
    then SB0 hv hδ k T h x else (SB0 hv hδ k T h x).rev

lemma SB0_pref (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (k : ℕ) (T : ℕ)
    (h : List ((kCutGame k).Act × Fin 2)) (x : CutVec k) :
    pieceValue (sigma0 k) (altPiece (tcut hv hδ x).1 (SB0 hv hδ k T h x).rev) ≤
      pieceValue (sigma0 k) (altPiece (tcut hv hδ x).1 (SB0 hv hδ k T h x)) := by
  unfold SB0
  split_ifs with hc
  · exact hc
  · push Not at hc
    exact hc.le

lemma SBz_pref (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (k : ℕ) (w z : ℝ) (T : ℕ)
    (h : List ((kCutGame k).Act × Fin 2)) (x : CutVec k) :
    pieceValue (sigmaSpike k w z) (altPiece (tcut hv hδ x).1 (SBz hv hδ k w z T h x).rev) ≤
      pieceValue (sigmaSpike k w z) (altPiece (tcut hv hδ x).1 (SBz hv hδ k w z T h x)) := by
  unfold SBz
  split_ifs with hc
  · exact hc
  · push Not at hc
    rw [Fin.rev_rev]
    exact hc.le

lemma bound_sigma0 (k : ℕ) (u : ℝ) : |sigma0 k u| ≤ 2 := abs_sigma0_le k u

lemma SB0_myopic (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (k : ℕ) :
    IsMyopic (kCutGame k) (tdens vA (sigma0 k)) (SB0 hv hδ k) := by
  intro T h a
  have e1 := pv_tdens hv hδ _ (measurable_sigma0 k) 2 (abs_sigma0_le k) (a : CutVec k)
    (SB0 hv hδ k T h a).rev
  have e2 := pv_tdens hv hδ _ (measurable_sigma0 k) 2 (abs_sigma0_le k) (a : CutVec k)
    (SB0 hv hδ k T h a)
  exact le_of_eq_of_le e1 ((SB0_pref hv hδ k T h a).trans_eq e2.symm)

lemma SBz_myopic (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (k : ℕ) (w z : ℝ) :
    IsMyopic (kCutGame k) (tdens vA (sigmaSpike k w z)) (SBz hv hδ k w z) := by
  intro T h a
  have e1 := pv_tdens hv hδ _ (measurable_sigmaSpike k w z) 2 (abs_sigmaSpike_le k w z)
    (a : CutVec k) (SBz hv hδ k w z T h a).rev
  have e2 := pv_tdens hv hδ _ (measurable_sigmaSpike k w z) 2 (abs_sigmaSpike_le k w z)
    (a : CutVec k) (SBz hv hδ k w z T h a)
  exact le_of_eq_of_le e1 ((SBz_pref hv hδ k w z T h a).trans_eq e2.symm)

lemma uniform_isDensity : IsDensity 1 1 (fun _ : ℝ => (1 : ℝ)) := by
  refine ⟨integrableOn_const (by simp), fun _ _ => ⟨le_rfl, le_rfl⟩, ?_⟩
  simp

lemma sigma0_bounds (k : ℕ) (hk : 2 ≤ k) (u : ℝ) : 1 / 2 ≤ sigma0 k u ∧ sigma0 k u ≤ 2 := by
  have h1 := lowValue_gt k hk
  have h2 := lowValue_lt k
  unfold sigma0
  split_ifs <;> constructor <;> linarith

lemma sigmaSpike_bounds (k : ℕ) (hk : 2 ≤ k) (w z u : ℝ) :
    1 / 2 ≤ sigmaSpike k w z u ∧ sigmaSpike k w z u ≤ 2 := by
  have := sigma0_bounds k hk u
  unfold sigmaSpike
  split_ifs <;> constructor <;> linarith [this.1, this.2]

lemma rpow_three_halves (k : ℝ) (hk : 0 ≤ k) : k ^ ((3 : ℝ) / 2) = k * Real.sqrt k := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hk (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

theorem proposition_3' :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ T : ℕ, T₀ ≤ T →
      ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ → ∀ vA : ℝ → ℝ, IsDensity δ Δ vA →
        ∀ SA : AliceStrategy (kCutGame k),
          ∃ vB : ℝ → ℝ, IsDensity (δ / 2) (2 * Δ) vB ∧
            ∃ SB : BobStrategy (kCutGame k), IsMyopic (kCutGame k) vB SB ∧
              c * Real.sqrt (T : ℝ) / (k : ℝ) ^ ((3 : ℝ) / 2) ≤ regA (kCutGame k) vA vB SA SB T := by
  refine ⟨1 / 288, by norm_num, 2304, ?_⟩
  intro k hk T hT δ Δ hδ hδΔ vA hvA SA
  have hk1 : 1 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hTr : (2304 : ℝ) ≤ T := by exact_mod_cast hT
  set sT := Real.sqrt (T : ℝ) with hsT
  set sk := Real.sqrt (k : ℝ) with hsk
  have hsT0 : 0 < sT := Real.sqrt_pos.2 (by linarith)
  have hsk0 : 0 < sk := Real.sqrt_pos.2 (by linarith)
  have hsT2 : sT ^ 2 = T := Real.sq_sqrt (by linarith)
  have hsk2 : sk ^ 2 = k := Real.sq_sqrt (by linarith)
  set S := sT * sk with hS
  have hS48 : 48 ≤ S := by
    have h1 : 48 ≤ sT := by rw [hsT, Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have h2 : 1 ≤ sk := by rw [hsk, Real.le_sqrt (by norm_num) (by linarith)]; linarith
    rw [hS]; nlinarith
  have hSpos : 0 < S := by linarith
  set w := 1 / S with hwdef
  have hw0 : 0 < w := by positivity
  have hw48 : w ≤ 1 / 48 := by rw [hwdef]; exact one_div_le_one_div_of_le (by norm_num) hS48
  have hwI : w ∈ Ioc (0 : ℝ) (1 / 48) := ⟨hw0, hw48⟩
  set N := ⌊S / 24⌋₊ with hN
  have hN1 : S / 48 ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one (S / 24)
    rw [← hN] at this
    linarith
  have hNw : 2 * (N : ℝ) * w ≤ 1 / 12 := by
    have := Nat.floor_le (show 0 ≤ S / 24 by positivity)
    rw [← hN] at this
    calc 2 * (N : ℝ) * w ≤ 2 * (S / 24) * w := by gcongr
      _ = 1 / 12 := by rw [hwdef]; field_simp; ring
  set zc : ℕ → ℝ := fun n => 5 / 6 + w + 2 * n * w with hzc
  have hzI : ∀ n < N, zc n ∈ Icc (5 / 6 : ℝ) (11 / 12) := by
    intro n hn
    have : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := by positivity
    constructor
    · show 5 / 6 ≤ 5 / 6 + w + 2 * n * w
      nlinarith
    · show 5 / 6 + w + 2 * n * w ≤ 11 / 12
      nlinarith
  obtain ⟨hL9a, hL9b⟩ := lemma_9' k hk
  have dens0 : IsDensity (δ / 2) (2 * Δ) (tdens vA (sigma0 k)) := by
    have := tdens_isDensity hvA hδ (sigma0 k) (measurable_sigma0 k) 2 (abs_sigma0_le k) (1 / 2) 2
      (by norm_num) (fun u _ => sigma0_bounds k hk u) (integral_sigma0_total k hk1)
    rwa [show δ * (1 / 2) = δ / 2 by ring, show Δ * 2 = 2 * Δ by ring] at this
  have densz : ∀ n < N, IsDensity (δ / 2) (2 * Δ) (tdens vA (sigmaSpike k w (zc n))) := by
    intro n hn
    have := tdens_isDensity hvA hδ (sigmaSpike k w (zc n)) (measurable_sigmaSpike k w (zc n)) 2
      (abs_sigmaSpike_le k w (zc n)) (1 / 2) 2 (by norm_num)
      (fun u _ => sigmaSpike_bounds k hk w (zc n) u)
      (integral_sigmaSpike_total k hk (zc n) w (hzI n hn) hwI)
    rwa [show δ * (1 / 2) = δ / 2 by ring, show Δ * 2 = 2 * Δ by ring] at this
  -- the σ₀ play
  set SB0' := SB0 hvA hδ k with hSB0'
  set xt : ℕ → CutVec k := fun t => aliceAct (kCutGame k) SA SB0' T t with hxt
  set bt : ℕ → Fin 2 := fun t => bobBin (kCutGame k) SA SB0' T t with hbt
  have bt_eq : ∀ t, bt t = SB0' T (history (kCutGame k) SA SB0' T t) (xt t) := fun t => rfl
  have pref0 : ∀ t, pieceValue (sigma0 k) (altPiece (tcut hvA hδ (xt t)).1 (bt t).rev) ≤
      pieceValue (sigma0 k) (altPiece (tcut hvA hδ (xt t)).1 (bt t)) := by
    intro t; rw [bt_eq]; exact SB0_pref hvA hδ k T _ (xt t)
  have u_le : ∀ t, pieceValue (fun _ => 1) (altPiece (tcut hvA hδ (xt t)).1 (bt t).rev) ≤ 2 / 3 := by
    intro t
    rw [← hL9a]
    apply le_stackValue' (fun _ => 1) (sigma0 k) (fun _ _ => zero_le_one) uniform_isDensity.1
      uniform_isDensity.2.2
    rw [Fin.rev_rev]; exact pref0 t
  have util0 : ∀ t, aliceUtil (kCutGame k) vA SA SB0' T t =
      pieceValue (fun _ => 1) (altPiece (tcut hvA hδ (xt t)).1 (bt t).rev) := by
    intro t
    unfold aliceUtil
    exact pv_alice hvA hδ (xt t) (bt t).rev
  have hk32 : (k : ℝ) ^ ((3 : ℝ) / 2) = k * sk := rpow_three_halves k (by linarith)
  set Dist : ℕ → ℕ → Prop := fun n t =>
    pieceValue (sigmaSpike k w (zc n)) (altPiece (tcut hvA hδ (xt t)).1 (bt t)) <
      pieceValue (sigmaSpike k w (zc n)) (altPiece (tcut hvA hδ (xt t)).1 (bt t).rev) with hDist
  by_cases hB : ∀ n < N, ∃ t < T, Dist n t
  · -- every spike is distinguished: play against `σ₀`-Bob
    refine ⟨tdens vA (sigma0 k), dens0, SB0', SB0_myopic hvA hδ k, ?_⟩
    have hstack : 2 / 3 ≤ stackValue (kCutGame k) vA (tdens vA (sigma0 k)) := by
      rw [← hL9a]; exact stack_tdens_ge hvA hδ _ (measurable_sigma0 k) 2 (abs_sigma0_le k) k
    classical
    set R := (Finset.range T).filter (fun t => ∃ n < N, Dist n t) with hR
    -- per-round regret
    have hterm : ∀ t ∈ Finset.range T,
        (if (∃ n < N, Dist n t) then 1 / (6 * (k : ℝ)) else 0) ≤
          stackValue (kCutGame k) vA (tdens vA (sigma0 k)) - aliceUtil (kCutGame k) vA SA SB0' T t := by
      intro t _
      rw [util0]
      split_ifs with hd
      · obtain ⟨n, hn, hdn⟩ := hd
        have hdis : Distinguishes k w (zc n) (tcut hvA hδ (xt t)) (bt t).rev := by
          refine ⟨?_, by rw [Fin.rev_rev]; exact pref0 t, Or.inl ?_⟩
          · rw [Fin.rev_rev]; exact hdn.le
          · rw [Fin.rev_rev]; exact hdn
        have := lemma_13' k hk (zc n) w (hzI n hn) hwI _ _ hdis
        linarith
      · linarith [u_le t]
    have hsum : (R.card : ℝ) * (1 / (6 * (k : ℝ))) ≤ regA (kCutGame k) vA (tdens vA (sigma0 k)) SA SB0' T := by
      unfold regA
      refine le_trans ?_ (Finset.sum_le_sum hterm)
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    -- counting
    have hcount : N ≤ R.card * k := by
      set St : ℕ → Finset ℕ := fun t => (Finset.range N).filter (fun n => Dist n t) with hSt
      have hSt_card : ∀ t, (St t).card ≤ k := by
        intro t
        let P : ℕ → Fin k → Prop := fun n q =>
          (zc n - w) * highLen k < (tcut hvA hδ (xt t)).1 q ∧
            (tcut hvA hδ (xt t)).1 q < (zc n + w) * highLen k
        let g : ℕ → Fin k := fun n => if h : ∃ q, P n q then Classical.choose h else ⟨0, by omega⟩
        have hg : ∀ n ∈ St t, P n (g n) := by
          intro n hnS
          simp only [hSt, Finset.mem_filter, Finset.mem_range] at hnS
          have hdis : Distinguishes k w (zc n) (tcut hvA hδ (xt t)) (bt t).rev := by
            refine ⟨?_, by rw [Fin.rev_rev]; exact pref0 t, Or.inl ?_⟩
            · rw [Fin.rev_rev]; exact hnS.2.le
            · rw [Fin.rev_rev]; exact hnS.2
          have hex := dist_spike k hk (zc n) w (hzI n hnS.1) hwI _ _ hdis
          show P n (g n)
          have : g n = Classical.choose hex := dif_pos hex
          rw [this]
          exact Classical.choose_spec hex
        have hinj : Set.InjOn g (St t) := by
          intro n hn m hm hgm
          have h1 := hg n hn
          have h2 := hg m hm
          rw [hgm] at h1
          have hℓ := highLen_pos k
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
            have : zc n + w ≤ zc m - w := by simp only [hzc]; nlinarith
            have := mul_le_mul_of_nonneg_right this hℓ.le
            linarith [h1.2, h2.1]
          · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
            have : zc m + w ≤ zc n - w := by simp only [hzc]; nlinarith
            have := mul_le_mul_of_nonneg_right this hℓ.le
            linarith [h1.1, h2.2]
        have := Finset.card_le_card_of_injOn g (fun n _ => Finset.mem_coe.2 (Finset.mem_univ (g n))) hinj
        simpa using this
      have hsub : Finset.range N ⊆ R.biUnion St := by
        intro n hn
        rw [Finset.mem_range] at hn
        obtain ⟨t, ht, hd⟩ := hB n hn
        rw [Finset.mem_biUnion]
        refine ⟨t, ?_, ?_⟩
        · rw [hR, Finset.mem_filter, Finset.mem_range]; exact ⟨ht, n, hn, hd⟩
        · simp only [hSt, Finset.mem_filter, Finset.mem_range]; exact ⟨hn, hd⟩
      have := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
      rw [Finset.card_range] at this
      refine this.trans ?_
      calc ∑ t ∈ R, (St t).card ≤ ∑ t ∈ R, k := Finset.sum_le_sum (fun t _ => hSt_card t)
        _ = R.card * k := by rw [Finset.sum_const, smul_eq_mul]
    -- arithmetic
    have hcountr : (N : ℝ) ≤ (R.card : ℝ) * k := by exact_mod_cast hcount
    refine le_trans ?_ hsum
    rw [hk32]
    have hkpos : (0 : ℝ) < k := by linarith
    have e1 : 1 / 288 * sT / (k * sk) = S / 48 / (6 * k ^ 2) := by
      rw [hS]; field_simp; rw [← hsk2]; ring
    rw [e1]
    have : S / 48 / (6 * k ^ 2) ≤ (R.card : ℝ) * k / (6 * k ^ 2) :=
      div_le_div_of_nonneg_right (hN1.trans hcountr) (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
  · -- some spike is never distinguished: play against that spiked Bob
    push Not at hB
    obtain ⟨n, hn, hnd⟩ := hB
    refine ⟨tdens vA (sigmaSpike k w (zc n)), densz n hn, SBz hvA hδ k w (zc n),
      SBz_myopic hvA hδ k w (zc n), ?_⟩
    have hagree : ∀ t < T, SBz hvA hδ k w (zc n) T (history (kCutGame k) SA SB0' T t)
        (aliceAct (kCutGame k) SA SB0' T t) = bobBin (kCutGame k) SA SB0' T t := by
      intro t ht
      have key := not_lt.1 (hnd t ht)
      unfold SBz
      exact if_pos key
    have hstack : 2 / 3 + 4 * w / (27 * (k : ℝ)) ≤
        stackValue (kCutGame k) vA (tdens vA (sigmaSpike k w (zc n))) :=
      (hL9b (zc n) w (hzI n hn) hwI).trans
        (stack_tdens_ge hvA hδ _ (measurable_sigmaSpike k w (zc n)) 2 (abs_sigmaSpike_le k w (zc n)) k)
    have hterm : ∀ t ∈ Finset.range T, 4 * w / (27 * (k : ℝ)) ≤
        stackValue (kCutGame k) vA (tdens vA (sigmaSpike k w (zc n))) -
          aliceUtil (kCutGame k) vA SA (SBz hvA hδ k w (zc n)) T t := by
      intro t ht
      rw [Finset.mem_range] at ht
      obtain ⟨ha, hb⟩ := play_eq_of (kCutGame k) SA SB0' (SBz hvA hδ k w (zc n)) T T hagree t ht
      have : aliceUtil (kCutGame k) vA SA (SBz hvA hδ k w (zc n)) T t =
          aliceUtil (kCutGame k) vA SA SB0' T t := by
        unfold aliceUtil; rw [ha, hb]
      rw [this, util0]
      linarith [u_le t]
    have hsum : (T : ℝ) * (4 * w / (27 * (k : ℝ))) ≤
        regA (kCutGame k) vA (tdens vA (sigmaSpike k w (zc n))) SA (SBz hvA hδ k w (zc n)) T := by
      unfold regA
      refine le_trans ?_ (Finset.sum_le_sum hterm)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_trans ?_ hsum
    rw [hk32]
    have e1 : (T : ℝ) * (4 * w / (27 * (k : ℝ))) = 4 / 27 * (sT / (k * sk)) := by
      rw [hwdef, hS, ← hsT2]; field_simp
    rw [e1]
    have : 0 ≤ sT / (k * sk) := by positivity
    have e2 : 1 / 288 * sT / (k * sk) = 1 / 288 * (sT / (k * sk)) := by ring
    rw [e2]
    nlinarith

end P3

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

lemma highLen_le_k (k : ℕ) (hk : 1 ≤ k) : highLen k ≤ 2 / (3 * (k : ℝ)) := by
  unfold highLen
  have h : k ≤ (k / 2) * 2 + 1 := by omega
  have hr : (k : ℝ) ≤ ((k / 2 : ℕ) : ℝ) * 2 + 1 := by exact_mod_cast h
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma max_sub_bin (f : Fin 2 → ℝ) (b : Fin 2) : max (f 0) (f 1) - f b = max 0 (f b.rev - f b) := by
  fin_cases b
  · show max (f 0) (f 1) - f 0 = max 0 (f 1 - f 0)
    rw [← max_sub_sub_right, sub_self]
  · show max (f 0) (f 1) - f 1 = max 0 (f 0 - f 1)
    rw [← max_sub_sub_right, sub_self, max_comm]

lemma double_count (N T k nd : ℕ) (D : ℕ → ℕ → Prop) [∀ n, DecidablePred (fun t => D n t)]
    [∀ t, DecidablePred (fun n => D n t)] [DecidablePred (fun t => ∃ n < N, D n t)]
    (hrow : ∀ t, ((Finset.range N).filter (fun n => D n t)).card ≤ k)
    (hB : ∀ n < N, nd ≤ ((Finset.range T).filter (fun t => D n t)).card) :
    N * nd ≤ ((Finset.range T).filter (fun t => ∃ n < N, D n t)).card * k := by
  have hempty : ∀ t, ¬ (∃ n < N, D n t) → (Finset.range N).filter (fun n => D n t) = ∅ := by
    intro t h
    rw [Finset.filter_eq_empty_iff]
    intro n hn hd
    exact h ⟨n, Finset.mem_range.1 hn, hd⟩
  have hdouble : ∑ n ∈ Finset.range N, ((Finset.range T).filter (fun t => D n t)).card =
      ∑ t ∈ Finset.range T, ((Finset.range N).filter (fun n => D n t)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : N * nd ≤ ∑ n ∈ Finset.range N, ((Finset.range T).filter (fun t => D n t)).card := by
    calc N * nd = ∑ _n ∈ Finset.range N, nd := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun n hn => hB n (Finset.mem_range.1 hn))
  have hup : ∑ t ∈ Finset.range T, ((Finset.range N).filter (fun n => D n t)).card ≤
      ((Finset.range T).filter (fun t => ∃ n < N, D n t)).card * k := by
    calc ∑ t ∈ Finset.range T, ((Finset.range N).filter (fun n => D n t)).card ≤
          ∑ t ∈ Finset.range T, (if (∃ n < N, D n t) then k else 0) :=
          Finset.sum_le_sum (fun t _ => by
            split_ifs with h
            · exact hrow t
            · rw [hempty t h]; simp)
      _ = _ := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
  rw [hdouble] at hlow
  exact hlow.trans hup

section Diff
variable (k : ℕ) (w z : ℝ)

lemma sD_le_ind (hk : 1 ≤ k) (hz : z ∈ Icc (5 / 6 : ℝ) (11 / 12)) (hw : w ∈ Ioc (0 : ℝ) (1 / 48))
    (t : ℝ) : sD k w z t ≤ (Ioc ((z - w) * highLen k) (z * highLen k)).indicator (fun _ => (1 / 2 : ℝ)) t := by
  have hind : 0 ≤ (Ioc ((z - w) * highLen k) (z * highLen k)).indicator (fun _ => (1 / 2 : ℝ)) t :=
    indicator_nonneg (fun _ _ => by norm_num) t
  have hℓ := highLen_pos k
  by_cases h1 : t ≤ (z - w) * highLen k
  · rw [sD_zero k w z hk hw.1 t (Or.inl h1)]; exact hind
  by_cases h2 : t ≤ z * highLen k
  · push Not at h1
    rw [sD_left k w z hk hz.2 (by linarith [hz.1, hw.2]) t h1 h2,
      indicator_of_mem (show t ∈ Ioc ((z - w) * highLen k) (z * highLen k) from ⟨h1, h2⟩)]
  by_cases h3 : t < (z + w) * highLen k
  · push Not at h2
    rw [sD_right k w z hk (by linarith [hz.2, hw.2]) hw.1 (by linarith [hz.1]) t h2 h3]
    linarith
  · push Not at h3
    rw [sD_zero k w z hk hw.1 t (Or.inr h3)]; exact hind

lemma neg_sD_le_ind (hk : 1 ≤ k) (hz : z ∈ Icc (5 / 6 : ℝ) (11 / 12)) (hw : w ∈ Ioc (0 : ℝ) (1 / 48))
    (t : ℝ) : -sD k w z t ≤ (Ioo (z * highLen k) ((z + w) * highLen k)).indicator (fun _ => (1 / 2 : ℝ)) t := by
  have hind : 0 ≤ (Ioo (z * highLen k) ((z + w) * highLen k)).indicator (fun _ => (1 / 2 : ℝ)) t :=
    indicator_nonneg (fun _ _ => by norm_num) t
  have hℓ := highLen_pos k
  by_cases h1 : t ≤ (z - w) * highLen k
  · rw [sD_zero k w z hk hw.1 t (Or.inl h1)]; simpa using hind
  by_cases h2 : t ≤ z * highLen k
  · push Not at h1
    rw [sD_left k w z hk hz.2 (by linarith [hz.1, hw.2]) t h1 h2]
    linarith
  by_cases h3 : t < (z + w) * highLen k
  · push Not at h2
    rw [sD_right k w z hk (by linarith [hz.2, hw.2]) hw.1 (by linarith [hz.1]) t h2 h3,
      indicator_of_mem (show t ∈ Ioo (z * highLen k) ((z + w) * highLen k) from ⟨h2, h3⟩)]
    norm_num
  · push Not at h3
    rw [sD_zero k w z hk hw.1 t (Or.inr h3)]; simpa using hind

lemma pv_spike_sub (S : Set ℝ) (hS1 : S ⊆ Icc (0 : ℝ) 1) :
    pieceValue (sigmaSpike k w z) S - pieceValue (sigma0 k) S = ∫ t in S, sD k w z t := by
  unfold pieceValue sD
  exact (integral_sub ((integrableOn_sigmaSpike k w z).mono_set hS1)
    ((integrableOn_sigma0 k).mono_set hS1)).symm

lemma integrableOn_sD (S : Set ℝ) (hS1 : S ⊆ Icc (0 : ℝ) 1) : IntegrableOn (sD k w z) S := by
  unfold sD
  exact ((integrableOn_sigmaSpike k w z).mono_set hS1).sub ((integrableOn_sigma0 k).mono_set hS1)

lemma spike_up (hk : 1 ≤ k) (hz : z ∈ Icc (5 / 6 : ℝ) (11 / 12)) (hw : w ∈ Ioc (0 : ℝ) (1 / 48))
    (S : Set ℝ) (hS1 : S ⊆ Icc (0 : ℝ) 1) :
    pieceValue (sigmaSpike k w z) S - pieceValue (sigma0 k) S ≤ w * highLen k / 2 := by
  rw [pv_spike_sub k w z S hS1]
  have hℓ := highLen_pos k
  set A := Ioc ((z - w) * highLen k) (z * highLen k)
  have hInt : Integrable (A.indicator (fun _ => (1 / 2 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  calc ∫ t in S, sD k w z t ≤ ∫ t in S, A.indicator (fun _ => (1 / 2 : ℝ)) t :=
        setIntegral_mono (integrableOn_sD k w z S hS1) hInt.integrableOn
          (fun t => sD_le_ind k w z hk hz hw t)
    _ ≤ ∫ t, A.indicator (fun _ => (1 / 2 : ℝ)) t :=
        setIntegral_le_integral hInt (Filter.Eventually.of_forall
          (fun t => indicator_nonneg (fun _ _ => by norm_num) t))
    _ = w * highLen k / 2 := by
        rw [integral_indicator_const _ measurableSet_Ioc]
        simp only [A, Measure.real, Real.volume_Ioc, smul_eq_mul]
        rw [ENNReal.toReal_ofReal (by nlinarith [hw.1])]
        ring

lemma spike_down (hk : 1 ≤ k) (hz : z ∈ Icc (5 / 6 : ℝ) (11 / 12)) (hw : w ∈ Ioc (0 : ℝ) (1 / 48))
    (S : Set ℝ) (hS1 : S ⊆ Icc (0 : ℝ) 1) :
    pieceValue (sigma0 k) S - pieceValue (sigmaSpike k w z) S ≤ w * highLen k / 2 := by
  have e := pv_spike_sub k w z S hS1
  have hℓ := highLen_pos k
  set A := Ioo (z * highLen k) ((z + w) * highLen k)
  have hInt : Integrable (A.indicator (fun _ => (1 / 2 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
  have : ∫ t in S, -sD k w z t ≤ w * highLen k / 2 :=
    calc ∫ t in S, -sD k w z t ≤ ∫ t in S, A.indicator (fun _ => (1 / 2 : ℝ)) t :=
        setIntegral_mono (integrableOn_sD k w z S hS1).neg hInt.integrableOn
          (fun t => neg_sD_le_ind k w z hk hz hw t)
    _ ≤ ∫ t, A.indicator (fun _ => (1 / 2 : ℝ)) t :=
        setIntegral_le_integral hInt (Filter.Eventually.of_forall
          (fun t => indicator_nonneg (fun _ _ => by norm_num) t))
    _ = w * highLen k / 2 := by
        rw [integral_indicator_const _ measurableSet_Ioo]
        simp only [A, Measure.real, Real.volume_Ioo, smul_eq_mul]
        rw [ENNReal.toReal_ofReal (by nlinarith [hw.1])]
        ring
  rw [integral_neg] at this
  linarith

end Diff

set_option maxHeartbeats 1000000 in
theorem prop5_core (α : ℝ) (hα1 : -1 < α) (hα2 : α < 1) :
    ∃ T₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ T : ℕ, T₀ ≤ T →
      2 ≤ (k : ℝ) * ((T : ℝ) / ((T : ℝ) ^ ((1 - α) / 3)) ^ 2) →
      ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ → ∀ vA : ℝ → ℝ, IsDensity δ Δ vA →
        ∀ SA : AliceStrategy (kCutGame k),
          ∃ vB : ℝ → ℝ, IsDensity (δ / 2) (2 * Δ) vB ∧ ∃ SB : BobStrategy (kCutGame k),
            regB (kCutGame k) vB SA SB T ≤ 1 * (T : ℝ) ^ α ∧
              1 / 576 * (T : ℝ) ^ ((2 + α) / 3) / (k : ℝ) ≤ regA (kCutGame k) vA vB SA SB T := by
  set e := (1 - α) / 3 with he
  have he0 : 0 < e := by rw [he]; linarith
  refine ⟨max 1 ⌈(48 : ℝ) ^ e⁻¹⌉₊, ?_⟩
  intro k hk T hT hkX0 δ Δ hδ hδΔ vA hvA SA
  classical
  have hk1 : 1 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (le_of_max_le_left hT)
  have hT0 : (0 : ℝ) < T := by linarith
  have hTc : (48 : ℝ) ^ e⁻¹ ≤ T := (Nat.le_ceil _).trans (by exact_mod_cast (le_of_max_le_right hT))
  set A := (T : ℝ) ^ e with hA
  have hA48 : 48 ≤ A := by
    have := Real.rpow_le_rpow (by positivity) hTc he0.le
    rwa [Real.rpow_inv_rpow (by norm_num) he0.ne'] at this
  have hApos : 0 < A := by linarith
  -- exponent identities
  have hA3 : (T : ℝ) / A ^ 3 = (T : ℝ) ^ α := by
    have : (T : ℝ) ^ α = (T : ℝ) ^ ((1 : ℝ) - e * ((3 : ℕ) : ℝ)) := by
      congr 1; push_cast; rw [he]; ring
    rw [this, Real.rpow_sub hT0, Real.rpow_one, Real.rpow_mul_natCast hT0.le]
  have hTA : (T : ℝ) / A = (T : ℝ) ^ ((2 + α) / 3) := by
    have : (2 + α) / 3 = 1 - e := by rw [he]; ring
    rw [this, Real.rpow_sub hT0, Real.rpow_one]
  set X := (T : ℝ) / A ^ 2 with hX
  set w := 1 / A with hwdef
  have hw0 : 0 < w := by positivity
  have hw48 : w ≤ 1 / 48 := by rw [hwdef]; exact one_div_le_one_div_of_le (by norm_num) hA48
  have hwI : w ∈ Ioc (0 : ℝ) (1 / 48) := ⟨hw0, hw48⟩
  set N := ⌊A / 24⌋₊ with hN
  have hN1 : A / 48 ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one (A / 24)
    rw [← hN] at this
    linarith
  have hNw : 2 * (N : ℝ) * w ≤ 1 / 12 := by
    have := Nat.floor_le (show 0 ≤ A / 24 by positivity)
    rw [← hN] at this
    calc 2 * (N : ℝ) * w ≤ 2 * (A / 24) * w := by gcongr
      _ = 1 / 12 := by rw [hwdef]; field_simp; ring
  set nd := ⌊(k : ℝ) * X⌋₊ with hnd
  have hkX : 2 ≤ (k : ℝ) * X := hkX0
  have hnd1 : (k : ℝ) * X / 2 ≤ (nd : ℝ) := by
    have := Nat.lt_floor_add_one ((k : ℝ) * X)
    rw [← hnd] at this
    linarith
  have hnd2 : (nd : ℝ) ≤ (k : ℝ) * X := by
    have := Nat.floor_le (show 0 ≤ (k : ℝ) * X by positivity)
    rwa [← hnd] at this
  set zc : ℕ → ℝ := fun n => 5 / 6 + w + 2 * n * w with hzc
  have hzI : ∀ n < N, zc n ∈ Icc (5 / 6 : ℝ) (11 / 12) := by
    intro n hn
    have : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := by positivity
    constructor
    · show 5 / 6 ≤ 5 / 6 + w + 2 * n * w
      nlinarith
    · show 5 / 6 + w + 2 * n * w ≤ 11 / 12
      nlinarith
  obtain ⟨hL9a, hL9b⟩ := lemma_9' k hk
  have dens0 : IsDensity (δ / 2) (2 * Δ) (tdens vA (sigma0 k)) := by
    have := tdens_isDensity hvA hδ (sigma0 k) (measurable_sigma0 k) 2 (abs_sigma0_le k) (1 / 2) 2
      (by norm_num) (fun u _ => sigma0_bounds k hk u) (integral_sigma0_total k hk1)
    rwa [show δ * (1 / 2) = δ / 2 by ring, show Δ * 2 = 2 * Δ by ring] at this
  have densz : ∀ n < N, IsDensity (δ / 2) (2 * Δ) (tdens vA (sigmaSpike k w (zc n))) := by
    intro n hn
    have := tdens_isDensity hvA hδ (sigmaSpike k w (zc n)) (measurable_sigmaSpike k w (zc n)) 2
      (abs_sigmaSpike_le k w (zc n)) (1 / 2) 2 (by norm_num)
      (fun u _ => sigmaSpike_bounds k hk w (zc n) u)
      (integral_sigmaSpike_total k hk (zc n) w (hzI n hn) hwI)
    rwa [show δ * (1 / 2) = δ / 2 by ring, show Δ * 2 = 2 * Δ by ring] at this
  -- the σ₀ play
  set SB0' := SB0 hvA hδ k with hSB0'
  set xt : ℕ → CutVec k := fun t => aliceAct (kCutGame k) SA SB0' T t with hxt
  set bt : ℕ → Fin 2 := fun t => bobBin (kCutGame k) SA SB0' T t with hbt
  have bt_eq : ∀ t, bt t = SB0' T (history (kCutGame k) SA SB0' T t) (xt t) := fun t => rfl
  have pref0 : ∀ t, pieceValue (sigma0 k) (altPiece (tcut hvA hδ (xt t)).1 (bt t).rev) ≤
      pieceValue (sigma0 k) (altPiece (tcut hvA hδ (xt t)).1 (bt t)) := by
    intro t; rw [bt_eq]; exact SB0_pref hvA hδ k T _ (xt t)
  have u_le : ∀ t, pieceValue (fun _ => 1) (altPiece (tcut hvA hδ (xt t)).1 (bt t).rev) ≤ 2 / 3 := by
    intro t
    rw [← hL9a]
    apply le_stackValue' (fun _ => 1) (sigma0 k) (fun _ _ => zero_le_one) uniform_isDensity.1
      uniform_isDensity.2.2
    rw [Fin.rev_rev]; exact pref0 t
  have util0 : ∀ t, aliceUtil (kCutGame k) vA SA SB0' T t =
      pieceValue (fun _ => 1) (altPiece (tcut hvA hδ (xt t)).1 (bt t).rev) := by
    intro t
    unfold aliceUtil
    exact pv_alice hvA hδ (xt t) (bt t).rev
  set Dist : ℕ → ℕ → Prop := fun n t =>
    pieceValue (sigmaSpike k w (zc n)) (altPiece (tcut hvA hδ (xt t)).1 (bt t)) <
      pieceValue (sigmaSpike k w (zc n)) (altPiece (tcut hvA hδ (xt t)).1 (bt t).rev) with hDist
  have hTαnn : 0 ≤ (T : ℝ) ^ α := by positivity
  by_cases hB : ∀ n < N, nd ≤ ((Finset.range T).filter (fun t => Dist n t)).card
  · -- every spike is distinguished `nd` times: the myopic `σ₀`-Bob
    refine ⟨tdens vA (sigma0 k), dens0, SB0', ?_, ?_⟩
    · have : regB (kCutGame k) (tdens vA (sigma0 k)) SA SB0' T = 0 := by
        unfold regB
        apply Finset.sum_eq_zero
        intro t _
        have h := SB0_myopic hvA hδ k T (history (kCutGame k) SA SB0' T t)
          (aliceAct (kCutGame k) SA SB0' T t)
        have m := max_sub_bin (fun j => pieceValue (tdens vA (sigma0 k))
          ((kCutGame k).pieces (aliceAct (kCutGame k) SA SB0' T t) j)) (bobBin (kCutGame k) SA SB0' T t)
        unfold bobUtil
        rw [m]
        exact max_eq_left (sub_nonpos.2 h)
      rw [this]; linarith
    set R := (Finset.range T).filter (fun t => ∃ n < N, Dist n t) with hR
    have hterm : ∀ t ∈ Finset.range T,
        (if (∃ n < N, Dist n t) then 1 / (6 * (k : ℝ)) else 0) ≤
          stackValue (kCutGame k) vA (tdens vA (sigma0 k)) - aliceUtil (kCutGame k) vA SA SB0' T t := by
      intro t _
      have hstack : 2 / 3 ≤ stackValue (kCutGame k) vA (tdens vA (sigma0 k)) := by
        rw [← hL9a]; exact stack_tdens_ge hvA hδ _ (measurable_sigma0 k) 2 (abs_sigma0_le k) k
      rw [util0]
      split_ifs with hd
      · obtain ⟨n, hn, hdn⟩ := hd
        have hdis : Distinguishes k w (zc n) (tcut hvA hδ (xt t)) (bt t).rev := by
          refine ⟨?_, by rw [Fin.rev_rev]; exact pref0 t, Or.inl ?_⟩
          · rw [Fin.rev_rev]; exact hdn.le
          · rw [Fin.rev_rev]; exact hdn
        have := lemma_13' k hk (zc n) w (hzI n hn) hwI _ _ hdis
        linarith
      · linarith [u_le t]
    have hsum : (R.card : ℝ) * (1 / (6 * (k : ℝ))) ≤ regA (kCutGame k) vA (tdens vA (sigma0 k)) SA SB0' T := by
      unfold regA
      refine le_trans ?_ (Finset.sum_le_sum hterm)
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    -- counting
    set St : ℕ → Finset ℕ := fun t => (Finset.range N).filter (fun n => Dist n t) with hSt
    have hSt_card : ∀ t, (St t).card ≤ k := by
      intro t
      let P : ℕ → Fin k → Prop := fun n q =>
        (zc n - w) * highLen k < (tcut hvA hδ (xt t)).1 q ∧
          (tcut hvA hδ (xt t)).1 q < (zc n + w) * highLen k
      let g : ℕ → Fin k := fun n => if h : ∃ q, P n q then Classical.choose h else ⟨0, by omega⟩
      have hg : ∀ n ∈ St t, P n (g n) := by
        intro n hnS
        simp only [hSt, Finset.mem_filter, Finset.mem_range] at hnS
        have hdis : Distinguishes k w (zc n) (tcut hvA hδ (xt t)) (bt t).rev := by
          refine ⟨?_, by rw [Fin.rev_rev]; exact pref0 t, Or.inl ?_⟩
          · rw [Fin.rev_rev]; exact hnS.2.le
          · rw [Fin.rev_rev]; exact hnS.2
        have hex := dist_spike k hk (zc n) w (hzI n hnS.1) hwI _ _ hdis
        show P n (g n)
        have : g n = Classical.choose hex := dif_pos hex
        rw [this]
        exact Classical.choose_spec hex
      have hinj : Set.InjOn g (St t) := by
        intro n hn m hm hgm
        have h1 := hg n hn
        have h2 := hg m hm
        rw [hgm] at h1
        have hℓ := highLen_pos k
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
          have : zc n + w ≤ zc m - w := by simp only [hzc]; nlinarith
          have := mul_le_mul_of_nonneg_right this hℓ.le
          linarith [h1.2, h2.1]
        · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
          have : zc m + w ≤ zc n - w := by simp only [hzc]; nlinarith
          have := mul_le_mul_of_nonneg_right this hℓ.le
          linarith [h1.1, h2.2]
      have := Finset.card_le_card_of_injOn g (fun n _ => Finset.mem_coe.2 (Finset.mem_univ (g n))) hinj
      rwa [Finset.card_univ, Fintype.card_fin] at this
    have hcount : N * nd ≤ R.card * k := double_count N T k nd Dist hSt_card hB
    have hcountr : (N : ℝ) * nd ≤ (R.card : ℝ) * k := by exact_mod_cast hcount
    have hR1 : (T : ℝ) / A / 96 ≤ R.card := by
      have h2 : A / 48 * ((k : ℝ) * X / 2) ≤ (N : ℝ) * nd :=
        mul_le_mul hN1 hnd1 (by linarith) (Nat.cast_nonneg _)
      have h3 : A / 48 * ((k : ℝ) * X / 2) = ((T : ℝ) / A / 96) * k := by
        rw [hX]; field_simp; ring
      rw [h3] at h2
      exact le_of_mul_le_mul_right (h2.trans hcountr) hkpos
    refine le_trans ?_ hsum
    rw [← hTA]
    have e1 : 1 / 576 * ((T : ℝ) / A) / k = ((T : ℝ) / A / 96) * (1 / (6 * (k : ℝ))) := by
      field_simp; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right hR1 (by positivity)
  · -- some spike is distinguished fewer than `nd` times: spiked Bob pretending to be `σ₀`-Bob
    push Not at hB
    obtain ⟨n, hn, hnd⟩ := hB
    refine ⟨tdens vA (sigmaSpike k w (zc n)), densz n hn, SB0', ?_, ?_⟩
    · have hℓ := highLen_pos k
      have hℓk := highLen_le_k k hk1
      have hterm : ∀ t ∈ Finset.range T,
          max (pieceValue (tdens vA (sigmaSpike k w (zc n)))
              ((kCutGame k).pieces (aliceAct (kCutGame k) SA SB0' T t) 0))
            (pieceValue (tdens vA (sigmaSpike k w (zc n)))
              ((kCutGame k).pieces (aliceAct (kCutGame k) SA SB0' T t) 1)) -
            bobUtil (kCutGame k) (tdens vA (sigmaSpike k w (zc n))) SA SB0' T t ≤
          if Dist n t then w * highLen k else 0 := by
        intro t _
        have key : ∀ j, pieceValue (tdens vA (sigmaSpike k w (zc n)))
            ((kCutGame k).pieces (aliceAct (kCutGame k) SA SB0' T t) j) =
            pieceValue (sigmaSpike k w (zc n)) (altPiece (tcut hvA hδ (xt t)).1 j) := fun j =>
          pv_tdens hvA hδ _ (measurable_sigmaSpike k w (zc n)) 2 (abs_sigmaSpike_le k w (zc n)) (xt t) j
        unfold bobUtil
        rw [key 0, key 1, key (bobBin (kCutGame k) SA SB0' T t)]
        have m := max_sub_bin (fun j => pieceValue (sigmaSpike k w (zc n))
          (altPiece (tcut hvA hδ (xt t)).1 j)) (bt t)
        have m' : max (pieceValue (sigmaSpike k w (zc n)) (altPiece (tcut hvA hδ (xt t)).1 0))
            (pieceValue (sigmaSpike k w (zc n)) (altPiece (tcut hvA hδ (xt t)).1 1)) -
            pieceValue (sigmaSpike k w (zc n)) (altPiece (tcut hvA hδ (xt t)).1
              (bobBin (kCutGame k) SA SB0' T t)) =
            max 0 (pieceValue (sigmaSpike k w (zc n)) (altPiece (tcut hvA hδ (xt t)).1 (bt t).rev) -
              pieceValue (sigmaSpike k w (zc n)) (altPiece (tcut hvA hδ (xt t)).1 (bt t))) := m
        rw [m']
        split_ifs with hd
        · refine max_le (by positivity) ?_
          have u1 := spike_up k w (zc n) hk1 (hzI n hn) hwI _ (altPiece_subset (tcut hvA hδ (xt t)) (bt t).rev)
          have u2 := spike_down k w (zc n) hk1 (hzI n hn) hwI _ (altPiece_subset (tcut hvA hδ (xt t)) (bt t))
          have u3 := pref0 t
          linarith
        · exact le_of_eq (max_eq_left (sub_nonpos.2 (not_lt.1 hd)))
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul] at hsum
      unfold regB
      refine hsum.trans ?_
      have hc : (((Finset.range T).filter (fun t => Dist n t)).card : ℝ) ≤ nd := by exact_mod_cast hnd.le
      calc (((Finset.range T).filter (fun t => Dist n t)).card : ℝ) * (w * highLen k)
          ≤ ((k : ℝ) * X) * (w * (2 / (3 * (k : ℝ)))) :=
            mul_le_mul (hc.trans hnd2) (mul_le_mul_of_nonneg_left hℓk hw0.le) (by positivity) (by positivity)
        _ = 2 / 3 * ((T : ℝ) / A ^ 3) := by rw [hX, hwdef]; field_simp
        _ ≤ 1 * (T : ℝ) ^ α := by rw [hA3]; linarith
    · have hstack : 2 / 3 + 4 * w / (27 * (k : ℝ)) ≤
          stackValue (kCutGame k) vA (tdens vA (sigmaSpike k w (zc n))) :=
        (hL9b (zc n) w (hzI n hn) hwI).trans
          (stack_tdens_ge hvA hδ _ (measurable_sigmaSpike k w (zc n)) 2 (abs_sigmaSpike_le k w (zc n)) k)
      have hterm : ∀ t ∈ Finset.range T, 4 * w / (27 * (k : ℝ)) ≤
          stackValue (kCutGame k) vA (tdens vA (sigmaSpike k w (zc n))) -
            aliceUtil (kCutGame k) vA SA SB0' T t := by
        intro t _
        rw [util0]
        linarith [u_le t]
      have hsum : (T : ℝ) * (4 * w / (27 * (k : ℝ))) ≤
          regA (kCutGame k) vA (tdens vA (sigmaSpike k w (zc n))) SA SB0' T := by
        unfold regA
        refine le_trans ?_ (Finset.sum_le_sum hterm)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine le_trans ?_ hsum
      rw [← hTA]
      have e1 : (T : ℝ) * (4 * w / (27 * (k : ℝ))) = 4 / 27 * ((T : ℝ) / A / k) := by
        rw [hwdef]; field_simp
      rw [e1]
      have : 0 ≤ (T : ℝ) / A / k := by positivity
      have e2 : 1 / 576 * ((T : ℝ) / A) / k = 1 / 576 * ((T : ℝ) / A / k) := by ring
      rw [e2]
      nlinarith

lemma X_ge_one (α : ℝ) (hα1 : -1 / 2 < α) (T : ℕ) (hT1 : 1 ≤ T) :
    1 ≤ (T : ℝ) / ((T : ℝ) ^ ((1 - α) / 3)) ^ 2 := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
  have : (T : ℝ) / ((T : ℝ) ^ ((1 - α) / 3)) ^ 2 = (T : ℝ) ^ ((1 : ℝ) - (1 - α) / 3 * ((2 : ℕ) : ℝ)) := by
    rw [Real.rpow_sub hT0, Real.rpow_one, Real.rpow_mul_natCast hT0.le]
  rw [this]
  exact Real.one_le_rpow (by exact_mod_cast hT1) (by push_cast; linarith)

theorem proposition_5' (α : ℝ) (hα : α ∈ Ioo (-1 / 2 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ T₀ : ℕ, ∀ k : ℕ, 2 ≤ k →
      ∀ T : ℕ, T₀ ≤ T → ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ → ∀ vA : ℝ → ℝ, IsDensity δ Δ vA →
        ∀ SA : AliceStrategy (kCutGame k),
          ∃ vB : ℝ → ℝ, IsDensity (δ / 2) (2 * Δ) vB ∧ ∃ SB : BobStrategy (kCutGame k),
            regB (kCutGame k) vB SA SB T ≤ C' * (T : ℝ) ^ α ∧
              c * (T : ℝ) ^ ((2 + α) / 3) / (k : ℝ) ≤ regA (kCutGame k) vA vB SA SB T := by
  obtain ⟨T₀, hT₀⟩ := prop5_core α (by linarith [hα.1]) hα.2
  refine ⟨1 / 576, by norm_num, 1, one_pos, max T₀ 1, ?_⟩
  intro k hk T hT
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hX := X_ge_one α hα.1 T (le_of_max_le_right hT)
  exact hT₀ k hk T (le_of_max_le_left hT) (by nlinarith)

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

lemma regB_zero_of_myopic {k : ℕ} (vB : ℝ → ℝ) (SA : AliceStrategy (kCutGame k))
    (SB : BobStrategy (kCutGame k)) (hSB : IsMyopic (kCutGame k) vB SB) (T : ℕ) :
    regB (kCutGame k) vB SA SB T = 0 := by
  unfold regB
  apply Finset.sum_eq_zero
  intro t _
  have h := hSB T (history (kCutGame k) SA SB T t) (aliceAct (kCutGame k) SA SB T t)
  have m := max_sub_bin (fun j => pieceValue vB
    ((kCutGame k).pieces (aliceAct (kCutGame k) SA SB T t) j)) (bobBin (kCutGame k) SA SB T t)
  unfold bobUtil
  rw [m]
  exact max_eq_left (sub_nonpos.2 h)

/-- The lower clause of Theorem 4 for every `α ∈ (-1, 1)`: the Proposition 5 construction when
`k T^{(2α+1)/3} ≥ 2`, and the myopic Proposition 3 bound otherwise. -/
theorem theorem_4_lower (α : ℝ) (hα : α ∈ Ioo (-1 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ T₀ : ℕ, ∀ k : ℕ, 3 ≤ k →
      ∀ T : ℕ, T₀ ≤ T → ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ → ∀ vA : ℝ → ℝ, IsDensity δ Δ vA →
        ∀ SA : AliceStrategy (kCutGame k),
          ∃ vB : ℝ → ℝ, IsDensity (δ / 2) (2 * Δ) vB ∧ ∃ SB : BobStrategy (kCutGame k),
            regB (kCutGame k) vB SA SB T ≤ C' * (T : ℝ) ^ α ∧
              c * (T : ℝ) ^ ((2 + α) / 3) / (k : ℝ) ≤ regA (kCutGame k) vA vB SA SB T := by
  obtain ⟨c3, hc3, T3, h3⟩ := proposition_3'
  obtain ⟨T5, h5⟩ := prop5_core α hα.1 hα.2
  refine ⟨min (1 / 576) (c3 / 2), lt_min (by norm_num) (by linarith), 1, one_pos,
    max (max T3 T5) 1, ?_⟩
  intro k hk T hT δ Δ hδ hδΔ vA hvA SA
  have hk2 : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hkpos : (0 : ℝ) < k := by linarith
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (le_of_max_le_right hT)
  have hT0 : (0 : ℝ) < T := by linarith
  have hTT3 : T3 ≤ T := le_trans (le_max_left _ _) (le_of_max_le_left hT)
  have hTT5 : T5 ≤ T := le_trans (le_max_right _ _) (le_of_max_le_left hT)
  have hTαnn : 0 ≤ (T : ℝ) ^ ((2 + α) / 3) := by positivity
  have hmin0 : 0 ≤ min (1 / 576 : ℝ) (c3 / 2) := le_min (by norm_num) (by linarith)
  set A := (T : ℝ) ^ ((1 - α) / 3) with hA
  have hApos : 0 < A := by positivity
  have hTA : (T : ℝ) / A = (T : ℝ) ^ ((2 + α) / 3) := by
    rw [show (2 + α) / 3 = 1 - (1 - α) / 3 by ring, Real.rpow_sub hT0, Real.rpow_one]
  set X := (T : ℝ) / A ^ 2 with hX
  by_cases hkX : 2 ≤ (k : ℝ) * X
  · obtain ⟨vB, hvB, SB, hB, hA5⟩ := h5 k hk2 T hTT5 hkX δ Δ hδ hδΔ vA hvA SA
    refine ⟨vB, hvB, SB, hB, le_trans ?_ hA5⟩
    apply div_le_div_of_nonneg_right _ hkpos.le
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hTαnn
  · push Not at hkX
    obtain ⟨vB, hvB, SB, hmy, hA3⟩ := h3 k hk2 T hTT3 δ Δ hδ hδΔ vA hvA SA
    refine ⟨vB, hvB, SB, ?_, le_trans ?_ hA3⟩
    · rw [regB_zero_of_myopic vB SA SB hmy T]; positivity
    rw [rpow_three_halves k (by linarith), ← hTA]
    have hX0 : 0 ≤ X := by positivity
    have hsX : Real.sqrt X = Real.sqrt T / A := by
      rw [hX, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hApos.le]
    have hTA' : (T : ℝ) / A = Real.sqrt T * Real.sqrt X := by
      rw [hsX, ← mul_div_assoc, Real.mul_self_sqrt hT0.le]
    have hkX2 : Real.sqrt k * Real.sqrt X ≤ 2 := by
      rw [← Real.sqrt_mul hkpos.le, show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hkpos
    have hsT : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
    calc min (1 / 576 : ℝ) (c3 / 2) * ((T : ℝ) / A) / k ≤ c3 / 2 * (Real.sqrt T * Real.sqrt X) / k := by
          rw [hTA']
          apply div_le_div_of_nonneg_right _ hkpos.le
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ c3 * Real.sqrt T / (k * Real.sqrt k) := by
          rw [div_le_div_iff₀ hkpos (by positivity)]
          have := mul_le_mul_of_nonneg_left hkX2 (show 0 ≤ c3 * Real.sqrt T * k / 2 by positivity)
          calc c3 / 2 * (Real.sqrt T * Real.sqrt X) * (k * Real.sqrt k)
              = c3 * Real.sqrt T * k / 2 * (Real.sqrt k * Real.sqrt X) := by ring
            _ ≤ c3 * Real.sqrt T * k / 2 * 2 := this
            _ = c3 * Real.sqrt T * k := by ring

end Aux

end DuelingMultiPieces

open DuelingMultiPieces MeasureTheory Set in
theorem solution (α : ℝ) (hα : α ∈ Ioo (-1 : ℝ) 1) :
    (∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ →
      ∃ C : ℝ, ∃ SA : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k),
      ∀ c : ℝ, 0 < c → ∃ T₀ : ℕ, ∀ k : ℕ, 3 ≤ k → ∀ T : ℕ, T₀ ≤ T →
        ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
          ∀ SB : BobStrategy (kCutGame k),
            regB (kCutGame k) vB (SA k vA) SB T ≤ c * (T : ℝ) ^ α →
              regA (kCutGame k) vA vB (SA k vA) SB T ≤ C * (T : ℝ) ^ ((3 + α) / 4) * (k : ℝ) ^ ((3 : ℝ) / 4) * Real.log (T : ℝ) ^ ((1 : ℝ) / 2)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ T₀ : ℕ, ∀ k : ℕ, 3 ≤ k →
      ∀ T : ℕ, T₀ ≤ T → ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ → ∀ vA : ℝ → ℝ, IsDensity δ Δ vA →
        ∀ SA : AliceStrategy (kCutGame k),
          ∃ vB : ℝ → ℝ, IsDensity (δ / 2) (2 * Δ) vB ∧ ∃ SB : BobStrategy (kCutGame k),
            regB (kCutGame k) vB SA SB T ≤ C' * (T : ℝ) ^ α ∧
              c * (T : ℝ) ^ ((2 + α) / 3) / (k : ℝ) ≤ regA (kCutGame k) vA vB SA SB T) :=
  ⟨fun δ Δ hδ hδΔ => DuelingMultiPieces.proposition_6 δ Δ hδ hδΔ α hα,
    DuelingMultiPieces.Aux.theorem_4_lower α hα⟩
