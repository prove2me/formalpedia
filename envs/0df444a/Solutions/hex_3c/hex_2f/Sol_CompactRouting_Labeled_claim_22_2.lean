-- Prove2me | solution 1 for CompactRouting.Labeled.claim_22_2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:11:43.256582+00:00
-- url     : https://prove2.me/submissions/3e33b507-865a-45b9-997a-f883fbb3432f

import Definitions.hex_cb.hex_05.Def_CompactRouting_Labeled_LevelLP
import Definitions.hex_e6.hex_b1.Def_CompactRouting_Labeled_Quantile
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open CompactRouting.Labeled
open MeasureTheory

private theorem quantile_bounds (ν : FinDistGeOne) {α δ : ℝ} (ha : α < 1)
    (htail : 1 - ν.tail δ ≤ α) : max 1 δ ≤ ν.quantile α := by
  classical
  have hmass : ∑ t ∈ ν.supp, ν.w t = 1 := by
    rw [← ν.total]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht hs
    exact le_antisymm (le_of_not_gt fun hp => hs (Finset.mem_filter.mpr ⟨ht, hp⟩)) (ν.nonneg t ht)
  have hs : ν.supp.Nonempty := by
    by_contra! he
    simp [he] at hmass
  let m := ν.supp.max' hs
  have hm : ν.cdf m = 1 := by
    refine le_antisymm (?_ : ν.cdf m ≤ 1) (?_ : 1 ≤ ν.cdf m)
    · rw [← ν.total]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t ht _ => ν.nonneg t ht)
    · rw [← hmass]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, Finset.le_max' _ t ht⟩
      · exact fun t ht _ => ν.nonneg t (Finset.mem_filter.mp ht).1
  unfold FinDistGeOne.quantile
  apply le_csInf (s := {t : ℝ | t ∈ ν.supp ∧ α < ν.cdf t})
    ⟨m, Finset.max'_mem _ _, hm ▸ ha⟩
  rintro t ⟨ht, hα⟩
  refine max_le (ν.ge_one t (Finset.mem_filter.mp ht).1) ?_
  by_contra! hlt
  have hsub : ν.S.filter (fun s => s ≤ t) ⊆ ν.S.filter (fun s => ¬ δ ≤ s) := by
    intro s hs
    obtain ⟨hs, hst⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hs, not_le.mpr (hst.trans_lt hlt)⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := ν.w) hsub
    (fun s hs _ => ν.nonneg s (Finset.mem_filter.mp hs).1)
  have hsum := Finset.sum_filter_add_sum_filter_not ν.S (fun s => δ ≤ s) ν.w
  rw [ν.total] at hsum
  unfold FinDistGeOne.tail at htail
  unfold FinDistGeOne.cdf at hα
  linarith

section
variable {x y : ℕ → ℝ} {τ : ℕ} {ν : FinDistGeOne}
local notation "R" => rr x y τ ν
local notation "H" => y τ
local notation "D" => (fun i : ℕ => max 1 (1 - R + R * (y (i + 1) - x i)))
local notation "P" => Psi x y τ ν

private theorem cost_le {i : ℕ} (hi : i < τ) :
    Cval x y τ ν ≤ 2 * x i + 2 * H * ν.tail (y (i + 1) - x i) := by
  classical
  apply csInf_le (Finset.bddBelow _)
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)

private theorem ratio_bounds (hN : NormalizedHeights x y τ) (hC : 2 * (τ : ℝ) < Cval x y τ ν) :
    1 / 2 ≤ R ∧ R ≤ 1 := by
  have ht : 0 < τ := by
    by_contra! h
    have := hN.H_pos
    rw [show τ = 0 by omega, hN.y_zero] at this
    exact lt_irrefl _ this
  have hc := cost_le (x := x) (y := y) (ν := ν) ht
  rw [hN.x_zero, sub_zero] at hc
  have ht1 (z : ℝ) : ν.tail z ≤ 1 := by
    rw [← ν.total]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t ht _ => ν.nonneg t ht)
  have hp := hN.H_pos
  unfold rr
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith [hN.H_le]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr (ht1 (y (0+1))))]

private theorem denom_le (hN : NormalizedHeights x y τ) (hr : 0 ≤ R) {i : ℕ} (hi : i < τ)
    {w : ℝ} (hw : x i ≤ w) (hw' : w < R * H) : D i ≤ phi x y τ ν w := by
  have hp := hN.H_pos
  have hratio : R * (2 * H) = Cval x y τ ν := div_mul_cancel₀ _ (by positivity)
  have ha : w / H < R := (div_lt_iff₀ hp).mpr hw'
  have ht : 1 - ν.tail (y (i+1) - x i) ≤ 1 - R + w / H := by
    have hh : R - ν.tail (y (i+1) - x i) ≤ w / H := by
      apply (le_div_iff₀ hp).mpr
      linarith only [cost_le (x := x) (y := y) (ν := ν) hi, hratio, hw]
    linarith
  have hq := quantile_bounds ν (by linarith : 1 - R + w / H < 1) ht
  have h1 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hq) hr
  have hd := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hq) hr
  unfold phi
  exact max_le (by linarith) (by linarith)

private theorem step_bound (hN : NormalizedHeights x y τ) (hr : 0 ≤ R) {i : ℕ} (hi : i < τ)
    {b k : ℝ} (hk : 0 ≤ k) (hlen : b - x i ≤ k * D i) : P b ≤ P (x i) + ENNReal.ofReal k := by
  let f := fun w => ENNReal.ofReal (1 / phi x y τ ν w)
  let e := min b (R * H)
  have hd : 0 < D i := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have cover : Set.Ioo 0 e ⊆ Set.Ioo 0 (min (x i) (R * H)) ∪ Set.Ico (x i) e := by
    intro w hw
    by_cases h : w < x i
    · exact Or.inl ⟨hw.1, lt_min h (hw.2.trans_le (min_le_right _ _))⟩
    · exact Or.inr ⟨le_of_not_gt h, hw.2⟩
  have hpiece : (∫⁻ w in Set.Ico (x i) e, f w) ≤ ENNReal.ofReal k := calc
    _ ≤ ∫⁻ _ in Set.Ico (x i) e, ENNReal.ofReal (1 / D i) := by
      apply setLIntegral_mono measurable_const
      intro w hw
      exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hd
        (denom_le hN hr hi hw.1 (hw.2.trans_le (min_le_right _ _))))
    _ = ENNReal.ofReal ((1 / D i) * (e - x i)) := by
      rw [setLIntegral_const, Real.volume_Ico, ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [one_div_mul_eq_div, div_le_iff₀ hd]
      exact (sub_le_sub_right (min_le_left _ _) _).trans hlen
  exact (lintegral_mono_set (f := f) cover).trans ((lintegral_union_le f _ _).trans
    (add_le_add (le_refl _) hpiece))

private theorem level_bound (hN : NormalizedHeights x y τ) (hC : 2 * (τ : ℝ) < Cval x y τ ν) :
    ∀ j < τ, P (x j) ≤ (j : ENNReal) := by
  obtain ⟨hr, _⟩ := ratio_bounds hN hC
  have hr0 : 0 ≤ R := by linarith
  have base : P (x 0) = 0 := by
    simp [Psi, hN.x_zero, min_eq_left (mul_nonneg hr0 hN.H_pos.le)]
  intro j
  induction j using Nat.twoStepInduction with
  | zero => simp [base]
  | one =>
    intro hj
    have h := step_bound hN hr0 (i := 0) (by omega) (b := x 1) (k := 1) (by norm_num) (by
      rw [hN.x_zero, sub_zero, one_mul]
      exact hN.N1.1.trans (le_max_left _ _))
    simpa [base] using h
  | more i ih _ =>
    intro hj
    have hi : i < τ := by omega
    have hd : y (i+1) - x i + 1 ≤ 2 * D i := by
      by_cases h : y (i+1) - x i ≤ 1
      · linarith [le_max_left 1 (1 - R + R * (y (i+1) - x i))]
      · nlinarith [le_max_right 1 (1 - R + R * (y (i+1) - x i)),
          mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (le_of_not_ge h))]
    have h := step_bound hN hr0 hi (b := x (i+2)) (k := 2) (by norm_num) (by linarith [hN.N2 (i+1) (by omega)])
    exact h.trans (by simpa using add_le_add_right (ih hi) (ENNReal.ofReal 2))


end

theorem solution (x y : ℕ → ℝ) (τ : ℕ) (hN : NormalizedHeights x y τ) (ν : FinDistGeOne)
    (hC : 2 * (τ : ℝ) < Cval x y τ ν) :
    Psi x y τ ν (rr x y τ ν * y τ) ≤ (τ : ENNReal) := by
  cases τ with
  | zero => exact (lt_irrefl 0 (hN.y_zero ▸ hN.H_pos)).elim
  | succ i =>
    obtain ⟨hr, hr1⟩ := ratio_bounds hN hC
    have hr0 : 0 ≤ rr x y (i+1) ν := by linarith
    have hx : ∀ j ≤ i, 0 ≤ x j := by
      intro j hj
      induction j with
      | zero => simp [hN.x_zero]
      | succ j ih => exact (ih (by omega)).trans (hN.x_mono j (by omega))
    have hlen : rr x y (i+1) ν * y (i+1) - x i ≤
        max 1 (1 - rr x y (i+1) ν + rr x y (i+1) ν * (y (i+1) - x i)) := by
      apply le_trans _ (le_max_right _ _)
      nlinarith only [hr1, mul_nonneg (sub_nonneg.mpr hr1) (hx i le_rfl)]
    have h := step_bound hN hr0 (Nat.lt_succ_self i) zero_le_one (by simpa only [one_mul] using hlen)
    exact h.trans (by simpa using add_le_add (level_bound hN hC i (Nat.lt_succ_self i)) (le_refl (1 : ENNReal)))
