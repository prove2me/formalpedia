-- Prove2me | solution 1 for QuantileDisclosure.example_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:44:03.338945+00:00
-- url     : https://prove2.me/submissions/ada406d1-6be7-41ef-9109-23d5eba783a4

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

noncomputable section
open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace QuantileDisclosure

theorem hingeValuation_coe (θ ω : Quality) :
    (hingeValuation θ ω : ℝ) = (θ : ℝ) * (1 - (ω : ℝ)) + (ω : ℝ) := by
  unfold hingeValuation
  rw [Real.coe_toNNReal _ (by nlinarith [θ.2.1, θ.2.2, ω.2.1, ω.2.2])]

theorem hingeValuation_linear : IsLinearValuation hingeValuation := by
  refine ⟨fun θ => ⟨1 - (θ : ℝ), θ, fun ω => by rw [hingeValuation_coe]; ring⟩, ?_, ?_⟩
  · intro θ a b hab
    have : (hingeValuation θ a : ℝ) ≤ hingeValuation θ b := by
      rw [hingeValuation_coe, hingeValuation_coe]
      have : (a : ℝ) ≤ b := hab
      nlinarith [θ.2.2]
    exact_mod_cast this
  · intro ω a b hab
    have : (hingeValuation a ω : ℝ) ≤ hingeValuation b ω := by
      rw [hingeValuation_coe, hingeValuation_coe]
      have : (a : ℝ) ≤ b := hab
      nlinarith [ω.2.2]
    exact_mod_cast this

theorem qZero_ne_qOne : qZero ≠ qOne := by
  intro h; have := congrArg Subtype.val h; simp [qZero, qOne] at this

open Classical in
/-- Measure of any set under a law supported on `{0,1}`. -/
theorem bernoulli_apply {c : Quality} {D : ProbabilityMeasure Quality} (hD : IsBernoulli01 c D)
    (A : Set Quality) :
    (D : Measure Quality) A =
      (if qZero ∈ A then ENNReal.ofReal (1 - c) else 0) + (if qOne ∈ A then ENNReal.ofReal c else 0) := by
  obtain ⟨h1, h0, h01⟩ := hD
  have hcompl : (D : Measure Quality) ({qZero, qOne} : Set Quality)ᶜ = 0 := by
    rw [measure_compl (by measurability) (measure_ne_top _ _), h01, measure_univ, tsub_self]
  have hA : (D : Measure Quality) A = (D : Measure Quality) (A ∩ {qZero, qOne}) := by
    apply le_antisymm
    · calc (D : Measure Quality) A ≤ (D : Measure Quality) (A ∩ {qZero, qOne} ∪ ({qZero, qOne})ᶜ) := by
            apply measure_mono; intro x hx
            by_cases h : x ∈ ({qZero, qOne} : Set Quality)
            · left; exact ⟨hx, h⟩
            · right; exact h
        _ ≤ _ + _ := measure_union_le _ _
        _ = _ := by rw [hcompl, add_zero]
    · exact measure_mono inter_subset_left
  rw [hA]
  have hne := qZero_ne_qOne
  by_cases ha : qZero ∈ A <;> by_cases hb : qOne ∈ A
  · have : A ∩ {qZero, qOne} = {qZero, qOne} := by
      ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl) <;> simp_all
    rw [this, if_pos ha, if_pos hb, Set.insert_eq, measure_union (disjoint_singleton.mpr hne)
      (measurableSet_singleton _), h0, h1]
  · have : A ∩ {qZero, qOne} = {qZero} := by
      ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · rfl
        · exact absurd hx hb
      · rintro rfl; exact ⟨ha, Or.inl rfl⟩
    rw [this, if_pos ha, if_neg hb, h0, add_zero]
  · have : A ∩ {qZero, qOne} = {qOne} := by
      ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · exact absurd hx ha
        · rfl
      · rintro rfl; exact ⟨hb, Or.inr rfl⟩
    rw [this, if_neg ha, if_pos hb, h1, zero_add]
  · have : A ∩ {qZero, qOne} = ∅ := by
      ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      rintro hx (rfl | rfl)
      · exact ha hx
      · exact hb hx
    rw [this, if_neg ha, if_neg hb, measure_empty, add_zero]

theorem example43_ppr (c : Quality) (hc0 : 0 < (c : ℝ)) (hc1 : (c : ℝ) < 1)
    (D : ProbabilityMeasure Quality) (hD : IsBernoulli01 c D) (x : Quality) :
    postedPriceRevenue hingeValuation D x = ENNReal.ofReal (hinge c x) := by
  have hv0 : (hingeValuation qZero x : ℝ) = x := by rw [hingeValuation_coe]; simp [qZero]
  have hv1 : (hingeValuation qOne x : ℝ) = 1 := by rw [hingeValuation_coe]; simp [qOne]
  unfold postedPriceRevenue hinge
  apply le_antisymm
  · apply iSup_le
    intro p
    rw [bernoulli_apply hD]
    simp only [mem_ofPred_eq]
    by_cases h0 : p ≤ hingeValuation qZero x
    · -- everyone buys at most; revenue ≤ p ≤ x
      have hp : (p : ℝ) ≤ x := by rw [← hv0]; exact_mod_cast h0
      have h1 : p ≤ hingeValuation qOne x := by
        have : (p : ℝ) ≤ hingeValuation qOne x := by rw [hv1]; linarith [x.2.2]
        exact_mod_cast this
      rw [if_pos h0, if_pos h1, ← ENNReal.ofReal_add (by linarith) c.2.1, sub_add_cancel,
        ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_trans hp (le_max_right _ _))
    · rw [if_neg h0, zero_add]
      by_cases h1 : p ≤ hingeValuation qOne x
      · have hp : (p : ℝ) ≤ 1 := by rw [← hv1]; exact_mod_cast h1
        rw [if_pos h1, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        calc (p : ℝ) * c ≤ 1 * c := by gcongr
          _ ≤ _ := by rw [one_mul]; exact le_max_left _ _
      · rw [if_neg h1, mul_zero]; exact zero_le
  · rw [ENNReal.ofReal_max]
    apply max_le
    · -- price 1 sells to type 1
      refine le_trans ?_ (le_iSup _ (1 : ℝ≥0))
      rw [bernoulli_apply hD]
      simp only [mem_ofPred_eq]
      have h1 : (1 : ℝ≥0) ≤ hingeValuation qOne x := by
        have : ((1 : ℝ≥0) : ℝ) ≤ hingeValuation qOne x := by rw [hv1]; simp
        exact_mod_cast this
      rw [if_pos h1, ENNReal.coe_one, one_mul]
      exact le_add_self
    · -- price x sells to everyone
      refine le_trans ?_ (le_iSup _ (Real.toNNReal x))
      rw [bernoulli_apply hD]
      simp only [mem_ofPred_eq]
      have h0 : Real.toNNReal x ≤ hingeValuation qZero x := by
        rw [Real.toNNReal_le_iff_le_coe, hv0]
      have h1 : Real.toNNReal x ≤ hingeValuation qOne x := by
        rw [Real.toNNReal_le_iff_le_coe, hv1]; exact x.2.2
      rw [if_pos h0, if_pos h1, ← ENNReal.ofReal_add (by linarith) c.2.1, sub_add_cancel,
        ENNReal.ofReal_one, mul_one]
      rfl

end QuantileDisclosure

open QuantileDisclosure

theorem solution (c : Quality) (hc0 : 0 < (c : ℝ)) (hc1 : (c : ℝ) < 1) :
    IsLinearValuation hingeValuation ∧
      ∀ D : ProbabilityMeasure Quality, IsBernoulli01 c D →
        ∀ x : Quality,
          postedPriceRevenue hingeValuation D x = ENNReal.ofReal (hinge c x) :=
  ⟨hingeValuation_linear, fun D hD x => example43_ppr c hc0 hc1 D hD x⟩
