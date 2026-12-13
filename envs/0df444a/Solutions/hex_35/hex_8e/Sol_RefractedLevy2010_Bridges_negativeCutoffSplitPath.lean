-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativeCutoffSplitPath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:30:01.246718+00:00
-- url     : https://prove2.me/submissions/c8475916-93fe-46fe-83a4-9f30b1aff7ad

import Mathlib
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Theorems.hex_a0.hex_ef.Thm_RefractedLevy2010_Bridges_integrableOnFinitePoissonRegion

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → ℝ × ℝ)
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P) :
    let Raw (B : Set ℝ) (t : ℝ≥0) (ω : Ω) :=
      -(∫⁻ z in Ioc (0:ℝ) (t:ℝ) ×ˢ B,ENNReal.ofReal (-z.2) ∂poissonRandomMeasure K J ω).toReal
    let B₀ := Iic (-1:ℝ)
    let B₁ (n : ℕ) := Ioo (-1:ℝ) 0 ∩ {z : ℝ | ((n:ℝ)+1)⁻¹ ≤ |z|}
    ∀ᵐ ω ∂P,∀ (n : ℕ) (t : ℝ≥0), Raw (Iic (-((n:ℝ)+1)⁻¹)) t ω = Raw B₀ t ω+Raw (B₁ n) t ω := by
  intro Raw B₀ B₁
  let B (n : ℕ) := Iic (-((n:ℝ)+1)⁻¹)
  let N := poissonRandomMeasure K J
  let H (b : Set ℝ) (t : ℝ) := Ioc (0:ℝ) t ×ˢ b
  have hB (n : ℕ) : ν (B n) < ⊤ := by
    have hr : 0 < ((n:ℝ)+1)⁻¹ := by positivity
    exact (measure_mono (show B n ⊆ {x | ((n:ℝ)+1)⁻¹ ≤ |x|} from fun x hx => by
      change x ≤ -((n:ℝ)+1)⁻¹ at hx
      rw [mem_setOf_eq,abs_of_neg (hx.trans_lt (neg_neg_of_pos hr))]
      linarith)).trans_lt (hν.measure_setOf_abs_ge_lt_top hr)
  have hN : ∀ᵐ ω ∂P,∀ n : ℕ,∀ k : ℕ,N ω (H (B n) k)<⊤ :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k =>
      ae_poissonRandomMeasure_apply_lt_top hd (measurableSet_Ioc.prod measurableSet_Iic)
        (volume_prod_Ioc_prod_lt_top (hB n))
  filter_upwards [hN] with ω hw n t
  have hsplit : B₀ ∪ B₁ n = B n := by
    ext y
    have hr : 0 < ((n:ℝ)+1)⁻¹ := by positivity
    have hle : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simp only [B₀,B₁,B,mem_union,mem_inter_iff,mem_Ioc,mem_Ioo,mem_Iic,mem_setOf_eq]
    constructor
    · rintro (h|⟨⟨_,hy⟩,h⟩)
      · linarith
      · rw [abs_of_neg hy] at h
        linarith
    · intro hy
      by_cases h : y ≤ -1
      · exact Or.inl h
      · have hz : y < 0 := hy.trans_lt (neg_neg_of_pos hr)
        right
        exact ⟨⟨lt_of_not_ge h,hz⟩,by rw [abs_of_neg hz]; linarith⟩
  have hD : Disjoint B₀ (B₁ n) := by
    refine disjoint_left.mpr ?_
    intro y h1 h2
    exact h2.1.1.not_ge h1
  have hBm : MeasurableSet (B₁ n) :=
    measurableSet_Ioo.inter (measurableSet_le measurable_const continuous_abs.measurable)
  have hB₀ : B₀ ⊆ B n := by rw [← hsplit]; exact subset_union_left
  have hB₁ : B₁ n ⊆ B n := by rw [← hsplit]; exact subset_union_right
  obtain ⟨k,hk⟩ := exists_nat_ge (t:ℝ)
  have hFin : N ω (H (B n) t)<⊤ :=
    (measure_mono (Set.prod_mono (Ioc_subset_Ioc_right hk) Subset.rfl)).trans_lt (hw n k)
  have hI (b : Set ℝ) (hbm : MeasurableSet b) (hsub : b ⊆ B n) :
      (∫⁻ z in H b t, ENNReal.ofReal (-z.2) ∂N ω) ≠ ⊤ := by
    have hi := RefractedLevy2010.Bridges.integrableOnFinitePoissonRegion K J ω (H b t)
      (measurableSet_Ioc.prod hbm)
      ((measure_mono (Set.prod_mono Subset.rfl hsub)).trans_lt hFin)
      (fun z : ℝ × ℝ => -z.2) measurable_snd.neg
    exact hi.lintegral_lt_top.ne
  have hUnion : H B₀ t ∪ H (B₁ n) t=H (B n) t := by
    simp only [H,← prod_union,hsplit]
  have hI₀ := hI B₀ measurableSet_Iic hB₀
  have hI₁ := hI (B₁ n) hBm hB₁
  change -(∫⁻ z in H (B n) t,ENNReal.ofReal (-z.2) ∂N ω).toReal =
      -(∫⁻ z in H B₀ t,ENNReal.ofReal (-z.2) ∂N ω).toReal -
      (∫⁻ z in H (B₁ n) t,ENNReal.ofReal (-z.2) ∂N ω).toReal
  rw [← hUnion,lintegral_union (measurableSet_Ioc.prod hBm)
    (Disjoint.set_prod_right hD _ _),ENNReal.toReal_add hI₀ hI₁]
  ring
