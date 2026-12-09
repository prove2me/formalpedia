-- Prove2me | solution 1 for Noba2021.Bridges.minimalVariationMutuallySingular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:41:03.00267+00:00
-- url     : https://prove2.me/submissions/26b2f005-ccd9-49cb-9c97-12a6c256aadd

import Theorems.hex_e6.hex_da.Thm_Noba2021_Bridges_commonStieltjesCorrection
import Theorems.hex_65.hex_27.Thm_Noba2021_Bridges_variationBoundFromMonotonePair
import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (A B : StieltjesFunction ℝ) (c : ℝ)
    (hY : ∀ t, Y t = A t - B t)
    (hc : A.measure (Iic c) = 0)
    (hmin : ∀ t ≥ c, eVariationOn Y (Icc c t) =
        ENNReal.ofReal (A t - A c + (B t - B c))) :
    A.measure ⟂ₘ B.measure := by
  let μ : Measure ℝ := A.measure ⊓ B.measure
  have hl : μ ≤ A.measure := inf_le_left
  have hr : μ ≤ B.measure := inf_le_right
  have hμc : μ (Iic c) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.le_iff.mp hl _ measurableSet_Iic).trans_eq hc)
  have hz (t : ℝ) (ht : c ≤ t) : μ (Ioc c t) = 0 := by
    let m (u : ℝ) := (μ (Ioc c u)).toReal
    have hA := Noba2021.Bridges.commonStieltjesCorrection A μ hl c t
    have hB := Noba2021.Bridges.commonStieltjesCorrection B μ hr c t
    have h := Noba2021.Bridges.variationBoundFromMonotonePair Y
      (fun u => A u - m u) (fun u => B u - m u) c t hA hB
      (fun u _ => by rw [hY]; ring)
    rw [hmin t ht] at h
    have hp : (A t - m t) - (A c - m c) + ((B t - m t) - (B c - m c)) ≥ 0 := by
      exact add_nonneg (sub_nonneg.mpr (hA ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht))
        (sub_nonneg.mpr (hB ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht))
    have hh := (ENNReal.ofReal_le_ofReal_iff hp).mp h
    have hm : m c = 0 := by simp [m]
    have hn : m t = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
    have hft : μ (Ioc c t) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (Measure.le_iff.mp hl _ measurableSet_Ioc)
      rw [A.measure_Ioc]
      exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hft, show (μ (Ioc c t)).toReal = 0 from hn, ENNReal.ofReal_zero]
  have hcover : Iic c ∪ (⋃ n : ℕ, Ioc c (max c (n:ℝ))) = univ := by
    ext x
    simp only [mem_union,mem_iUnion,mem_Iic,mem_Ioc,mem_univ,iff_true]
    rcases le_or_gt x c with h | h
    · exact Or.inl h
    · obtain ⟨n,hn⟩ := exists_nat_ge x
      exact Or.inr ⟨n,h,hn.trans (le_max_right _ _)⟩
  have hμ : μ = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [← hcover]
    exact measure_union_null hμc (measure_iUnion_null_iff.mpr fun n => hz _ (le_max_left _ _))
  apply Measure.mutuallySingular_iff_disjoint.mpr
  rw [disjoint_iff_inf_le]
  exact hμ.le
