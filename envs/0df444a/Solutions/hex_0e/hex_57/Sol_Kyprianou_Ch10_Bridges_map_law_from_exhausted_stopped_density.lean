-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.map_law_from_exhausted_stopped_density
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:47:18.651595+00:00
-- url     : https://prove2.me/submissions/95962a78-7067-4dd2-b94a-d161c3149790

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (P Q : Measure Ω) [IsProbabilityMeasure Q]
    (D : Ω → ℝ≥0∞) (hMass : (∫⁻ w, D w ∂P) = 1)
    (G : Ω → V) (hG : Measurable G)
    (S : ℕ → Set Ω) (hSm : ∀ n, MeasurableSet (S n)) (hSo : Monotone S)
    (hZero : ∀ᵐ w ∂P.restrict (⋃ n, S n)ᶜ, D w = 0)
    (hSlice : ∀ (n : ℕ) (B : Set V), MeasurableSet B →
      (∫⁻ w in G ⁻¹' B ∩ S n, D w ∂P) ≤ Q (G ⁻¹' B ∩ S n)) :
    (P.withDensity D).map G = Q.map G := by
  let R := P.withDensity D
  let U := ⋃ n, S n
  have hU : MeasurableSet U := MeasurableSet.iUnion hSm
  have hZ : R Uᶜ = 0 := by
    rw [withDensity_apply D hU.compl, lintegral_congr_ae hZero, lintegral_zero]
  have hR : R univ = 1 := by
    rw [withDensity_apply D MeasurableSet.univ, Measure.restrict_univ]
    exact hMass
  letI : IsProbabilityMeasure R := ⟨hR⟩
  letI : IsProbabilityMeasure (R.map G) := Measure.isProbabilityMeasure_map hG.aemeasurable
  letI : IsProbabilityMeasure (Q.map G) := Measure.isProbabilityMeasure_map hG.aemeasurable
  apply Measure.eq_of_le_of_measure_univ_eq ?_ (by simp)
  refine Measure.le_iff.mpr (fun B hB => ?_)
  rw [Measure.map_apply hG hB, Measure.map_apply hG hB]
  let A := G ⁻¹' B
  have hT : Monotone (fun n => A ∩ S n) := fun n k hnk _ hw => ⟨hw.1, hSo hnk hw.2⟩
  have he : (⋃ n, A ∩ S n) = A ∩ U := by
    ext w
    simp only [U, mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨n, ha, hs⟩ => ⟨ha, n, hs⟩, fun ⟨ha,n,hs⟩ => ⟨n,ha,hs⟩⟩
  have hle : R (A ∩ U) ≤ Q (A ∩ U) := by
    rw [← he, hT.measure_iUnion, hT.measure_iUnion]
    exact iSup_mono fun n => by
      rw [withDensity_apply D ((hG hB).inter (hSm n))]
      exact hSlice n B hB
  calc
    R A ≤ R ((A ∩ U) ∪ Uᶜ) := by
      apply measure_mono
      intro w hw
      by_cases hu : w ∈ U
      · exact Or.inl ⟨hw,hu⟩
      · exact Or.inr hu
    _ ≤ R (A ∩ U) + R Uᶜ := measure_union_le _ _
    _ = R (A ∩ U) := by rw [hZ, add_zero]
    _ ≤ Q (A ∩ U) := hle
    _ ≤ Q A := measure_mono inter_subset_left
