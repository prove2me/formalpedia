-- Prove2me | solution 1 for Kyprianou.Ch09.sourceBVNegativeTailsFromStrictExponentLossV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:38:12.735629+00:00
-- url     : https://prove2.me/submissions/c6e8f924-8e94-47dc-afdd-3752d320ebdb

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_7e.hex_d5.Thm_Kyprianou_Ch09_bvSubordinatorLaplaceLossV1
import Theorems.hex_ab.hex_b7.Thm_Kyprianou_Ch09_strictJumpLaplaceLossDoubleV1
import Theorems.hex_c0.hex_4a.Thm_Kyprianou_Ch09_negativeIncrementFromStrictJumpLossV1
import Theorems.hex_6b.hex_53.Thm_Kyprianou_Ch09_positiveFixedNegativeTailV1
import Theorems.hex_82.hex_ee.Thm_Kyprianou_Ch09_levyNegativeTailPropagationV1

open MeasureTheory Set Kyprianou.Ch09
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X S : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ)
    (hX : B1.SourceModel P X F) (hBV : B1.IsBVNegativeLevy P X ψ d S Jm)
    (hMeanLoss : ψ 1 < d) :
    ∀ a < 0, ∃ t : ℝ≥0, 0 < t ∧ 0 < P {ω | X t ω < a} := by
  let J := fun θ : ℝ => ∫ y in Ioi (0 : ℝ), 1 - Real.exp (-θ * y) ∂Jm
  obtain ⟨hS, hLap⟩ := bvSubordinatorLaplaceLossV1 P X ψ d S Jm hBV
  have hJ₁ := hBV.2.2.2.2.2 1 zero_le_one
  have hJ : 0 < J 1 := by
    change ψ 1 = d * 1 - J 1 at hJ₁
    linarith
  have hJS : J 2 < 2 * J 1 := by
    simpa only [J, neg_mul, neg_one_mul, one_mul] using strictJumpLaplaceLossDoubleV1 Jm (by
      simpa only [J, neg_one_mul, one_mul] using hJ)
  obtain ⟨t,_,ht⟩ := negativeIncrementFromStrictJumpLossV1 P S d (J 1) (J 2) hJS hS
    (fun t => by simpa only [one_mul] using hLap 1 zero_le_one t)
    (hLap 2 (by norm_num))
  have htt : ¬ ∀ᵐ w ∂P, 0 ≤ X t w := by
    intro h
    apply ht
    filter_upwards [h,hBV.2.2.2.1] with w hw hrep
    rw [hrep t] at hw
    linarith
  obtain ⟨ε,hε,hT⟩ := positiveFixedNegativeTailV1 P (X t) htt
  intro a ha
  obtain ⟨u,hu⟩ := levyNegativeTailPropagationV1 P X hX.1 t ε hε hT a
  refine ⟨u,lt_of_le_of_ne zero_le ?_,hu⟩
  intro hz
  subst u
  rw [hX.1.start_zero] at hu
  have em : {w : Ω | (0 : ℝ) < a} = ∅ := by
    ext w
    simp [not_lt_of_ge ha.le]
  simpa only [em, measure_empty, lt_self_iff_false] using hu
