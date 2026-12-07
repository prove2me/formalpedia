-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.mirror_mgf_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T05:15:38.349344+00:00
-- url     : https://prove2.me/submissions/2c13baf7-bdbb-47d4-ae70-d904b9c39886

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib
import Theorems.hex_5d.hex_38.Thm_Kyprianou_Ch08_StageB_positiveMGFOfSpectrallyNegativeTripletLawV1
import Theorems.hex_2b.hex_96.Thm_Kyprianou_Ch10_Levy_mirror_charFun_sqrt

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

-- F2' (mirror_mgf_sqrt): the attempted re-prove file from block-f2-reprove,
-- with the ONLY change being the hChar triple field T.gaussianVariance ^ 2
-- -> T.gaussianVariance (matching F1' mirror_charFun_sqrt, 2b965349, and
-- B1' corrected_apply_sqrt, 6a9c4c5f). The hneg step and the donor step
-- (hSigma matches on the field-v triple) are unchanged. The hCharMu line
-- that was blocked on published F2 (a5461fdf) is now well-typed.
theorem solution
    (T : Kyprianou.Ch10.Mechanism.Parameters)
    (hν : ProbabilityTheory.IsLevyMeasure (T.jumps.map ((↑) : ℝ≥0 → ℝ)))
    (hνm : ProbabilityTheory.IsLevyMeasure
      ((T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg))
    (hνIio : (T.jumps.map ((↑) : ℝ≥0 → ℝ)) (Set.Iio 0) = 0)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, AEMeasurable (X t) P)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent
            ⟨T.drift, T.gaussianVariance, T.jumps.map ((↑) : ℝ≥0 → ℝ), hν⟩ ξ))
    (σ : ℝ) (hσ : σ ^ 2 = (T.gaussianVariance : ℝ))
    (t : ℝ≥0) (θ : ℝ) (hθ : 0 ≤ θ) :
    Integrable (fun x : ℝ => Real.exp (θ * x))
        (P.map (fun ω => -(X t ω))) ∧
    (∫ x : ℝ, Real.exp (θ * x) ∂(P.map (fun ω => -(X t ω)))) =
      Real.exp ((t : ℝ) *
        Kyprianou.Ch08.tripletLaplace T.drift σ
          ((T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg) θ) := by
  have hneg : ((T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg) (Set.Ici 0) = 0 := by
    rw [Measure.map_apply measurable_neg measurableSet_Ici]
    have hpre : Neg.neg ⁻¹' (Set.Ici (0 : ℝ)) = Set.Iic 0 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic, neg_nonneg]
    rw [hpre]
    have hIic : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
      ext x
      simp only [Set.mem_Iic, Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff,
        le_iff_lt_or_eq]
    rw [hIic, measure_union_null hνIio hν.1]
  have hprob : IsProbabilityMeasure (P.map (fun ω => -(X t ω))) := by
    apply Measure.isProbabilityMeasure_map
    exact (hX t).neg
  -- F2': hChar now has triple field T.gaussianVariance, matching
  -- mirror_charFun_sqrt's required type.
  have hCharμ : ∀ ξ : ℝ, charFun
      (((⟨P.map (fun ω => -(X t ω)), hprob⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent
            ⟨-T.drift, T.gaussianVariance,
              (T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg, hνm⟩ ξ) :=
    fun ξ => Kyprianou.Ch10.Levy.mirror_charFun_sqrt T hν hνm P X hX hChar t ξ
  have hdonor := Kyprianou.Ch08.StageB.positiveMGFOfSpectrallyNegativeTripletLawV1
    ⟨-T.drift, T.gaussianVariance,
      (T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg, hνm⟩
    hneg σ hσ t ⟨P.map (fun ω => -(X t ω)), hprob⟩ hCharμ θ hθ
  simpa only [ProbabilityMeasure.coe_mk, neg_neg] using hdonor
