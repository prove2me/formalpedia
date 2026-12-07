-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.mirror_charFun
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T04:41:07.475509+00:00
-- url     : https://prove2.me/submissions/5111ab1f-a73a-4c76-8016-6c76ad29f475

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
import Theorems.hex_8e.hex_62.Thm_Kyprianou_Ch10_Levy_levyTripleExponent_mirror

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (T : Kyprianou.Ch10.Mechanism.Parameters)
    (hν : ProbabilityTheory.IsLevyMeasure (T.jumps.map ((↑) : ℝ≥0 → ℝ)))
    (hνm : ProbabilityTheory.IsLevyMeasure
      ((T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, AEMeasurable (X t) P)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent
            ⟨T.drift, T.gaussianVariance ^ 2, T.jumps.map ((↑) : ℝ≥0 → ℝ), hν⟩ ξ))
    (t : ℝ≥0) (ξ : ℝ) :
    charFun (P.map (fun ω => -(X t ω))) ξ =
      Complex.exp ((((t : ℝ) : ℂ)) *
        Kyprianou.Ch01.levyTripleExponent
          ⟨-T.drift, T.gaussianVariance ^ 2,
            (T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg, hνm⟩ ξ) := by
  have hneg : charFun (P.map (fun ω => -(X t ω))) ξ = charFun (P.map (X t)) (-ξ) := by
    have hfun : (fun ω => -(X t ω)) = (fun ω => (-1 : ℝ) • (X t ω)) := by
      funext ω
      simp only [neg_one_smul]
    rw [hfun, MeasureTheory.charFun_map_smul_comp (hX t) (-1) ξ]
    simp only [neg_one_smul]
  rw [hneg, hChar t (-ξ),
    Kyprianou.Ch10.Levy.levyTripleExponent_mirror
      ⟨T.drift, T.gaussianVariance ^ 2, T.jumps.map ((↑) : ℝ≥0 → ℝ), hν⟩ ξ hνm]
