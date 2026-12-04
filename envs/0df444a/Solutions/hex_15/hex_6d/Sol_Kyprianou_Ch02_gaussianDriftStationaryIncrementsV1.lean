-- Prove2me | solution 1 for Kyprianou.Ch02.gaussianDriftStationaryIncrementsV1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:35:00.915162+00:00
-- url     : https://prove2.me/submissions/cc831105-ebca-44f8-b348-65a29f970806

import Theorems.hex_e0.hex_26.Thm_Kyprianou_Ch01_mathlibIndepIncrements_toLeanLevy
import Theorems.hex_f0.hex_b8.Thm_LevyStochCalc_Brownian_BrownianMotion_hasIndepIncrements_readable
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Theorems.hex_7d.hex_92.Thm_Kyprianou_Ch02_sourceFaithfulGaussianDriftStationaryIncrementsV1

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false


namespace Kyprianou.Ch02
theorem _root_.solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ) (σ : ℝ≥0)
    (B : LevyStochCalc.Brownian.BrownianMotion P)
    (hB0 : ∀ ω : Ω, B.W 0 ω = 0)
 :
    ProbabilityTheory.HasStationaryIncrements
      (fun (t : ℝ≥0) (ω : Ω) =>
        (σ : ℝ) * B.W (t : ℝ) ω - a * (t : ℝ)) P
    := by
  first
  | exact (Kyprianou.Ch02.sourceFaithfulGaussianDriftStationaryIncrementsV1 P a σ B (fun ω => (hB0 ω)))
  | (intros; exact (Kyprianou.Ch02.sourceFaithfulGaussianDriftStationaryIncrementsV1 P a σ B (fun ω => (hB0 ω))))
  | (apply Kyprianou.Ch02.sourceFaithfulGaussianDriftStationaryIncrementsV1 <;> first | assumption | infer_instance)
end Kyprianou.Ch02
