-- Prove2me | solution 2 for Kyprianou.Ch02.compensatedFiniteRegionMartingaleUnderCompletedFiltrationV1_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T14:20:06.166705+00:00
-- url     : https://prove2.me/submissions/5a04e994-0f4f-4365-a499-03e2dc21a7bc

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : Kyprianou.Ch02.compensatedFiniteRegionMartingaleUnderCompletedFiltrationV1
-- Original proof   : submission 39ce1458-8f12-47de-9acf-bbd00bc1af74 by WillR (2026-11-23T13:05:47.326278+00:00)
-- Same statement, same mathematics.  The only change: the historical
-- decomposition rows that carried the false-as-typed children are not
-- reproduced, and every replaced child is referred to by its clean name.
-- Attribution: the proof above is the work of WillR.
--

import Mathlib
import Theorems.hex_e1.hex_52.Thm_Kyprianou_Ch02_prmFiniteCompensatedStronglyAdaptedIntegrableV1_clean
import Theorems.hex_42.hex_ac.Thm_Kyprianou_Ch02_prmFiniteCompensatedConditionalExpectationV1_clean
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hfinite : ν B < ⊤)
    (hfirst : Integrable (fun x : ℝ => x) (ν.restrict B))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N ℱ) :
    MeasureTheory.Martingale
      (fun (t : ℝ≥0) ω =>
      (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ B),
        z.2 ∂(N.N ω)) -
      (t : ℝ) * (∫ x in B, x ∂ν)) ℱ P := by
  have hAI := Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedIntegrableV1_clean
    P ν N B hB hfinite hfirst ℱ hℱ
  refine ⟨hAI.1, ?_⟩
  intro s t hst
  exact Kyprianou.Ch02.prmFiniteCompensatedConditionalExpectationV1_clean
    P ν N B hB hfinite hfirst ℱ hℱ s t hst
