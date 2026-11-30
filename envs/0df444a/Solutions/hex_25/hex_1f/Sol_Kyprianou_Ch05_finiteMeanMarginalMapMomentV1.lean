-- Prove2me | solution 1 for Kyprianou.Ch05.finiteMeanMarginalMapMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T08:24:44.490133+00:00
-- url     : https://prove2.me/submissions/11fe36bc-717a-4a87-9a48-27ddeeba62eb


import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
/-- Equal marginal laws transfer integrability and nonnegative moment -/
theorem solution
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) (Q : Measure Lambda)
    (Y : Omega → Real) (X : Lambda → Real)
    (hY : AEMeasurable Y P) (hX : AEMeasurable X Q)
    (hLaw : P.map Y = Q.map X) (hInt : Integrable Y P) :
    Integrable X Q ∧
      (∫⁻ w, ENNReal.ofReal (Y w) ∂P) = ∫⁻ w, ENNReal.ofReal (X w) ∂Q := by
  have hp : Integrable (fun z : Real => z) (P.map Y) :=
    (integrable_map_measure (g := fun z : Real => z)
      measurable_id.aestronglyMeasurable hY).2 hInt
  rw [hLaw] at hp
  refine ⟨(integrable_map_measure (g := fun z : Real => z)
    measurable_id.aestronglyMeasurable hX).1 hp, ?_⟩
  rw [← lintegral_map' ENNReal.measurable_ofReal.aemeasurable hY,
    ← lintegral_map' ENNReal.measurable_ofReal.aemeasurable hX, hLaw]
