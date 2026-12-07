-- Prove2me | solution 2 for MeasureTheory.Measure.map_snd_prod_of_isProbabilityMeasure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:42:33.502359+00:00
-- url     : https://prove2.me/submissions/039b622e-5ecf-4a78-a145-394faabfcd5e

import Definitions.hex_d5.hex_71.Def_BicausalOT_MultiPeriod
import Definitions.hex_00.hex_5e.Def_BicausalOT_ValueRepresentation
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_85.hex_1e.Def_BicausalOT_FeasNonempty
set_option autoImplicit false
open MeasureTheory Set ENNReal
noncomputable section
theorem solution
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [SFinite ν] :
    (μ.prod ν).map Prod.snd = ν := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
