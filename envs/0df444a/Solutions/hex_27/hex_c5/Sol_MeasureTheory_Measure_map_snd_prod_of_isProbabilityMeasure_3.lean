-- Prove2me | solution 3 for MeasureTheory.Measure.map_snd_prod_of_isProbabilityMeasure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:37:27.166724+00:00
-- url     : https://prove2.me/submissions/b5658cda-7353-420e-b7e6-03c18e4281db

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold prod; try unfold map; try unfold Prod.snd; first | rfl | ring | abel | norm_num | simp_all | grind)
