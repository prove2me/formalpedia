-- Prove2me | solution 2 for Csg.idsRoundHealthy_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:41:19.298579+00:00
-- url     : https://prove2.me/submissions/60fc4721-09b7-4c53-9e61-605b16e82aea

import Definitions.hex_55.hex_95.Def_Csg_IntrusionDetection
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Definitions.hex_c4.hex_fb.Def_Csg_IntrusionDetectionRecurrence
set_option autoImplicit true
open Csg
open MeasureTheory Measure ProbabilityTheory
variable (q : ℕ → PMF AttackAction)
theorem solution : Measurable idsRoundHealthy := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
