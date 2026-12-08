-- Prove2me | solution 3 for Csg.idsRoundHealthy_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:12.405161+00:00
-- url     : https://prove2.me/submissions/ed92d76f-8ee1-4ed2-b284-57fbba969a8c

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold idsRoundHealthy; first | fun_prop | continuity | measurability | simp_all | aesop)
