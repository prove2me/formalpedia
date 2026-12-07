-- Prove2me | solution 2 for EisTube.continuous_cz_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:47:05.673806+00:00
-- url     : https://prove2.me/submissions/a880d8a4-fc4c-4966-ae32-1258792eaf5e

import Mathlib
import Definitions.hex_3e.hex_97.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_TubeDomainExtension_Statement
import Definitions.hex_45.hex_04.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_TubeDomainExtension_Lemmas
import Definitions.hex_26.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_TubeDomainExtension_TubeExtendsFarCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory
open EisTube
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {ι : Type} [Fintype ι]
theorem solution (x : ι → ℝ) : Continuous (fun y : ι → ℝ => cz x y) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
