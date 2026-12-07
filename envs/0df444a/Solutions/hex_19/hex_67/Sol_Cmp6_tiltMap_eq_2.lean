-- Prove2me | solution 2 for Cmp6.tiltMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:36:25.837031+00:00
-- url     : https://prove2.me/submissions/ec13a767-8f4f-427f-921b-9843ad0fc971

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]
theorem solution : Reformulated.AutPerF.Tilt.map l (e l).toRingHom = Formalism.Per6.tiltMap l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
