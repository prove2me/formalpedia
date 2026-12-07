-- Prove2me | solution 2 for period_ring_base.BaseB.toBot_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:14:29.945203+00:00
-- url     : https://prove2.me/submissions/2c3ef95d-88e7-4b35-a51e-75bb6c04cc22

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_df.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_BaseThetaVanishing_BaseThZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open Topology Filter
open period_ring_base.BaseB
variable {l : ℕ} [Fact l.Prime]
theorem solution (g h : GQ l) : toBot (g * h) = toBot g * toBot h := by 
  first | rfl | exact map_mul _ _ _
