-- Prove2me | solution 1 for period_ring_base.BaseB.toBot_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:12:56.299638+00:00
-- url     : https://prove2.me/submissions/cf11dbae-6f30-4e44-8cfb-ce57059d1b1b

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_df.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_BaseThetaVanishing_BaseThZero
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext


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
namespace period_ring_base.BaseB
theorem _root_.solution (g h : GQ l) : toBot (g * h) = toBot g * toBot h := AlgEquiv.ext fun _ => rfl
end period_ring_base.BaseB
