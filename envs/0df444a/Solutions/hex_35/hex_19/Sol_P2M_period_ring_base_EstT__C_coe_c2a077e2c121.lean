-- Prove2me | solution 1 for P2M_period_ring_base_EstT__C_coe_c2a077e2c121
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:21:29.78984+00:00
-- url     : https://prove2.me/submissions/448748a4-f809-48ca-a444-79cfe906bfba

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_54.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_ThetaAlgebraMap_ThAlgebraMap
import Theorems.hex_e3.hex_9c.Thm_GroundTheory_PAdicHodge_galCp_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.EstT
variable {l : ℕ} [Fact l.Prime]
namespace period_ring_base.EstT
theorem _root_.solution (g : GQ l) (y : PadicAlgCl l) : σC g (y : ℂ_[l]) = ((g y : PadicAlgCl l) : ℂ_[l]) := by
  rw [σC, galCp_coe]
  rfl
end period_ring_base.EstT
