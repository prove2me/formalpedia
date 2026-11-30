-- Prove2me | solution 1 for PI.SupportDatumW.dmin_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:36:21.084533+00:00
-- url     : https://prove2.me/submissions/e1b0b080-140b-418c-888a-d5f9813068d3

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_36.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Blocks
import Theorems.hex_70.hex_ea.Thm_PI_SupportDatumW_ptEntry_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.SupportDatumW
theorem _root_.solution (D : Formalism.BasicNotions.D7) {n : ℕ} (w : Point D.host.E n) : Dmin w n = blkDet w.1 := by
  have hw := w.2
  unfold Dmin ptMat
  rw [dif_pos le_rfl, ← ptEntry_det w.1 n hw.2]
  congr 1
end PI.SupportDatumW
