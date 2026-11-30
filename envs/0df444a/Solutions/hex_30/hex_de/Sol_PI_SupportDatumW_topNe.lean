-- Prove2me | solution 1 for PI.SupportDatumW.topNe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:46:00.640707+00:00
-- url     : https://prove2.me/submissions/91e4c04a-aac6-4d9c-b7df-8c3a54d6fa65

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_36.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Blocks
import Theorems.hex_0b.hex_41.Thm_PI_SupportDatumW_blkDet_ne_zero
import Theorems.hex_2f.hex_68.Thm_PI_SupportDatumW_dmin_top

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (w : Point D.host.E (D.R.rS + 1)) : Dmin w (D.R.rS + 1) ≠ 0 := by
  rw [dmin_top]
  exact blkDet_ne_zero _ (fun b hb => (w.2.1 b hb).1)
end PI.SupportDatumW
