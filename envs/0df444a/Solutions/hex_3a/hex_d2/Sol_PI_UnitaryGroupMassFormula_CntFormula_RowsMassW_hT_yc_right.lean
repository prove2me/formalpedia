-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hT_yc_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:35:23.257782+00:00
-- url     : https://prove2.me/submissions/88a0fc25-f01e-4fed-bf8f-ad16fcf7539c

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_71.hex_ac.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hT_f_xc
import Theorems.hex_4d.hex_5f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_xc_mem_X
import Theorems.hex_cf.hex_7b.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_mem_span
import Theorems.hex_23.hex_de.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hX_yc
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hperpf_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}
variable {f : Fin D.R.rS → (VS D).V}
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (hf : IsDualF F0 f) (p w : (VS D).V) :
    (VS D).hT p (ycL F0 f w) = (VS D).hT (xcL F0 f p) w := by
  have hu : ∀ a, (VS D).hT (f a) (p - xcL F0 f p) = 0 := by
    intro a
    rw [map_sub, hT_f_xc hf, sub_self]
  have h1 : (VS D).hT (p - xcL F0 f p) (ycL F0 f w) = 0 := hperpf_span hu (yc_mem_span w)
  have h2 : (VS D).hT (xcL F0 f p) (ycL F0 f w) = (VS D).hT (xcL F0 f p) w := hX_yc hf (xc_mem_X p) w
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
  rw [h1, h2]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
