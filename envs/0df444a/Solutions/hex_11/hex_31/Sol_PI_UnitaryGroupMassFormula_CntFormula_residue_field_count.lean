-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.residue_field_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:17:14.67586+00:00
-- url     : https://prove2.me/submissions/74a05e47-123b-4545-8bed-d0962a8cb5ae

import Mathlib
import Definitions.hex_1d.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FrIcFree
import Definitions.hex_21.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResidueFieldCount
import Theorems.hex_00.hex_e3.Thm_PI_UnitaryGroupMassFormula_CntFormula_fr_frob
import Theorems.hex_1b.hex_08.Thm_PI_UnitaryGroupMassFormula_CntFormula_fr_card
import Theorems.hex_e0.hex_49.Thm_PI_UnitaryGroupMassFormula_CntFormula_fr_max


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S
open ValuativeRel
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution : FResField := by
  intro F E _ _ _ _ _ _ L hl hc hE ϖ hϖ
  exact ⟨fr_max L hl hE ϖ hϖ, fr_card L hl hc hE ϖ hϖ, fr_frob L hl hc hE ϖ hϖ⟩
end PI.UnitaryGroupMassFormula.CntFormula
