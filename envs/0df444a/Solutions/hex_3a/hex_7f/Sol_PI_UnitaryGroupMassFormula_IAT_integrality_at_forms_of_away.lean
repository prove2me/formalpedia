-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.integrality_at_forms_of_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:37.234235+00:00
-- url     : https://prove2.me/submissions/6e857bcf-3e3b-4954-bb12-b8ad8e6c5b2b

import Definitions.hex_a2.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfAwayUp
import Definitions.hex_95.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DnLatB
import Definitions.hex_bf.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfAway
import Theorems.hex_24.hex_08.Thm_PI_UnitaryGroupMassFormula_IAT_dnLatLoc0_of_away
import Theorems.hex_be.hex_f1.Thm_PI_UnitaryGroupMassFormula_IAT_integrality_at_forms_of_away_up


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution
    (hA : ∀ (D : D7) (u : D.what₂.Word) (T : Forms0 D u), LocalLatticeBases.ChiFin0 T → admS D u → HidaSetting D u → AwayLat0 T)
    (D : D7) (u : D.what₂.Word) : Formalism.MainNotions.RT.IntegralityLevelZeroUnderForms D u :=
  integrality_at_forms_of_away_up hA (fun D u T hC hA' hS => dnLatLoc0_of_away T (hA D u T hC hA' hS)) D u
end PI.UnitaryGroupMassFormula.IAT
