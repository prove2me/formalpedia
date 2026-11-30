-- Prove2me | solution 1 for term_id_iff_in_s
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:18.19835+00:00
-- url     : https://prove2.me/submissions/8cd48fa8-c909-4f21-b59d-354fd0d24c4f

import Mathlib
import Definitions.hex_55.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TermIdIffInSOf
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_22.hex_dd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IdCellInS
import Theorems.hex_ea.hex_d7.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_termIdIffInS_of
import Theorems.hex_32.hex_9c.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_traceOne_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word) : Formalism.L2.SG.FourParts.TermIdIffInS D u u' :=
  PI.UnitaryGroupMassFormula.IdCellInSW.termIdIffInS_of D (PI.UnitaryGroupMassFormula.IdCellInSW.traceOne_holds D) u u'
