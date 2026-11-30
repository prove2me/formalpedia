-- Prove2me | solution 1 for quantum_minor_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:47:47.72346+00:00
-- url     : https://prove2.me/submissions/b7ee7df9-21ad-466e-8d82-af95265a7ac4

import Definitions.hex_f2.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerProductCast_OfFnProdIntCast
import Definitions.hex_6e.hex_ea.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmRowForm
import Definitions.hex_c0.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmStar
import Theorems.hex_e2.hex_0c.Thm_PI_UnitaryGroupMassFormula_QmStar_qmStar_of
import Theorems.hex_2c.hex_98.Thm_quantum_minor_row_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.QmStar :=
  PI.UnitaryGroupMassFormula.QmStar.qmStar_of quantum_minor_row_form
