-- Prove2me | solution 1 for PIW.AdelClassFin.stKFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T13:02:07.184137+00:00
-- url     : https://prove2.me/submissions/dc8164e3-fc78-4f83-a371-1672e99b02a1

import Mathlib
import Definitions.hex_8a.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_IsImgTrans
import Definitions.hex_ea.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_KsetMulVecMem
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_dd.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_StHOfOpen
import Definitions.hex_1e.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_Partial
import Theorems.hex_66.hex_23.Thm_PIW_AdelClassFin_lattice_dense
import Theorems.hex_27.hex_cc.Thm_PIW_AdelClassFin_stKFin_of
import Theorems.hex_8c.hex_f7.Thm_PIW_AdelClassFin_stLatFin_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.AdelClassFin
namespace PIW.AdelClassFin
theorem _root_.solution : StKFin := stKFin_of (stLatFin_of lattice_dense)
end PIW.AdelClassFin
