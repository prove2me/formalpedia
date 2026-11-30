-- Prove2me | solution 1 for level_product_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T16:07:44.740331+00:00
-- url     : https://prove2.me/submissions/51eae11a-28b2-438b-bbdd-614d67dfeed1

import Mathlib
import Definitions.hex_1f.hex_d8.Def_Formalism_PeriodIntegrals_LevelProdIdx
import Definitions.hex_9a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelProductIndex_ZeroMemLatSet
import Definitions.hex_f0.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelProductIndex_PrVTmulEqTmulApply
import Definitions.hex_cf.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelProductIndex_PrVMemTensInt
import Definitions.hex_d9.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelProductIndex_SingleApply
import Definitions.hex_27.hex_03.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelProdIdx
import Theorems.hex_95.hex_0a.Thm_PI_LPI_levelProdIdx_of
import Theorems.hex_35.hex_fa.Thm_PI_LPI_plDown
import Theorems.hex_f4.hex_8e.Thm_PI_LPI_plGen
import Theorems.hex_b3.hex_37.Thm_PI_LPI_plInj
import Theorems.hex_17.hex_17.Thm_PI_LPI_plLocal_of
import Theorems.hex_5b.hex_e3.Thm_PI_LPI_plUp_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.LevelProdIdx :=
  PI.LPI.levelProdIdx_of PI.LPI.plDown (PI.LPI.plUp_of PI.LPI.plGen PI.LPI.plInj)
    (PI.LPI.plLocal_of PI.LPI.plGen PI.LPI.plDown)
