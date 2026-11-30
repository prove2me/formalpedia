-- Prove2me | solution 1 for PI.ScalarPairDr.W.hT_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:47:13.888082+00:00
-- url     : https://prove2.me/submissions/7bedb6bf-18d8-46e7-b5f3-0adf3c658c34

import Mathlib
import Definitions.hex_cf.hex_c4.Def_Formalism_PeriodIntegrals_ScalarPairDr
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Theorems.hex_9a.hex_6b.Thm_PI_PairCorankPos_W_hT_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.ScalarPairDr PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (S : HSpace E)
namespace PI.ScalarPairDr.W
theorem _root_.solution (x y : S.V) : S.hT y x = star (S.hT x y) := PI.PairCorankPos.W.hT_swap S x y
end PI.ScalarPairDr.W
