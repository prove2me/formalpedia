-- Prove2me | solution 2 for PI.SqPairLocal.RU.cj_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:02.661612+00:00
-- url     : https://prove2.me/submissions/fdc92cb2-4b7a-4188-8061-fe42dfa92523

import Mathlib
import Definitions.hex_b2.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_MemFixSub
import Definitions.hex_b2.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_ExistsConjugationFixedUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.SqPairLocal PI.SqPairLocal.RU
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem solution (x : 𝓞 E) : ((cj E x : 𝓞 E) : E) = star (x : E) := by 
  rfl
