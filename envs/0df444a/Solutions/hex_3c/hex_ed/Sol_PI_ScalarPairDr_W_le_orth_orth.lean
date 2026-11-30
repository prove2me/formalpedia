-- Prove2me | solution 1 for PI.ScalarPairDr.W.le_orth_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:20:28.419543+00:00
-- url     : https://prove2.me/submissions/aa389a3e-e1c2-482c-b31f-1ee073061377

import Mathlib
import Definitions.hex_cf.hex_c4.Def_Formalism_PeriodIntegrals_ScalarPairDr
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Theorems.hex_35.hex_e5.Thm_PI_ScalarPairDr_W_hT_swap
import Theorems.hex_be.hex_06.Thm_PI_ScalarPairDr_W_mem_orth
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
theorem _root_.solution (U : Submodule E S.V) : U ≤ orth S (orth S U) := by
  intro x hx
  rw [mem_orth]
  intro v hv
  rw [hT_swap S x v, (mem_orth S).1 hv x hx, star_zero]
end PI.ScalarPairDr.W
