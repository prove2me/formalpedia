-- Prove2me | solution 1 for PI.ScalarPairDr.W.orth_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:28:11.812057+00:00
-- url     : https://prove2.me/submissions/57bda37c-90ea-4840-8d9d-ef7412390c7b

import Mathlib
import Definitions.hex_cf.hex_c4.Def_Formalism_PeriodIntegrals_ScalarPairDr
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Theorems.hex_74.hex_8b.Thm_PI_ScalarPairDr_W_finrank_orth
import Theorems.hex_3c.hex_ed.Thm_PI_ScalarPairDr_W_le_orth_orth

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
theorem _root_.solution (U : Submodule E S.V) : orth S (orth S U) = U := by
  refine (Submodule.eq_of_le_of_finrank_eq (le_orth_orth S U) ?_).symm
  have h1 := finrank_orth S U
  have h2 := finrank_orth S (orth S U)
  omega
end PI.ScalarPairDr.W
