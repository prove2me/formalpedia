-- Prove2me | solution 1 for GroundTheory.FunctionField.Divisor.finrank_L_le_deg_add_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:27.503135+00:00
-- url     : https://prove2.me/submissions/f91dc89e-ec7e-4d09-8ea2-dc938031c9df

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Theorems.hex_b9.hex_82.Thm_GroundTheory_FunctionField_Divisor_finrank_L_le_deg_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
variable {k K}
variable [IsFunctionField k K]
open GroundTheory.FunctionField.Divisor
namespace GroundTheory.FunctionField.Divisor
theorem _root_.solution (hk : algebraicClosure k K = ⊥) {D : Divisor k K}
    (hD : 0 ≤ D) : (finrank k (L D) : ℤ) ≤ deg D + 1 := by
  have := finrank_L_le_deg_add hD
  rw [hk, IntermediateField.finrank_bot] at this
  exact_mod_cast this
end GroundTheory.FunctionField.Divisor
