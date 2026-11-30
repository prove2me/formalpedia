-- Prove2me | solution 1 for GlobalTheory.T.unit_power_in_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:12:42.385805+00:00
-- url     : https://prove2.me/submissions/2c07eeb4-377e-4831-bc4c-e3fbe8f62a8c

import Mathlib
import Definitions.hex_6b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitPowerInOrder
import Mathlib
import Definitions.hex_c7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitPowerInOrderStatement
import Theorems.hex_87.hex_aa.Thm_GlobalTheory_order_unit_pow_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K F : Type) [CommRing K] [IsDomain K] [Module.Finite ℤ K] [Field F] [NumberField F] [Algebra K F] [IsFractionRing K F] (u : (𝓞 F)ˣ), ∃ e : ℕ, 0 < e ∧ ∃ a : Kˣ, algebraMap K F (a : K) = ((u : 𝓞 F) : F) ^ e := by
  first | exact @GlobalTheory.order_unit_pow_mem | exact GlobalTheory.order_unit_pow_mem | (intros; apply GlobalTheory.order_unit_pow_mem <;> assumption)
end _root_.GlobalTheory.T
