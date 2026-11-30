-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.E_E_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:14:40.803311+00:00
-- url     : https://prove2.me/submissions/4e6e6138-fae8-4d8f-9f74-0e9b04a74093

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_10.hex_e7.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_E_p

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hp : Sys p) (hE : MUnits A p E) {i j k l : Fin n} (hjk : j ≠ k) : E i j * E k l = 0 := by
  have h := hE.2.2.1 k l
  conv_lhs => rw [← h]
  rw [← mul_assoc, ← mul_assoc, E_p hp hE, if_neg hjk, zero_mul, zero_mul]
end LateralTheory.DivDb.UnitFactorizationTheorem
