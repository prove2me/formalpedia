-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.zT_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:46.507491+00:00
-- url     : https://prove2.me/submissions/49fccf95-ed02-47dc-898d-48180300bad2

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_e7.hex_5d.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_p
import Theorems.hex_b1.hex_15.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_p_E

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
theorem _root_.solution (hp : Sys p) (hE : MUnits A p E) (T : Finset (Fin n)) (i j : Fin n) :
    zT p T * E i j = if i ∈ T then E i j else 0 := by
  have h : p i * E i j = E i j := by rw [p_E hp hE, if_pos rfl]
  conv_lhs => rw [← h]
  rw [← mul_assoc, zT_p hp]
  split_ifs <;> simp [h]
end LateralTheory.DivDb.UnitFactorizationTheorem
