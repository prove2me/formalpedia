-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.E_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:09:28.798455+00:00
-- url     : https://prove2.me/submissions/cc4566c7-c6e5-4f4f-b8f0-285de0d2b5f3

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_8e.hex_fc.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_pp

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
theorem _root_.solution (hp : Sys p) (hE : MUnits A p E) (i j k : Fin n) :
    E i j * p k = if j = k then E i j else 0 := by
  have h := hE.2.2.1 i j
  conv_lhs => rw [← h]
  rw [mul_assoc, pp hp]
  split_ifs with h'
  · subst h'; exact h
  · simp
end LateralTheory.DivDb.UnitFactorizationTheorem
