-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.UnitFactor_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:52:38.552899+00:00
-- url     : https://prove2.me/submissions/67473ae5-ec79-42fa-bc20-aa89fe180d36

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_a2.hex_1c.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_sum_p
import Theorems.hex_5f.hex_b2.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_main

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
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution : LateralTheory.DivDb.UnitFactorization := by
  intro C _ N n A p E hp hE v hv hu
  have h := main hp hE hv hu Finset.univ (fun _ _ _ => by simp)
  have hz : zT p Finset.univ = 1 := sum_p hp
  rw [hz, sub_self, zero_add, one_mul] at h
  obtain ⟨u, hu', d, hd, h'⟩ := h
  exact ⟨u, hu', d, hd, h'⟩
end LateralTheory.DivDb.UnitFactorizationTheorem
