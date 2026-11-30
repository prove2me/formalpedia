-- Prove2me | solution 1 for Formalism.BasicNotions.posPl_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:33:29.093698+00:00
-- url     : https://prove2.me/submissions/5cce93b3-b4f7-4265-878b-bab3bd5fab8b

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G
open scoped BigOperators
namespace Formalism.BasicNotions
theorem _root_.solution (D : D7) (p : ℕ) (z : Bool × HH D) : posPl D p z (nP D p) = z := by
  have key : ¬ (IsSg D p ∧ Odd (nP D p)) ∧ nP D p • hP D p = 0 := by
    by_cases hs : IsSg D p
    · have hn : nP D p = 2 * addOrderOf (2 • hP D p) := if_pos hs
      rw [hn]
      refine ⟨fun h => (Nat.not_odd_iff_even.2 (even_two_mul _)) h.2, ?_⟩
      rw [mul_comm, mul_smul]
      exact addOrderOf_nsmul_eq_zero _
    · have hn : nP D p = addOrderOf (hP D p) := if_neg hs
      rw [hn]
      exact ⟨fun h => hs h.1, addOrderOf_nsmul_eq_zero _⟩
  refine Prod.ext ?_ ?_
  · show xor z.1 (decide (IsSg D p ∧ Odd (nP D p))) = z.1
    rw [decide_eq_false key.1, Bool.xor_false]
  · show z.2 + nP D p • hP D p = z.2
    rw [key.2, add_zero]
end Formalism.BasicNotions
