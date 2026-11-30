-- Prove2me | solution 1 for Bl.FirstBlockLemmaI.goal1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:29:08.194435+00:00
-- url     : https://prove2.me/submissions/da404e4b-60f7-4334-816b-645e4a195500

import Mathlib
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Bl Bl.FirstBlockLemmaI
namespace Bl.FirstBlockLemmaI
theorem _root_.solution :
  ∀ {R : Type} [inst : CommRing.{0} R] {u z : R},
  IsUnit.{0} u → Membership.mem.{0, 0} (Ideal.jacobson.{0} Bot.bot.{0}) z → IsUnit.{0} (HAdd.hAdd.{0, 0, 0} u z) := by
  intro R _ u z hu hz
  obtain ⟨v, rfl⟩ := hu
  have h := (Ideal.mem_jacobson_bot.mp hz) (↑v⁻¹ : R)
  have e : (v : R) + z = (z * ↑v⁻¹ + 1) * ↑v := by
    rw [add_mul, one_mul, mul_assoc, Units.inv_mul, mul_one, add_comm]
  rw [e]
  exact h.mul v.isUnit
end Bl.FirstBlockLemmaI
