-- Prove2me | solution 1 for GlobalTheory.Sieg.Model.admissible_example_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:27:10.469957+00:00
-- url     : https://prove2.me/submissions/52ce5d88-3701-478e-a3c7-d8ffcd4bd3a4

import Mathlib
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Model
namespace GlobalTheory.Sieg.Model
theorem _root_.solution : admitted 5 ![1 / 3, 0] := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨⟨n, hn⟩, -⟩
  simp at hn
  have h : (3 * n : ℤ) = 5 := by
    have : (3 * (n : ℚ)) = 5 := by rw [hn]; norm_num
    exact_mod_cast this
  omega
end GlobalTheory.Sieg.Model
