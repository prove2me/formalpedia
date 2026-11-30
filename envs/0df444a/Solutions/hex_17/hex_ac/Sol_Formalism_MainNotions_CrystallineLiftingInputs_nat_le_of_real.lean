-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.nat_le_of_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:47:17.247197+00:00
-- url     : https://prove2.me/submissions/c1b28678-b10d-4fc9-b975-9565dbdd815d

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
namespace Formalism.MainNotions.CrystallineLiftingInputs
theorem _root_.solution {e t c : ℕ} {x : ℝ} (ht : (t : ℝ) ≤ e * max 0 x) (hx : x ≤ c) :
    t ≤ e * c := by
  have h1 : max 0 x ≤ (c : ℝ) := max_le (Nat.cast_nonneg c) hx
  have h2 : (t : ℝ) ≤ (e : ℝ) * c := ht.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg e))
  exact_mod_cast h2
end Formalism.MainNotions.CrystallineLiftingInputs
