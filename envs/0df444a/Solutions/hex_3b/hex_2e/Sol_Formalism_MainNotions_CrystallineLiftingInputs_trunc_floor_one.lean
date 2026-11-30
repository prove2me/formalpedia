-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.trunc_floor_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:01:36.219478+00:00
-- url     : https://prove2.me/submissions/05969bf5-2ba5-4070-b8b4-b8f6fb8dca18

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Theorems.hex_a5.hex_37.Thm_Formalism_KernelCokernelLengths_length_theorems_with_earlier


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.CrystallineLiftingInputs
theorem _root_.solution (A : Type) [CommRing A] (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (X u : A)
    (M η y : ℕ) (hM : 1 ≤ M) :
    (l : A) ^ ⌊((M : ℝ) + η) / ((l : ℝ) - 1) + 1⌋₊ * (u * X * (X + (l : A)) ^ (l - 1)) ^ y ∈
      Ideal.span {(l : A) ^ eY l y, X ^ M * (X + (l : A)) ^ η} := by
  have hl' : (3 : ℝ) ≤ l := by exact_mod_cast hl
  have h0 : 0 ≤ ((M : ℝ) + η) / ((l : ℝ) - 1) := div_nonneg (by positivity) (by linarith)
  rw [Nat.floor_add_one h0]
  exact Formalism.KernelCokernelLengths.length_theorems_with_earlier.2.2.2.2.1 A l hl X u M η y hM
end Formalism.MainNotions.CrystallineLiftingInputs
