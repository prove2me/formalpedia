-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.eL_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:00:30.472222+00:00
-- url     : https://prove2.me/submissions/9fe826f2-a500-45c1-a023-fa63dc0b6855

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_9a.hex_74.Thm_Formalism_MainNotions_BridgeCSB_Lc_injective
import Theorems.hex_5b.hex_f4.Thm_Formalism_MainNotions_BridgeCSB_Lc_surj
import Theorems.hex_36.hex_2a.Thm_Formalism_MainNotions_BridgeCSB_RL_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
open MeasureTheory.Measure
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution : Function.Bijective (eL (k := k) (r := r)) := by
  constructor
  · intro x y h
    have := congrArg Subtype.val h
    exact Lc_injective (RL_injective this)
  · rintro ⟨y, hy⟩
    rw [lieE_N] at hy
    obtain ⟨X, hX, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := Lc_surj hX
    exact ⟨x, rfl⟩
end Formalism.MainNotions.BridgeCSB
