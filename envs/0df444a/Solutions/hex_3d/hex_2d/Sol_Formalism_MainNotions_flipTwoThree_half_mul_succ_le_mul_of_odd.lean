-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.half_mul_succ_le_mul_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:21:42.816738+00:00
-- url     : https://prove2.me/submissions/7160fabd-c23c-42bb-983b-74145d8facdc

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (R : Ranks) : (((R.m * (R.t + 1) / 2 : ℕ) : ℤ) : ℝ) ≤ (R.m : ℝ) * R.t := by
  rcases R with ⟨F, k, m, t, hk, hm, ht⟩
  show (((m * (t + 1) / 2 : ℕ) : ℤ) : ℝ) ≤ (m : ℝ) * t
  have ht1 : 1 ≤ t := ht.pos
  have key : m * (t + 1) / 2 ≤ m * t := Nat.div_le_of_le_mul (by nlinarith [Nat.mul_le_mul_left m ht1])
  exact_mod_cast key
end Formalism.MainNotions.flipTwoThree
