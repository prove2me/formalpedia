-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.size_of_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:18:55.122325+00:00
-- url     : https://prove2.me/submissions/fa1192c8-50a6-444b-acaa-cf178a3502e1

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
namespace Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
theorem _root_.solution (m q l : ℕ) (hm : 4 ≤ m) (hq : 1 ≤ q) (h : l = m * q + 1 ∨ l + 1 = m * q) :
    (3 / 4 : ℝ) * ((m : ℝ) * q) ≤ l ∧ (l : ℝ) ≤ 2 * ((m : ℝ) * q) := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hP : (4 : ℝ) ≤ (m : ℝ) * q := by nlinarith
  rcases h with h | h
  · have hl : (l : ℝ) = (m : ℝ) * q + 1 := by exact_mod_cast h
    constructor <;> linarith
  · have hl : (l : ℝ) + 1 = (m : ℝ) * q := by exact_mod_cast h
    constructor <;> linarith
end Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
