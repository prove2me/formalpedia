-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.kappa_exponent_le_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:00:34.464343+00:00
-- url     : https://prove2.me/submissions/aaab5b86-e702-46e4-866c-ce6fbd69ebbc

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (l E L : ℕ) {JS JS' : Finset ℤ} (hsub : JS ⊆ JS') (hE : E ≤ L) :
    Formalism.ExponentWindows.E.kapExp l E JS ≤ vPP1 l L JS' := by
  unfold Formalism.ExponentWindows.E.kapExp vPP1
  have h1 : ∑ i ∈ JS.erase 0, (1 + E + padicValInt l i) ≤
      ∑ i ∈ JS'.erase 0, (1 + E + padicValInt l i) :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset_erase 0 hsub)
  have h2 : ∑ i ∈ JS'.erase 0, (1 + E + padicValInt l i) ≤
      ∑ i ∈ JS'.erase 0, (L + 1 + padicValInt l i) :=
    Finset.sum_le_sum fun i _ => by omega
  omega
end Formalism.MainNotions.WachCoordinates
