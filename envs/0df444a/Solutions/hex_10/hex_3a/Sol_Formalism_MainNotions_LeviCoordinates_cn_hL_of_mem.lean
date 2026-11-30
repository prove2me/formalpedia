-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_hL_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:24:22.55297+00:00
-- url     : https://prove2.me/submissions/2a46b2e0-0163-4d4f-a908-767b4a6cce63

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (f j : ℕ) {ts s : ℝ} (h0 : ts ≤ s) (h1 : s < 1 / 2) : cn_hL f j ts s = 2 * (f : ℝ) * j / s :=
  Set.indicator_of_mem (show s ∈ Set.Ico ts (1 / 2) from ⟨h0, h1⟩) _
end Formalism.MainNotions.LeviCoordinates
