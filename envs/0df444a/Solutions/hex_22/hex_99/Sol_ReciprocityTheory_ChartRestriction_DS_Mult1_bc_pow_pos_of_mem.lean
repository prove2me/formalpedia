-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.bc_pow_pos_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:24:31.73796+00:00
-- url     : https://prove2.me/submissions/d86246ab-1adb-4da5-9ea6-b3a30918a6f4

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (hGL : GNLower) {g : Mat k r} (hg : g ∈ GV k r) (A : ℝ) :
    0 < bcPow A (g : Mt k r) := by
  have h1 : 1 ≤ gN (Matrix.of g : Mat k r) := hGL k r g hg
  unfold bcPow
  exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)
end ReciprocityTheory.ChartRestriction.DS.Mult1
