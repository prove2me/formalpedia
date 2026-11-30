-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd.isClosed_setUH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:46:30.238756+00:00
-- url     : https://prove2.me/submissions/2ea14544-d9c2-47dc-abc2-d69cbb5b2890

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_36.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_MeasurableIndicatorNormSq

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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
theorem _root_.solution (k r : ℕ) : IsClosed {y : Mt k r | Matrix.of y ∈ UH (Hpk k r)} := by
  have hc : Continuous (fun y : Mt k r => (Matrix.of y)ᴴ * Hpk k r * Matrix.of y) := by
    have h1 : Continuous (fun y : Mt k r => (Matrix.of y : Mat k r)) := continuous_id
    exact ((h1.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul h1
  exact isClosed_eq hc continuous_const
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
