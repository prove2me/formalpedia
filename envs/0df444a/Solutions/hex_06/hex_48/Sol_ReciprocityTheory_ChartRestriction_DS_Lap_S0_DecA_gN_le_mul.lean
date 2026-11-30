-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA.gN_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:49:29.538349+00:00
-- url     : https://prove2.me/submissions/2add5543-8e50-44e2-a2e8-38cbdb49668d

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
import Theorems.hex_87.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_mul_inv
import Theorems.hex_70.hex_86.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_mul_le__b92f5d7aa8f0
import Theorems.hex_f8.hex_18.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_inv__0ebc42c0cea3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
theorem _root_.solution {k r : ℕ} {y g : Mat k r} (hg : g ∈ UH (Hpk k r)) :
    Formalism.FourierDecayAlt.B.gN y ≤ Formalism.FourierDecayAlt.B.gN (y * g) * Formalism.FourierDecayAlt.B.gN g := by
  have := gN_mul_le' (y * g) g⁻¹
  rwa [Matrix.mul_assoc, mul_inv hg, Matrix.mul_one, gN_inv' hg] at this
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
