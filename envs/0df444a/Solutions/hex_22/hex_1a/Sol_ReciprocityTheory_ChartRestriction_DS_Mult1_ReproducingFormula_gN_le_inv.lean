-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.gN_le_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:55:45.054356+00:00
-- url     : https://prove2.me/submissions/db090040-68c7-425c-972f-83988acc7972

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Theorems.hex_1f.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_gN_inv_le
import Theorems.hex_79.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_inv_mem_G
import Theorems.hex_b8.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_inv_inv_G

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
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
theorem _root_.solution {k r : ℕ} (hCG : IsClosedSubgroup (GV k r)) {g : Mat k r} (hg : g ∈ GV k r) :
    gN g ≤ KH k r * gN g⁻¹ := by
  have := gN_inv_le (inv_mem_G hCG hg)
  rwa [inv_inv_G hCG hg] at this
end ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
