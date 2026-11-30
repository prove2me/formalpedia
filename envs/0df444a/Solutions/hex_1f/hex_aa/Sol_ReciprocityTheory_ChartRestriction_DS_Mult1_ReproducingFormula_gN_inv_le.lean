-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.gN_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:39:43.133385+00:00
-- url     : https://prove2.me/submissions/bcb9136a-80fd-47c6-a134-5e19bbd4e249

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Theorems.hex_8d.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_gN_mul_le
import Theorems.hex_26.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_gN_conjTranspose
import Theorems.hex_a6.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_gN_nonneg
import Theorems.hex_a7.hex_5f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_GV_inv_eq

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
theorem _root_.solution {k r : ℕ} {g : Mat k r} (hg : g ∈ GV k r) : gN g⁻¹ ≤ KH k r * gN g := by
  rw [GV_inv_eq hg]
  have h0 := gN_nonneg (Hpk k r)
  calc gN (Hpk k r * gᴴ * Hpk k r) ≤ gN (Hpk k r * gᴴ) * gN (Hpk k r) := gN_mul_le _ _
    _ ≤ gN (Hpk k r) * gN gᴴ * gN (Hpk k r) := by gcongr; exact gN_mul_le _ _
    _ = KH k r * gN g := by rw [gN_conjTranspose, KH]; ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
