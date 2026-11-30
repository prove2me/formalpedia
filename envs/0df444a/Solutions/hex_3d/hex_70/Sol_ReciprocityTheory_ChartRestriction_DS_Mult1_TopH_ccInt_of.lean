-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.ccInt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:52:40.04154+00:00
-- url     : https://prove2.me/submissions/0be50816-1b90-4b95-8291-61e2cd9e2eef

import Definitions.hex_db.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MinorsOnOfDD
import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_ef.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HalfRatioLeSegmentBaseOfStd
import Theorems.hex_a1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_ae_G
import Theorems.hex_6d.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_nonneg
import Theorems.hex_c3.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_pos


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
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (D : RealPlaceData k r Wp Wp) (hGN : GNIntSharp) {A : ℝ} (hA : AB k r ≤ A) {c : ℝ≥0} (hc : 0 < c) :
    CCIntegrable (rescale D hc) A := by
  intro F c' _ hF
  show (∫⁻ g : Mt k r, ‖F (Matrix.of g)‖ₑ ∂((c : ℝ≥0∞) • D.μG)) < ∞
  rw [lintegral_smul_measure]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
  have hfin := hGN k r D.μG A D.haarG hA
  have hb : ∀ᵐ g ∂D.μG, ‖F (Matrix.of g)‖ₑ ≤
      ENNReal.ofReal (max c' 0) * ENNReal.ofReal (gN (Matrix.of g) ^ (-A)) := by
    filter_upwards [ae_G D] with g hg
    have hp : 0 < gN (Matrix.of g) ^ A := Real.rpow_pos_of_pos (gN_pos hg) A
    have h1 : ‖F (Matrix.of g)‖ ≤ max c' 0 * gN (Matrix.of g) ^ (-A) := by
      rw [Real.rpow_neg (gN_nonneg _), ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
      exact (hF _ hg).trans (le_max_left _ _)
    rw [← ENNReal.ofReal_mul (le_max_right _ _), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h1
  refine lt_of_le_of_lt (lintegral_mono_ae hb) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
