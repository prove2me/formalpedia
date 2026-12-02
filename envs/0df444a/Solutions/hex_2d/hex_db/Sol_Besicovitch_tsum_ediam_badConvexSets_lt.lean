-- Prove2me | solution 1 for Besicovitch.tsum_ediam_badConvexSets_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:15.470341+00:00
-- url     : https://prove2.me/submissions/6e6f2c86-e79f-4444-90fb-9563e2d17359

module
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Definitions.hex_f6.hex_e9.Def_Besicovitch_Rectifiability_BadConvexPacking
public import Theorems.hex_aa.hex_ed.Thm_Besicovitch_mul_tsum_ediam_badConvexSets_le
public import Theorems.hex_f8.hex_6d.Thm_Besicovitch_mem_badConvexSets
attribute [local simp] Besicovitch.mem_badConvexSets



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]
namespace Besicovitch
theorem _root_.solution
    {mu : Measure E}
    {F : Set E}
    (hF : MeasurableSet F) {alpha enlargement : ℝ} (halpha : 0 < alpha)
    (henlargement : 0 < enlargement) {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha) (hcountable : chosen.Countable)
    (hdisjoint : chosen.PairwiseDisjoint id)
    (houtside : mu Fᶜ < ENNReal.ofReal (alpha / enlargement) * mu F) :
    ∑' V : chosen, Metric.ediam (V : Set E) <
      ENNReal.ofReal (1 / enlargement) * mu F := by
  have hpacking := mul_tsum_ediam_badConvexSets_le hF hchosen hcountable hdisjoint
  have hcombined := hpacking.trans_lt houtside
  have hfactor : ENNReal.ofReal (alpha / enlargement) =
      ENNReal.ofReal alpha * ENNReal.ofReal (1 / enlargement) := by
    rw [ENNReal.ofReal_div_of_pos henlargement, ENNReal.ofReal_div_of_pos henlargement]
    simp [div_eq_mul_inv]
  have hcombined' : ENNReal.ofReal alpha *
      (∑' V : chosen, Metric.ediam (V : Set E)) <
      ENNReal.ofReal alpha * (ENNReal.ofReal (1 / enlargement) * mu F) := by
    rw [hfactor, mul_assoc] at hcombined
    exact hcombined
  exact lt_of_mul_lt_mul_left hcombined' (by positivity)
end Besicovitch
