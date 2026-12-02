-- Prove2me | solution 1 for Besicovitch.exists_weightedPairScore_chord_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:57:04.113099+00:00
-- url     : https://prove2.me/submissions/5ae6b498-164f-40e7-ac84-6baa94ed9b5f

module
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Mathlib.Topology.Order.IntermediateValue
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Theorems.hex_a2.hex_bb.Thm_Besicovitch_exists_norm_sub_smul_eq
public import Theorems.hex_e5.hex_25.Thm_Besicovitch_weightedPairScore_le_smul_second_left
public import Theorems.hex_9f.hex_e6.Thm_Besicovitch_weightedPairScore_le_smul_second_right

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution (e : E) {c lambda mu : ℝ}
    {p₁ p₂ w₁ w₂ : E} (hc : 1 < c)
    (hp₁ : ‖p₁‖ ≤ 1) (hw₁ : ‖w₁‖ ≤ 1)
    (hp : c ≤ ‖p₁ - p₂‖) (hw : c ≤ ‖w₁ - w₂‖)
    (hmu : 0 ≤ mu) (hpenalty : 2 + mu ≤ weightedSecondPenalty c lambda mu) :
    ∃ p₂' w₂' : E,
      ‖p₁ - p₂'‖ = c ∧ ‖w₁ - w₂'‖ = c ∧
      ‖p₂'‖ ≤ ‖p₂‖ ∧ ‖w₂'‖ ≤ ‖w₂‖ ∧
      weightedPairScore e c lambda mu p₁ p₂ w₁ w₂ ≤
        weightedPairScore e c lambda mu p₁ p₂' w₁ w₂' := by
  obtain ⟨a, ⟨ha_zero, ha_one⟩, ha⟩ :=
    exists_norm_sub_smul_eq (p := p₁) (q := p₂) (c := c) (hp₁.trans_lt hc) hp
  obtain ⟨b, ⟨hb_zero, hb_one⟩, hb⟩ :=
    exists_norm_sub_smul_eq (p := w₁) (q := w₂) (c := c) (hw₁.trans_lt hc) hw
  refine ⟨a • p₂, b • w₂, ha, hb, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha_zero]
    exact mul_le_of_le_one_left (norm_nonneg _) ha_one
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb_zero]
    exact mul_le_of_le_one_left (norm_nonneg _) hb_one
  · exact (weightedPairScore_le_smul_second_left e c lambda mu p₁ p₂ w₁ w₂
      ha_zero ha_one hmu hpenalty).trans
      (weightedPairScore_le_smul_second_right e c lambda mu p₁ (a • p₂) w₁ w₂
        hb_zero hb_one hmu hpenalty)
end Besicovitch
