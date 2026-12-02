-- Prove2me | solution 1 for Besicovitch.exists_fourChildren_split_iff_routing_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:57:23.539163+00:00
-- url     : https://prove2.me/submissions/ca62a438-10c7-451a-ac89-cdb16b4cff03

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren
public import Theorems.hex_60.hex_40.Thm_Besicovitch_exists_fourChildren_split_of_routing_bounds

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace Besicovitch
theorem _root_.solution
    {L M T B11 B12 B21 B22 : ℝ} (hL : L ≤ 2) (hM : M ≤ 2) :
    (∃ x y : ℝ, L - 1 ≤ x ∧ x ≤ 1 ∧ M - 1 ≤ y ∧ y ≤ 1 ∧
      fourChildrenSplitDiameter L M x y B11 B12 B21 B22 ≤ T) ↔
      2 * L ≤ T ∧ 2 * M ≤ T ∧
      L + M + B11 - 2 ≤ T ∧ L + M + B12 - 2 ≤ T ∧
      L + M + B21 - 2 ≤ T ∧ L + M + B22 - 2 ≤ T ∧
      L + M + L - 2 + B11 + B12 ≤ 2 * T ∧
      L + M + L - 2 + B21 + B22 ≤ 2 * T ∧
      L + M + M - 2 + B11 + B21 ≤ 2 * T ∧
      L + M + M - 2 + B12 + B22 ≤ 2 * T ∧
      L + M + B11 + B22 ≤ 2 * T ∧ L + M + B12 + B21 ≤ 2 * T := by
  constructor
  · rintro ⟨x, y, hx_lower, hx_upper, hy_lower, hy_upper, hdiameter⟩
    simp only [fourChildrenSplitDiameter, fourChildrenCrossMaximum, max_le_iff]
      at hdiameter
    rcases hdiameter with ⟨hsameL, hsameM, hd11, hd12, hd21, hd22⟩
    exact ⟨hsameL, hsameM, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hsameL, hsameM, h11, h12, h21, h22, hrow1, hrow2, hcolumn1,
      hcolumn2, hmatching1, hmatching2⟩
    obtain ⟨x, y, hx_lower, hx_upper, hy_lower, hy_upper, hd11, hd12, hd21, hd22⟩ :=
      exists_fourChildren_split_of_routing_bounds hL hM h11 h12 h21 h22 hrow1 hrow2
        hcolumn1 hcolumn2 hmatching1 hmatching2
    refine ⟨x, y, hx_lower, hx_upper, hy_lower, hy_upper, ?_⟩
    simp only [fourChildrenSplitDiameter, fourChildrenCrossMaximum, max_le_iff]
    exact ⟨hsameL, hsameM, hd11, hd12, hd21, hd22⟩
end Besicovitch
