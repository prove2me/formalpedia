-- Prove2me | solution 1 for Besicovitch.exists_siblingTriangle_split_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:58:41.603143+00:00
-- url     : https://prove2.me/submissions/74023851-f64f-447f-9ce3-47441c2fe274

module
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Theorems.hex_d2.hex_e4.Thm_Besicovitch_le_triangleMaximum
public import Theorems.hex_e1.hex_e4.Thm_Besicovitch_exists_triangleMaximum_eq

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace Besicovitch
theorem _root_.solution
    {L M T : ℝ} {leftReach rightReach : SixPointLabel → ℝ} (hL : L ≤ 2) :
    (∃ x : ℝ, L - 1 ≤ x ∧ x ≤ 1 ∧
      siblingTriangleSplitDiameter L M x leftReach rightReach ≤ T) ↔
      2 * L ≤ T ∧ 2 * M ≤ T ∧
      (∀ label, L - 1 + leftReach label ≤ T) ∧
      (∀ label, L - 1 + rightReach label ≤ T) ∧
      (∀ leftLabel rightLabel,
        L + leftReach leftLabel + rightReach rightLabel ≤ 2 * T) := by
  constructor
  · rintro ⟨x, hx_lower, hx_upper, hdiameter⟩
    simp only [siblingTriangleSplitDiameter, max_le_iff] at hdiameter
    rcases hdiameter with ⟨hsameL, hsameM, hleft, hright⟩
    refine ⟨hsameL, hsameM, ?_, ?_, ?_⟩
    · intro label
      nlinarith [le_triangleMaximum leftReach label]
    · intro label
      nlinarith [le_triangleMaximum rightReach label]
    · intro leftLabel rightLabel
      nlinarith [le_triangleMaximum leftReach leftLabel,
        le_triangleMaximum rightReach rightLabel]
  · rintro ⟨hsameL, hsameM, hleft, hright, hbalanced⟩
    obtain ⟨leftLabel, hleftLabel⟩ := exists_triangleMaximum_eq leftReach
    obtain ⟨rightLabel, hrightLabel⟩ := exists_triangleMaximum_eq rightReach
    have hleftMax : L - 1 + triangleMaximum leftReach ≤ T := by
      rw [hleftLabel]
      exact hleft leftLabel
    have hrightMax : L - 1 + triangleMaximum rightReach ≤ T := by
      rw [hrightLabel]
      exact hright rightLabel
    have hbalancedMax :
        L + triangleMaximum leftReach + triangleMaximum rightReach ≤ 2 * T := by
      rw [hleftLabel, hrightLabel]
      exact hbalanced leftLabel rightLabel
    let x := max (L - 1) (L + triangleMaximum rightReach - T)
    have hx_lower : L - 1 ≤ x := le_max_left _ _
    have hx_upper : x ≤ 1 := by
      simp only [x, max_le_iff]
      exact ⟨by linarith, by linarith⟩
    have hcrossLeft : x + triangleMaximum leftReach ≤ T := by
      simp only [x, max_add, max_le_iff]
      exact ⟨by linarith, by linarith⟩
    have hcrossRight : L - x + triangleMaximum rightReach ≤ T := by
      nlinarith [le_max_right (L - 1) (L + triangleMaximum rightReach - T)]
    refine ⟨x, hx_lower, hx_upper, ?_⟩
    simp only [siblingTriangleSplitDiameter, max_le_iff]
    exact ⟨hsameL, hsameM, hcrossLeft, hcrossRight⟩
end Besicovitch
