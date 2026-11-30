-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_scaledBracketBump_scale_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:31:13.681597+00:00
-- url     : https://prove2.me/submissions/d4eb5be0-b844-4ed8-be03-2c1777d20fc3

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_a1.hex_f0.Thm_Auto_aux_compareBracketsNat_base
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution {r s x : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) (hsr : s ≤ 2 * r) :
    scaledBracketBump 2 s x ≤ 2 * scaledBracketBump 2 r x := by
  have hcoord : r * |r⁻¹ * x| ≤ s * |s⁻¹ * x| := by
    have hrne : r ≠ 0 := ne_of_gt hr
    have hsne : s ≠ 0 := ne_of_gt hs
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hr),
      abs_of_pos (inv_pos.mpr hs)]
    field_simp [hrne, hsne]
    exact le_rfl
  have hbracket := aux_compareBracketsNat_base 2 hr hs hrs hcoord
  have hratio : s * r⁻¹ ≤ 2 := by
    calc
      s * r⁻¹ ≤ (2 * r) * r⁻¹ :=
        mul_le_mul_of_nonneg_right hsr (inv_nonneg.mpr hr.le)
      _ = 2 := by field_simp [ne_of_gt hr]
  have hnon : 0 ≤ scaledBracketBump 2 r x :=
    aux_scaledBracketBump_nonneg 2 hr _
  calc
    scaledBracketBump 2 s x = s⁻¹ * bracketBump (s⁻¹ * x) ^ 2 := by
      rfl
    _ = (s * s⁻¹ ^ 2) * bracketBump (s⁻¹ * x) ^ 2 := by
      congr 1
      field_simp [ne_of_gt hs]
    _ =
        s * (s⁻¹ ^ 2 * bracketBump (s⁻¹ * x) ^ 2) := by
      ring
    _ ≤ s * (r⁻¹ ^ 2 * bracketBump (r⁻¹ * x) ^ 2) :=
      mul_le_mul_of_nonneg_left hbracket hs.le
    _ = (s * r⁻¹) * scaledBracketBump 2 r x := by
      change s * (r⁻¹ ^ 2 * (1 + |r⁻¹ * x|)⁻¹ ^ 2) =
        (s * r⁻¹) * (r⁻¹ * (1 + |r⁻¹ * x|)⁻¹ ^ 2)
      ring
    _ ≤ 2 * scaledBracketBump 2 r x :=
      mul_le_mul_of_nonneg_right hratio hnon
end Auto.aux_caseThree
