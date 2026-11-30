-- Prove2me | solution 1 for Auto.aux_caseOne_scaledBracketBumpReal_simul_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:46:06.637165+00:00
-- url     : https://prove2.me/submissions/5bed7812-9c01-4778-bdd2-7bcc5e50c93d

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (N c s x : ℝ) (hc : 0 < c) :
    c * scaledBracketBumpReal N (c * s) (c * x) = scaledBracketBumpReal N s x := by
  unfold scaledBracketBumpReal
  have hcne : c ≠ 0 := ne_of_gt hc
  have harg : (c * s)⁻¹ * (c * x) = s⁻¹ * x := by
    field_simp [hcne]
  have hinv : c * (c * s)⁻¹ = s⁻¹ := by
    field_simp [hcne]
  rw [harg]
  calc
    c * ((c * s)⁻¹ * (1 + |s⁻¹ * x|).rpow (-N)) =
        (c * (c * s)⁻¹) * (1 + |s⁻¹ * x|).rpow (-N) := by ring
    _ = s⁻¹ * (1 + |s⁻¹ * x|).rpow (-N) := by rw [hinv]
end Auto
