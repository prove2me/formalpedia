-- Prove2me | solution 1 for Auto.scaleKernel_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:10.310936+00:00
-- url     : https://prove2.me/submissions/f46a39aa-d091-4c2f-bb00-1dc2c92a5708

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_7b.hex_50.Thm_Auto_aux_tBump_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ) (s t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ r⁻¹ * phi (r⁻¹ * s))
      (-t⁻¹ ^ 2 * aux_tBump phi (t⁻¹ * s)) t := by
  have hinv : HasDerivAt (fun r : ℝ ↦ r⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht
  have harg : HasDerivAt (fun r : ℝ ↦ r⁻¹ * s) ((-(t ^ 2)⁻¹) * s) t := hinv.mul_const s
  have hphi : HasDerivAt (fun r : ℝ ↦ phi (r⁻¹ * s))
      (deriv (fun z : ℝ ↦ phi z) (t⁻¹ * s) * ((-(t ^ 2)⁻¹) * s)) t :=
    (phi.hasDerivAt (t⁻¹ * s)).comp t harg
  have h := hinv.mul hphi
  have h' : HasDerivAt (fun r : ℝ ↦ r⁻¹ * phi (r⁻¹ * s))
      ((-(t ^ 2)⁻¹) * phi (t⁻¹ * s) +
        t⁻¹ * (deriv (fun z : ℝ ↦ phi z) (t⁻¹ * s) * ((-(t ^ 2)⁻¹) * s))) t := by
    change HasDerivAt (fun r : ℝ ↦ r⁻¹ * phi (r⁻¹ * s)) _ t at h
    exact h
  convert h' using 1
  rw [aux_tBump_eq]
  field_simp
  ring
end Auto
