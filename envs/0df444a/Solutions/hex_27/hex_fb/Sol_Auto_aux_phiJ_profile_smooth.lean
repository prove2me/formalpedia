-- Prove2me | solution 1 for Auto.aux_phiJ_profile_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:24:27.547828+00:00
-- url     : https://prove2.me/submissions/e768cfc0-4ccd-465d-911f-3cb2e5b4b7a7

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (aux_phiJ_profile phi) := by
  let phiC : SchwartzMap ℝ ℂ :=
    phi.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  have hs : ContDiff ℝ (⊤ : ℕ∞) (FourierTransform.fourier phiC : ℝ → ℂ) :=
    (FourierTransform.fourier phiC).smooth (⊤ : ℕ∞)
  have hphiC : (phiC : ℝ → ℂ) = fun x : ℝ => (phi x : ℂ) := by
    funext x
    simp [phiC, SchwartzMap.postcompCLM_apply]
  rw [SchwartzMap.fourier_coe, hphiC] at hs
  exact hs
end Auto
