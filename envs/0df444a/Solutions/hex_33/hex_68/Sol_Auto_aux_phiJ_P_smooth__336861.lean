-- Prove2me | solution 1 for Auto.aux_phiJ_P_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:28:34.742663+00:00
-- url     : https://prove2.me/submissions/c36e2c02-2ebc-48b6-832b-ace84d7f0c6a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_15.hex_2f.Thm_Auto_aux_phiJ_diagMap_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (aux_phiJ_P Psi) := by
  let PsiC : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ :=
    Psi.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  have hs : ContDiff ℝ (⊤ : ℕ∞)
      (FourierTransform.fourier PsiC : EuclideanSpace ℝ (Fin 2) → ℂ) :=
    (FourierTransform.fourier PsiC).smooth (⊤ : ℕ∞)
  have hPsiC : (PsiC : EuclideanSpace ℝ (Fin 2) → ℂ) =
      fun x : EuclideanSpace ℝ (Fin 2) => (Psi x : ℂ) := by
    funext x
    simp [PsiC, SchwartzMap.postcompCLM_apply]
  rw [SchwartzMap.fourier_coe, hPsiC] at hs
  unfold aux_phiJ_P
  have hcomp : ContDiff ℝ (⊤ : ℕ∞)
      (fun xi : ℝ => FourierTransform.fourier
        (fun x : EuclideanSpace ℝ (Fin 2) => (Psi x : ℂ)) (aux_phiJ_diagMap xi)) :=
    hs.comp aux_phiJ_diagMap.contDiff
  simpa only [aux_phiJ_diagMap_apply] using hcomp
end Auto
