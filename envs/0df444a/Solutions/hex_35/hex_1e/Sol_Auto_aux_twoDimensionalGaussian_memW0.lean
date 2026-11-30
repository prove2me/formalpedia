-- Prove2me | solution 1 for Auto.aux_twoDimensionalGaussian_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:46:37.406842+00:00
-- url     : https://prove2.me/submissions/00682873-fd1b-45b9-9b15-3831d86f0650

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_e7.hex_ab.Thm_Auto_aux_WContinuousLinearEquiv_apply
public import Theorems.hex_97.hex_52.Thm_Auto_MemW0_aux_comp_continuousLinearEquiv_between_of_integrable_radius
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod
public import Theorems.hex_a7.hex_8c.Thm_Auto_aux_gaussianRescale_memW0
public import Theorems.hex_f9.hex_33.Thm_P2M_Auto_aux_integrable_wienerEnvelope_of_integrable__1e1fced5a7d3


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (q : Fin 2 → ℝ) (u : Fin 2)
    (hq : ∀ r, 0 < q r) :
    MemW0 (twoDimensionalGaussian q u) := by
  let g : RealPlane → ℝ := fun v =>
    gaussianRescale (q 0) v.1 * gaussianRescale (q 1) v.2
  have hg : MemW0 g := by
    exact (aux_gaussianRescale_memW0 (hq 0)).aux_mul_prod
      (aux_gaussianRescale_memW0 (hq 1))
  have hcomp : MemW0 (g ∘ aux_WContinuousLinearEquiv u) := by
    apply hg.aux_comp_continuousLinearEquiv_between_of_integrable_radius
      (aux_WContinuousLinearEquiv u)
    exact aux_integrable_wienerEnvelope_of_integrable' hg.1 zero_lt_one
      (norm_nonneg _) hg.2
  have hfun : twoDimensionalGaussian q u = g ∘ aux_WContinuousLinearEquiv u := by
    funext v
    simp only [g, Function.comp_apply, aux_WContinuousLinearEquiv_apply,
      twoDimensionalGaussian]
  rw [hfun]
  exact hcomp
end Auto
