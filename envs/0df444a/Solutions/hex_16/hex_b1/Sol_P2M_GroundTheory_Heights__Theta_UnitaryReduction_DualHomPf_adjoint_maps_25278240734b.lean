-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_adjoint_maps_25278240734b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:19:05.450281+00:00
-- url     : https://prove2.me/submissions/6fb59ab5-f935-4c46-9ab3-135441e22de8

import Mathlib
import Definitions.hex_ff.hex_54.Def_GroundTheory_HeightsAndTheta_Theta_UnitaryReduction_UnipotentRadicalPlaces
import Definitions.hex_e7.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_LinearFormEqZeroOfIntegers
import Theorems.hex_d7.hex_ed.Thm_GroundTheory_Automorphic_HermitianForm_mem_orthogonal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.UnitaryReduction
open GroundTheory.Heights₂.Theta.UnitaryReduction.DualHomPf
open NumberField Module FunctionalEquationAlt FunctionalEquationAlt.MetSpace NumberField.InfinitePlace
open scoped InnerProductSpace nonZeroDivisors ComplexConjugate
variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
namespace GroundTheory.Heights₂.Theta.UnitaryReduction.DualHomPf
theorem _root_.solution (X : H₁ →ₗ[ℂ] H₂) (K₁ : Submodule ℂ H₁) (K₂ : Submodule ℂ H₂)
    (h1 : ∀ y ∈ K₁ᗮ, X y = 0) (h2 : ∀ y, X y ∈ K₂) :
    (∀ y ∈ K₂ᗮ, LinearMap.adjoint X y = 0) ∧ ∀ y, LinearMap.adjoint X y ∈ K₁ := by
  constructor
  · intro y hy
    refine ext_inner_left ℂ fun u => ?_
    rw [LinearMap.adjoint_inner_right, inner_zero_right]
    exact Submodule.inner_right_of_mem_orthogonal (h2 u) hy
  · intro y
    rw [← Submodule.orthogonal_orthogonal K₁, Submodule.mem_orthogonal]
    intro u hu
    rw [LinearMap.adjoint_inner_right, h1 u hu, inner_zero_left]
end GroundTheory.Heights₂.Theta.UnitaryReduction.DualHomPf
