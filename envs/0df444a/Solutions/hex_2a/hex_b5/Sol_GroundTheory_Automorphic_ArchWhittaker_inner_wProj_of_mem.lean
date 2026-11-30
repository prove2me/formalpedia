-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.inner_wProj_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:30:49.0989+00:00
-- url     : https://prove2.me/submissions/14eaf403-f7f7-4721-8c68-fd65bd7e0472

import Mathlib
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Theorems.hex_07.hex_1b.Thm_GroundTheory_Automorphic_ArchWhittaker_inner_map_kMat_of_mem
import Theorems.hex_bf.hex_fb.Thm_GroundTheory_Automorphic_ArchWhittaker_chi_mul_chi_neg
import Theorems.hex_4d.hex_c0.Thm_GroundTheory_Automorphic_ArchWhittaker_inner_wProj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ComplexConjugate ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {j : ℤ} {y : H} (hy : y ∈ weightSpace σ j) (u : H) :
    ⟪y, wProj σ j u⟫_ℂ = ⟪y, u⟫_ℂ := by
  rw [inner_wProj]
  have : (fun θ : ℝ => chi j (-θ) * ⟪y, σ (kMat θ) u⟫_ℂ) = fun _ => ⟪y, u⟫_ℂ := by
    funext θ
    rw [inner_map_kMat_of_mem σ hy, ← mul_assoc, mul_comm (chi j (-θ)), chi_mul_chi_neg, one_mul]
  rw [this, intervalIntegral.integral_const, sub_zero, Complex.real_smul, ← mul_assoc]
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  rw [inv_mul_cancel₀ hπ, one_mul]
end GroundTheory.Automorphic.ArchWhittaker
