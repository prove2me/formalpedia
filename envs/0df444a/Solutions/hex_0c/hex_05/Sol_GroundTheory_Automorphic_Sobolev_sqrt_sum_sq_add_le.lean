-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sqrt_sum_sq_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:18:39.945811+00:00
-- url     : https://prove2.me/submissions/2ddaff97-50ea-4988-b9f3-5da8a33d3417

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Theorems.hex_7d.hex_d5.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_eq_norm
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (x y : ι → ℝ) :
    Real.sqrt (∑ i, (x i + y i) ^ 2) ≤ Real.sqrt (∑ i, x i ^ 2) + Real.sqrt (∑ i, y i ^ 2) := by
  rw [sqrt_sum_sq_eq_norm, sqrt_sum_sq_eq_norm, sqrt_sum_sq_eq_norm]
  have : (WithLp.toLp 2 (fun i ↦ x i + y i) : EuclideanSpace ℝ ι) =
      WithLp.toLp 2 x + WithLp.toLp 2 y := by
    ext i; simp
  rw [this]
  exact norm_add_le _ _
end GroundTheory.Automorphic.Sobolev
