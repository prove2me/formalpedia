-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.norm_integrated_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:23:50.288792+00:00
-- url     : https://prove2.me/submissions/db02e4c9-0d60-4dc7-b50a-75cbe0a67e58

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_a4.hex_79.Thm_GroundTheory_Automorphic_secondCountableTopology_subgroup_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory NormedSpace Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (π : BanachRep G E)
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts μ]
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution (hπ : ∀ g, ‖π g‖ ≤ 1) {f : G → ℂ} (hf : h.IsTestFunction f) (x : E) :
    ‖π.integrated μ f x‖ ≤ (∫ g, ‖f g‖ ∂μ) * ‖x‖ := by
  have := secondCountableTopology_subgroup_units G
  rw [BanachRep.integrated]
  calc ‖∫ g, f g • π g x ∂μ‖ ≤ ∫ g, ‖f g • π g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ g, ‖f g‖ * ‖x‖ ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (((hf.continuous h).norm.mul continuous_const).integrable_of_hasCompactSupport
            hf.2.norm.mul_right) (Eventually.of_forall fun g => ?_)
        show ‖f g • π g x‖ ≤ ‖f g‖ * ‖x‖
        rw [norm_smul]
        gcongr
        calc ‖π g x‖ ≤ ‖π g‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖x‖ := by gcongr; exact hπ _
          _ = ‖x‖ := one_mul _
    _ = (∫ g, ‖f g‖ ∂μ) * ‖x‖ := integral_mul_const _ _
end GroundTheory.Automorphic.IsExpLieAlgebra
