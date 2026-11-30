-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.integrable_prod_rightMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:10:48.387138+00:00
-- url     : https://prove2.me/submissions/bbcaa4c6-0899-4265-a140-9fd35fb82c72

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_b6.hex_62.Thm_GroundTheory_Automorphic_RightCosetSpace_measurePreserving_rightMul
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply


attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvQ_mk

set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsMulLeftInvariant]
variable [IsFiniteMeasureOnCompacts μ]
variable [μ.IsMulRightInvariant] [IsFiniteMeasure (quotientMeasure Γ μ)]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ)
    (φ : Lp ℂ 2 (quotientMeasure Γ μ)) :
    Integrable (uncurry fun (g : G) (x : RightCosetSpace Γ) => f g * φ (rightMul Γ g x))
      (μ.prod (quotientMeasure Γ μ)) := by
  have hcont : Continuous fun p : G × RightCosetSpace Γ => rightMul Γ p.1 p.2 :=
    (continuous_rightMul_prod Γ).comp (continuous_snd.prodMk continuous_fst)
  have hmeas : StronglyMeasurable
      (uncurry fun (g : G) (x : RightCosetSpace Γ) => f g * φ (rightMul Γ g x)) :=
    (f.continuous.comp continuous_fst).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable φ).comp_measurable hcont.measurable)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hφ1 : ∫⁻ x, ‖φ x‖ₑ ∂quotientMeasure Γ μ < ⊤ := ((Lp.memLp φ).integrable one_le_two).2
  have hf1 : ∫⁻ g, ‖f g‖ₑ ∂μ < ⊤ :=
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).2
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hmeas.aestronglyMeasurable.enorm]
  calc ∫⁻ g, ∫⁻ x, ‖uncurry (fun g x => f g * φ (rightMul Γ g x)) (g, x)‖ₑ ∂quotientMeasure Γ μ ∂μ
      = ∫⁻ g, ‖f g‖ₑ * ∫⁻ x, ‖φ x‖ₑ ∂quotientMeasure Γ μ ∂μ := by
        congr 1
        ext g
        simp only [uncurry_apply_pair, enorm_mul]
        rw [lintegral_const_mul' _ _ enorm_ne_top,
          (measurePreserving_rightMul μ g).lintegral_comp (Lp.stronglyMeasurable φ).measurable.enorm]
    _ = (∫⁻ g, ‖f g‖ₑ ∂μ) * ∫⁻ x, ‖φ x‖ₑ ∂quotientMeasure Γ μ := lintegral_mul_const' _ _ hφ1.ne
    _ < ⊤ := ENNReal.mul_lt_top hf1 hφ1
end GroundTheory.Automorphic.RightCosetSpace
