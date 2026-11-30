-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.inner_kernelOperator_toLp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:18:49.316329+00:00
-- url     : https://prove2.me/submissions/248d7aef-316d-4725-95af-2f9ab19b652e

import Mathlib
import Definitions.hex_67.hex_a7.Def_GroundTheory_AutomorphicForms_QuotientRightRegular
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_44.hex_5c.Thm_GroundTheory_Automorphic_L2Kernel_kernelOp_toLp_apply_ae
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
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply


attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk

set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [DiscreteTopology Γ]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
variable [CompactSpace (RightCosetSpace Γ)]
omit [μ.IsMulRightInvariant]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ)
    (φ ψ : C(RightCosetSpace Γ, ℂ)) :
    ⟪ContinuousMap.toLp 2 (quotientMeasure Γ μ) ℂ ψ,
      kernelOperator Γ μ f (ContinuousMap.toLp 2 (quotientMeasure Γ μ) ℂ φ)⟫_ℂ =
      ∫ x, conj (ψ x) * ∫ y, quotientKernel Γ f (x, y) * φ y ∂quotientMeasure Γ μ
        ∂quotientMeasure Γ μ := by
  set ν := quotientMeasure Γ μ with hν
  set Ψ := ContinuousMap.toLp 2 ν ℂ ψ
  set Φ := ContinuousMap.toLp 2 ν ℂ φ
  have hΨ : Ψ =ᵐ[ν] ψ := ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) ψ
  have hΦ : Φ =ᵐ[ν] φ := ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) φ
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hΨ, L2Kernel.kernelOp_toLp_apply_ae (memLp_quotientKernel Γ μ f) Φ] with x h1 h2
  rw [kernelOperator, h1, h2, RCLike.inner_apply']
  congr 1
  exact integral_congr_ae (hΦ.mono fun y hy => by dsimp only; rw [hy])
end GroundTheory.Automorphic.RightCosetSpace
