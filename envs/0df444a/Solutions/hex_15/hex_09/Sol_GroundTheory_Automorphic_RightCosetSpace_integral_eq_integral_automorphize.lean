-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.integral_eq_integral_automorphize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:43:23.058429+00:00
-- url     : https://prove2.me/submissions/74544b66-a85a-4751-9db9-cc55d0aaeb48

import Mathlib
import Definitions.hex_70.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RightCosetSpaceCompact
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Theorems.hex_6c.hex_6d.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_quotientMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
open GroundTheory GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
open GroundTheory.Automorphic.RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
variable {Γ}
variable (Γ)
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [DiscreteTopology Γ]
variable [LocallyCompactSpace G] [T2Space G]
variable (μ : Measure G)
variable {Γ} [μ.IsMulLeftInvariant]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : Integrable f μ) :
    ∫ g, f g ∂μ = ∫ x, MulAction.automorphize f x ∂quotientMeasure Γ μ := by
  have hF := isFundamentalDomain_fundamentalDomain Γ μ
  rw [integral_quotientMeasure]
  calc ∫ g, f g ∂μ = ∑' γ : Γ, ∫ g in fundamentalDomain Γ, f (γ • g) ∂μ :=
        hF.integral_eq_tsum'' f hf
    _ = ∫ g in fundamentalDomain Γ, ∑' γ : Γ, f (γ • g) ∂μ := by
        rw [integral_tsum]
        · exact fun γ ↦ (hf.1.comp_quasiMeasurePreserving
            (measurePreserving_smul γ μ).quasiMeasurePreserving).restrict
        · rw [← hF.lintegral_eq_tsum'' (‖f ·‖ₑ)]
          exact hf.2.ne
    _ = ∫ g in fundamentalDomain Γ, MulAction.automorphize f (mk Γ g) ∂μ := rfl
end GroundTheory.Automorphic.RightCosetSpace
