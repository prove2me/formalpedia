-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.map_rightMul_quotientMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:43:26.884544+00:00
-- url     : https://prove2.me/submissions/e62bd68e-46c0-448b-a50e-b0d343b2c212

import Mathlib
import Definitions.hex_70.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RightCosetSpaceCompact
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure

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
theorem _root_.solution [μ.IsMulRightInvariant] (g : G) :
    Measure.map (rightMul Γ g) (quotientMeasure Γ μ) = quotientMeasure Γ μ := by
  set F := fundamentalDomain Γ
  have hF' : IsFundamentalDomain Γ ((· * g⁻¹) ⁻¹' F) μ :=
    (isFundamentalDomain_fundamentalDomain Γ μ).preimage_of_equiv
      (measurePreserving_mul_right μ g⁻¹).quasiMeasurePreserving (e := id) Function.bijective_id
      fun γ x ↦ mul_assoc (γ : G) x g⁻¹
  have hmg : Measurable (· * g : G → G) := measurable_mul_const g
  have h1 : (· * g : G → G) ⁻¹' ((· * g⁻¹) ⁻¹' F) = F := by
    ext x
    simp
  have hcomm : rightMul Γ g ∘ mk Γ = mk Γ ∘ (· * g) := rfl
  have key : Measure.map (mk Γ) (μ.restrict ((· * g⁻¹) ⁻¹' F)) = quotientMeasure Γ μ :=
    map_restrict_eq_quotientMeasure μ hF'
  conv_rhs => rw [← key]
  have h2 : Measure.map (· * g) (μ.restrict F) = μ.restrict ((· * g⁻¹) ⁻¹' F) := by
    conv_lhs => rw [← h1]
    rw [← Measure.restrict_map hmg ((measurableSet_fundamentalDomain Γ).preimage
      (measurable_mul_const g⁻¹)), map_mul_right_eq_self]
  rw [show quotientMeasure Γ μ = Measure.map (mk Γ) (μ.restrict F) from rfl,
    Measure.map_map (continuous_rightMul Γ g).measurable (measurable_mk Γ), hcomm,
    ← Measure.map_map (measurable_mk Γ) hmg, h2]
end GroundTheory.Automorphic.RightCosetSpace
