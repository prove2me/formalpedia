-- Prove2me | Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
-- name    : GroundTheory_AutomorphicForms_TraceFormulaCentralizer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:11:56.146127+00:00
-- url     : https://prove2.me/theorems/90a2d3a7-d984-54f0-9b26-e1ea45940669
-- title:
--   Trace Formula Centralizer
-- statement:
--   Definitions and structural lemmas for Trace Formula Centralizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCentralizer.lean

import Mathlib
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Theorems.hex_a6.hex_e8.Thm_GroundTheory_Automorphic_RightCosetSpace_conjOrbitFun_mk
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
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.conjOrbitFun_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply


set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
namespace GroundTheory.Automorphic
noncomputable section
namespace RightCosetSpace
section Maps
variable {G : Type*} [Group G]
def mapOfLe {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) : RightCosetSpace H₁ → RightCosetSpace H₂ :=
  Quotient.map' id (by
    rintro a b ⟨η, rfl⟩
    exact ⟨⟨η, h η.2⟩, rfl⟩)
@[simp] theorem mapOfLe_mk {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) (x : G) :
    mapOfLe h (mk H₁ x) = mk H₂ x :=
  rfl
def centralizerLattice (Γ : Subgroup G) (γ : G) : Subgroup (Subgroup.centralizer {γ}) :=
  Γ.comap (Subgroup.centralizer {γ}).subtype
end Maps
section Topology
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
theorem isClosed_centralizer (γ : G) : IsClosed (Subgroup.centralizer {γ} : Set G) :=
  Set.isClosed_centralizer {γ}
instance locallyCompactSpace_centralizer [LocallyCompactSpace G] (γ : G) :
    LocallyCompactSpace (Subgroup.centralizer {γ}) :=
  (isClosed_centralizer γ).locallyCompactSpace
instance discreteTopology_centralizerLattice (Γ : Subgroup G) [DiscreteTopology Γ] (γ : G) :
    DiscreteTopology (centralizerLattice Γ γ) :=
  DiscreteTopology.of_continuous_injective
    (f := fun h : centralizerLattice Γ γ => (⟨((h : Subgroup.centralizer {γ}) : G), h.2⟩ : Γ))
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    (fun a b hab => by
      simp only at hab
      exact Subtype.ext (Subtype.ext (by injection hab)))
instance secondCountableTopology_centralizer [SecondCountableTopology G] (γ : G) :
    SecondCountableTopology (Subgroup.centralizer {γ}) :=
  inferInstanceAs (SecondCountableTopology (Subgroup.centralizer {γ} : Set G))
variable [LocallyCompactSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
end Topology
section Weil
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
def IsWeilMeasure (H : Subgroup G) (μ : Measure G) (ν : Measure H)
    (ρ : Measure (RightCosetSpace H)) : Prop :=
  ∀ (φ : G → ℝ≥0∞) (F : RightCosetSpace H → ℝ≥0∞), Measurable φ →
    (∀ x, F (mk H x) = ∫⁻ h, φ ((h : G) * x) ∂ν) → ∫⁻ x, φ x ∂μ = ∫⁻ y, F y ∂ρ
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G)
end Weil
end RightCosetSpace
end
end GroundTheory.Automorphic


