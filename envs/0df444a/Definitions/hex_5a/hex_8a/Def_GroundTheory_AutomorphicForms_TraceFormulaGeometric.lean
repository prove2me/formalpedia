-- Prove2me | Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
-- name    : GroundTheory_AutomorphicForms_TraceFormulaGeometric
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:48:32.846173+00:00
-- url     : https://prove2.me/theorems/5a8ad096-8928-570e-8e69-0467add51fb9
-- title:
--   Trace Formula Geometric
-- statement:
--   Definitions and structural lemmas for Trace Formula Geometric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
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


set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
namespace GroundTheory.Automorphic
noncomputable section
namespace RightCosetSpace
section Algebra
variable {G : Type*} [Group G]
def centralizerIn (Γ : Subgroup G) (γ : G) : Subgroup G :=
  Γ ⊓ Subgroup.centralizer {γ}
theorem centralizerIn_le_centralizer (Γ : Subgroup G) (γ : G) :
    centralizerIn Γ γ ≤ Subgroup.centralizer {γ} :=
  inf_le_right
theorem centralizerIn_le (Γ : Subgroup G) (γ : G) : centralizerIn Γ γ ≤ Γ :=
  inf_le_left
theorem mem_centralizer_singleton_iff {γ δ : G} :
    δ ∈ Subgroup.centralizer {γ} ↔ δ⁻¹ * γ * δ = γ := by
  rw [Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    rw [mul_assoc, h, inv_mul_cancel_left]
  · intro h
    calc γ * δ = δ * (δ⁻¹ * γ * δ) := by group
      _ = δ * γ := by rw [h]
def conjOrbitFun {E : Type*} (H : Subgroup G) {γ : G} (hH : H ≤ Subgroup.centralizer {γ})
    (f : G → E) : RightCosetSpace H → E :=
  Quotient.lift (fun x => f (x⁻¹ * γ * x)) (by
    rintro a b ⟨η, rfl⟩
    have h : (η : G)⁻¹ * γ * η = γ := mem_centralizer_singleton_iff.1 (hH η.2)
    change f (((η : G) * b)⁻¹ * γ * ((η : G) * b)) = f (b⁻¹ * γ * b)
    congr 1
    calc ((η : G) * b)⁻¹ * γ * ((η : G) * b) = b⁻¹ * ((η : G)⁻¹ * γ * η) * b := by group
      _ = b⁻¹ * γ * b := by rw [h])
end Algebra
section Geometric
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
instance discreteTopology_centralizerIn (γ : G) : DiscreteTopology (centralizerIn Γ γ) :=
  DiscreteTopology.of_continuous_injective
    (f := Subgroup.inclusion (centralizerIn_le Γ γ))
    (continuous_subtype_val.subtype_mk _) (Subgroup.inclusion_injective _)
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable [CompactSpace (RightCosetSpace Γ)]
def conjClassRep {α : Type*} [Monoid α] (c : ConjClasses α) : α :=
  (ConjClasses.exists_rep c).choose
end Geometric
end RightCosetSpace
end
end GroundTheory.Automorphic


