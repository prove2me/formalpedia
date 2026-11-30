-- Prove2me | Definitions.hex_7a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersion
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:11:20.606483+00:00
-- url     : https://prove2.me/theorems/7a7c5c20-105d-4501-8a75-2f57879fabfa
-- title:
--   Cm Model Coefficient Inclusions Etale Open Immersion
-- statement:
--   Definitions and structural lemmas for Cm Model Coefficient Inclusions Etale Open Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CmModelCoefficientInclusionsEtaleOpenImmersion.lean

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
namespace GlobalTheory.BaseRing
theorem zeta_eq_pow {A A' : ℕ} (hA' : 0 < A') (h : A ∣ A') : ∃ k : ℕ, zeta A = zeta A' ^ k := by
  obtain ⟨k, rfl⟩ := h
  have hA : (A : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hA').ne'
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hA').ne'
  refine ⟨k, ?_⟩
  unfold zeta
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)
theorem w_mem (S A : ℕ) : (1 + H.rt0) / 2 ∈ RZ H S A := Subring.subset_closure (by simp)
theorem inv_mem (S A : ℕ) : (S : ℂ)⁻¹ ∈ RZ H S A := Subring.subset_closure (by simp)
theorem zeta_mem (S A : ℕ) : zeta A ∈ RZ H S A := Subring.subset_closure (by simp)
theorem RZ_le {S S' A A' : ℕ} (hS' : 0 < S') (hA' : 0 < A') (hS : S ∣ S') (hA : A ∣ A') :
    RZ H S A ≤ RZ H S' A' := by
  refine Subring.closure_le.mpr ?_
  rintro g (rfl | rfl | rfl)
  · exact w_mem H _ _
  · obtain ⟨k, hk⟩ := hS
    have h1 : (S : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right (hk ▸ hS')).ne'
    have h2 : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left (hk ▸ hS')).ne'
    have : (S : ℂ)⁻¹ = k * (S' : ℂ)⁻¹ := by rw [hk]; push_cast; field_simp
    rw [this]
    exact Subring.mul_mem _ (natCast_mem _ _) (inv_mem H _ _)
  · obtain ⟨k, hk⟩ := zeta_eq_pow hA' hA
    rw [hk]
    exact Subring.pow_mem _ (zeta_mem H _ _) _
end GlobalTheory.BaseRing
end


