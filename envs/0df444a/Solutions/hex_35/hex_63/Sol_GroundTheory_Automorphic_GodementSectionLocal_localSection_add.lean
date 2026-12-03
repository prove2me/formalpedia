-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSectionLocal.localSection_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:07:48.807765+00:00
-- url     : https://prove2.me/submissions/fcace4a4-c3f6-491b-b57c-b0cda977480c

import Mathlib
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Theorems.hex_1a.hex_0b.Thm_GroundTheory_Automorphic_GodementSectionLocal_integrable_localSectionIntegrand
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped NNReal ValuativeRel
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.LocalField
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementSectionLocal
theorem _root_.solution {χ₁ χ₂ : Fˣ →* ℂˣ} (h₁ : Continuous χ₁) (h₂ : Continuous χ₂) {s : ℂ}
    (hs : -quasiCharExponent (χ₁ * χ₂⁻¹) < 2 * s.re) {Φ Ψ : (Fin 2 → F) → ℂ}
    (hΦ : Φ ∈ schwartzBruhat2 F) (hΨ : Ψ ∈ schwartzBruhat2 F) :
    localSection χ₁ χ₂ s (Φ + Ψ) = localSection χ₁ χ₂ s Φ + localSection χ₁ χ₂ s Ψ := by
  funext g
  have hZ : localZeta (slice (Φ + Ψ) g) (χ₁ * χ₂⁻¹) (2 * s) =
      localZeta (slice Φ g) (χ₁ * χ₂⁻¹) (2 * s) + localZeta (slice Ψ g) (χ₁ * χ₂⁻¹) (2 * s) := by
    simp only [localZeta]
    rw [← integral_add (integrable_localSectionIntegrand h₁ h₂ hs hΦ g)
      (integrable_localSectionIntegrand h₁ h₂ hs hΨ g)]
    congr 1
    funext t
    simp only [slice, Pi.add_apply]
    ring
  simp only [localSection, Pi.add_apply, hZ]
  ring
end GroundTheory.Automorphic.GodementSectionLocal
