-- Prove2me | solution 1 for GroundTheory.Automorphic.ContragredientTranspose.rank_whittaker_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:14:26.865947+00:00
-- url     : https://prove2.me/submissions/ff426282-04c4-4d37-8f76-8f09a9c36071

import Mathlib
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_eb.hex_09.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_Character
import Definitions.hex_61.hex_2c.Def_GroundTheory_AutomorphicForms_WhittakerLocal
import Definitions.hex_65.hex_32.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_MapThetaTInvariant
import Definitions.hex_94.hex_3b.Def_GroundTheory_AutomorphicForms_ContragredientTranspose
import Theorems.hex_18.hex_02.Thm_GroundTheory_Automorphic_ContragredientTranspose_nonempty_equiv_contragredient
import Theorems.hex_80.hex_93.Thm_GroundTheory_Automorphic_ContragredientTranspose_longestWeyl_mul_self
import Theorems.hex_97.hex_ed.Thm_GroundTheory_Automorphic_ContragredientTranspose_thetaT_eq_longestWeyl
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_1b.hex_c3.Thm_GroundTheory_Automorphic_ContragredientTranspose_transposeHomeo_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_7e.hex_4d.Thm_GroundTheory_Automorphic_Whittaker_psiN_theta
import Theorems.hex_51.hex_3b.Thm_GroundTheory_Automorphic_Whittaker_rank_whittaker_le_one_of_contragredient
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.ContragredientTranspose.transposeHomeo_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose
open MeasureTheory Measure GroundTheory.Automorphic.Whittaker
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.ContragredientTranspose
theorem _root_.solution (ψ₀ : AddChar F ℂ) (hψ : Continuous ψ₀) (hψ₁ : ψ₀ ≠ 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) F) V) (hπ : IsAdmissible π) [π.IsIrreducible] :
    Module.rank ℂ (equivariantFunctionals π
      (fun u : Iwasawa.unipotent F n => psiN ψ₀ (u : GL (Fin n) F))) ≤ 1 := by
  by_cases h0 : equivariantFunctionals π
      (fun u : Iwasawa.unipotent F n => psiN ψ₀ (u : GL (Fin n) F)) = ⊥
  · rw [h0, rank_bot]
    exact zero_le_one
  refine rank_whittaker_le_one_of_contragredient ψ₀ hψ hψ₁ π hπ ?_
  obtain ⟨ℓ, hℓ, hℓ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨E⟩ := nonempty_equiv_contragredient π hπ
  set w₀ : GL (Fin n) F := longestWeyl
  let ℓ' : Module.Dual ℂ (smoothVectors (Representation.dual π)) :=
    ℓ ∘ₗ π w₀ ∘ₗ E.toLinearEquiv.toLinearMap
  have hℓ' : ∀ x, ℓ' x = ℓ (π w₀ (E.toLinearEquiv x)) := fun _ => rfl
  have hmem : ℓ' ∈ equivariantFunctionals (contragredient π)
      (fun u : Iwasawa.unipotent F n => (psiN ψ₀ (u : GL (Fin n) F))⁻¹) := by
    intro u x
    rw [hℓ', hℓ', Representation.Equiv.toLinearEquiv_apply, E.toIntertwiningMap.isIntertwining,
      ← Representation.Equiv.toLinearEquiv_apply]
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
    rw [← Module.End.mul_apply, ← map_mul, thetaT_eq_longestWeyl]
    have e : w₀ * (longestWeyl * theta (u : GL (Fin n) F) * longestWeyl) =
        theta (u : GL (Fin n) F) * w₀ := by
      simp only [w₀, ← mul_assoc, longestWeyl_mul_self, one_mul]
    rw [e, map_mul, Module.End.mul_apply]
    have := hℓ ⟨theta (u : GL (Fin n) F), theta_mem_unipotent u.2⟩ (π w₀ (E.toLinearEquiv x))
    simp only at this
    rw [this, psiN_theta ψ₀ u.2]
  intro hbot
  rw [hbot] at hmem
  have h0' : ℓ' = 0 := (Submodule.mem_bot ℂ).1 hmem
  apply hℓ0
  refine LinearMap.ext fun v => ?_
  have := congrArg (fun φ : Module.Dual ℂ (smoothVectors (Representation.dual π)) =>
    φ (E.toLinearEquiv.symm (π w₀ v))) h0'
  simp only [hℓ', LinearEquiv.apply_symm_apply, LinearMap.zero_apply] at this
  rw [← Module.End.mul_apply, ← map_mul, longestWeyl_mul_self, map_one, Module.End.one_apply]
    at this
  rw [this, LinearMap.zero_apply]
end GroundTheory.Automorphic.ContragredientTranspose
