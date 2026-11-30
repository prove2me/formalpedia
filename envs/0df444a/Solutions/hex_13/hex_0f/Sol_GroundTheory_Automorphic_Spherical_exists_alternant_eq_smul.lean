-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.exists_alternant_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:49:37.425238+00:00
-- url     : https://prove2.me/submissions/4c5fba04-d2f2-4798-8514-70ae745aea55

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Theorems.hex_81.hex_e3.Thm_GroundTheory_Automorphic_Spherical_alternant_comp
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c3.hex_17.Thm_GroundTheory_Automorphic_Spherical_alternant_eq_zero
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {ν : Fin n → ℤ} (h0 : ∀ i, 0 ≤ ν i) (h1 : ∀ i, ν i ≤ n - 1) :
    ∃ c : ℂ, alternant ν = c • alternant (staircase n) := by
  by_cases hinj : Function.Injective ν
  · let f : Fin n → Fin n := fun i => ⟨n - 1 - (ν i).toNat, by
      have := h1 i; have := h0 i; have := i.2; omega⟩
    have hf : ∀ i, staircase n (f i) = ν i := by
      intro i
      simp only [staircase, f]
      have := h1 i; have := h0 i; have := i.2
      omega
    have hfi : Function.Injective f := fun i j h => hinj (by rw [← hf i, ← hf j, h])
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
    have hν : ν = staircase n ∘ σ := funext fun i => (hf i).symm
    refine ⟨((Equiv.Perm.sign σ : ℤ) : ℂ), ?_⟩
    rw [hν, alternant_comp, Units.smul_def, Int.cast_smul_eq_zsmul]
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    exact ⟨0, by rw [zero_smul, alternant_eq_zero hne hij]⟩
end GroundTheory.Automorphic.Spherical
