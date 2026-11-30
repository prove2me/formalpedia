-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.domLE_rearrangement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:31:37.950725+00:00
-- url     : https://prove2.me/submissions/09276eaf-6b2d-49b1-9d3c-96f4657703be

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Theorems.hex_22.hex_37.Thm_GroundTheory_Automorphic_Spherical_card_initSeg
import Theorems.hex_6f.hex_cf.Thm_GroundTheory_Automorphic_Spherical_card_tailSet
import Theorems.hex_68.hex_f8.Thm_GroundTheory_Automorphic_Spherical_tailSum_eq_sum_tailSet
import Theorems.hex_69.hex_7e.Thm_GroundTheory_Automorphic_Spherical_tailSum_add
import Theorems.hex_42.hex_41.Thm_GroundTheory_Automorphic_Spherical_sum_lamS_eq_card
import Theorems.hex_6f.hex_55.Thm_GroundTheory_Automorphic_Spherical_card_tailSet_inter_initSeg_le
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_2a.hex_00.Thm_GroundTheory_Automorphic_Spherical_tailSum_le_sum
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
open Finset
variable {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {l : Fin n → ℤ} (hl : Antitone l) {r : ℕ} (hr : r ≤ n)
    {S : Finset (Fin n)} (hS : S.card = r) (σ : Equiv.Perm (Fin n)) :
    DomLE ((l + lamS S) ∘ σ) (l + lamS (initSeg hr)) := by
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [tailSum_add, tailSum_eq_sum_tailSet (lamS _), sum_lamS_eq_card,
      tailSum_eq_sum_tailSet ((l + lamS S) ∘ σ)]
    have hA : ((tailSet hm).map σ.toEmbedding).card = m := by
      rw [Finset.card_map, card_tailSet]
    have hsum : ∑ i ∈ tailSet hm, ((l + lamS S) ∘ σ) i =
        ∑ i ∈ (tailSet hm).map σ.toEmbedding, (l + lamS S) i := by
      rw [Finset.sum_map]
      rfl
    rw [hsum]
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, sum_lamS_eq_card]
    have h1 := tailSum_le_sum hl hm _ hA
    have h2 := card_tailSet_inter_initSeg_le hm hr hA hS
    have h2' : (((tailSet hm).filter (· ∈ initSeg hr)).card : ℤ) ≤
        ((((tailSet hm).map σ.toEmbedding).filter (· ∈ S)).card : ℤ) := by exact_mod_cast h2
    linarith
  · show ∑ i, (l + lamS S) (σ i) = _
    rw [Equiv.sum_comp σ (l + lamS S)]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [sum_lamS_eq_card, sum_lamS_eq_card, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, hS, card_initSeg]
end GroundTheory.Automorphic.Spherical
