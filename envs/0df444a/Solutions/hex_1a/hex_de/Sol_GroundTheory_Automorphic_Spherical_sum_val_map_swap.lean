-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.sum_val_map_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:28:09.818785+00:00
-- url     : https://prove2.me/submissions/3f19a890-062e-495a-aab0-1012a9563854

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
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
theorem _root_.solution {S : Finset (Fin n)} {i j : Fin n} (hij : (j : ℕ) = i + 1) (hi : i ∉ S)
    (hj : j ∈ S) :
    ∑ x ∈ S.map (Equiv.swap i j).toEmbedding, (x : ℕ) + 1 = ∑ x ∈ S, (x : ℕ) := by
  rw [Finset.sum_map]
  rw [← Finset.insert_erase hj, Finset.sum_insert (Finset.notMem_erase j S),
    Finset.sum_insert (Finset.notMem_erase j S)]
  have hrest : ∑ x ∈ S.erase j, ((Equiv.swap i j).toEmbedding x : ℕ) = ∑ x ∈ S.erase j, (x : ℕ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxj : x ≠ j := Finset.ne_of_mem_erase hx
    have hxi : x ≠ i := fun h => hi (h ▸ Finset.mem_of_mem_erase hx)
    simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  rw [hrest]
  simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_right]
  omega
end GroundTheory.Automorphic.Spherical
