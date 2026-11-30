-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.hlR_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:53:13.23547+00:00
-- url     : https://prove2.me/submissions/2b16bb81-f344-4306-aa79-a811dbd65ef1

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Theorems.hex_b0.hex_4e.Thm_GroundTheory_Automorphic_Spherical_exists_antisymm_hlFactor_eq
import Theorems.hex_a0.hex_66.Thm_GroundTheory_Automorphic_Spherical_evalAt_hlFactor
import Theorems.hex_d5.hex_95.Thm_GroundTheory_Automorphic_Spherical_evalAt_antisymm
import Theorems.hex_6f.hex_d4.Thm_GroundTheory_Automorphic_Spherical_alternant_staircase_eq_vdm
import Theorems.hex_5a.hex_c7.Thm_GroundTheory_Automorphic_Spherical_evalAt_vdm_det
import Theorems.hex_3e.hex_28.Thm_GroundTheory_Automorphic_Spherical_exists_succ_of_ne_rev
import Theorems.hex_43.hex_74.Thm_GroundTheory_Automorphic_Spherical_prod_pairs_pow_sub_eq_vPoly_mul
import Theorems.hex_18.hex_ca.Thm_GroundTheory_Automorphic_Spherical_prod_pairs_eq_range
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_61.hex_e7.Thm_GroundTheory_Automorphic_Spherical_altQuot_eq_of_mul
import Theorems.hex_a9.hex_37.Thm_GroundTheory_Automorphic_Spherical_permAct_one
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
theorem _root_.solution (t : ℂ) (ht : Function.Injective fun k : ℕ => t ^ k) :
    hlR t (0 : Fin n → ℤ) = algebraMap ℂ (LaurentRing n) (vPoly n t) := by
  have ht0 : t ≠ 0 := fun h => by
    have := @ht 1 2 (by simp [h])
    omega
  have ht1 : t ≠ 1 := fun h => by
    have := @ht 0 1 (by simp [h])
    omega
  have hne : ∀ a b : ℕ, a ≠ b → t ^ a - t ^ b ≠ 0 := fun a b h h' => h (ht (sub_eq_zero.1 h'))
  obtain ⟨c, hc⟩ := exists_antisymm_hlFactor_eq (n := n) t
  have hR : hlR t (0 : Fin n → ℤ) = algebraMap ℂ (LaurentRing n) c := by
    rw [hlR, show (monomial (0 : Fin n → ℤ) : LaurentRing n) = 1 from rfl, one_mul]
    refine altQuot_eq_of_mul ?_
    rw [hc, Algebra.smul_def, mul_comm]
  rw [hR]
  congr 1
  rcases n.eq_zero_or_pos with hn | hn
  · subst hn

    have hδ : alternant (staircase 0) = 1 := by
      rw [alternant, antisymm_apply, Fintype.sum_unique]
      simp only [Equiv.Perm.default_eq, Equiv.Perm.sign_one, one_smul]
      rw [permAct_one, AlgHom.id_apply,
        show staircase 0 = (0 : Fin 0 → ℤ) from funext fun i => i.elim0]
      rfl
    have hD : hlFactor 0 t = 1 := by
      rw [hlFactor]
      exact Finset.prod_eq_one fun p _ => p.1.elim0
    rw [hD, hδ, antisymm_apply, Fintype.sum_unique] at hc
    simp only [Equiv.Perm.sign_one, one_smul, map_one] at hc
    rw [vPoly, Finset.range_zero, Finset.prod_empty]
    have := congrArg (fun p : LaurentRing 0 => p.coeff 0) hc
    simp [AddMonoidAlgebra.one_def] at this
    exact this.symm

  set z : Fin n → ℂˣ := revPoint t ht0 with hz
  set P := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) with hP
  have hzv : ∀ k : Fin n, (z k : ℂ) = t ^ (n - 1 - (k : ℕ)) := fun k => rfl
  have hev := congrArg (evalAt z) hc
  rw [evalAt_antisymm, map_smul, alternant_staircase_eq_vdm hn, map_mul, map_intCast,
    evalAt_vdm_det, smul_eq_mul] at hev
  rw [Finset.sum_eq_single (Fin.revPerm : Equiv.Perm (Fin n))] at hev
  ·
    rw [evalAt_hlFactor] at hev
    have hA : ∏ p ∈ P, (((z ∘ Fin.revPerm) p.1 : ℂ) - t * (z ∘ Fin.revPerm) p.2) =
        ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j, (t ^ i - t ^ (j + 1)) := by
      rw [← prod_pairs_eq_range (n := n) (fun i j => t ^ i - t ^ (j + 1))]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [Function.comp_apply, hzv, Fin.revPerm_apply, Fin.val_rev]
      rw [← pow_succ']
      congr 2 <;> omega
    have hV : (Matrix.vandermonde fun i => (z i : ℂ)).det =
        ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j, (t ^ i - t ^ j) := by
      rw [Matrix.det_vandermonde, ← prod_pairs_eq_range (n := n) (fun i j => t ^ i - t ^ j)]
      rw [show (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((z j : ℂ) - z i)) =
          ∏ p ∈ P, ((z p.2 : ℂ) - z p.1) by
        rw [hP, Finset.prod_filter, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_filter]
        congr 1
        ext j
        simp]
      refine Finset.prod_nbij' (fun p => (Fin.rev p.2, Fin.rev p.1)) (fun p => (Fin.rev p.2, Fin.rev p.1))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact Fin.rev_lt_rev.2 hp
      · intro p hp
        simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact Fin.rev_lt_rev.2 hp
      · intro p _
        simp
      · intro p _
        simp
      · intro p _
        simp only [hzv, Fin.val_rev]
        congr 2 <;> omega
    rw [hA, hV] at hev
    have hs : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : ℂ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;>
        simp [h]
    have hVne : ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j, (t ^ i - t ^ j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun i hi =>
        hne i j (by have := Finset.mem_range.1 hi; omega)
    rw [prod_pairs_pow_sub_eq_vPoly_mul t ht1] at hev
    set V := ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j, (t ^ i - t ^ j)
    have h2 : (vPoly n t * V) * ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : ℂ) =
        (c * V) * ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : ℂ) := by
      rw [mul_comm _ ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : ℂ), hev]
      ring
    exact (mul_right_cancel₀ hVne (mul_right_cancel₀ hs h2)).symm
  ·
    intro σ _ hσ
    obtain ⟨a, b, hab, hσab⟩ := exists_succ_of_ne_rev hσ
    rw [evalAt_hlFactor, Finset.prod_eq_zero (i := (a, b)) (by simp [hP, hab]), mul_zero]
    simp only [Function.comp_apply, hzv]
    rw [← pow_succ']
    have := (σ b).2
    rw [show n - 1 - (σ b : ℕ) + 1 = n - 1 - (σ a : ℕ) by omega, sub_self]
  · intro h
    exact absurd (Finset.mem_univ _) h
end GroundTheory.Automorphic.Spherical
