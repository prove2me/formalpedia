-- Prove2me | Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
-- name    : GroundTheory_AutomorphicForms_MacdonaldAlternant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:30:57.108845+00:00
-- url     : https://prove2.me/theorems/e18d54eb-3679-53d0-a987-7e120ecdd945
-- title:
--   Macdonald Alternant
-- statement:
--   Definitions and structural lemmas for Macdonald Alternant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_af.hex_ac.Thm_GroundTheory_Automorphic_Spherical_DomLE_antisymm
import Theorems.hex_02.hex_45.Thm_GroundTheory_Automorphic_Spherical_permAct_single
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
namespace GroundTheory.Automorphic
namespace Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}
variable (n) in

def antisymm : LaurentRing n →ₗ[ℂ] LaurentRing n where
  toFun p := ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • permAct σ p
  map_add' p q := by
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [map_smul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_comm]
theorem antisymm_apply (p : LaurentRing n) :
    antisymm n p = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • permAct σ p := rfl
theorem antisymm_mul_of_symm {q : LaurentRing n} (hq : ∀ σ, permAct σ q = q) (p : LaurentRing n) :
    antisymm n (q * p) = q * antisymm n p := by
  rw [antisymm_apply, antisymm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul, hq, mul_smul_comm]
def alternant (μ : Fin n → ℤ) : LaurentRing n := antisymm n (monomial μ)
theorem permAct_monomial (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) :
    permAct σ (monomial μ) = monomial (μ ∘ σ.symm) :=
  permAct_single σ μ 1
theorem monomial_add (μ ν : Fin n → ℤ) : monomial (μ + ν) = monomial μ * monomial ν := by
  simp only [monomial, single_mul_single, mul_one]
theorem permAct_monomial_const (c : ℤ) (σ : Equiv.Perm (Fin n)) :
    permAct σ (monomial fun _ => c) = monomial fun _ => c := by
  rw [permAct_monomial]
  rfl
theorem alternant_add_const (μ : Fin n → ℤ) (c : ℤ) :
    alternant (μ + fun _ => c) = monomial (fun _ => c) * alternant μ := by
  rw [alternant, alternant, monomial_add, mul_comm, antisymm_mul_of_symm (permAct_monomial_const c)]
theorem alternant_eq_det (μ : Fin n → ℤ) :
    alternant μ = (Matrix.of fun a b : Fin n => monomial (Pi.single a (μ b))).det := by
  rw [alternant, antisymm_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [Matrix.of_apply, monomial]
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one, permAct_single]
  congr 1
  funext x
  simp only [Function.comp_apply, Finset.sum_apply, Pi.single_apply]
  rw [Finset.sum_eq_single (σ.symm x)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (by rw [h, Equiv.symm_apply_apply])
  · intro h
    exact absurd (Finset.mem_univ _) h
variable (n) in

def staircase : Fin n → ℤ := fun i => (n : ℤ) - 1 - i
abbrev varL (a : Fin n) : LaurentRing n := monomial (Pi.single a 1)
theorem monomial_single_natCast (a : Fin n) (m : ℕ) :
    monomial (Pi.single a (m : ℤ)) = varL a ^ m := by
  simp only [varL, monomial, single_pow, one_pow]
  congr 1
  funext x
  simp only [Pi.smul_apply, Pi.single_apply, nsmul_eq_mul]
  split_ifs <;> simp
open Polynomial in

def rootPoly (n : ℕ) : (LaurentRing n)[X] := ∏ a : Fin n, (X - C (varL a))
open Polynomial in
theorem rootPoly_monic : (rootPoly n).Monic :=
  monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _
open Polynomial in
theorem natDegree_rootPoly : (rootPoly n).natDegree = n := by
  rw [rootPoly, natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C _]
  simp
open Polynomial in
theorem eval_rootPoly (a : Fin n) : (rootPoly n).eval (varL a) = 0 := by
  rw [rootPoly, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
open Polynomial in

def remCoeff (m k : ℕ) : LaurentRing n := ((X ^ m : (LaurentRing n)[X]) %ₘ rootPoly n).coeff k
open Polynomial in

theorem pow_eq_sum_remCoeff (hn : 0 < n) (a : Fin n) (m : ℕ) :
    varL a ^ m = ∑ k : Fin n, remCoeff (n := n) m k * varL a ^ (k : ℕ) := by
  have hne : rootPoly n ≠ 1 := by
    intro h
    have := natDegree_rootPoly (n := n)
    rw [h, natDegree_one] at this
    omega
  have hdeg : ((X ^ m : (LaurentRing n)[X]) %ₘ rootPoly n).natDegree < n := by
    have := natDegree_modByMonic_lt (X ^ m : (LaurentRing n)[X]) rootPoly_monic hne
    rwa [natDegree_rootPoly] at this
  have h1 : (X ^ m : (LaurentRing n)[X]).eval (varL a) =
      ((X ^ m : (LaurentRing n)[X]) %ₘ rootPoly n).eval (varL a) := by
    conv_lhs => rw [← modByMonic_add_div (X ^ m : (LaurentRing n)[X]) (rootPoly n)]
    rw [eval_add, eval_mul, eval_rootPoly, zero_mul, add_zero]
  rw [eval_pow, eval_X, eval_eq_sum_range' hdeg, Finset.sum_range] at h1
  rw [h1]
  rfl
def vdm : Matrix (Fin n) (Fin n) (LaurentRing n) := Matrix.of fun a k => varL a ^ (k : ℕ)
def remMat (m : Fin n → ℕ) : Matrix (Fin n) (Fin n) (LaurentRing n) :=
  Matrix.of fun k b => remCoeff (m b) k
theorem alternant_natCast_eq (hn : 0 < n) (m : Fin n → ℕ) :
    alternant (fun b => (m b : ℤ)) = vdm.det * (remMat m).det := by
  rw [alternant_eq_det, ← Matrix.det_mul]
  congr 1
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, vdm, remMat]
  rw [monomial_single_natCast, pow_eq_sum_remCoeff hn a (m b)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
open Polynomial in
theorem remMat_staircase (hn : 0 < n) :
    remMat (fun b : Fin n => n - 1 - (b : ℕ)) = Fin.revPerm.permMatrix (LaurentRing n) := by
  ext k b
  simp only [remMat, Matrix.of_apply, remCoeff, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Fin.revPerm_apply]
  have hlt : (X ^ (n - 1 - (b : ℕ)) : (LaurentRing n)[X]).degree < (rootPoly n).degree := by
    rw [degree_X_pow, degree_eq_natDegree rootPoly_monic.ne_zero, natDegree_rootPoly]
    exact_mod_cast (show n - 1 - (b : ℕ) < n by omega)
  rw [(modByMonic_eq_self_iff rootPoly_monic).2 hlt, coeff_X_pow]
  by_cases h : (k : ℕ) = n - 1 - (b : ℕ)
  · rw [if_pos h, if_pos]
    exact Fin.ext (by simp [Fin.val_rev]; omega)
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    rw [← h']
    simp [Fin.val_rev]
    omega
theorem staircase_eq_natCast :
    staircase n = fun b : Fin n => ((n - 1 - (b : ℕ) : ℕ) : ℤ) := by
  funext b
  simp only [staircase]
  have := b.2
  omega
theorem exists_alternant_eq_mul (μ : Fin n → ℤ) :
    ∃ q, alternant μ = alternant (staircase n) * q := by
  rcases n.eq_zero_or_pos with hn | hn
  · subst hn
    exact ⟨1, by rw [mul_one]; congr 1; funext i; exact i.elim0⟩

  set s : LaurentRing n := ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : LaurentRing n)
  have hs : s * s = 1 := by
    simp only [s]
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hδ : alternant (staircase n) = vdm.det * s := by
    rw [staircase_eq_natCast, alternant_natCast_eq hn, remMat_staircase hn, Matrix.det_permutation]
  have hV : vdm.det = alternant (staircase n) * s := by
    rw [hδ, mul_assoc, hs, mul_one]

  set c : ℤ := ∑ i, |μ i|
  have hc : ∀ i, 0 ≤ μ i + c := by
    intro i
    have := Finset.single_le_sum (f := fun i => |μ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have := neg_abs_le (μ i)
    simp only [c]
    linarith
  have hshift : (μ + fun _ => c) = fun b => (((μ b + c).toNat : ℕ) : ℤ) := by
    funext b
    simp only [Pi.add_apply]
    rw [Int.toNat_of_nonneg (hc b)]
  have h1 := alternant_add_const μ c
  rw [hshift, alternant_natCast_eq hn, hV] at h1
  refine ⟨monomial (fun _ => -c) * s * (remMat fun b => (μ b + c).toNat).det, ?_⟩
  have hinv : monomial (fun _ : Fin n => -c) * monomial (fun _ => c) = 1 := by
    rw [← monomial_add]
    simp only [Pi.add_def, neg_add_cancel]
    rfl
  calc alternant μ = monomial (fun _ : Fin n => -c) * (monomial (fun _ => c) * alternant μ) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = _ := by rw [← h1]; ring
theorem exists_antisymm_eq_mul (p : LaurentRing n) :
    ∃ q, antisymm n p = alternant (staircase n) * q := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨qx, hqx⟩ := hx
    obtain ⟨qy, hqy⟩ := hy
    exact ⟨qx + qy, by rw [map_add, hqx, hqy, mul_add]⟩
  | single μ c =>
    obtain ⟨q, hq⟩ := exists_alternant_eq_mul μ
    refine ⟨c • q, ?_⟩
    have : (single μ c : LaurentRing n) = c • monomial μ := by
      simp [monomial, smul_single']
    rw [this, map_smul, ← alternant, hq, mul_smul_comm]
def altQuot (p : LaurentRing n) : LaurentRing n := (exists_antisymm_eq_mul p).choose
def esymmL (n r : ℕ) : LaurentRing n := ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, monomial (lamS S)
def schur (l : Fin n → ℤ) : LaurentRing n := altQuot (monomial (l + staircase n))
def hlFactor (n : ℕ) (t : ℂ) : LaurentRing n :=
  ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), (varL p.1 - t • varL p.2)
def hlR (t : ℂ) (l : Fin n → ℤ) : LaurentRing n := altQuot (monomial l * hlFactor n t)
end Spherical
end GroundTheory.Automorphic


