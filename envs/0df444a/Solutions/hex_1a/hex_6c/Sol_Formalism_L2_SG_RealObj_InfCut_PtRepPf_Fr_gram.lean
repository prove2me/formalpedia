-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.gram
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:07:01.105187+00:00
-- url     : https://prove2.me/submissions/49824f9e-4554-472e-941f-776c6adfbd44

import Mathlib
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
import Definitions.hex_f1.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n : ℕ} (ε : Fin n → Bool)
variable {ε}
open Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr
variable {r k : ℕ} (F : Fr ε r k)
variable (i0 : Fin k) (Z Aα : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (t : Fin (r + 1) → ℂ)
theorem solution (hA : ∀ j, Aα (Fin.last r) j = 0) (b c : Fin (r + 1)) :
    hJ ε (F.yv i0 Z Aα t b) (F.yv i0 Z Aα t c) =
      -(F.T : ℂ)⁻¹ * (star (Z (Fin.last r) b) * Z (Fin.last r) c) + (Zᴴ * Aα) b c + (Aαᴴ * Z) b c +
        star (t b) * t c := by
  have hT : (F.T : ℂ) ≠ 0 := by exact_mod_cast F.T_pos.ne'
  have hsc : star (-(F.T : ℂ)⁻¹) = -(F.T : ℂ)⁻¹ := by simp [Complex.conj_ofReal]
  have h0r : ∀ x : Fin n → ℂ, hJ ε x 0 = 0 := fun x => by simp [hJ_apply]
  have h0l : ∀ x : Fin n → ℂ, hJ ε 0 x = 0 := fun x => by simp [hJ_apply]
  have hsum : ∀ (x : Fin n → ℂ) (s : Fin (r + 1) → Fin n → ℂ) (c : Fin (r + 1) → ℂ),
      hJ ε x (∑ a, c a • s a) = ∑ a, c a * hJ ε x (s a) := by
    intro x s c
    simp only [hJ_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  have hy : ∀ (x : Fin n → ℂ) (b : Fin (r + 1)), hJ ε x (F.yv i0 Z Aα t b) =
      ∑ a, Z a b * hJ ε x (F.Fv a) + ∑ a, Aα a b * hJ ε x (F.E0 a) + t b * hJ ε x (F.wb i0) := by
    intro x b
    unfold yv
    rw [hJ_add_right, hJ_add_right, hsum, hsum, hJ_smul_right]
  have hfe : ∀ a b, hJ ε (F.fd a) (F.e b) = if a = b then 1 else 0 := by
    intro a b
    rw [← hJ_conj, F.ef b a]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  have hze : ∀ a, hJ ε F.z (F.e a) = 0 := fun a => by rw [← hJ_conj, F.ez a, star_zero]
  have hzf : ∀ a, hJ ε F.z (F.fd a) = 0 := fun a => by rw [← hJ_conj, F.fz a, star_zero]
  have hwe : ∀ i a, hJ ε (F.wb i) (F.e a) = 0 := fun i a => by rw [← hJ_conj, F.ew a i, star_zero]
  have hwf : ∀ i a, hJ ε (F.wb i) (F.fd a) = 0 := fun i a => by rw [← hJ_conj, F.fw a i, star_zero]
  have hwz : ∀ i, hJ ε (F.wb i) F.z = 0 := fun i => by rw [← hJ_conj, F.zw i, star_zero]
  have hzdl : ∀ y, hJ ε F.zd y = -(F.T : ℂ)⁻¹ * hJ ε F.z y := fun y => by
    unfold zd
    rw [hJ_smul_left, hsc]
  have hzdr : ∀ y, hJ ε y F.zd = -(F.T : ℂ)⁻¹ * hJ ε y F.z := fun y => by
    unfold zd
    rw [hJ_smul_right]
  have P2 : ∀ a c, hJ ε (F.Fv a) (F.yv i0 Z Aα t c) =
      (if a = Fin.last r then -(F.T : ℂ)⁻¹ * Z (Fin.last r) c else 0) + Aα a c := by
    intro a c
    rw [hy]
    refine Fin.lastCases ?_ (fun i => ?_) a
    · have h1 : ∀ a', hJ ε (F.Fv (Fin.last r)) (F.Fv a') = if a' = Fin.last r then -(F.T : ℂ)⁻¹ else 0 := by
        intro a'
        refine Fin.lastCases ?_ (fun j => ?_) a' <;> simp only [Fv, fam, Fin.snoc_last, Fin.snoc_castSucc]
        · rw [hzdl, hzdr, F.zz]
          simp only [if_true]
          field_simp
        · rw [hzdl, hzf j, mul_zero]; simp [(Fin.castSucc_ne_last j)]
      have h2 : ∀ a', hJ ε (F.Fv (Fin.last r)) (F.E0 a') = 0 := by
        intro a'
        refine Fin.lastCases ?_ (fun j => ?_) a' <;> simp only [Fv, E0, fam, Fin.snoc_last, Fin.snoc_castSucc]
        · exact h0r _
        · rw [hzdl, hze j, mul_zero]
      have h3 : hJ ε (F.Fv (Fin.last r)) (F.wb i0) = 0 := by
        simp only [Fv, fam, Fin.snoc_last]
        rw [hzdl, F.zw i0, mul_zero]
      simp only [h1, h2, h3, mul_zero, Finset.sum_const_zero, add_zero, mul_ite,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hA, if_pos]
      ring
    · have h1 : ∀ a', hJ ε (F.Fv (Fin.castSucc i)) (F.Fv a') = 0 := by
        intro a'
        refine Fin.lastCases ?_ (fun j => ?_) a' <;> simp only [Fv, fam, Fin.snoc_last, Fin.snoc_castSucc]
        · rw [hzdr, F.fz i, mul_zero]
        · exact F.ff i j
      have h2 : ∀ a', hJ ε (F.Fv (Fin.castSucc i)) (F.E0 a') = if a' = Fin.castSucc i then 1 else 0 := by
        intro a'
        refine Fin.lastCases ?_ (fun j => ?_) a' <;> simp only [Fv, E0, fam, Fin.snoc_last, Fin.snoc_castSucc]
        · rw [h0r]; simp [(Fin.castSucc_ne_last i).symm]
        · rw [hfe i j]
          by_cases h : i = j
          · subst h; simp
          · simp [h, Ne.symm h, Fin.castSucc_inj]
      have h3 : hJ ε (F.Fv (Fin.castSucc i)) (F.wb i0) = 0 := by
        simp only [Fv, fam, Fin.snoc_castSucc]
        exact F.fw i i0
      simp only [h1, h2, h3, mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp [Fin.castSucc_ne_last]
  have P3 : ∀ a c, hJ ε (F.E0 a) (F.yv i0 Z Aα t c) = if a = Fin.last r then 0 else Z a c := by
    intro a c
    rw [hy]
    refine Fin.lastCases ?_ (fun i => ?_) a
    · simp only [E0, fam, Fin.snoc_last, h0l, mul_zero, Finset.sum_const_zero, add_zero]
      simp
    · have h1 : ∀ a', hJ ε (F.E0 (Fin.castSucc i)) (F.Fv a') = if a' = Fin.castSucc i then 1 else 0 := by
        intro a'
        refine Fin.lastCases ?_ (fun j => ?_) a' <;> simp only [E0, Fv, fam, Fin.snoc_last, Fin.snoc_castSucc]
        · rw [hzdr, F.ez i, mul_zero]; simp [(Fin.castSucc_ne_last i).symm]
        · rw [F.ef i j]
          by_cases h : i = j
          · subst h; simp
          · simp [h, Ne.symm h, Fin.castSucc_inj]
      have h2 : ∀ a', hJ ε (F.E0 (Fin.castSucc i)) (F.E0 a') = 0 := by
        intro a'
        refine Fin.lastCases ?_ (fun j => ?_) a' <;> simp only [E0, fam, Fin.snoc_last, Fin.snoc_castSucc]
        · exact h0r _
        · exact F.ee i j
      have h3 : hJ ε (F.E0 (Fin.castSucc i)) (F.wb i0) = 0 := by
        simp only [E0, fam, Fin.snoc_castSucc]
        exact F.ew i i0
      simp only [h1, h2, h3, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp [Fin.castSucc_ne_last]
  have P4 : ∀ (i : Fin k) c, hJ ε (F.wb i) (F.yv i0 Z Aα t c) = if i = i0 then t c else 0 := by
    intro i c
    rw [hy]
    have h1 : ∀ a, hJ ε (F.wb i) (F.Fv a) = 0 := by
      intro a
      refine Fin.lastCases ?_ (fun j => ?_) a <;> simp only [Fv, fam, Fin.snoc_last, Fin.snoc_castSucc]
      · rw [hzdr, hwz, mul_zero]
      · exact hwf i j
    have h2 : ∀ a, hJ ε (F.wb i) (F.E0 a) = 0 := by
      intro a
      refine Fin.lastCases ?_ (fun j => ?_) a <;> simp only [E0, fam, Fin.snoc_last, Fin.snoc_castSucc]
      · exact h0r _
      · exact hwe i j
    simp only [h1, h2, F.ww, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one]
  have hc : ∀ X, hJ ε (F.yv i0 Z Aα t b) X = star (hJ ε X (F.yv i0 Z Aα t b)) := fun X => (hJ_conj ε X _).symm
  rw [hy]
  simp only [hc, P2, P3, P4, if_true]
  simp only [Fin.sum_univ_castSucc, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.castSucc_ne_last, if_false,
    if_true, hA, star_add, star_zero, star_mul', hsc, add_zero, zero_add, mul_zero, star_zero]
  rw [Finset.sum_congr rfl (fun x _ => mul_comm (star (Z (Fin.castSucc x) b)) (Aα (Fin.castSucc x) c)),
    Finset.sum_congr rfl (fun x _ => mul_comm (star (Aα (Fin.castSucc x) b)) (Z (Fin.castSucc x) c))]
  ring
