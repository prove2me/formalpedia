-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.head_algebra_relations_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:57:53.600048+00:00
-- url     : https://prove2.me/submissions/3e7d3402-2e13-446b-b5dd-892b8a3eac49

import Definitions.hex_b2.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHead
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_67.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHeadV
import Theorems.hex_0e.hex_2b.Thm_Formalism_FourierDecayAlt_P_PBG_headAlg_gen
import Theorems.hex_90.hex_c0.Thm_Formalism_FourierDecayAlt_P_PBG_ep_sq
import Theorems.hex_02.hex_1b.Thm_Formalism_FourierDecayAlt_P_PBG_rv_val
import Theorems.hex_5b.hex_19.Thm_Formalism_FourierDecayAlt_P_PBG_rv_eI
import Theorems.hex_29.hex_f9.Thm_Formalism_FourierDecayAlt_P_PBG_Emir_gl
import Theorems.hex_09.hex_1e.Thm_Formalism_FourierDecayAlt_P_PBG_AAx_mirror
import Theorems.hex_e7.hex_aa.Thm_Formalism_FourierDecayAlt_P_PBG_prod_ep_xR
import Theorems.hex_82.hex_f5.Thm_Formalism_FourierDecayAlt_P_PBG_prod_neg_one_sq
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val



set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.SignAntidiagonal
namespace Formalism.FourierDecayAlt.P.PBG
namespace _root_.Formalism.FourierDecayAlt.P
theorem _root_.solution : HeadAlgV := by
  intro A _ _ M _ _ k r m hm z' E La y W d ℓ hG hR hW hd hL hy hyl
  set xi'' : Fin r → Fin (2 * r + k + 1) → ℂ := fun a q => ep q * y a (rv q) with hxidef
  set εv : Fin (m + 1) → ℂ := fun b => (-1 : ℂ) ^ (b : ℕ) with hεv
  set Z'' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := W * Matrix.diagonal εv with hZdef
  have hεsq : ∀ b, εv b * εv b = 1 := by intro b; simp only [hεv]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hDinv : (Matrix.diagonal εv)⁻¹ = Matrix.diagonal εv := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp [Matrix.diagonal_apply, hεsq, Matrix.one_apply]
  have hDdet : (Matrix.diagonal εv).det = ∏ b : Fin (m + 1), εv b := Matrix.det_diagonal
  have hZdet : Z''.det = W.det * ∏ b : Fin (m + 1), εv b := by rw [hZdef, Matrix.det_mul, hDdet]
  have hεne : (∏ b : Fin (m + 1), εv b) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun b _ => by
    simp only [hεv]; exact pow_ne_zero _ (by norm_num))
  have hZ : Z''.det ≠ 0 := by rw [hZdet]; exact mul_ne_zero hW hεne
  have hZinv : ∀ b, Z''⁻¹ b (Fin.last m) = εv b * W⁻¹ b (Fin.last m) := by
    intro b
    have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
    have hDu : IsUnit (Matrix.diagonal εv).det := isUnit_iff_ne_zero.2 (by rw [hDdet]; exact hεne)
    rw [hZdef, Matrix.mul_inv_rev, hDinv, Matrix.diagonal_mul]
  set c : ℂ := (-1 : ℂ) ^ (m + 1) * d with hcdef
  set c' : ℂ := -((-1 : ℂ) ^ (m + 1) * d) with hc'def
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hd

  have hR'' : ∀ (x : A) (p q : Fin (2 * r + k + 1)), p.val < q.val → q.val < r →
      La (x * Emir E p q) = (if q.val = p.val + 1 then (1 : ℂ) else 0) • La x := by
    intro x p q hpq hqr
    have hin : C3.InNp k r (rv q) (rv p) := by
      unfold C3.InNp; rw [rv_val, rv_val]; omega
    unfold Emir
    rw [mul_neg, mul_smul_comm, map_neg, map_smul, hR x _ _ hin]
    have hdp : C3.dpsiP k r z' (rv q) (rv p) = if q.val = p.val + 1 then 1 else 0 := by
      unfold C3.dpsiP
      rw [rv_val, rv_val]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      by_cases h : q.val = p.val + 1
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    rw [hdp]
    by_cases h : q.val = p.val + 1
    · simp only [if_pos h, one_smul]
      have : ep p * ep q = -1 := by
        unfold ep; rw [h, pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      rw [this, neg_one_smul, neg_neg]
    · simp only [if_neg h, zero_smul, smul_zero, neg_zero]
  have hepI : ∀ (b : ℕ) (hb : b < r), ep (eI k r ⟨b, hb⟩) = (-1 : ℂ) ^ b := by intro b hb; simp [ep, eI]
  have hL'' : ∀ (b : Fin (m + 1)) (x : A), La (Emir E (eI k r ⟨m + 1, by omega⟩) (eI k r ⟨b, by omega⟩) * x) =
      (c' * Z''⁻¹ b (Fin.last m)) • La x := by
    intro b x
    unfold Emir
    rw [neg_mul, smul_mul_assoc, map_neg, map_smul, rv_eI, rv_eI, hL b x, hZinv b, smul_smul, hepI, hepI]
    rw [← neg_smul]
    congr 1
    simp only [hc'def, hεv]
    ring
  have hxi'' : ∀ (a : Fin (m + 1)) (q : Fin (2 * r + k + 1)), xi'' ⟨a, by omega⟩ q =
      if h : q.val < m + 1 then Z'' a ⟨q, h⟩ else 0 := by
    intro a q
    simp only [hxidef]
    rw [hy a (rv q)]
    by_cases hq : q.val < m + 1
    · rw [dif_pos (by rw [rv_val]; omega), dif_pos hq, hZdef, Matrix.mul_diagonal]
      have e1 : (⟨2 * r + k - (rv q).val, by rw [rv_val]; omega⟩ : Fin (m + 1)) = ⟨q.val, hq⟩ :=
        Fin.ext (by simp only; rw [rv_val]; omega)
      rw [e1]
      simp only [hεv, ep]
      ring
    · rw [dif_neg (by rw [rv_val]; omega), dif_neg hq, mul_zero]
  have hxl'' : ∀ q : Fin (2 * r + k + 1), xi'' ⟨m + 1, by omega⟩ q = if q.val = m + 1 then c else 0 := by
    intro q
    simp only [hxidef]
    rw [hyl (rv q)]
    by_cases hq : q.val = m + 1
    · rw [if_pos (by rw [rv_val]; omega), if_pos hq, hcdef]
      simp only [ep, hq]
    · rw [if_neg (by rw [rv_val]; omega), if_neg hq, mul_zero]
  have hmain := headAlg_gen A M k r m hm (Emir E) La xi'' Z'' c c' (-ℓ) (Emir_gl hG) hR'' hZ hc hL'' hxi'' hxl''
  have hsupp : ∀ m' : ℕ, m' ≤ m + 2 → ∀ (a : Fin r) (p : Fin (2 * r + k + 1)), a.val < m' → y a p ≠ 0 →
      r + k < p.val := by
    intro m' hm' a p ha hne
    by_cases h1 : a.val < m + 1
    · have e : a = ⟨((⟨a.val, h1⟩ : Fin (m + 1)) : ℕ), by omega⟩ := Fin.ext rfl
      rw [e, hy] at hne
      split_ifs at hne with hc0
      · exact hc0.1
      · exact absurd rfl hne
    · have e : a = ⟨m + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [e, hyl] at hne
      split_ifs at hne with hc0
      · omega
      · exact absurd rfl hne
  simp only [hxidef] at hmain
  rw [AAx_mirror E hG y (m + 2) hm ℓ (hsupp _ le_rfl), AAx_mirror E hG y (m + 1) _ ℓ (hsupp _ (by omega)),
    AAx_mirror E hG y m _ ℓ (hsupp _ (by omega))] at hmain
  have hEd : Emir E (eI k r ⟨m + 1, by omega⟩) (eI k r ⟨m + 1, by omega⟩) =
      -E (esI k r ⟨m + 1, by omega⟩) (esI k r ⟨m + 1, by omega⟩) := by
    unfold Emir; rw [ep_sq, one_smul, rv_eI]
  have hal : algebraMap ℂ A (-ℓ - ((m + 1 : ℕ) : ℂ)) = -algebraMap ℂ A (ℓ + ((m + 1 : ℕ) : ℂ)) := by
    rw [← map_neg]; congr 1; ring
  rw [hEd, hal, ← neg_add, mul_neg, map_neg, smul_mul_assoc, map_smul, map_smul, map_smul] at hmain
  simp only [prod_ep_xR] at hmain
  rw [hZdet] at hmain
  have hPe : (∏ b : Fin (m + 1), εv b) = (∏ l : Fin m, (-1 : ℂ) ^ (l : ℕ)) * (-1) ^ m := by
    simp only [hεv]; rw [Fin.prod_univ_castSucc]; simp
  have hP1 : (∏ l : Fin (m + 1), (-1 : ℂ) ^ (l : ℕ)) = (∏ l : Fin m, (-1 : ℂ) ^ (l : ℕ)) * (-1) ^ m := by
    rw [Fin.prod_univ_castSucc]; simp
  have hP2 : (∏ l : Fin (m + 2), (-1 : ℂ) ^ (l : ℕ)) =
      (∏ l : Fin m, (-1 : ℂ) ^ (l : ℕ)) * (-1) ^ m * (-1) ^ (m + 1) := by
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [hP1]
  rw [hPe, hP2] at hmain
  try rw [hP1] at hmain
  set P0 := ∏ l : Fin m, (-1 : ℂ) ^ (l : ℕ) with hP0
  set e := (-1 : ℂ) ^ m with he
  have hP0sq : P0 * P0 = 1 := prod_neg_one_sq m
  have hesq : e * e = 1 := by rw [he, ← mul_pow]; norm_num
  have hP0ne : P0 ≠ 0 := fun h => by rw [h, zero_mul] at hP0sq; exact zero_ne_one hP0sq
  have hene : e ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm1 : (-1 : ℂ) ^ (m + 1) = -e := by rw [pow_succ, he]; ring
  have hm2 : (-1 : ℂ) ^ (m + 2) = e := by rw [pow_add, he]; norm_num
  rw [hcdef, hc'def] at hmain
  try simp only [hm1, hm2] at hmain
  set V2 := La (C3.AAv k r E y (m + 2) hm ℓ) with hV2
  set V1 := La (C3.AAv k r E y (m + 1) (by omega) ℓ *
    (algebraMap ℂ A (ℓ + ((m + 1 : ℕ) : ℂ)) + E (esI k r ⟨m + 1, by omega⟩) (esI k r ⟨m + 1, by omega⟩))) with hV1
  set V0 := La (C3.AAv k r E y m (by omega) ℓ) with hV0
  rw [smul_smul, smul_neg, smul_smul, smul_smul, ← neg_smul] at hmain
  have e1 : ((W.det * (P0 * e)) * (-e * d))⁻¹ * (P0 * e * -e * e) = e * (W.det * d)⁻¹ := by
    field_simp
  have e2 : -((W.det * (P0 * e))⁻¹ * (P0 * e * -e)) = e * W.det⁻¹ := by
    field_simp
  have e3 : -(-e * d) * (W.det * (P0 * e))⁻¹ * (P0 * e) = e * (d * W.det⁻¹) := by
    field_simp
  rw [e1, e2, e3, ← smul_smul, ← smul_smul, ← smul_smul, ← smul_sub] at hmain
  exact smul_right_injective M hene hmain
end _root_.Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P.PBG
