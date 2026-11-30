-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.AAx_mirror
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:56:36.411559+00:00
-- url     : https://prove2.me/submissions/b48a0c5c-15a2-4af8-adae-e41599bcec57

import Definitions.hex_b2.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHead
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_67.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHeadV
import Theorems.hex_02.hex_1b.Thm_Formalism_FourierDecayAlt_P_PBG_rv_val
import Theorems.hex_b7.hex_89.Thm_Formalism_FourierDecayAlt_P_PBG_qminor_Emir
import Theorems.hex_99.hex_cc.Thm_Formalism_FourierDecayAlt_P_PBG_prod_ep_sq
import Theorems.hex_57.hex_aa.Thm_Formalism_FourierDecayAlt_P_PBG_rv_xR
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_bd.hex_f6.Thm_Formalism_FourierDecayAlt_P_Qx5_duality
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
variable {A : Type} [Ring A] [Algebra ℂ A] {k r : ℕ}
open scoped Classical
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → A) (hG : Formalism.REAL.GlRel E)
    (y : Fin r → Fin (2 * r + k + 1) → ℂ) (m : ℕ) (hm : m ≤ r) (ℓ : ℂ)
    (hsupp : ∀ (a : Fin r) (p : Fin (2 * r + k + 1)), a.val < m → y a p ≠ 0 → r + k < p.val) :
    C3.AAx k r (Emir E) (fun a q => ep q * y a (rv q)) m hm (-ℓ) =
      ((∏ l : Fin m, ep (xR k r m hm l)) * (-1) ^ m) • C3.AAv k r E y m hm ℓ := by
  unfold C3.AAx C3.AAv
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv ((Equiv.refl (Fin m)).arrowCongr (Fin.revPerm : Equiv.Perm (Fin (2 * r + k + 1)))) _ _
    (fun c => ?_)
  have hB : ((Equiv.refl (Fin m)).arrowCongr (Fin.revPerm : Equiv.Perm (Fin (2 * r + k + 1)))) c = rv ∘ c := by
    funext l; simp [Equiv.arrowCongr_apply, rv]
  rw [hB]
  set Yc : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a l => y (Fin.castLE hm a) (rv (c l)) with hYc
  have hdet : (Matrix.of fun a l : Fin m => ep (c l) * y (Fin.castLE hm a) (rv (c l))).det =
      (∏ l, ep (c l)) * Yc.det := Matrix.det_mul_row _ _

  have hq : qminor (Emir E) (xR k r m hm) c (-ℓ) =
      (((∏ l, ep (xR k r m hm l)) * (∏ l, ep (c l))) * (-1) ^ m) • qminor E (rv ∘ c) (sR k r m hm) (ℓ + (m : ℂ) - 1) := by
    rw [qminor_Emir, rv_xR, Formalism.FourierDecayAlt.P.Qx5.duality hG (rv ∘ c) (sR k r m hm) (ℓ + (m : ℂ) - 1), smul_smul]
    have hp : ((m : ℂ) - 1 - (ℓ + (m : ℂ) - 1)) = -ℓ := by ring
    have hs : ((-1 : ℂ) ^ m * (-1) ^ m) = 1 := by rw [← mul_pow]; norm_num
    rw [hp, mul_assoc, hs, mul_one]
  by_cases hY : Yc.det = 0
  · have h1 : (Matrix.of fun a l : Fin m => y (Fin.castLE hm a) ((rv ∘ c) l)).det = 0 := hY
    rw [hdet, hY, mul_zero]
    simp only [h1, zero_smul, ite_self, smul_zero]
  ·
    have hcol : ∀ l, (c l).val < r := by
      intro l
      by_contra hl
      apply hY
      apply Matrix.det_eq_zero_of_column_eq_zero l
      intro a
      simp only [hYc, Matrix.of_apply]
      by_contra hne
      have := hsupp _ _ (by simp) hne
      rw [rv_val] at this
      omega
    have hkey : ∀ l, C3.keyS k r ((rv ∘ c) l) = (c l).val := by
      intro l
      simp only [Function.comp_apply, C3.keyS, rv_val]
      rw [if_pos (by have := hcol l; omega)]
      have := (c l).isLt
      omega
    have hmono : StrictMono c ↔ StrictMono (fun l => C3.keyS k r ((rv ∘ c) l)) := by
      simp only [hkey]
      exact ⟨fun h a b hab => h hab, fun h a b hab => h hab⟩
    by_cases hS : StrictMono c
    · have hYc' : (Matrix.of fun a l : Fin m => y (Fin.castLE hm a) ((rv ∘ c) l)).det = Yc.det := rfl
      rw [if_pos hS, if_pos (hmono.1 hS), hdet, hq, smul_smul, smul_smul, hYc']
      congr 1
      have h2 := prod_ep_sq (k := k) (r := r) c
      linear_combination ((∏ l, ep (xR k r m hm l)) * (-1) ^ m * Yc.det) * h2
    · rw [if_neg hS, if_neg (fun h => hS (hmono.2 h)), smul_zero]
end Formalism.FourierDecayAlt.P.PBG
