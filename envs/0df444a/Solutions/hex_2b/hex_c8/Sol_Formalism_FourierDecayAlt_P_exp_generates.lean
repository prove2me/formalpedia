-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.exp_generates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:15:51.98447+00:00
-- url     : https://prove2.me/submissions/0d9799c0-404f-46c6-8a5b-bc05f5f9cebd

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_6e.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankFour
import Theorems.hex_a5.hex_ea.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_unitary_log
import Theorems.hex_54.hex_f3.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_complete
import Theorems.hex_3b.hex_75.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_exp_lift
import Theorems.hex_4a.hex_40.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_decomp
import Theorems.hex_a7.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_gramM_apply
import Theorems.hex_eb.hex_f6.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_mul_colM
import Theorems.hex_81.hex_3f.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_dual_fix
import Theorems.hex_91.hex_34.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_unitary_of
import Theorems.hex_cc.hex_f3.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_skew_of
import Theorems.hex_cd.hex_2b.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_gram_CC
import Theorems.hex_9a.hex_39.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_gram_VC
import Theorems.hex_a5.hex_c0.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_gram_CV
import Theorems.hex_61.hex_dd.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_fix_c
import Theorems.hex_48.hex_ed.Thm_P2M_Formalism_FourierDecayAlt_P_HermitianFormRankFour_fix_c__73ded1355d45
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9e.hex_ef.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open HermitianFormRankFour
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Qr.ExpGen := by
  intro k r z hz hT Pr h1 hstep h hh
  obtain ⟨Bs, hB⟩ := Qx8.frame_exists hz hT
  have hzz : herm (Hpk k r) z z ≠ 0 := by
    intro e
    unfold Tz at hT
    rw [e] at hT
    simp at hT
  have g1 : (colM Bs)ᴴ * Hpk k r * colM Bs = 1 := by
    ext a b
    rw [gramM_apply, hB.2.1, Matrix.one_apply]
    simp [eq_comm]
  have g2 : (colM Bs)ᴴ * Hpk k r * colM (cvec k r z) = 0 := by
    ext a j
    rw [gramM_apply]
    exact gram_VC hB a j
  have g3 : (colM (cvec' k r z))ᴴ * Hpk k r * colM Bs = 0 := by
    ext j a
    rw [gramM_apply]
    exact gram_CV hB a j
  have g4 : (colM (cvec' k r z))ᴴ * Hpk k r * colM (cvec k r z) = 1 := by
    ext i j
    rw [gramM_apply, Matrix.one_apply]
    exact gram_CC hz hzz i j
  have hc := complete (Fintype.equivOfCardEq (by simp; omega)) g1 g2 g3 g4
  have hC : h * colM (cvec k r z) = colM (cvec k r z) := by
    rw [mul_colM]
    congr 1
    funext j
    exact fix_c hh j
  have hC' : h * colM (cvec' k r z) = colM (cvec' k r z) := by
    rw [mul_colM]
    congr 1
    funext j
    exact fix_c' hh j
  have hCd := dual_fix hh.1 hC'
  obtain ⟨e1, e2⟩ := decomp hc g3 h hC hCd
  obtain ⟨B, hBs, hBe⟩ := unitary_log _ (unitary_of Qx8.hpk_herm hh.1 g1 e1)
  have hXC : colM Bs * B * ((colM Bs)ᴴ * Hpk k r) * colM (cvec k r z) = 0 := by
    rw [Matrix.mul_assoc, g2, Matrix.mul_zero]
  have col : ∀ j, (colM Bs * B * ((colM Bs)ᴴ * Hpk k r)) *ᵥ cvec k r z j = 0 := by
    intro j
    funext p
    exact congrFun (congrFun hXC p) j
  have hX : InLieW k r z (colM Bs * B * ((colM Bs)ᴴ * Hpk k r)) :=
    ⟨⟨skew_of Qx8.hpk_herm hBs, fun a _ => ⟨col (Sum.inl a), col (Sum.inr (Sum.inl a))⟩⟩,
      col (Sum.inr (Sum.inr ()))⟩
  have hfin := hstep _ 1 hX h1
  rw [Matrix.mul_one, exp_lift hc g1 g2 B, hBe, ← e2] at hfin
  exact hfin
end Formalism.FourierDecayAlt.P
