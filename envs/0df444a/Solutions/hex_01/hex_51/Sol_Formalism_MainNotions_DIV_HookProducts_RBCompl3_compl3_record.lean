-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.RBCompl3.compl3_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:59:58.582404+00:00
-- url     : https://prove2.me/submissions/18e89484-ce5f-492d-a3cd-c466c5cda988

import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_eb.hex_e3.Def_Formalism_SharpRestriction_Divisibility_HookProducts_Compl3Record
import Theorems.hex_ad.hex_63.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_compl3_abs_le
import Theorems.hex_a1.hex_0d.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_sc_add_wj_le
import Theorems.hex_90.hex_ee.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_kSc_le_b
import Theorems.hex_86.hex_fd.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_abs_logOm_le
import Theorems.hex_51.hex_69.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_log_M_le
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV.HookProducts.RBCompl3
theorem _root_.solution (D : D7) (L : SizeData₂ D) (Z : DivX D) (Csz : ℝ) (P : ParameterChoice' D L) (S : SizesAt L) :
    Formalism.L2.DIV.Compl3 L Z Csz (20 + 6 / L.sc.eps) := by
  unfold Formalism.L2.DIV.Compl3
  intro u u'
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith
  have heps : 0 < L.sc.eps := L.sc.eps_pos
  have hL1 : 1 ≤ L.sc.L := Real.one_le_rpow hx1.le heps.le
  have hb1 : 1 ≤ L.sc.b := Real.one_le_exp (by linarith)
  have hx6 : 1 ≤ L.sc.x ^ 6 := one_le_pow₀ hx1.le
  have hM1 : 1 ≤ 6 * L.sc.x ^ 6 * L.sc.b := by
    have h6 : 1 ≤ 6 * L.sc.x ^ 6 := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ 6 * L.sc.x ^ 6 * L.sc.b := mul_le_mul h6 hb1 (by norm_num) (by linarith)
  have h := compl3_abs_le D L Z Csz (6 * L.sc.x ^ 6 * L.sc.b) hM1 (fun i hi τ => sc_add_wj_le D L S i hi τ) u u'
  refine le_trans h ?_
  have hlogM := log_M_le L.sc
  have hOm := abs_logOm_le D L S P
  have hkSc := kSc_le_b D L S
  have hQ0 : 0 ≤ Real.log (6 * L.sc.x ^ 6 * L.sc.b) + |L.logOm| :=
    add_nonneg (Real.log_nonneg hM1) (abs_nonneg _)
  have hK0 : 0 ≤ 14 + 6 / L.sc.eps := by positivity
  have hQ : Real.log (6 * L.sc.x ^ 6 * L.sc.b) + |L.logOm| ≤ (14 + 6 / L.sc.eps) * L.sc.L := by
    have e1 : 6 * (L.sc.L / L.sc.eps) = 6 / L.sc.eps * L.sc.L := by ring
    have e2 : (14 + 6 / L.sc.eps) * L.sc.L = 14 * L.sc.L + 6 / L.sc.eps * L.sc.L := by ring
    linarith
  have hm1 : (1 : ℝ) ≤ D.R.m := by
    have := D.R.two_le_m
    exact_mod_cast (by omega : 1 ≤ D.R.m)
  have hf0 : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have hb0 : 0 ≤ L.sc.b := by linarith
  have hL0 : 0 ≤ L.sc.L := by linarith
  have h1 : (D.R.k : ℝ) * (L.Sc * (Real.log (6 * L.sc.x ^ 6 * L.sc.b) + |L.logOm|)) ≤
      L.sc.b * ((14 + 6 / L.sc.eps) * L.sc.L) := by
    rw [← mul_assoc]
    exact mul_le_mul hkSc hQ hQ0 hb0
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hf0) hm0
  refine le_trans h2 ?_
  have hB0 : L.B0 = (D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L := rfl
  obtain ⟨_, _, _, _, _, _, hQD, _⟩ := S
  have hrd : 1 ≤ D.host.rdE := hQD.2.2.2.2.2.2.1
  have ha1 : 1 ≤ L.sc.a := by
    unfold Scale.a
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ L.sc.x * L.sc.b := mul_le_mul hx1.le hb1 (by norm_num) (by linarith)
  have hLa0 : 0 ≤ L.La := by
    unfold SizeData₂.La
    apply Real.log_nonneg
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ L.sc.a * D.host.rdE := mul_le_mul ha1 hrd (by norm_num) (by linarith)
  have hTaLa : 0 ≤ (D.host.TT.card : ℝ) * L.sc.a * L.La :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hLa0
  have hC0 : 0 ≤ 20 + 6 / L.sc.eps := by positivity
  have hY : 0 ≤ (D.R.f : ℝ) * L.sc.b * L.sc.L := by positivity
  calc (D.R.m : ℝ) * ((D.R.f : ℝ) * (L.sc.b * ((14 + 6 / L.sc.eps) * L.sc.L)))
      = (14 + 6 / L.sc.eps) * ((D.R.m : ℝ) * ((D.R.f : ℝ) * L.sc.b * L.sc.L)) := by ring
    _ ≤ (20 + 6 / L.sc.eps) * ((D.R.m : ℝ) * ((D.R.f : ℝ) * L.sc.b * L.sc.L)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hm0 hY)
    _ ≤ (20 + 6 / L.sc.eps) * ((D.R.m : ℝ) * ((D.R.f : ℝ) * L.sc.b * L.sc.L) * D.R.m) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (mul_nonneg hm0 hY) hm1) hC0
    _ = (20 + 6 / L.sc.eps) * ((D.R.m : ℝ) * L.B0) := by rw [hB0]; ring
    _ ≤ (20 + 6 / L.sc.eps) * ((D.host.TT.card : ℝ) * L.sc.a * L.La + (D.R.m : ℝ) * L.B0) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hTaLa) hC0
end Formalism.MainNotions.DIV.HookProducts.RBCompl3
