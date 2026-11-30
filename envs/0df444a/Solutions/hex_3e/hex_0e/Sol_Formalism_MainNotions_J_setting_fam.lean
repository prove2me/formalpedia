-- Prove2me | solution 1 for Formalism.MainNotions.J.setting_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:38:45.642843+00:00
-- url     : https://prove2.me/submissions/ad80a8ae-6fbc-4173-bb44-f6dce72c0bce

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0c.hex_29.Thm_Formalism_MainNotions_J_levelPrime_setting_of_sizes
import Theorems.hex_35.hex_53.Thm_Formalism_MainNotions_J_numsL_wtsL_fam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hT : TuSize Fm) (hDl : DlSize Fm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, product_first_zeroth_parts.HidaSetting (Fm.D x i) u := by
  have key : ∀ X e : ℝ, 256 ≤ X → 0 < e → e < 1 / 52 →
      (4 : ℝ) ≤ X ^ (-(e / 100)) * Real.sqrt (X * X ^ (-(e / 8))) := by
    intro X e hX he he'
    have hX0 : 0 < X := by linarith
    have h1 : X * X ^ (-(e / 8)) = X ^ (1 + -(e / 8)) := by
      rw [Real.rpow_add hX0, Real.rpow_one]
    rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
    have h256 : (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h256]
    calc (256 : ℝ) ^ ((1 : ℝ) / 4) ≤ X ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by norm_num) hX (by norm_num)
      _ ≤ X ^ (-(e / 100) + (1 + -(e / 8)) * (1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  obtain ⟨Cn₀, hCn⟩ := numsL_wtsL_fam Fm hT hDl
  obtain ⟨x2, hx2⟩ := hCn Cn₀ le_rfl 3 le_rfl
  obtain ⟨x3, hx3⟩ := hT
  refine ⟨max (max x2 x3) (max (Fm.x1 + 1) 256), fun x hx i u => ?_⟩
  have hxa : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : Fm.x1 < x := by
    have : Fm.x1 + 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    linarith
  have h256 : (256 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hN, hW⟩ := hx2 x hxa i
  have hTu := (hx3 x hxb i).1
  have hm : 4 ≤ (Fm.D x i).R.m := by
    have S := Fm.sizes x hx1 i
    have hM : SizeM (Fm.L x i) := S.2.1
    unfold SizeM szTh Scale.delta1 at hM
    have hX : (256 : ℝ) ≤ (Fm.L x i).sc.x := by
      rw [Fm.L_x x i hx1]
      exact h256
    have h4 := key _ _ hX (Fm.L x i).sc.eps_pos (Fm.L x i).sc.eps_lt
    exact_mod_cast h4.trans hM.1
  exact levelPrime_setting_of_sizes le_rfl hN hW hTu hm u
end Formalism.MainNotions.J
