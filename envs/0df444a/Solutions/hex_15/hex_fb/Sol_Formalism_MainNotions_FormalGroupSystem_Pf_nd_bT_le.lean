-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nd_bT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:59:57.221913+00:00
-- url     : https://prove2.me/submissions/019bf73e-c4ee-4534-82e5-4d5c417d5a40

import Definitions.hex_68.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdLszLe
import Definitions.hex_1e.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdBNonneg
import Theorems.hex_27.hex_e8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_x_ge
import Theorems.hex_f2.hex_1e.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_nd_b__nonneg_6e3082cd7a74
import Theorems.hex_3d.hex_b8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_k_ge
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hS : Formalism.MainNotions.SizesAt L) (t : D.host.TT) : (L.bT t : ℝ) ≤ 5 / 4 * L.sc.a := by
  have hS' := hS
  unfold Formalism.MainNotions.SizesAt at hS'
  obtain ⟨hN, -, hK, -, -, -, -, -, hLa, -, hBot, -⟩ := hS'
  unfold Formalism.MainNotions.SizeN at hN
  unfold Formalism.MainNotions.SizeK at hK
  unfold Formalism.MainNotions.SizeLa at hLa
  unfold Formalism.MainNotions.SizeBot at hBot
  have hb := hBot t
  unfold Formalism.MainNotions.szNst at hb
  unfold Formalism.MainNotions.szTh at hN hK hLa
  have hx : (1 : ℝ) ≤ L.sc.x := nd_x_ge
  have hx0 : (0 : ℝ) < L.sc.x := by linarith
  have he0 : 0 < L.sc.eps := L.sc.eps_pos
  have he1 : L.sc.eps < 1 / 52 := L.sc.eps_lt
  have hk0 : (0 : ℝ) < (D.R.k : ℝ) := by have := nd_k_ge (D := D); linarith
  have hxe0 : 0 ≤ L.sc.x ^ L.sc.eps := Real.rpow_nonneg hx0.le _
  have hLa0 : 0 ≤ L.LaG := le_trans hxe0 hLa.1
  have hn0 : (0 : ℝ) ≤ (D.R.n : ℝ) := by positivity
  have hkey : (D.R.n : ℝ) * L.sc.x ^ L.sc.eps * L.LaG ≤ (D.R.k : ℝ) := by
    calc (D.R.n : ℝ) * L.sc.x ^ L.sc.eps * L.LaG
        ≤ L.sc.x ^ (2 + 8 * L.sc.eps + L.sc.eps / 100) * L.sc.x ^ L.sc.eps *
            L.sc.x ^ (L.sc.eps + L.sc.eps / 100) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hN.2 hxe0) hLa.2 hLa0
            (mul_nonneg (Real.rpow_nonneg hx0.le _) hxe0)
      _ = L.sc.x ^ (2 + 8 * L.sc.eps + L.sc.eps / 100 + L.sc.eps + (L.sc.eps + L.sc.eps / 100)) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      _ ≤ L.sc.x ^ (9 / 2 + 10 * L.sc.eps - L.sc.eps / 100) :=
          Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ ≤ (D.R.k : ℝ) := hK.1
  have hd1 : L.sc.delta1 ≤ 1 := by
    unfold Scale.delta1
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hd0 : 0 ≤ L.sc.delta1 := by
    unfold Scale.delta1
    exact Real.rpow_nonneg hx0.le _
  have hb' : 0 ≤ L.sc.b' := nd_b'_nonneg
  have hE : 2 * (D.R.n : ℝ) * L.sc.delta1 * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / (D.R.k : ℝ) ≤
      2 * L.sc.b' := by
    rw [div_le_iff₀ hk0]
    nlinarith [mul_le_mul_of_nonneg_left hkey (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd0) hb'),
      mul_le_mul_of_nonneg_right hd1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb') hk0.le)]
  have ha : 0 ≤ L.sc.a := by
    unfold Scale.a Scale.b
    exact mul_nonneg hx0.le (Real.exp_pos _).le
  have hX : 12 / 5 ≤ L.sc.X' := by
    unfold Scale.X'
    have h1' : (1 : ℝ) ≤ L.sc.x ^ (L.sc.eps / 3) := Real.one_le_rpow hx (by linarith)
    first
    | nlinarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ L.sc.x ^ (L.sc.eps / 3) by linarith)]
    | (have h2' := Real.exp_le_exp.mpr h1'; have h3' := Real.exp_one_gt_d9; linarith)
  have hb'a : 3 * L.sc.b' ≤ 5 / 4 * L.sc.a := by
    unfold Scale.b'
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hX ha]
  linarith
end Formalism.MainNotions.FormalGroupSystem.Pf
