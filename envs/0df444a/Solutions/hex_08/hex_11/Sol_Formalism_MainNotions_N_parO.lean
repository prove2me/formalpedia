-- Prove2me | solution 1 for Formalism.MainNotions.N.parO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:18:38.841184+00:00
-- url     : https://prove2.me/submissions/d49e3b04-9e60-4c85-bb71-c788b3e574a1

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_04.hex_55.Thm_Formalism_MainNotions_N_ev_pow
import Theorems.hex_02.hex_4e.Thm_Formalism_MainNotions_N_sizes_basic
import Theorems.hex_6c.hex_57.Thm_Formalism_MainNotions_N_eps_pos
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
namespace Formalism.MainNotions.N
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : Formalism.MainNotions.ArithmeticCylinders.ParO Fm := by
  intro δ hδ
  have heps := eps_pos Fm
  have e1 := ev_pow (4 / δ) 10 8 eps (eps / 2) (by norm_num) heps (by linarith)
  obtain ⟨x0, h0⟩ := (e1.and ((eventually_gt_atTop Fm.x1).and (eventually_ge_atTop 1))).exists_forall_of_atTop
  refine ⟨x0, fun x hx i k => ?_⟩
  obtain ⟨a1, hx1, hx2⟩ := h0 x hx
  have hX := Fm.L_x x i hx1
  have hE := Fm.L_eps x i
  have hs := Fm.sizes x hx1 i
  obtain ⟨-, -, -, hr_hi, hr2, hk1⟩ := sizes_basic (Fm.L x i) hs.1 hs.2.2.1 (by rw [hX]; exact hx2)
  have hG : SizeG (Fm.L x i) := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have g1 : (((Fm.D x i).R.k : ℝ) * Real.exp ((Fm.L x i).sc.x ^ (Fm.L x i).sc.eps)) ^ 8 ≤
      ((Fm.D x i).host.g k : ℝ) := (hG k k).1
  rw [hX] at hr_hi
  rw [hX, hE] at g1
  have hb8 : Real.exp (8 * x ^ eps) ≤ ((Fm.D x i).host.g k : ℝ) := by
    refine le_trans ?_ g1
    have : Real.exp (8 * x ^ eps) = Real.exp (x ^ eps) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (le_mul_of_one_le_left (Real.exp_pos _).le hk1) 8
  have hone : Real.exp (-(x ^ (eps / 2))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg (by linarith) _))
  have h2 : 4 * x ^ 10 ≤ δ * Real.exp (8 * x ^ eps) := by
    have h3 := a1.trans hone
    have hpos := Real.exp_pos (8 * x ^ eps)
    have h4 : 4 / δ * x ^ 10 * Real.exp (-(8 * x ^ eps)) = (4 * x ^ 10) / (δ * Real.exp (8 * x ^ eps)) := by
      rw [Real.exp_neg]; field_simp
    rw [h4, div_le_one (by positivity)] at h3
    exact h3
  calc ((Fm.D x i).R.r : ℝ) ^ 2 ≤ (2 * x ^ 5) ^ 2 := pow_le_pow_left₀ (by linarith) hr_hi 2
    _ = 4 * x ^ 10 := by ring
    _ ≤ δ * Real.exp (8 * x ^ eps) := h2
    _ ≤ δ * ((Fm.D x i).host.g k : ℝ) := mul_le_mul_of_nonneg_left hb8 hδ.le
end Formalism.MainNotions.N
