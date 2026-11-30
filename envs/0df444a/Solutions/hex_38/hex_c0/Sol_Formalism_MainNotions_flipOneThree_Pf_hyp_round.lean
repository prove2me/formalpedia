-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.hyp_round
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:32:22.522455+00:00
-- url     : https://prove2.me/submissions/51c9987a-1695-4f4e-898e-e0b034663043

import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
import Theorems.hex_8c.hex_6a.Thm_Formalism_MainNotions_flipOneThree_Pf_La_round
import Theorems.hex_56.hex_9e.Thm_Formalism_MainNotions_flipOneThree_Pf_r12
import Theorems.hex_8e.hex_cb.Thm_Formalism_MainNotions_flipOneThree_Pf_r15
import Theorems.hex_79.hex_78.Thm_Formalism_MainNotions_flipOneThree_Pf_r16
import Theorems.hex_e1.hex_34.Thm_Formalism_MainNotions_flipOneThree_Pf_rde
import Theorems.hex_4d.hex_85.Thm_Formalism_MainNotions_flipOneThree_Pf_rband
import Theorems.hex_60.hex_fa.Thm_Formalism_MainNotions_flipOneThree_Pf_r19
import Theorems.hex_4f.hex_a9.Thm_Formalism_MainNotions_flipOneThree_Pf_r22
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_14.hex_e3.Thm_Formalism_MainNotions_flipOneThree_Pf_logs_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {K : Cst} (hK : K.Pos) {CH : ℝ} (hCH : K.TM ≤ CH) {X : Dat} (h : X.Hyp K.C₀ CH) (B : Base K CH X) :
    HypI K.C₀ K.CH X.p X.n' X.m X.TT X.G' X.N₁ X.Y (X.Yb / 2) (X.a : ℝ) X.b' X.bl X.bu X.ccl X.Dp X.cStar := by
  obtain ⟨hY, hp, hev, hseg2, hgap, hN1, hm, hLa8, hb, hbl, hbu, hIb1, hIb2, hYb, hk2, hab, hde, hpab, hkLa, hband,
    hccl, hD, hcs, hsize⟩ := h
  obtain ⟨l1, l2, l3⟩ := La_round hK B
  obtain ⟨-, -, g3, g4⟩ := logs_of B
  have hCH1 : 0 < K.CH := hK.2.1
  have hCH4 : 4 * K.CH + 1 ≤ CH := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hCH
  have h108 : (108 : ℝ) ≤ CH :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hCH
  have hYb0 : 0 ≤ X.Yb := by linarith
  have hN0 : (0 : ℝ) ≤ (X.TT.card : ℝ) := by positivity
  have hk5 : (5 : ℝ) ≤ (X.m : ℝ) + 1 := B.hk5
  have hk0 : (0 : ℝ) < (X.m : ℝ) + 1 := by linarith
  have hLa1 : 1 ≤ LaI K.C₀ X.N₁ X.ar := B.hLa1
  have hLa'0 : 0 ≤ LaI K.C₀ X.N₁ X.a := by linarith
  have hN1r : (1 : ℝ) ≤ (X.N₁ : ℝ) := B.hN1
  have hY0 : 0 ≤ X.Y := by linarith
  have hdd : deI K.CH K.C₀ X.m X.N₁ X.a X.b' X.bl X.bu + 1 / ((X.m : ℝ) + 1) ≤
      deI CH K.C₀ X.m X.N₁ X.ar X.b' X.bl X.bu := by
    unfold deI
    exact rde CH K.CH X.N₁ _ _ _ _ hCH1.le (by linarith) hN1r hLa1 l2 hk0
  have hk1 : 0 < 1 / ((X.m : ℝ) + 1) := by positivity
  have hde0 : 0 ≤ deI K.CH K.C₀ X.m X.N₁ X.a X.b' X.bl X.bu := by
    unfold deI
    have : 0 ≤ X.bu - X.bl := by linarith
    positivity
  have hde6 : deI K.CH K.C₀ X.m X.N₁ X.a X.b' X.bl X.bu < 1 / 6 := by linarith
  have hka : (X.m : ℝ) + 1 ≤ X.ar := by
    have h1 : (X.m : ℝ) + 1 ≤ X.p := B.hkp
    have h2 := le_mul_of_one_le_right (by linarith [B.hp25] : (0 : ℝ) ≤ X.p) (by linarith [B.hb8] : (1 : ℝ) ≤ X.b')
    linarith [B.hpa]
  refine ⟨hY, hp, hev, hseg2, hgap, hN1, hm, by linarith, hb, hbl, hbu, ?_, hIb2, by linarith, ?_, ?_, hde6, ?_, ?_,
    ?_, ?_, ?_, hcs, ?_⟩
  · exact r12 _ _ _ _ _ _ _ hYb0 hN0 hb.le hk0 l2 hIb1
  · exact r15 _ _ _ _ _ hYb0 hN0 l2 hk2
  · exact r16 _ _ _ _ _ _ _ _ _ _ _ hk0.le hY0 hYb0 hN0 hb B.haa l3 hab
  · exact lt_of_lt_of_le hpab (div_le_div_of_nonneg_right B.haa hb.le)
  · exact r19 CH _ _ _ _ _ hCH1.le (by linarith) hN0 hLa'0 l2 hkLa
  · intro d hd hc
    exact hband d hd (rband _ _ _ _ _ _ _ hb hk0 hka B.haa B.haa1.le hde0 hde6 hdd hc)
  · have : LaI K.C₀ X.N₁ X.ar * X.b' / ((X.m : ℝ) + 1) ≤ LaI K.C₀ X.N₁ X.a * X.b' / ((X.m : ℝ) + 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l1 hb.le) hk0.le
    linarith
  · have hG : (0 : ℝ) ≤ (X.TT.card : ℝ) * X.Y ^ 2 * ((X.N₁ : ℝ) ^ 5 + ((X.m : ℝ) + 1) ^ 3) := by positivity
    have := r22 CH K.CH _ _ _ _ hCH1.le (by linarith) hG (by linarith [B.hL1]) g4
      (by calc CH * ((X.TT.card : ℝ) * X.Y ^ 2 * ((X.N₁ : ℝ) ^ 5 + ((X.m : ℝ) + 1) ^ 3)) * Real.logb X.p X.ar
            = CH * (X.TT.card : ℝ) * X.Y ^ 2 * ((X.N₁ : ℝ) ^ 5 + ((X.m : ℝ) + 1) ^ 3) * Real.logb X.p X.ar := by ring
          _ ≤ (X.Dp : ℝ) := hD)
    calc K.CH * (X.TT.card : ℝ) * X.Y ^ 2 * ((X.N₁ : ℝ) ^ 5 + ((X.m : ℝ) + 1) ^ 3) * Real.logb X.p X.a
        = K.CH * ((X.TT.card : ℝ) * X.Y ^ 2 * ((X.N₁ : ℝ) ^ 5 + ((X.m : ℝ) + 1) ^ 3)) * Real.logb X.p X.a := by ring
      _ ≤ (X.Dp : ℝ) := this
  · have hG : (0 : ℝ) ≤ ((X.m : ℝ) + 1) ^ 3 * X.TT.card * ((X.p : ℝ) ^ X.G') ^ 4 *
        ((X.cStar : ℝ) + X.TT.card * X.ccl + X.n' * X.ccl) * X.Y := by positivity
    have := mul_le_mul_of_nonneg_right (by linarith : K.CH ≤ CH) hG
    calc K.CH * ((X.m : ℝ) + 1) ^ 3 * X.TT.card * ((X.p : ℝ) ^ X.G') ^ 4 *
          ((X.cStar : ℝ) + X.TT.card * X.ccl + X.n' * X.ccl) * X.Y
        = K.CH * (((X.m : ℝ) + 1) ^ 3 * X.TT.card * ((X.p : ℝ) ^ X.G') ^ 4 *
          ((X.cStar : ℝ) + X.TT.card * X.ccl + X.n' * X.ccl) * X.Y) := by ring
      _ ≤ CH * (((X.m : ℝ) + 1) ^ 3 * X.TT.card * ((X.p : ℝ) ^ X.G') ^ 4 *
          ((X.cStar : ℝ) + X.TT.card * X.ccl + X.n' * X.ccl) * X.Y) := this
      _ = CH * ((X.m : ℝ) + 1) ^ 3 * X.TT.card * ((X.p : ℝ) ^ X.G') ^ 4 *
          ((X.cStar : ℝ) + X.TT.card * X.ccl + X.n' * X.ccl) * X.Y := by ring
      _ ≤ X.b' := hsize
end Formalism.MainNotions.flipOneThree.Pf
