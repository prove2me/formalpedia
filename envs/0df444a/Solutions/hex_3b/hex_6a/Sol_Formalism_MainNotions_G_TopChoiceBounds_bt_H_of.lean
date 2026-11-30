-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bt_H_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:22:32.889143+00:00
-- url     : https://prove2.me/submissions/18c54de0-da02-40a0-8151-8aa4888e4d7f

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_05.hex_bb.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_a
import Theorems.hex_d9.hex_ea.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_k
import Theorems.hex_fb.hex_36.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_pw
import Theorems.hex_08.hex_db.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_sq
import Theorems.hex_77.hex_a4.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_loga
import Theorems.hex_10.hex_20.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_q
import Theorems.hex_5f.hex_4d.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_48
import Theorems.hex_38.hex_ba.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_bt_48__e197ae3c2fef
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a2.hex_4c.Thm_Formalism_MainNotions_J_delta1_le_one
import Theorems.hex_5c.hex_64.Thm_Formalism_MainNotions_J_delta1_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (L : SizeData₂ D) (K : Consts) (hK : K.Nonneg) (Ce : ℝ) (hCe : 0 < Ce) (hsz : SizesAt L)
    (hA : ∀ de x : ℝ, 0 < de → de ≤ 1 → 3 ≤ x →
      (goodG' (rG L.sc) de (hG L.sc) x : ℝ) ≤ Ce * Real.log x / de ∧
      (orbitWindowCount (rG L.sc) de (hG L.sc) x : ℝ) ≤ Ce * Real.log x ∧
      (orbitWindowCount (rG L.sc) de (hG L.sc) x : ℝ) ≤ 20 * (goodG' (rG L.sc) de (hG L.sc) x : ℝ) * de ∧
      ∀ (n' : ℕ) (TT : Finset (Fin n')) (L₂ K : ℕ), 3 * goodG' (rG L.sc) de (hG L.sc) x ≤ n' →
        IsGoodOrbit n' TT L₂ K (rG L.sc) de (hG L.sc) x →
        (n' : ℝ) * de / (Ce * Real.log x) ≤ TT.card ∧ (TT.card : ℝ) ≤ 40 * n' * de)
    (hB : ∀ n' : ℕ, L.sc.x ^ (L.sc.eps / 4) ≤ (n' : ℝ) → 3 * Gp L.sc ≤ n')
    (n1 : 48 ≤ L.sc.x ^ (L.sc.eps / 2)) (n2 : 26 * Real.log L.sc.x ≤ L.sc.x ^ (L.sc.eps / 2))
    (n3 : Ce * Real.log L.sc.x ≤ L.sc.x ^ (L.sc.eps / 24))
    (n4 : (rG L.sc : ℝ) ≤ L.sc.x ^ (L.sc.eps / 2)) (n4' : K.DI ≤ L.sc.x ^ (L.sc.eps / 2))
    (n4'' : K.kappaThresholdTwo ≤ L.sc.x ^ (L.sc.eps / 2)) (n5 : 3 / 2 ≤ L.sc.x ^ (L.sc.eps / 4))
    (n6 : K.La ≤ L.sc.x ^ (1 / 2 : ℝ)) (n6' : Ce * Real.log L.sc.x ≤ L.sc.x ^ (1 / 2 : ℝ))
    (n7 : 120 * (Ce * Real.log L.sc.x) ≤ L.sc.x) (n8 : 37 * Real.log L.sc.x ≤ L.sc.x ^ (L.sc.eps / 3))
    (n9 : 3 ≤ L.sc.x) : bt_H D L K Ce (Real.exp (L.sc.x ^ (L.sc.eps / 2))) := by
  obtain ⟨hN, _, hKk, _, _, _, _, _, hLaS, hRho, hBot, _, _, _, _, _, hDel, _⟩ := hsz
  obtain ⟨hLa0, _⟩ := hK
  have hx1 := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith only [hx1]
  have he := L.sc.eps_pos
  have he2 := L.sc.eps_lt
  have hlx : 0 < Real.log L.sc.x := Real.log_pos hx1
  have hδ0 := J.delta1_pos L.sc
  have hδ1 := J.delta1_le_one L.sc
  obtain ⟨hG', hN1, _, hcnt⟩ := hA L.sc.delta1 L.sc.x hδ0 hδ1 n9
  have hk5 := bt_k D
  generalize hy : L.sc.x ^ (L.sc.eps / 2) = y at *
  have hyS : y ≤ Real.exp y := by linarith only [Real.add_one_le_exp y]
  have hy2 : y ^ 2 = L.sc.x ^ L.sc.eps := by rw [← hy]; exact bt_sq hx0.le _
  have hmono : ∀ E : ℝ, E ≤ L.sc.eps / 2 → L.sc.x ^ E ≤ y := by
    intro E hE
    rw [← hy]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le hE
  have hkx : (D.R.k : ℝ) ≤ L.sc.x ^ (5 : ℝ) := by
    refine le_trans hKk.2 (Real.rpow_le_rpow_of_exponent_le hx1.le ?_)
    unfold szTh
    linarith only [he2]
  have hla := bt_loga L.sc
  have hde : 1 / L.sc.delta1 = L.sc.x ^ (L.sc.eps / 8) := by
    unfold Scale.delta1
    rw [Real.rpow_neg hx0.le, one_div, inv_inv]
  have hy48 : 48 * y ≤ y ^ 2 := bt_48 n1
  have hN1' : (N1 L.sc : ℝ) ≤ Ce * Real.log L.sc.x := hN1
  have hN10 : (0 : ℝ) ≤ (N1 L.sc : ℝ) := Nat.cast_nonneg _
  refine ⟨by linarith only [n1, hyS], mul_pos hCe hlx, ?_, ?_, ?_, ?_, by linarith only [n4, hyS], ?_, ?_, ?_, ?_,
    by linarith only [n4', hyS], by linarith only [n4'', hyS], ?_, ?_, ?_, ?_, hN1', ?_, ?_⟩
  ·
    have := hmono (L.sc.eps / 24) (by linarith only [he])
    linarith only [this, n3, hyS]
  · rw [hde]
    have := hmono (L.sc.eps / 8) (by linarith only [he])
    linarith only [this, hyS]
  · exact le_trans hkx (bt_pw hx0 (by linarith only [n2, hlx]))
  · refine le_trans hN.2 (bt_pw hx0 ?_)
    unfold szTh
    have : (2 + 8 * L.sc.eps + L.sc.eps / 100) * Real.log L.sc.x ≤ 3 * Real.log L.sc.x :=
      mul_le_mul_of_nonneg_right (by linarith only [he2]) hlx.le
    linarith only [this, n2, hlx]
  ·
    rw [hla, ← hy2]
    have h3 := Real.pow_div_factorial_le_exp y (by linarith only [n1]) 3
    have h6 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6] at h3
    have h4 : 48 * y ^ 2 ≤ y ^ 3 := bt_48' n1
    linarith only [h3, h4, hy48, n2, hlx, n1]
  ·
    unfold cG
    rw [L.Sc_eq]
    have a1 : (16 : ℝ) ≤ Real.exp (y / 3) := by linarith only [Real.add_one_le_exp (y / 3), n1]
    have a2 : (D.R.k : ℝ) ≤ Real.exp (y / 3) := le_trans hkx (bt_pw hx0 (by linarith only [n2, hlx]))
    have hD0 : (0 : ℝ) ≤ (D.s.Del : ℝ) := le_trans (by positivity) hDel.1
    have a3 : (D.s.Del : ℝ) ≤ Real.exp (y / 3) := by
      rcases hD0.eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · rw [← Real.exp_log h0]
        apply Real.exp_le_exp.2
        refine le_trans hDel.2.2.1 ?_
        have hq : (L.sc.x ^ (L.sc.eps / 4)) ^ 2 = y := by
          rw [← hy, ← bt_sq hx0.le (L.sc.eps / 2)]
          congr 2
          ring
        exact bt_q hq n5
    have e : Real.exp y = Real.exp (y / 3) * Real.exp (y / 3) * Real.exp (y / 3) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    have := mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a3 hD0 (by positivity)
    linarith only [this]
  · exact bt_pw hx0 (by unfold Scale.A; linarith only [n2])
  ·
    unfold Scale.X'
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have g1 : (Gp L.sc : ℝ) ≤ L.sc.x ^ (L.sc.eps / 24) * L.sc.x ^ (L.sc.eps / 8) := by
      have : (Gp L.sc : ℝ) ≤ Ce * Real.log L.sc.x / L.sc.delta1 := hG'
      rw [div_eq_mul_one_div, hde] at this
      exact le_trans this (mul_le_mul_of_nonneg_right n3 (by positivity))
    have g2 := mul_le_mul_of_nonneg_right g1 (Real.rpow_nonneg hx0.le (L.sc.eps / 3))
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0] at g2
    have e : L.sc.eps / 24 + L.sc.eps / 8 + L.sc.eps / 3 = L.sc.eps / 2 := by ring
    rw [e, hy] at g2
    exact g2
  ·
    rw [← Real.exp_nat_mul]
    unfold Scale.b' Scale.a Scale.b Scale.L Scale.X'
    rw [le_div_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have h1 : Real.exp (((20 : ℕ) : ℝ) * y + L.sc.x ^ (L.sc.eps / 3)) ≤ Real.exp (L.sc.x ^ L.sc.eps) := by
      apply Real.exp_le_exp.2
      have := hmono (L.sc.eps / 3) (by linarith only [he])
      rw [← hy2]
      push_cast
      linarith only [this, hy48, n1]
    have h2 : Real.exp (L.sc.x ^ L.sc.eps) ≤ L.sc.x * Real.exp (L.sc.x ^ L.sc.eps) :=
      le_mul_of_one_le_left (Real.exp_pos _).le hx1.le
    exact le_trans h1 h2
  ·
    unfold La
    generalize hz : L.sc.x ^ (1 / 2 : ℝ) = z at *
    have hz2 : z ^ 2 = L.sc.x := by
      rw [← hz]
      have := bt_sq hx0.le 1
      rwa [Real.rpow_one] at this
    have hz0 : 0 ≤ z := by rw [← hz]; positivity
    have hN1z : (N1 L.sc : ℝ) ≤ z := le_trans hN1' n6'
    have hlaz : Real.log L.sc.a ≤ 2 * z ^ 2 := by
      rw [hla, hz2]
      have h1 := Real.log_le_self hx0.le
      have h2 : L.sc.x ^ L.sc.eps ≤ L.sc.x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [he2])
      rw [Real.rpow_one] at h2
      linarith only [h1, h2]
    have hla0 : 0 ≤ Real.log L.sc.a := Real.log_nonneg (bt_a L.sc).le
    have h1 : (N1 L.sc : ℝ) * (K.La * (N1 L.sc : ℝ) ^ 2 * Real.log L.sc.a) ≤ z * (z * z ^ 2 * (2 * z ^ 2)) :=
      mul_le_mul hN1z (mul_le_mul (mul_le_mul n6 (pow_le_pow_left₀ hN10 hN1z 2) (by positivity) hz0) hlaz hla0
        (by positivity)) (by positivity) hz0
    have h2 : L.sc.x ^ (4 : ℝ) ≤ (D.R.k : ℝ) := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1.le ?_) hKk.1
      unfold szTh
      linarith only [he]
    have h3 : L.sc.x ^ (4 : ℝ) = z ^ 8 := by
      rw [← hz2]
      have : ((4 : ℝ)) = ((4 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
      ring
    have h4 : 2 * z ^ 6 ≤ z ^ 8 := by
      have : z ^ 8 = z ^ 2 * z ^ 6 := by ring
      rw [this, hz2]
      exact mul_le_mul_of_nonneg_right (by linarith only [n9]) (by positivity)
    have h5 : z * (z * z ^ 2 * (2 * z ^ 2)) = 2 * z ^ 6 := by ring
    linarith only [h1, h2, h3, h4, h5]
  ·
    unfold Scale.p0
    have h1 : L.sc.x ^ (1 / 2 : ℝ) ≤ L.sc.x ^ Scale.A :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by unfold Scale.A; norm_num)
    have h2 : (1 : ℝ) ≤ (D.R.k : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hk5])
    have h3 := le_mul_of_one_le_left (Real.rpow_nonneg hx0.le Scale.A) h2
    linarith only [hN1', n6', h1, h3]
  ·
    unfold Scale.p0 Scale.X' Scale.A
    have h1 : (D.R.k : ℝ) ^ 2 ≤ L.sc.x ^ (10 : ℝ) := by
      have := pow_le_pow_left₀ (by linarith only [hk5]) hkx 2
      have e : (L.sc.x ^ (5 : ℝ)) ^ 2 = L.sc.x ^ (10 : ℝ) := by
        have := bt_sq hx0.le 10
        rw [← this]
        norm_num
      rwa [e] at this
    have h2 : 120 * (Ce * Real.log L.sc.x) * ((D.R.k : ℝ) ^ 2 * L.sc.x ^ (26 : ℝ)) ≤
        L.sc.x ^ (1 : ℝ) * (L.sc.x ^ (10 : ℝ) * L.sc.x ^ (26 : ℝ)) := by
      rw [Real.rpow_one]
      exact mul_le_mul n7 (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity) hx0.le
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0] at h2
    refine le_trans h2 (bt_pw hx0 ?_)
    norm_num
    linarith only [n8]
  ·
    intro t
    refine le_trans (hBot t) ?_
    have hb0 : 0 ≤ L.sc.b' := by unfold Scale.b' Scale.X'; have := bt_a L.sc; positivity
    have hLaG : 0 ≤ L.LaG := le_trans (by positivity) hLaS.1
    have hk0 : (0 : ℝ) < (D.R.k : ℝ) := by linarith only [hk5]
    have h2 : 0 ≤ L.sc.x ^ szTh L * Real.log L.sc.x * L.LaG / D.R.k := by positivity
    have h3 : L.sc.x ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by norm_num)
    have h4 : szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k ≤ 1 := by
      unfold SizeRho at hRho
      have e : 4 * szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k = 4 * (szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) := by
        ring
      have h5 : 0 ≤ szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k := by unfold szNst; positivity
      linarith only [hRho, e, h2, h3, h5]
    have e : szNst L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / D.R.k =
        (szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) * L.sc.b' := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right h4 hb0
    linarith only [this]
  · intro n' TT hn hg
    exact hcnt n' TT _ _ (hB n' hn) hg
end Formalism.MainNotions.G.TopChoiceBounds
