-- Prove2me | solution 1 for GlobalTheory.OtherLoss.nums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:02:13.204647+00:00
-- url     : https://prove2.me/submissions/ba1f14da-54dc-4def-9153-02a9c5787cf5

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_b4.hex_9a.Def_Development_AutomorphicArithmetic_OrbitLabellings_TwoPowDvdSubOrAddOneOfOddAddOrderOfHP
import Definitions.hex_9a.hex_d0.Def_Development_AutomorphicArithmetic_OrbitLabellings_SumLogDivCubeLeOfTwoPowDvd
import Definitions.hex_75.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OtherLossSum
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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.OtherLoss
open Formalism.MainNotions.G
namespace GlobalTheory.OtherLoss
theorem _root_.solution {D : D7} {L : SizeData₂ D} (h : SizesAt L) :
    (D.R.k : ℝ) * (L.sc.b' + L.etaSz) ≤ D.R.m * L.sc.b ∧ L.Sc ≤ L.sc.b ∧ L.sc.b' ≤ L.sc.b ∧
    L.sc.X'' D.R.n * L.etaSz ≤ L.sc.b ∧ Nm D ^ 2 ≤ L.etaSz ∧ 4 * Nm D ≤ L.etaSz ∧ L.sc.L ≤ L.etaSz ∧
    (D.R.f : ℝ) * L.etaSz ≤ L.sc.b ∧ 2 * L.sc.x ≤ L.sc.b ∧ (∀ t, (L.bT t : ℝ) ≤ 2 * L.sc.b') ∧
    L.sc.w'' D.R.n ≤ L.sc.b' ∧ 0 < L.sc.w'' D.R.n := by
  obtain ⟨-, -, -, -, -, -, -, -, hLa, hRho, hBot, -, -, hEta, hNodes, hLs, -⟩ := h
  have hx1 := L.sc.one_lt_alt
  have hx : 0 < L.sc.x := lt_trans one_pos hx1
  have hb : 0 < L.sc.b := Real.exp_pos _
  have hb' : 0 < L.sc.b' := div_pos (mul_pos hx hb) (Real.exp_pos _)
  have hL : 1 ≤ L.sc.L := Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
  have hmn := D.R.two_le_m
  have hkn := D.R.m_add_three_le_k
  have hmfn : D.R.m ≤ D.R.f := D.R.m_le_f
  have hm : (1 : ℝ) ≤ D.R.m := by exact_mod_cast (by omega : 1 ≤ D.R.m)
  have hk : (1 : ℝ) ≤ D.R.k := by exact_mod_cast (by omega : 1 ≤ D.R.k)
  have hmk : (D.R.m : ℝ) ≤ D.R.k := by exact_mod_cast (by omega : D.R.m ≤ D.R.k)
  have hf : (1 : ℝ) ≤ D.R.f := by exact_mod_cast (by omega : 1 ≤ D.R.f)
  have hn : (1 : ℝ) ≤ D.R.n := by exact_mod_cast D.R.ord_pos
  have ht : (1 : ℝ) ≤ D.R.t := L.t_win.1
  have hN : (1 : ℝ) ≤ D.R.N D.R.m := by
    exact_mod_cast (by unfold Ranks.N; omega : 1 ≤ D.R.N D.R.m)
  have hη := L.etaSz_pos
  have hS := L.Sc_pos
  have hηm : L.etaSz / D.R.m ≤ L.etaSz := div_le_self hη.le hm

  have hden : (D.R.k : ℝ) ≤ (D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * ((D.R.N D.R.m : ℝ) + D.R.t) * L.sc.L ^ 2 +
      (D.R.k : ℝ) * (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + L.sc.L) := by
    have a1 : 0 ≤ (D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * ((D.R.N D.R.m : ℝ) + D.R.t) * L.sc.L ^ 2 := by positivity
    have a2 : (1 : ℝ) ≤ (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + L.sc.L) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) (by linarith)
    have a3 := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ D.R.k) a2
    rw [← mul_assoc] at a3
    linarith
  have hl1 : szlStar L ≤ D.R.m * L.sc.b / D.R.k :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) hden
  have hl0 : 0 ≤ szlStar L := div_nonneg (by positivity) (by linarith)
  have hl2 : L.sc.b' + L.Sc + L.etaSz ≤ D.R.m * L.sc.b / D.R.k := by
    have := hLs.1
    have a : 0 ≤ L.sc.b / szlStar L := div_nonneg hb.le hl0
    linarith
  have hl3 : (D.R.m : ℝ) * L.sc.b / D.R.k ≤ L.sc.b := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hw : L.sc.w'' D.R.n ≤ L.sc.b' :=
    div_le_self hb'.le (one_le_mul_of_one_le_of_one_le hx1.le hn)
  have hw0 : 0 < L.sc.w'' D.R.n := div_pos hb' (by positivity)
  have hxη : L.sc.x * L.etaSz ≤ L.sc.w'' D.R.n := by
    have a := hEta.2.2.2.1
    rw [le_div_iff₀ hx] at a
    have a2 : L.etaSz ≤ D.R.t * L.etaSz := le_mul_of_one_le_left hη.le ht
    nlinarith
  have hN3 : 4 * (D.R.N D.R.m : ℝ) ^ 3 + 6 ≤ L.etaSz := by
    have := hNodes.2.2.2.1
    linarith
  have a3 : (D.R.N D.R.m : ℝ) ^ 2 ≤ (D.R.N D.R.m : ℝ) ^ 3 := pow_le_pow_right₀ hN (by norm_num)
  have a4 : (D.R.N D.R.m : ℝ) ^ 1 ≤ (D.R.N D.R.m : ℝ) ^ 3 := pow_le_pow_right₀ hN (by norm_num)
  rw [pow_one] at a4
  refine ⟨?_, by linarith, by linarith, ?_, by unfold Nm; linarith, by unfold Nm; linarith, ?_, ?_, ?_, ?_, hw, hw0⟩
  · rw [le_div_iff₀ (by linarith)] at hl2
    nlinarith
  · unfold Scale.X'' Scale.a
    rw [div_mul_eq_mul_div, div_le_iff₀ hw0]
    nlinarith
  · have a := hNodes.2.1
    have a2 : L.sc.L ≤ D.R.k * D.R.t * L.sc.L :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hk ht)
    linarith
  · have a1 := hEta.2.1
    rw [le_div_iff₀ (by positivity)] at a1
    have a2 : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 3 * (D.R.k : ℝ) ^ 3 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) (one_le_pow₀ hk)
    have a3 : (D.R.f : ℝ) * L.etaSz ≤ (D.R.f : ℝ) * L.etaSz * ((D.R.t : ℝ) ^ 3 * (D.R.k : ℝ) ^ 3) :=
      le_mul_of_one_le_right (by positivity) a2
    calc _ ≤ _ := a3
      _ = L.etaSz * ((D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3) := by ring
      _ ≤ _ := a1
  · have : L.sc.x * 2 ≤ L.sc.x * L.etaSz := mul_le_mul_of_nonneg_left (by nlinarith) hx.le
    linarith
  · intro t
    have hLa0 : 0 ≤ L.LaG := le_trans (by positivity) hLa.1
    have hx2 : L.sc.x ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by norm_num)
    have h5 : 0 ≤ L.sc.x ^ szTh L * Real.log L.sc.x * L.LaG / D.R.k :=
      div_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hx1.le)) hLa0) (by linarith)
    unfold SizeRho at hRho
    have h6 : szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k ≤ 1 / 4 := by
      have : 4 * szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k =
        4 * (szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) := by ring
      linarith
    have h7 := hBot t
    have h8 : szNst L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / D.R.k =
      (szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) * L.sc.b' := by ring
    have h9 := mul_le_mul_of_nonneg_right h6 hb'.le
    linarith
end GlobalTheory.OtherLoss
