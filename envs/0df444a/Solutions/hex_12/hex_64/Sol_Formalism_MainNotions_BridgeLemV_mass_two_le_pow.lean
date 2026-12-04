-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemV.mass_two_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:07:52.115585+00:00
-- url     : https://prove2.me/submissions/d3fc20a4-12ba-4da8-a347-ea1a0cc623e5

import Definitions.hex_fc.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVN
import Definitions.hex_8e.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVL
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_27.hex_55.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CovolumeIntegerLatticeEq
import Definitions.hex_c9.hex_07.Def_Formalism_FlagUnipotentLattices_ArithmeticIdentityEntries
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemV
import Theorems.hex_cf.hex_f8.Thm_Formalism_MainNotions_BridgeLemV_MassTwoBound_holds
import Theorems.hex_66.hex_23.Thm_Formalism_HermitianLattices_Ext_L3_vInv_pos
import Theorems.hex_8a.hex_3b.Thm_Formalism_MainNotions_MassRatioZetaBound_one_le_two_vInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemV
open NumberField Formalism.HermitianLatticesTheory Formalism.HermitianLattices.Ext.L3
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.MainNotions.BridgeLemV
theorem _root_.solution (hK : IsCMUnram K) {Y : ℝ} (hY : 2 ≤ Y) (hv : 2 * vInv K ≤ Y)
    (hf : (fDeg K : ℝ) ≤ Y) :
    mass (Formalism.MainNotions.StandardLattice.stdForm K 2) (Formalism.MainNotions.StandardLattice.stdLat K 2) ≤ Y ^ (22 * fDeg K) := by
  refine (MassTwoBound_holds K hK).trans ?_
  unfold boundTwo
  have hv0 : 0 ≤ vInv K := (vInv_pos K).le
  have hr1 : 1 ≤ 2 * vInv K := Formalism.MainNotions.MassRatioZetaBound.one_le_two_vInv
  have hY0 : 0 ≤ Y := by linarith
  have hf0 : (0 : ℝ) ≤ fDeg K := Nat.cast_nonneg _
  have p1 : (2 : ℝ) ^ fDeg K ≤ Y ^ fDeg K := pow_le_pow_left₀ (by norm_num) hY _
  have p2 : (2 * vInv K) ^ fDeg K ≤ Y ^ fDeg K := pow_le_pow_left₀ (by linarith) hv _
  have hl0 : 0 ≤ Real.log (2 * vInv K) := Real.log_nonneg hr1
  have hl : Real.log (2 * vInv K) ≤ 2 * vInv K :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hL : 1 + (fDeg K : ℝ) * Real.log (2 * vInv K) ≤ Y ^ 3 := by
    have h1 : (fDeg K : ℝ) * Real.log (2 * vInv K) ≤ Y * Y := mul_le_mul hf (hl.trans hv) hl0 hY0
    nlinarith
  have hL0 : 0 ≤ 1 + (fDeg K : ℝ) * Real.log (2 * vInv K) := by positivity
  have p3 : (1 + (fDeg K : ℝ) * Real.log (2 * vInv K)) ^ (2 * fDeg K) ≤ (Y ^ 3) ^ (2 * fDeg K) :=
    pow_le_pow_left₀ hL0 hL _
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hq0 : 0 ≤ vInv K / Real.pi := div_nonneg hv0 (by linarith)
  have hq : vInv K / Real.pi ≤ Y := (div_le_self hv0 hpi).trans (by linarith)
  have p4 : ((vInv K / Real.pi) ^ 2) ^ fDeg K ≤ (Y ^ 2) ^ fDeg K :=
    pow_le_pow_left₀ (pow_nonneg hq0 2) (pow_le_pow_left₀ hq0 hq 2) _
  have he8 : Real.exp 8 ≤ 2 ^ 12 := by
    have e : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc Real.exp 1 ^ 8 ≤ (2.7182818286 : ℝ) ^ 8 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 8
      _ ≤ 2 ^ 12 := by norm_num
  have p5 : Real.exp (2 * Real.pi ^ 2 * fDeg K / 3) ≤ (Y ^ 12) ^ fDeg K := by
    have hpi2 : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    calc Real.exp (2 * Real.pi ^ 2 * fDeg K / 3) ≤ Real.exp ((fDeg K : ℕ) * 8) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ = Real.exp 8 ^ fDeg K := Real.exp_nat_mul 8 _
      _ ≤ (2 ^ 12) ^ fDeg K := pow_le_pow_left₀ (Real.exp_pos 8).le he8 _
      _ ≤ (Y ^ 12) ^ fDeg K := pow_le_pow_left₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hY 12) _
  have q1 := mul_le_mul p1 p2 (pow_nonneg (by linarith) _) (pow_nonneg hY0 _)
  have q2 := mul_le_mul q1 p3 (pow_nonneg hL0 _) (mul_nonneg (pow_nonneg hY0 _) (pow_nonneg hY0 _))
  have q3 := mul_le_mul q2 p4 (pow_nonneg (pow_nonneg hq0 2) _)
    (mul_nonneg (mul_nonneg (pow_nonneg hY0 _) (pow_nonneg hY0 _)) (pow_nonneg (pow_nonneg hY0 3) _))
  have q4 := mul_le_mul q3 p5 (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hY0 _) (pow_nonneg hY0 _))
      (pow_nonneg (pow_nonneg hY0 3) _)) (pow_nonneg (pow_nonneg hY0 2) _))
  refine q4.trans (le_of_eq ?_)
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  ring
end Formalism.MainNotions.BridgeLemV
