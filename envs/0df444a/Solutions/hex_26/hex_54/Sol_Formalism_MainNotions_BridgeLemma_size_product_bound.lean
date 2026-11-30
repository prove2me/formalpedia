-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.size_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:41:11.591601+00:00
-- url     : https://prove2.me/submissions/c3581c48-b890-46d8-bb8c-e943499a4fe0

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open scoped ENNReal
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) {K Cb secondBesselConstant Cn CM e θ gain Q : ℝ}
    (hK : 0 ≤ K) (hCB2 : 1 ≤ secondBesselConstant) (hCn : 0 ≤ Cn) (hCM : 0 ≤ CM) (he0 : 0 ≤ e) (he : e ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ large₂.sc.b ^ (Cn * (D.R.m : ℝ) ^ 2)) (hgain : 0 ≤ gain) (hQ : 0 ≤ Q) :
    gain * large₂.sc.b ^ (K * (D.R.m : ℝ) ^ 4 * (D.R.f : ℝ)) * Real.exp (Cb * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) *
        secondBesselConstant ^ (D.R.f * (D.R.rS + 1)) *
        (θ ^ (2 * D.R.f) * large₂.sc.b ^ (CM * (D.R.m : ℝ) ^ 2 * (D.R.f : ℝ)) * ((1 + e) * Q)) ≤
      gain * Real.exp ((K + Cb + Real.log secondBesselConstant + 2 * Cn + CM + 1) * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) * Q := by
  have hb : ∀ t : ℝ, large₂.sc.b ^ t = Real.exp (large₂.sc.L * t) := fun t => by unfold Scale.b; rw [Real.exp_mul]
  have hL1 : 1 ≤ large₂.sc.L := by
    unfold Scale.L; exact Real.one_le_rpow large₂.sc.one_lt_alt.le large₂.sc.eps_pos.le
  have hL0 : 0 ≤ large₂.sc.L := by linarith
  have hm2 : (2 : ℝ) ≤ (D.R.m : ℝ) := by exact_mod_cast D.R.two_le_m
  have hm1 : (1 : ℝ) ≤ (D.R.m : ℝ) := by linarith
  have hf1 : (1 : ℝ) ≤ (D.R.f : ℝ) := by
    have : 1 ≤ D.R.f := by
      have h1 : 0 < D.R.n := D.R.ord_pos
      have h2 : D.R.f = 2 * D.R.n := rfl
      omega
    exact_mod_cast this
  have hf0 : (0 : ℝ) ≤ (D.R.f : ℝ) := by linarith
  set y : ℝ := (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L with hy
  have hm45 : (D.R.m : ℝ) ^ 4 ≤ (D.R.m : ℝ) ^ 5 := pow_le_pow_right₀ hm1 (by norm_num)
  have hm25 : (D.R.m : ℝ) ^ 2 ≤ (D.R.m : ℝ) ^ 5 := pow_le_pow_right₀ hm1 (by norm_num)
  have hm15 : (D.R.m : ℝ) ≤ (D.R.m : ℝ) ^ 5 := by
    calc (D.R.m : ℝ) = (D.R.m : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hm1 (by norm_num)
  have y4 : (D.R.m : ℝ) ^ 4 * (D.R.f : ℝ) * large₂.sc.L ≤ y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm45 hf0) hL0
  have y2 : (D.R.m : ℝ) ^ 2 * (D.R.f : ℝ) * large₂.sc.L ≤ y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm25 hf0) hL0
  have y1 : 1 ≤ y := by
    have h5 : (1 : ℝ) ≤ (D.R.m : ℝ) ^ 5 := one_le_pow₀ hm1
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ y := mul_le_mul (mul_le_mul h5 hf1 (by norm_num) (by linarith)) hL1 (by norm_num) (by positivity)
  have F1 : large₂.sc.b ^ (K * (D.R.m : ℝ) ^ 4 * (D.R.f : ℝ)) ≤ Real.exp (K * y) := by
    rw [hb]; apply Real.exp_le_exp.2
    calc large₂.sc.L * (K * (D.R.m : ℝ) ^ 4 * (D.R.f : ℝ)) = K * ((D.R.m : ℝ) ^ 4 * (D.R.f : ℝ) * large₂.sc.L) := by ring
      _ ≤ K * y := mul_le_mul_of_nonneg_left y4 hK
  have F4b : large₂.sc.b ^ (CM * (D.R.m : ℝ) ^ 2 * (D.R.f : ℝ)) ≤ Real.exp (CM * y) := by
    rw [hb]; apply Real.exp_le_exp.2
    calc large₂.sc.L * (CM * (D.R.m : ℝ) ^ 2 * (D.R.f : ℝ)) = CM * ((D.R.m : ℝ) ^ 2 * (D.R.f : ℝ) * large₂.sc.L) := by ring
      _ ≤ CM * y := mul_le_mul_of_nonneg_left y2 hCM
  have hr : ((D.R.rS + 1 : ℕ) : ℝ) ≤ (D.R.m : ℝ) := by
    have : D.R.rS + 1 ≤ D.R.m := by
      have := D.R.two_le_m
      unfold Ranks.rS; omega
    exact_mod_cast this
  have F3 : secondBesselConstant ^ (D.R.f * (D.R.rS + 1)) ≤ Real.exp (Real.log secondBesselConstant * y) := by
    have hlog : 0 ≤ Real.log secondBesselConstant := Real.log_nonneg hCB2
    conv_lhs => rw [← Real.exp_log (show 0 < secondBesselConstant by linarith)]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hn : ((D.R.f * (D.R.rS + 1) : ℕ) : ℝ) ≤ y := by
      push_cast
      have h1 : (D.R.f : ℝ) * ((D.R.rS : ℝ) + 1) ≤ (D.R.f : ℝ) * (D.R.m : ℝ) ^ 5 := by
        apply mul_le_mul_of_nonneg_left _ hf0
        have : ((D.R.rS : ℝ) + 1) ≤ (D.R.m : ℝ) := by exact_mod_cast hr
        linarith
      have h2 : (D.R.f : ℝ) * (D.R.m : ℝ) ^ 5 ≤ y := by
        rw [hy]
        have : 0 ≤ (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) := by positivity
        nlinarith
      linarith
    calc ((D.R.f * (D.R.rS + 1) : ℕ) : ℝ) * Real.log secondBesselConstant ≤ y * Real.log secondBesselConstant := mul_le_mul_of_nonneg_right hn hlog
      _ = Real.log secondBesselConstant * y := by ring
  have F4a : θ ^ (2 * D.R.f) ≤ Real.exp (2 * Cn * y) := by
    calc θ ^ (2 * D.R.f) ≤ (large₂.sc.b ^ (Cn * (D.R.m : ℝ) ^ 2)) ^ (2 * D.R.f) := pow_le_pow_left₀ hθ0 hθ _
      _ = Real.exp (((2 * D.R.f : ℕ) : ℝ) * (large₂.sc.L * (Cn * (D.R.m : ℝ) ^ 2))) := by rw [hb, ← Real.exp_nat_mul]
      _ ≤ Real.exp (2 * Cn * y) := by
          apply Real.exp_le_exp.2
          push_cast
          calc 2 * (D.R.f : ℝ) * (large₂.sc.L * (Cn * (D.R.m : ℝ) ^ 2)) =
                2 * Cn * ((D.R.m : ℝ) ^ 2 * (D.R.f : ℝ) * large₂.sc.L) := by ring
            _ ≤ 2 * Cn * y := mul_le_mul_of_nonneg_left y2 (by positivity)
  have F4c : 1 + e ≤ Real.exp y := by
    have := Real.add_one_le_exp y
    linarith
  have e5 : Cb * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L = Cb * y := by rw [hy]; ring
  have e6 : (K + Cb + Real.log secondBesselConstant + 2 * Cn + CM + 1) * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L =
      K * y + Cb * y + Real.log secondBesselConstant * y + (2 * Cn * y + CM * y + y) := by rw [hy]; ring
  rw [e5, e6, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  have hb0 : ∀ t : ℝ, 0 ≤ large₂.sc.b ^ t := fun t => by rw [hb]; positivity
  calc gain * large₂.sc.b ^ (K * (D.R.m : ℝ) ^ 4 * (D.R.f : ℝ)) * Real.exp (Cb * y) * secondBesselConstant ^ (D.R.f * (D.R.rS + 1)) *
        (θ ^ (2 * D.R.f) * large₂.sc.b ^ (CM * (D.R.m : ℝ) ^ 2 * (D.R.f : ℝ)) * ((1 + e) * Q))
      ≤ gain * Real.exp (K * y) * Real.exp (Cb * y) * Real.exp (Real.log secondBesselConstant * y) *
        (Real.exp (2 * Cn * y) * Real.exp (CM * y) * (Real.exp y * Q)) := by
        have := hb0 (K * (D.R.m : ℝ) ^ 4 * (D.R.f : ℝ))
        have := hb0 (CM * (D.R.m : ℝ) ^ 2 * (D.R.f : ℝ))
        gcongr
    _ = gain * (Real.exp (K * y) * Real.exp (Cb * y) * Real.exp (Real.log secondBesselConstant * y) *
        (Real.exp (2 * Cn * y) * Real.exp (CM * y) * Real.exp y)) * Q := by ring
end Formalism.MainNotions.BridgeLemma
