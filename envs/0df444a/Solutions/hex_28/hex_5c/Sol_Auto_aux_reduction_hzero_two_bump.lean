-- Prove2me | solution 1 for Auto.aux_reduction_hzero_two_bump
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:48:28.45602+00:00
-- url     : https://prove2.me/submissions/8796889f-e3a6-4ef6-acbb-2055d645b139

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_54.hex_e6.Thm_Auto_aux_reduction_two_bump_constant
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_8c.hex_10.Thm_Auto_twoBumpEstimate


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (x y s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) s (x - p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t (y - p)) ≤
      (2 : ℝ) ^ (6 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max s t) (x - y) := by
  have hC : C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) :=
    aux_reduction_two_bump_constant.le
  have hN : 1 < (7 / 6 : ℝ) := by norm_num
  have hnon (p : ℝ) : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) s (x - p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t (y - p) :=
    mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hs)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht)
  by_cases hts : t ≤ s
  · have htwo := twoBumpEstimate x y s t (7 / 6 : ℝ) (7 / 6 : ℝ)
      hs ht hts hN hN
    have hint : 0 ≤ ∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) s (x - p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t (y - p) := integral_nonneg hnon
    rw [max_eq_left hts]
    calc
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) s (x - p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t (y - p)) ≤
          |∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) s (x - p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t (y - p)| := le_abs_self _
      _ ≤ C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) *
          scaledBracketBumpReal (min (7 / 6 : ℝ) (7 / 6 : ℝ)) s (x - y) := htwo
      _ ≤ (2 : ℝ) ^ (6 : ℕ) * scaledBracketBumpReal (7 / 6 : ℝ) s (x - y) := by
        norm_num at hC ⊢
        exact mul_le_mul_of_nonneg_right hC
          (aux_scaledBracketBumpReal_nonneg _ _ _ hs)
  · have hst : s ≤ t := le_of_not_ge hts
    have htwo := twoBumpEstimate y x t s (7 / 6 : ℝ) (7 / 6 : ℝ)
      ht hs hst hN hN
    have hswap :
        (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) s (x - p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t (y - p)) =
        ∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t (y - p) *
          scaledBracketBumpReal (7 / 6 : ℝ) s (x - p) := by
      apply integral_congr_ae
      filter_upwards [] with p
      ring
    rw [hswap, max_eq_right hst]
    calc
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t (y - p) *
          scaledBracketBumpReal (7 / 6 : ℝ) s (x - p)) ≤
          |∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t (y - p) *
            scaledBracketBumpReal (7 / 6 : ℝ) s (x - p)| := le_abs_self _
      _ ≤ C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) *
          scaledBracketBumpReal (min (7 / 6 : ℝ) (7 / 6 : ℝ)) t (y - x) := htwo
      _ = C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) *
          scaledBracketBumpReal (7 / 6 : ℝ) t (x - y) := by
        rw [show min (7 / 6 : ℝ) (7 / 6 : ℝ) = 7 / 6 by norm_num]
        congr 1
        rw [show y - x = -(x - y) by ring, aux_scaledBracketBumpReal_neg]
      _ ≤ (2 : ℝ) ^ (6 : ℕ) * scaledBracketBumpReal (7 / 6 : ℝ) t (x - y) := by
        norm_num at hC ⊢
        exact mul_le_mul_of_nonneg_right hC
          (aux_scaledBracketBumpReal_nonneg _ _ _ ht)
end Auto
