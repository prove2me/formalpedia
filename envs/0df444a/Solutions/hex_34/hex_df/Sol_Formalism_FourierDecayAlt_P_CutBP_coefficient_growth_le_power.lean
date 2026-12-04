-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.coefficient_growth_le_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:06:44.319633+00:00
-- url     : https://prove2.me/submissions/e02b482c-0aa3-47a8-9164-7cf93c987d97

import Definitions.hex_f8.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_b2.hex_f2.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hpow
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (n r : ℕ) (b H CH C₃ : ℝ) (hb : 2 ≤ b) (hn : (n : ℝ) ≤ b) (hH : 0 ≤ H)
    (hHb : H ≤ b ^ (CH * ((2 * r + 2 : ℕ) : ℝ))) (hC : CH / 2 + 5 / 8 ≤ C₃) :
    (2 * (n : ℝ) ^ (3 / 2 : ℝ) * H) ^ (r + 1) ≤ b ^ (C₃ * ((2 * r + 2 : ℕ) : ℝ) ^ 2) := by
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hm : ((2 * r + 2 : ℕ) : ℝ) = 2 * (r : ℝ) + 2 := by push_cast; ring
  rw [hm] at hHb ⊢
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h32 : (n : ℝ) ^ (3 / 2 : ℝ) ≤ b ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hn0 hn (by norm_num)
  have hn32 : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hn0 _
  have hX0 : 0 ≤ 2 * (n : ℝ) ^ (3 / 2 : ℝ) * H := mul_nonneg (by positivity) hH
  have hX : 2 * (n : ℝ) ^ (3 / 2 : ℝ) * H ≤ b ^ ((5 / 2 : ℝ) + CH * (2 * (r : ℝ) + 2)) := by
    have e : b ^ ((5 / 2 : ℝ) + CH * (2 * (r : ℝ) + 2)) = b * b ^ (3 / 2 : ℝ) * b ^ (CH * (2 * (r : ℝ) + 2)) := by
      rw [Real.rpow_add hb0, show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hb0, Real.rpow_one]
    rw [e]
    have h1 : 2 * (n : ℝ) ^ (3 / 2 : ℝ) ≤ b * b ^ (3 / 2 : ℝ) := mul_le_mul hb h32 hn32 hb0.le
    exact mul_le_mul h1 hHb hH (mul_pos hb0 (Real.rpow_pos_of_pos hb0 _)).le
  have hpow : (2 * (n : ℝ) ^ (3 / 2 : ℝ) * H) ^ (r + 1) ≤ (b ^ ((5 / 2 : ℝ) + CH * (2 * (r : ℝ) + 2))) ^ (r + 1) := by
    first
      | exact pow_le_pow_left₀ hX0 hX (r + 1)
      | exact pow_le_pow_left hX0 hX (r + 1)
  refine hpow.trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
  apply Real.rpow_le_rpow_of_exponent_le hb1
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (2 * (r : ℝ) + 2))]
end Formalism.FourierDecayAlt.P.CutBP
