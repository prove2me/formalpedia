-- Prove2me | solution 1 for GlobalTheory.DegAsm.parith_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:27:46.167638+00:00
-- url     : https://prove2.me/submissions/8cb7380a-4ed7-4f77-855f-2e6f237fdd08

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PairBdNonneg
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_c5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPairBdMulDatBdLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm
namespace GlobalTheory.DegAsm
theorem _root_.solution (r f : ℕ) (hr : 1 ≤ r) (hf : 1 ≤ f) (b w c : ℝ) (hb : 2 ≤ b) (hw : 1 ≤ w) (hwb : w ≤ b)
    (hc : c ≤ 4 * r) (hfb : (f : ℝ) ≤ b ^ (2 * r)) :
    2 + 2 * ((20 * (f : ℝ) * w ^ 2) ^ (2 * (f : ℝ) * (6 + c)) * w ^ f) ≤ (b ^ (r ^ 2 * f)) ^ 183 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hf' : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hb1 : 1 ≤ b := by linarith
  have h20 : (20 : ℝ) ≤ b ^ 5 := by
    calc (20 : ℝ) ≤ 2 ^ 5 := by norm_num
      _ ≤ b ^ 5 := by gcongr
  have hw2 : 1 ≤ w ^ 2 := one_le_pow₀ hw
  have h1 : (20 * (f : ℝ) * w ^ 2) ^ (2 * (f : ℝ) * (6 + c)) ≤ b ^ ((9 * r) * (20 * r * f)) := by
    calc _ ≤ (20 * (f : ℝ) * w ^ 2) ^ ((20 * r * f : ℕ) : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by nlinarith); push_cast; nlinarith
      _ = (20 * (f : ℝ) * w ^ 2) ^ (20 * r * f) := Real.rpow_natCast _ _
      _ ≤ (b ^ 5 * b ^ (2 * r) * b ^ 2) ^ (20 * r * f) := by gcongr
      _ ≤ (b ^ (9 * r)) ^ (20 * r * f) := by
          gcongr
          rw [← pow_add, ← pow_add]
          exact pow_le_pow_right₀ hb1 (by omega)
      _ = _ := by rw [← pow_mul]
  have hn : f ≤ r ^ 2 * f := Nat.le_mul_of_pos_left _ (by positivity)
  set X := b ^ (r ^ 2 * f) with hX
  have hX2 : b ^ f ≤ X := pow_le_pow_right₀ hb1 hn
  have hX3 : 2 ≤ X := le_trans (le_trans hb (le_self_pow₀ hb1 (by omega))) hX2
  have h2 : b ^ ((9 * r) * (20 * r * f)) = X ^ 180 := by rw [hX, ← pow_mul]; congr 1; ring
  have h3 : w ^ f ≤ X := le_trans (by gcongr) hX2
  have h4 : (20 * (f : ℝ) * w ^ 2) ^ (2 * (f : ℝ) * (6 + c)) * w ^ f ≤ X ^ 181 := by
    calc _ ≤ X ^ 180 * X := by rw [← h2]; gcongr
      _ = _ := by ring
  have h5 : 1 ≤ X ^ 181 := one_le_pow₀ (by linarith)
  have h6 : X ^ 183 = X ^ 181 * X ^ 2 := by ring
  have h7 : 4 ≤ X ^ 2 := by nlinarith
  rw [h6]
  nlinarith
end GlobalTheory.DegAsm
