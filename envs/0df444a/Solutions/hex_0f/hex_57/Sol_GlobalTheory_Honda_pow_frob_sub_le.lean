-- Prove2me | solution 1 for GlobalTheory.Honda.pow_frob_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:59:59.127907+00:00
-- url     : https://prove2.me/submissions/86f809ca-a0b9-40d4-9906-1aa4154d9d16

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_d6.hex_77.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_MemSpanOfNormLe
import Definitions.hex_74.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PowPrimePowSubFrobeniusTwistNormLe
import Theorems.hex_11.hex_32.Thm_GlobalTheory_Honda_isFrobLift_pow
import Theorems.hex_f1.hex_ac.Thm_Formalism_ELL_CubeTwoAlt_main
import Theorems.hex_5f.hex_6e.Thm_Formalism_ELL_Lemma2Aux_main
import Theorems.hex_6d.hex_54.Thm_Formalism_ELL_QuadraticDifferenceHypotheses_expand
import Theorems.hex_be.hex_bf.Thm_Formalism_LT_FrobP_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
open GlobalTheory GlobalTheory.Honda
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.Honda
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] (l : ℕ) (σ : K →+* K), Unr K l σ → ∀ (s : Type) (A : MvPowerSeries s K), (∀ m, ‖MvPowerSeries.coeff m A‖ ≤ 1) → ∀ (i : ℕ) (h : l ^ i ≠ 0) (m : s →₀ ℕ), ‖MvPowerSeries.coeff m (A ^ (l ^ i) - MvPowerSeries.expand (l ^ i) h (MvPowerSeries.map (σ ^ i) A))‖ ≤ ‖(l : K)‖ := by
  intro K _ _ _ l σ hU s A hA i h m
  have hpr : l.Prime := hU.1
  have hl1 : ‖(l : K)‖ < 1 := hU.2.2.1
  have hp0 : (l : K) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
  exact Formalism.LT.FrobP.main l i hpr (σ ^ i) hp0 hl1 (isFrobLift_pow l σ hU i).1 A hA m
end GlobalTheory.Honda
