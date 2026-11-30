-- Prove2me | solution 1 for FirstPassageLinearTransport.reciprocal_sqrt_entropy_tail_exact_rate_Icc_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:10:22.626811+00:00
-- url     : https://prove2.me/submissions/93c2f18e-f5eb-402b-b3eb-d8d4daa20e03

import Definitions.hex_4d.hex_c6.Def_FirstPassageLinearTransport_TimeoutFirstBad
import Definitions.hex_8d.hex_85.Def_FirstPassageLinearTransport_MovingSharpTail
import Definitions.hex_12.hex_d5.Def_FirstPassageLinearTransport_TimeoutProfile
import Theorems.hex_93.hex_1e.Thm_FirstPassageLinearTransport_StageSetup_lowerTolerance_M0
import Theorems.hex_d7.hex_5b.Thm_FirstPassageLinearTransport_ballotWordValue_cons
import Theorems.hex_85.hex_1d.Thm_FirstPassageLinearTransport_ballotWordValue_scale
import Theorems.hex_55.hex_13.Thm_FirstPassageLinearTransport_ballotWordValue_zero
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_ba.hex_43.Thm_FirstPassageLinearTransport_bootstrapC_zero
import Theorems.hex_9f.hex_ee.Thm_FirstPassageLinearTransport_bootstrapD_zero
import Theorems.hex_20.hex_fe.Thm_FirstPassageLinearTransport_bootstrapSet_zero
import Theorems.hex_97.hex_94.Thm_FirstPassageLinearTransport_card_boolSupport_cons
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_46.hex_5c.Thm_FirstPassageLinearTransport_mem_firstBadLandingEnvelope
import Theorems.hex_5b.hex_f5.Thm_FirstPassageLinearTransport_mem_generatedFirstBadSources
import Theorems.hex_58.hex_db.Thm_FirstPassageLinearTransport_mem_landingBad
import Theorems.hex_4a.hex_2e.Thm_FirstPassageLinearTransport_mem_lossFilteredTaggedFiber
import Theorems.hex_7a.hex_bb.Thm_FirstPassageLinearTransport_mem_lossFilteredTransportedSources
import Theorems.hex_8f.hex_2a.Thm_FirstPassageLinearTransport_mem_lossFilteredTransportedSourcesAtTimes
import Theorems.hex_b0.hex_04.Thm_FirstPassageLinearTransport_mem_prefixBad
import Theorems.hex_ff.hex_0d.Thm_FirstPassageLinearTransport_mem_shrinkingFeasibleTimes
import Theorems.hex_ad.hex_12.Thm_FirstPassageLinearTransport_mem_taggedFiber
import Theorems.hex_07.hex_0c.Thm_FirstPassageLinearTransport_mem_timeoutFirstBadSourcesAtRank
import Theorems.hex_ed.hex_2f.Thm_FirstPassageLinearTransport_mem_transportedSources
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_3f.hex_6b.Thm_FirstPassageLinearTransport_offset_exp_Icc_le
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_a8.hex_93.Thm_FirstPassageLinearTransport_rawOrbit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
import Theorems.hex_24.hex_99.Thm_FirstPassageLinearTransport_shrinkingHighSetup_M0
import Theorems.hex_60.hex_2d.Thm_FirstPassageLinearTransport_stageClock_zero
import Theorems.hex_2d.hex_0f.Thm_FirstPassageLinearTransport_stageOrbit_zero
import Theorems.hex_7b.hex_91.Thm_FirstPassageLinearTransport_stoppedBallotValue_cons
attribute [local simp] FirstPassageLinearTransport.StageSetup.lowerTolerance_M0
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_cons
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_scale
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_zero
attribute [local simp] FirstPassageLinearTransport.boolParityCode_eq_word
attribute [local simp] FirstPassageLinearTransport.bootstrapC_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapD_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapSet_zero
attribute [local simp] FirstPassageLinearTransport.card_boolSupport_cons
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.mem_firstBadLandingEnvelope
attribute [local simp] FirstPassageLinearTransport.mem_generatedFirstBadSources
attribute [local simp] FirstPassageLinearTransport.mem_landingBad
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTaggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTransportedSources
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTransportedSourcesAtTimes
attribute [local simp] FirstPassageLinearTransport.mem_prefixBad
attribute [local simp] FirstPassageLinearTransport.mem_shrinkingFeasibleTimes
attribute [local simp] FirstPassageLinearTransport.mem_taggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_timeoutFirstBadSourcesAtRank
attribute [local simp] FirstPassageLinearTransport.mem_transportedSources
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.rawOrbit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero
attribute [local simp] FirstPassageLinearTransport.shrinkingHighSetup_M0
attribute [local simp] FirstPassageLinearTransport.stageClock_zero
attribute [local simp] FirstPassageLinearTransport.stageOrbit_zero
attribute [local simp] FirstPassageLinearTransport.stoppedBallotValue_cons



set_option autoImplicit true
open FirstPassageLinearTransport
open scoped BigOperators Real
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution
    {b₀ b : ℝ} (hb₀ : 0 < b₀) (hb₀b : b₀ ≤ b)
    {L U : ℕ} (hL : 1 ≤ L) (hLU : L + 1 ≤ U) :
    ∑ p ∈ Finset.Icc (L + 1) U,
        ((p + 1 : ℕ) : ℝ) /
            (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) *
          Real.exp (-(b * ((p - 1 : ℕ) : ℝ))) ≤
      (3 / Real.sqrt L) * Real.exp (-(b * (L : ℝ))) *
        weightedTailConstant b₀ (b₀ / 2) := by
  have hterm : ∀ p ∈ Finset.Icc (L + 1) U,
      ((p + 1 : ℕ) : ℝ) /
            (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) *
          Real.exp (-(b * ((p - 1 : ℕ) : ℝ))) ≤
        ((3 / Real.sqrt L) * Real.exp (-(b * (L : ℝ)))) *
          (((p - (L + 1) + 1 : ℕ) : ℝ) *
            Real.exp (-(b * ((p - (L + 1) : ℕ) : ℝ)))) := by
    intro p hp
    have hpLower : L + 1 ≤ p := (Finset.mem_Icc.mp hp).1
    have hp2 : 2 ≤ p := by omega
    have hpSubPos : 0 < p - 1 := by omega
    have hLp : L ≤ p - 1 := by omega
    have hsqrtLPos : 0 < Real.sqrt (L : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast (show 0 < L by omega))
    have hsqrtPPos : 0 < Real.sqrt ((p - 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast hpSubPos)
    have hsqrtLe : Real.sqrt (L : ℝ) ≤
        Real.sqrt ((p - 1 : ℕ) : ℝ) := by
      apply Real.sqrt_le_sqrt
      exact_mod_cast hLp
    have hrecip : 1 / Real.sqrt ((p - 1 : ℕ) : ℝ) ≤
        1 / Real.sqrt (L : ℝ) :=
      one_div_le_one_div_of_le hsqrtLPos hsqrtLe
    have hrankNat : p + 1 ≤ 3 * (p - 1) := by omega
    have hrank : ((p + 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ 3 := by
      apply (div_le_iff₀ (by exact_mod_cast hpSubPos)).2
      exact_mod_cast hrankNat
    have hoffset : (1 : ℝ) ≤ ((p - (L + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
    have hratio :
        ((p + 1 : ℕ) : ℝ) /
            (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) ≤
          (3 / Real.sqrt L) * ((p - (L + 1) + 1 : ℕ) : ℝ) := by
      calc
        ((p + 1 : ℕ) : ℝ) /
              (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) =
            (((p + 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) *
              (1 / Real.sqrt ((p - 1 : ℕ) : ℝ)) := by ring
        _ ≤ 3 * (1 / Real.sqrt (L : ℝ)) := by gcongr
        _ ≤ (3 / Real.sqrt L) * ((p - (L + 1) + 1 : ℕ) : ℝ) := by
          have hnonneg : 0 ≤ 3 / Real.sqrt (L : ℝ) := by positivity
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hoffset hnonneg
    have hexpSplit :
        Real.exp (-(b * ((p - 1 : ℕ) : ℝ))) =
          Real.exp (-(b * (L : ℝ))) *
            Real.exp (-(b * ((p - (L + 1) : ℕ) : ℝ))) := by
      have hcastSub : ((p - 1 : ℕ) : ℝ) =
          (L : ℝ) + ((p - (L + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show p - 1 = L + (p - (L + 1)) by omega)
      rw [hcastSub, ← Real.exp_add]
      congr 1
      ring
    rw [hexpSplit]
    calc
      _ ≤ ((3 / Real.sqrt L) * ((p - (L + 1) + 1 : ℕ) : ℝ)) *
          (Real.exp (-(b * (L : ℝ))) *
            Real.exp (-(b * ((p - (L + 1) : ℕ) : ℝ)))) := by
        gcongr
      _ = ((3 / Real.sqrt L) * Real.exp (-(b * (L : ℝ)))) *
          (((p - (L + 1) + 1 : ℕ) : ℝ) *
            Real.exp (-(b * ((p - (L + 1) : ℕ) : ℝ)))) := by ring
  have hcoef0 : 0 ≤ (3 / Real.sqrt L) *
      Real.exp (-(b * (L : ℝ))) := by positivity
  calc
    _ ≤ ∑ p ∈ Finset.Icc (L + 1) U,
        ((3 / Real.sqrt L) * Real.exp (-(b * (L : ℝ)))) *
          (((p - (L + 1) + 1 : ℕ) : ℝ) *
            Real.exp (-(b * ((p - (L + 1) : ℕ) : ℝ)))) :=
      Finset.sum_le_sum hterm
    _ = ((3 / Real.sqrt L) * Real.exp (-(b * (L : ℝ)))) *
        ∑ p ∈ Finset.Icc (L + 1) U,
          (((p - (L + 1) + 1 : ℕ) : ℝ) *
            Real.exp (-(b * ((p - (L + 1) : ℕ) : ℝ)))) := by
      rw [Finset.mul_sum]
    _ ≤ ((3 / Real.sqrt L) * Real.exp (-(b * (L : ℝ)))) *
        weightedTailConstant b₀ (b₀ / 2) := by
      exact mul_le_mul_of_nonneg_left
        (offset_exp_Icc_le hb₀ hb₀b hLU) hcoef0
end FirstPassageLinearTransport
