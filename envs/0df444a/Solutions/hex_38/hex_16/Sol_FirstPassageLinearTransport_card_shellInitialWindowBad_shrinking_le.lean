-- Prove2me | solution 1 for FirstPassageLinearTransport.card_shellInitialWindowBad_shrinking_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:39:08.836134+00:00
-- url     : https://prove2.me/submissions/c3392f2d-2b19-4f47-bf20-cc7d32167ff1

import Definitions.hex_16.hex_89.Def_FirstPassageLinearTransport_ShrinkingProfile
import Definitions.hex_f9.hex_30.Def_FirstPassageLinearTransport_BarrierDensity
import Definitions.hex_97.hex_c6.Def_FirstPassageLinearTransport_ShrinkingHighDensity
import Theorems.hex_7e.hex_71.Thm_FirstPassageLinearTransport_shrinkingHighTolerance_eq_formula
import Theorems.hex_9b.hex_77.Thm_FirstPassageLinearTransport_shrinkingHighTolerance_sq_mul
import Theorems.hex_93.hex_1e.Thm_FirstPassageLinearTransport_StageSetup_lowerTolerance_M0
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_6a.hex_49.Thm_FirstPassageLinearTransport_card_shellInitialWindowBad_le_quadratic
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_46.hex_5c.Thm_FirstPassageLinearTransport_mem_firstBadLandingEnvelope
import Theorems.hex_5b.hex_f5.Thm_FirstPassageLinearTransport_mem_generatedFirstBadSources
import Theorems.hex_58.hex_db.Thm_FirstPassageLinearTransport_mem_landingBad
import Theorems.hex_4a.hex_2e.Thm_FirstPassageLinearTransport_mem_lossFilteredTaggedFiber
import Theorems.hex_7a.hex_bb.Thm_FirstPassageLinearTransport_mem_lossFilteredTransportedSources
import Theorems.hex_8f.hex_2a.Thm_FirstPassageLinearTransport_mem_lossFilteredTransportedSourcesAtTimes
import Theorems.hex_b0.hex_04.Thm_FirstPassageLinearTransport_mem_prefixBad
import Theorems.hex_ff.hex_0d.Thm_FirstPassageLinearTransport_mem_shrinkingFeasibleTimes
import Theorems.hex_79.hex_d6.Thm_FirstPassageLinearTransport_mem_shrinkingFirstBadSourcesAtRank
import Theorems.hex_ad.hex_12.Thm_FirstPassageLinearTransport_mem_taggedFiber
import Theorems.hex_ed.hex_2f.Thm_FirstPassageLinearTransport_mem_transportedSources
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_a8.hex_93.Thm_FirstPassageLinearTransport_rawOrbit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
import Theorems.hex_24.hex_99.Thm_FirstPassageLinearTransport_shrinkingHighSetup_M0
import Theorems.hex_eb.hex_57.Thm_FirstPassageLinearTransport_shrinkingSwitchRank_lower
attribute [local simp] FirstPassageLinearTransport.StageSetup.lowerTolerance_M0
attribute [local simp] FirstPassageLinearTransport.boolParityCode_eq_word
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.mem_firstBadLandingEnvelope
attribute [local simp] FirstPassageLinearTransport.mem_generatedFirstBadSources
attribute [local simp] FirstPassageLinearTransport.mem_landingBad
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTaggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTransportedSources
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTransportedSourcesAtTimes
attribute [local simp] FirstPassageLinearTransport.mem_prefixBad
attribute [local simp] FirstPassageLinearTransport.mem_shrinkingFeasibleTimes
attribute [local simp] FirstPassageLinearTransport.mem_shrinkingFirstBadSourcesAtRank
attribute [local simp] FirstPassageLinearTransport.mem_taggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_transportedSources
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.rawOrbit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero
attribute [local simp] FirstPassageLinearTransport.shrinkingHighSetup_M0



set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution
    (P : ShrinkingBarrierRunData) {C : ℝ}
    (hC : 0 < C) (hcap : P.D / Real.sqrt C ≤ P.tau)
    {M : ℕ} (hM : 1 ≤ M)
    (hSwitch : shrinkingSwitchRank C M ≤ M) :
    ((shellInitialWindowBad M (shrinkingHighTolerance P M M)).card : ℝ) /
        (2 : ℝ) ^ M ≤
      quadraticWindowShellConstant *
        Real.exp (-(maximalBarrierC0 * P.D ^ 2 *
          Real.log ((M : ℝ) + 2))) := by
  have hCM : C * Real.log ((M : ℝ) + 2) ≤ (M : ℝ) :=
    (shrinkingSwitchRank_lower C M).trans (by exact_mod_cast hSwitch)
  have htEq := shrinkingHighTolerance_eq_formula P hC hcap hM hCM
  have ht0 := shrinkingHighTolerance_pos P M M
  have ht1 := (shrinkingHighTolerance_le_tau P M M).trans P.pHi.eta_le_one
  have hcard := card_shellInitialWindowBad_le_quadratic
    (M := M) ht0 ht1
  have hpow : 0 < (2 : ℝ) ^ M := by positivity
  have hdiv := (div_le_iff₀ hpow).2 hcard
  have hexp := shrinkingHighTolerance_sq_mul P hC hcap hM hCM
  have hexpScaled :
      maximalBarrierC0 * shrinkingHighTolerance P M M ^ 2 * (M : ℝ) =
        maximalBarrierC0 * (P.D ^ 2 * Real.log ((M : ℝ) + 2)) := by
    calc
      _ = maximalBarrierC0 *
          (shrinkingHighTolerance P M M ^ 2 * (M : ℝ)) := by ring
      _ = _ := by rw [hexp]
  calc
    _ ≤ quadraticWindowShellConstant *
          Real.exp (-(maximalBarrierC0 *
            shrinkingHighTolerance P M M ^ 2 * M)) := by
      simpa [mul_assoc] using hdiv
    _ = quadraticWindowShellConstant *
        Real.exp (-(maximalBarrierC0 * P.D ^ 2 *
          Real.log ((M : ℝ) + 2))) := by
      rw [hexpScaled]
      ring
end FirstPassageLinearTransport
