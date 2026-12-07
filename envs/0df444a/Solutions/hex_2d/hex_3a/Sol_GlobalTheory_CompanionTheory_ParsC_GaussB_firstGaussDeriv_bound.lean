-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.GaussB.firstGaussDeriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:34:24.715167+00:00
-- url     : https://prove2.me/submissions/371be3bb-3e14-433a-a6f1-dc7da7dfcf21

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
import Theorems.hex_be.hex_a8.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Ks_eq
import Theorems.hex_e5.hex_85.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_gw_pos
import Theorems.hex_ba.hex_b3.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_re_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.GaussB
namespace GlobalTheory.CompanionTheory.ParsC.GaussB
theorem _root_.solution (ε : ℝ) (hε : 0 < ε) (v c w : ℂ) :
    |G1 ε v c w| ≤ 2 * Real.pi * ε * ‖c‖ * Kf (ε • (w - v)) := by
  rw [Ks_eq ε hε]
  have hg := gw_pos ε v w
  have hr := re_le c (w - v)
  have hpi := Real.pi_pos
  set r := ((starRingEnd ℂ) c * (w - v)).re with hrdef
  set u := ‖w - v‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg _
  have e : |G1 ε v c w| = 2 * Real.pi * ε ^ 2 * |r| * gw ε v w := by
    unfold G1
    rw [abs_mul, abs_mul, abs_of_pos hg, abs_of_nonpos (a := -2 * Real.pi * ε ^ 2)]
    · ring
    · have : 0 ≤ 2 * Real.pi * ε ^ 2 := by positivity
      linarith
  rw [e]
  have hx : ε * u ≤ 1 + (ε * u) ^ 2 := by nlinarith [sq_nonneg (ε * u - 1)]
  have h1 : 2 * Real.pi * ε ^ 2 * |r| ≤ 2 * Real.pi * ε * ‖c‖ * (1 + (ε * u) ^ 2) := by
    calc 2 * Real.pi * ε ^ 2 * |r| ≤ 2 * Real.pi * ε ^ 2 * (‖c‖ * u) := by gcongr
      _ = 2 * Real.pi * ε * ‖c‖ * (ε * u) := by ring
      _ ≤ 2 * Real.pi * ε * ‖c‖ * (1 + (ε * u) ^ 2) := by gcongr
  calc 2 * Real.pi * ε ^ 2 * |r| * gw ε v w
      ≤ (2 * Real.pi * ε * ‖c‖ * (1 + (ε * u) ^ 2)) * gw ε v w := by gcongr
    _ = 2 * Real.pi * ε * ‖c‖ * ((1 + (ε * u) ^ 2) * gw ε v w) := by ring
end GlobalTheory.CompanionTheory.ParsC.GaussB
