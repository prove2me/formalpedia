-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.GaussB.secondGaussDeriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:34:26.874753+00:00
-- url     : https://prove2.me/submissions/894f3921-c54b-4208-8041-4141f6cc0a48

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
import Theorems.hex_be.hex_a8.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Ks_eq
import Theorems.hex_e5.hex_85.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_gw_pos
import Theorems.hex_ba.hex_b3.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_re_le
import Theorems.hex_92.hex_0a.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_two_pi_le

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
    |G2 ε v c w| ≤ 4 * Real.pi ^ 2 * ε ^ 2 * ‖c‖ ^ 2 * Kf (ε • (w - v)) := by
  rw [Ks_eq ε hε]
  have hg := gw_pos ε v w
  have hr := re_le c (w - v)
  have hpi := Real.pi_pos
  set r := ((starRingEnd ℂ) c * (w - v)).re with hrdef
  set u := ‖w - v‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg _
  have hr2 : r ^ 2 ≤ ‖c‖ ^ 2 * u ^ 2 := by
    rw [← mul_pow, ← sq_abs r]
    exact pow_le_pow_left₀ (abs_nonneg r) hr 2
  have e : |G2 ε v c w| = |-2 * Real.pi * ε ^ 2 * ‖c‖ ^ 2 + 4 * Real.pi ^ 2 * ε ^ 4 * r ^ 2| * gw ε v w := by
    unfold G2
    rw [abs_mul, abs_of_pos hg]
  rw [e]
  have h1 : |-2 * Real.pi * ε ^ 2 * ‖c‖ ^ 2 + 4 * Real.pi ^ 2 * ε ^ 4 * r ^ 2|
      ≤ 4 * Real.pi ^ 2 * ε ^ 2 * ‖c‖ ^ 2 * (1 + (ε * u) ^ 2) := by
    have a : 0 ≤ 2 * Real.pi * ε ^ 2 * ‖c‖ ^ 2 := by positivity
    have b : 0 ≤ 4 * Real.pi ^ 2 * ε ^ 4 * r ^ 2 := by positivity
    have c1 : 2 * Real.pi * ε ^ 2 * ‖c‖ ^ 2 ≤ 4 * Real.pi ^ 2 * ε ^ 2 * ‖c‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right two_pi_le (by positivity : 0 ≤ ε ^ 2 * ‖c‖ ^ 2)
      linarith
    have c2 : 4 * Real.pi ^ 2 * ε ^ 4 * r ^ 2 ≤ 4 * Real.pi ^ 2 * ε ^ 4 * (‖c‖ ^ 2 * u ^ 2) := by
      gcongr
    have e2 : 4 * Real.pi ^ 2 * ε ^ 2 * ‖c‖ ^ 2 * (1 + (ε * u) ^ 2)
        = 4 * Real.pi ^ 2 * ε ^ 2 * ‖c‖ ^ 2 + 4 * Real.pi ^ 2 * ε ^ 4 * (‖c‖ ^ 2 * u ^ 2) := by ring
    rw [e2, abs_le]
    constructor <;> linarith
  calc _ ≤ (4 * Real.pi ^ 2 * ε ^ 2 * ‖c‖ ^ 2 * (1 + (ε * u) ^ 2)) * gw ε v w := by gcongr
    _ = 4 * Real.pi ^ 2 * ε ^ 2 * ‖c‖ ^ 2 * ((1 + (ε * u) ^ 2) * gw ε v w) := by ring
end GlobalTheory.CompanionTheory.ParsC.GaussB
