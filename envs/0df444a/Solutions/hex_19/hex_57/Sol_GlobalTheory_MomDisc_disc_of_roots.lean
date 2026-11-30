-- Prove2me | solution 1 for GlobalTheory.MomDisc.disc_of_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:23:04.015049+00:00
-- url     : https://prove2.me/submissions/c618d524-4922-41b8-86ef-14e9e9261cb5

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
import Definitions.hex_c1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomDisc
namespace GlobalTheory.MomDisc
theorem _root_.solution {g2 g3 a b c : ℂ} (ha : 4 * a ^ 3 - g2 * a - g3 = 0) (hb : 4 * b ^ 3 - g2 * b - g3 = 0)
    (hc : 4 * c ^ 3 - g2 * c - g3 = 0) (hab : a - b ≠ 0) (hac : a - c ≠ 0) (hbc : b - c ≠ 0) :
    g2 ^ 3 - 27 * g3 ^ 2 = 16 * ((a - b) * (a - c) * (b - c)) ^ 2 := by
  have e1 : 4 * (a ^ 2 + a * b + b ^ 2) = g2 := by
    have h : (a - b) * (4 * (a ^ 2 + a * b + b ^ 2) - g2) = 0 := by linear_combination ha - hb
    linear_combination (mul_eq_zero.mp h).resolve_left hab
  have e2 : 4 * (a ^ 2 + a * c + c ^ 2) = g2 := by
    have h : (a - c) * (4 * (a ^ 2 + a * c + c ^ 2) - g2) = 0 := by linear_combination ha - hc
    linear_combination (mul_eq_zero.mp h).resolve_left hac
  have hs : a + b + c = 0 := by
    have h : (b - c) * (a + b + c) = 0 := by linear_combination (e1 - e2) / 4
    exact (mul_eq_zero.mp h).resolve_left hbc
  have hc' : c = -a - b := by linear_combination hs
  have hg3 : g3 = 4 * a ^ 3 - g2 * a := by linear_combination -ha
  rw [hg3, ← e1, hc']
  ring
end GlobalTheory.MomDisc
