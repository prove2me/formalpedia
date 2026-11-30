-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.caseD_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:24:28.202129+00:00
-- url     : https://prove2.me/submissions/9a8bf0ed-a638-4460-b812-ae93409f5fc0

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (N n nd r lx b' G u c c0 kQ S1 Dw C31 Pr2 tc C : ℝ)
    (hN : 1 ≤ N) (hn0 : 0 ≤ n) (_hnd0 : 0 ≤ nd) (hr : 1 ≤ r) (hlx : 1 ≤ lx) (hb : 1 ≤ b') (hnG : n ≤ N * G)
    (hnd : nd ≤ N * (C31 * lx)) (hGu : G * u ≤ b') (hc0' : 0 ≤ c) (hcu : c ≤ u) (hc03 : c0 ≤ 3 * b')
    (hc00 : 0 ≤ c0) (hkQ : kQ ≤ b') (hS1 : 0 ≤ S1) (hDw0 : 0 ≤ Dw) (hDw : Dw ≤ b') (hPr2 : 0 ≤ Pr2)
    (htc : 0 ≤ tc) (hC31 : 0 ≤ C31) (hC1 : tc * r ≤ C) (hC2 : 2 * Pr2 + 4 * tc + 160 * C31 + 7 ≤ C) :
    Pr2 * r * (N * b' + n * u) + (tc * r * N * (S1 + c0 + kQ) + 2 * r * n * c + 1) +
      (40 * nd * Dw + 2 * r * n * c + r * (40 * nd) * c0 + 1) + 1 ≤ N * (C * r * b' * lx + C * lx * S1) := by
  have hu0 : 0 ≤ u := le_trans hc0' hcu
  have hN0 : 0 ≤ N := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hb0 : 0 ≤ b' := by linarith
  have hlx0 : 0 ≤ lx := by linarith
  have hC0 : 0 ≤ C := by linarith
  have t1 : n * u ≤ N * b' := by
    calc n * u ≤ N * G * u := mul_le_mul_of_nonneg_right hnG hu0
      _ = N * (G * u) := by ring
      _ ≤ N * b' := mul_le_mul_of_nonneg_left hGu hN0
  have t2 : n * c ≤ N * b' := le_trans (mul_le_mul_of_nonneg_left hcu hn0) t1
  have hZ : 1 ≤ N * b' := by nlinarith
  have hZ0 : 0 ≤ N * b' := by linarith
  have hCl0 : 0 ≤ C31 * lx := mul_nonneg hC31 hlx0
  have t3 : nd * Dw ≤ C31 * (N * b' * lx) := by
    calc nd * Dw ≤ N * (C31 * lx) * Dw := mul_le_mul_of_nonneg_right hnd hDw0
      _ ≤ N * (C31 * lx) * b' := mul_le_mul_of_nonneg_left hDw (mul_nonneg hN0 hCl0)
      _ = C31 * (N * b' * lx) := by ring
  have t4 : nd * c0 ≤ 3 * (C31 * (N * b' * lx)) := by
    calc nd * c0 ≤ N * (C31 * lx) * c0 := mul_le_mul_of_nonneg_right hnd hc00
      _ ≤ N * (C31 * lx) * (3 * b') := mul_le_mul_of_nonneg_left hc03 (mul_nonneg hN0 hCl0)
      _ = 3 * (C31 * (N * b' * lx)) := by ring
  have y0 : N * b' ≤ N * b' * r := le_mul_of_one_le_right hZ0 hr
  have y1 : N * b' * r ≤ N * b' * r * lx := le_mul_of_one_le_right (by linarith) hlx
  have y2 : N * b' * lx ≤ N * b' * r * lx := by
    have := mul_le_mul_of_nonneg_right y0 hlx0
    linarith
  have B1 : Pr2 * r * (n * u) ≤ Pr2 * r * (N * b') := mul_le_mul_of_nonneg_left t1 (mul_nonneg hPr2 hr0)
  have B2 : Pr2 * (N * b' * r) ≤ Pr2 * (N * b' * r * lx) := mul_le_mul_of_nonneg_left y1 hPr2
  have B3 : tc * r * N * (c0 + kQ) ≤ tc * r * N * (4 * b') :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg htc hr0) hN0)
  have B4 : tc * (N * b' * r) ≤ tc * (N * b' * r * lx) := mul_le_mul_of_nonneg_left y1 htc
  have B5 : tc * r * (N * S1) ≤ C * (N * S1) := mul_le_mul_of_nonneg_right hC1 (mul_nonneg hN0 hS1)
  have B6 : C * (N * S1) ≤ C * (N * S1) * lx := le_mul_of_one_le_right (mul_nonneg hC0 (mul_nonneg hN0 hS1)) hlx
  have B7 : r * (n * c) ≤ r * (N * b') := mul_le_mul_of_nonneg_left t2 hr0
  have BetaSesquilinearity : C31 * (N * b' * lx) ≤ C31 * (N * b' * r * lx) := mul_le_mul_of_nonneg_left y2 hC31
  have B9 : r * (nd * c0) ≤ r * (3 * (C31 * (N * b' * lx))) := mul_le_mul_of_nonneg_left t4 hr0
  have lowerOffDiagonalCoeff : (2 * Pr2 + 4 * tc + 160 * C31 + 7) * (N * b' * r * lx) ≤ C * (N * b' * r * lx) :=
    mul_le_mul_of_nonneg_right hC2 (by linarith)
  nlinarith [B1, B2, B3, B4, B5, B6, B7, BetaSesquilinearity, B9, lowerOffDiagonalCoeff, t3, y0, y1, y2, hZ]
end Formalism.MainNotions.AuxBlock8.Pf.St
