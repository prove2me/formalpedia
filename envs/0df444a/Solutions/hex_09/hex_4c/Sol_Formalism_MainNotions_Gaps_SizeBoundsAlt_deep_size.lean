-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.deep_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:48:51.56859+00:00
-- url     : https://prove2.me/submissions/fea31b7f-9364-4293-9aec-fd7811d7ef53

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (t a0 LamW Lam0 lrw G Prw tableDegreeThreeBase Pd PO L F0 ka ld lnK lrd : ℝ) (ht : 1 ≤ t) (ha0 : 0 ≤ a0)
    (hG : 0 ≤ G) (hPrw : 0 ≤ Prw) (hPd : 0 ≤ Pd) (hPO : 0 ≤ PO) (hka : 1 ≤ ka) (hF0 : 0 ≤ F0)
    (hW : LamW ≤ G * L) (h0 : Lam0 ≤ G * F0) (hwt : a0 * L + F0 = ka + a0) (ha : a0 ≤ ka)
    (hrw : lrw ≤ Prw * (L - 1)) (hd : ld ≤ Pd) (hn : lnK ≤ PO) (hr : lrd ≤ PO) :
    a0 * (LamW + lrw) + Lam0 + (tableDegreeThreeBase * ka + Pd / 2) + (t * ld + (t - 1 / 2) * lnK) + lrd ≤
      (2 * G + Prw + tableDegreeThreeBase + (t + 1 / 2) * (Pd + PO)) * ka := by
  have e1 : a0 * LamW ≤ a0 * (G * L) := mul_le_mul_of_nonneg_left hW ha0
  have e2 : a0 * (G * L) + G * F0 = G * (ka + a0) := by rw [← hwt]; ring
  have e3 : G * (ka + a0) ≤ G * (2 * ka) := mul_le_mul_of_nonneg_left (by linarith) hG
  have e4 : a0 * lrw ≤ a0 * (Prw * (L - 1)) := mul_le_mul_of_nonneg_left hrw ha0
  have e5 : a0 * (Prw * (L - 1)) = Prw * (ka - F0) := by
    have h : a0 * L = ka + a0 - F0 := by linarith
    calc a0 * (Prw * (L - 1)) = Prw * (a0 * L - a0) := by ring
      _ = Prw * (ka - F0) := by rw [h]; ring
  have e6 : Prw * (ka - F0) ≤ Prw * ka := mul_le_mul_of_nonneg_left (by linarith) hPrw
  have e7 : t * ld ≤ t * Pd := mul_le_mul_of_nonneg_left hd (by linarith)
  have e8 : (t - 1 / 2) * lnK ≤ (t - 1 / 2) * PO := mul_le_mul_of_nonneg_left hn (by linarith)
  have e9 : (t + 1 / 2) * (Pd + PO) * 1 ≤ (t + 1 / 2) * (Pd + PO) * ka :=
    mul_le_mul_of_nonneg_left hka (mul_nonneg (by linarith) (by linarith))
  have e10 : (2 * G + Prw + tableDegreeThreeBase + (t + 1 / 2) * (Pd + PO)) * ka =
      G * (2 * ka) + Prw * ka + tableDegreeThreeBase * ka + (t + 1 / 2) * (Pd + PO) * ka := by ring
  have e11 : a0 * (LamW + lrw) = a0 * LamW + a0 * lrw := by ring
  have e12 : (t + 1 / 2) * (Pd + PO) * 1 = t * Pd + Pd / 2 + ((t - 1 / 2) * PO + PO) := by ring
  rw [e10, e11]
  linarith
end Formalism.MainNotions.Gaps.SizeBoundsAlt
