-- Prove2me | solution 1 for Formalism.MainNotions.ptArith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:15:25.32728+00:00
-- url     : https://prove2.me/submissions/ad2a0708-8dbd-4978-b497-6bf13dcb7803

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
open scoped ENNReal
namespace Formalism.MainNotions
theorem _root_.solution {b m Ca Cf Cb Cβ C x : ℝ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hCa : 0 ≤ Ca) (hCf : 0 ≤ Cf) (_hCb : 0 ≤ Cb)
    (hβ : 0 ≤ Cβ) (hC1 : Ca + Cβ * (Cf + Cb + Cf * Cb) ≤ C) (hC2 : Cb ≤ C) (hx : 1 ≤ x) :
    b ^ (Ca * m ^ 2) * ((b ^ Cβ) ^ (Cf * m ^ 2) * ((b ^ Cβ) ^ (Cb * m ^ 4) *
      ((b ^ Cβ) ^ (Cf * m ^ 2) * x) ^ (Cb * m ^ 2))) ≤ b ^ (C * m ^ 4) * x ^ (C * m ^ 2) := by
  have hb0 : 0 ≤ b := by linarith
  have hbp : 0 < b := by linarith
  have hx0 : 0 ≤ x := by linarith
  have e1 : (b ^ Cβ) ^ (Cf * m ^ 2) = b ^ (Cβ * (Cf * m ^ 2)) := (Real.rpow_mul hb0 _ _).symm
  have e2 : (b ^ Cβ) ^ (Cb * m ^ 4) = b ^ (Cβ * (Cb * m ^ 4)) := (Real.rpow_mul hb0 _ _).symm
  have e3 : (b ^ (Cβ * (Cf * m ^ 2)) * x) ^ (Cb * m ^ 2) =
      b ^ (Cβ * (Cf * m ^ 2) * (Cb * m ^ 2)) * x ^ (Cb * m ^ 2) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hb0 _) hx0, ← Real.rpow_mul hb0]
  rw [e1, e2, e3]
  have e4 : b ^ (Ca * m ^ 2) * (b ^ (Cβ * (Cf * m ^ 2)) * (b ^ (Cβ * (Cb * m ^ 4)) *
      (b ^ (Cβ * (Cf * m ^ 2) * (Cb * m ^ 2)) * x ^ (Cb * m ^ 2)))) =
      b ^ (Ca * m ^ 2 + Cβ * (Cf * m ^ 2) + Cβ * (Cb * m ^ 4) + Cβ * (Cf * m ^ 2) * (Cb * m ^ 2)) * x ^ (Cb * m ^ 2) := by
    rw [Real.rpow_add hbp, Real.rpow_add hbp, Real.rpow_add hbp]; ring
  rw [e4]
  have hs1 : 1 ≤ m ^ 2 := by nlinarith
  have hs : m ^ 2 ≤ m ^ 4 := by nlinarith
  have h4 : 0 ≤ m ^ 4 := by positivity
  have hexp : Ca * m ^ 2 + Cβ * (Cf * m ^ 2) + Cβ * (Cb * m ^ 4) + Cβ * (Cf * m ^ 2) * (Cb * m ^ 2) ≤ C * m ^ 4 := by
    have a1 : Ca * m ^ 2 ≤ Ca * m ^ 4 := mul_le_mul_of_nonneg_left hs hCa
    have a2 : Cβ * Cf * m ^ 2 ≤ Cβ * Cf * m ^ 4 := mul_le_mul_of_nonneg_left hs (mul_nonneg hβ hCf)
    have a3 : (Ca + Cβ * (Cf + Cb + Cf * Cb)) * m ^ 4 ≤ C * m ^ 4 := mul_le_mul_of_nonneg_right hC1 h4
    nlinarith
  have hexp2 : Cb * m ^ 2 ≤ C * m ^ 2 := mul_le_mul_of_nonneg_right hC2 (by positivity)
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hb hexp) (Real.rpow_le_rpow_of_exponent_le hx hexp2)
    (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hb0 _)
end Formalism.MainNotions
