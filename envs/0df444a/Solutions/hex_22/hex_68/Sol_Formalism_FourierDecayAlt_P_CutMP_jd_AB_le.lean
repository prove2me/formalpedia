-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jd_AB_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:19.020157+00:00
-- url     : https://prove2.me/submissions/5cd455e4-feae-4567-a3e0-94bf94bed04c

import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_10.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBetaFrame
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_3a.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSquareIntegrableHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
open NumberField
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (k r : ℕ) : B.AB k r ≤ 3 * ((r : ℝ) + 1) ^ 2 * nDim k r := by
  have ha : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hn : nDim k r = 2 * (r : ℝ) + k + 1 := by unfold nDim; push_cast; ring
  unfold B.AB
  rw [hn]
  nlinarith [sq_nonneg (r : ℝ), mul_nonneg ha hb, mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
    mul_nonneg (mul_nonneg ha hb) ha]
end Formalism.FourierDecayAlt.P.CutMP
