-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LieBracketMultiplication.lie_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:16:45.585507+00:00
-- url     : https://prove2.me/submissions/df43d284-2512-4095-a8cb-f64d429d026e

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ba.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftDerivativeCurves
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.LieBracketMultiplication
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.FourierDecayAlt.P.LieBracketMultiplication
theorem _root_.solution {X Y : Mx k r} (hX : InLieW k r z X) (hY : InLieW k r z Y) :
    InLieW k r z (X * Y - Y * X) := by
  unfold InLieW inLieLev at *
  obtain ⟨⟨h1, h1'⟩, h2⟩ := hX
  obtain ⟨⟨h3, h3'⟩, h4⟩ := hY
  have eX : Xᴴ * Hpk k r = -(Hpk k r * X) := eq_neg_of_add_eq_zero_left h1
  have eY : Yᴴ * Hpk k r = -(Hpk k r * Y) := eq_neg_of_add_eq_zero_left h3
  have t1 : Yᴴ * Xᴴ * Hpk k r = Hpk k r * Y * X := by
    rw [mul_assoc, eX, mul_neg, ← mul_assoc, eY, neg_mul, neg_neg]
  have t2 : Xᴴ * Yᴴ * Hpk k r = Hpk k r * X * Y := by
    rw [mul_assoc, eY, mul_neg, ← mul_assoc, eX, neg_mul, neg_neg]
  refine ⟨⟨?_, fun a ha => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, sub_mul, t1, t2,
      mul_sub, ← mul_assoc, ← mul_assoc]
    abel
  · rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (h1' a ha).1, (h3' a ha).1,
      Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
  · rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (h1' a ha).2, (h3' a ha).2,
      Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
  · rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2, h4,
      Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
end Formalism.FourierDecayAlt.P.LieBracketMultiplication
