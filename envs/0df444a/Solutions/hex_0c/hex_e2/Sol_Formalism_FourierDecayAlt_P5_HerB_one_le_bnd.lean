-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.one_le_bnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:50:57.82774+00:00
-- url     : https://prove2.me/submissions/bcfb29a8-b13c-442e-9a74-d807954eaf0a

import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable (z z' : Fin (2 * r + k + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (hT' : 0 < Tz k r z') (p q : Fin (2 * r + k + 1)) (R : ℝ) : 1 ≤ bnd z z' p q R := by
  unfold bnd
  have h0 : 0 ≤ (-(herm (Hpk k r) z' z').re)⁻¹ := inv_nonneg.mpr (le_of_lt hT')
  have h1 : 0 ≤ (-(herm (Hpk k r) z' z').re)⁻¹ * (‖herm (Hpk k r) (bvec q) z'‖ ^ 2 + bz z z' p R ^ 2 +
      ‖herm (Hpk k r) (bvec q) z'‖ * |bz z z' p R|) := mul_nonneg h0 (by positivity)
  have h2 := abs_nonneg (herm (Hpk k r) (bvec q) (bvec q)).re
  have h3 := abs_nonneg (herm (Hpk k r) (bvec p) (bvec p)).re
  linarith
end Formalism.FourierDecayAlt.P5.HerB
