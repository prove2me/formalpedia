-- Prove2me | Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:55:21.176869+00:00
-- url     : https://prove2.me/theorems/95cd389d-2350-44a0-88d2-0cfb44996d74
-- title:
--   Is Compact Zeta Le
-- statement:
--   Definitions and structural lemmas for Is Compact Zeta Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsCompactZetaLe.lean

import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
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
namespace Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Form
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
end Form
section Wb
variable {k r : ℕ}
end Wb
section Bound
variable {k r : ℕ}
end Bound
section Group
variable {k r : ℕ}
variable (z z' : Fin (2 * r + k + 1) → ℂ)
def bz (p : Fin (2 * r + k + 1)) (R : ℝ) : ℝ :=
  (herm (Hpk k r) (bvec p) (bvec p)).re + (herm (Hpk k r) z' z').re +
    (-(herm (Hpk k r) z z).re)⁻¹ * (‖herm (Hpk k r) (bvec p) z‖ ^ 2 + R ^ 2 + ‖herm (Hpk k r) (bvec p) z‖ * R)
def bnd (p q : Fin (2 * r + k + 1)) (R : ℝ) : ℝ :=
  1 + |(herm (Hpk k r) (bvec q) (bvec q)).re| + |(herm (Hpk k r) (bvec p) (bvec p)).re| +
    (-(herm (Hpk k r) z' z').re)⁻¹ * (‖herm (Hpk k r) (bvec q) z'‖ ^ 2 + bz z z' p R ^ 2 +
      ‖herm (Hpk k r) (bvec q) z'‖ * |bz z z' p R|)
end Group
end Formalism.FourierDecayAlt.P5.HerB


