-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LieBracketMultiplication.lie_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:35:51.004052+00:00
-- url     : https://prove2.me/submissions/fbf606bf-259a-4a3a-a9fc-921d9f361972

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ba.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftDerivativeCurves
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_6d.hex_c7.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_lie_conj
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv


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
theorem _root_.solution {X h : Mx k r} (hX : InLieW k r z X) (hh : h ∈ UWset k r z) : InLieW k r z (h * X * h⁻¹) := by
  have hi := uw_inv hh
  have h1 := LeftDerivativeCurves.lie_conj (Qx8.uw_glev (Fin.last r) hi) hX.1
  rw [Matrix.nonsing_inv_nonsing_inv _ (WeylGroupFacts.isUnit_of_uh hh.1)] at h1
  refine ⟨h1, ?_⟩
  rw [← Matrix.mulVec_mulVec, hi.2.2, ← Matrix.mulVec_mulVec, hX.2, Matrix.mulVec_zero]
end Formalism.FourierDecayAlt.P.LieBracketMultiplication
