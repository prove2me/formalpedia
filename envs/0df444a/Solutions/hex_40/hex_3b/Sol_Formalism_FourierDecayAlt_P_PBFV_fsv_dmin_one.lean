-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBFV.fsv_dmin_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:17:26.019166+00:00
-- url     : https://prove2.me/submissions/f29628b0-6d2c-4222-a13c-b62a1ed612e8

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Theorems.hex_03.hex_05.Thm_Formalism_FourierDecayAlt_P_PBFV_phaseL_apply
import Theorems.hex_a8.hex_08.Thm_Formalism_FourierDecayAlt_P_PBFV_dmin_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBFV
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBFV
theorem _root_.solution (s : ℂ) (z z' : Fin (2 * r + k + 1) → ℂ) (g : Mat k r) (h : 1 < r + 2) :
    P5.fsv s (Dmin k r z z' g ⟨1, h⟩) =
      Complex.exp (phaseL s (JCx2.mnLinHerm (fvec k r z' 0) (fvec k r z 0)) g) := by
  rw [dmin_one, phaseL_apply, P5.fsv, map_mul]
  rfl
end Formalism.FourierDecayAlt.P.PBFV
