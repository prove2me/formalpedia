-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEX.isOpen_UT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:45:43.773691+00:00
-- url     : https://prove2.me/submissions/05c1f9e4-7c61-48fa-8ed7-9b8a34ad5357

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_6d.hex_2d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXp
import Definitions.hex_ac.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameTransportToLastLevel
import Definitions.hex_3d.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstBasisVectorIsRadialSlice
import Definitions.hex_db.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbRadHeadOf
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_56.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXAsm
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_db.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx8_GGl_cont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutEX
theorem _root_.solution (k r : ℕ) (z z' : Fin (2 * (r - r) + k + 1) → ℂ) : IsOpen (UT k r z z') := by
  have h1 : Continuous fun q : (Fin r → Fin r → ℂ) × Mt k (r - r) => (Matrix.of q.1).det :=
    Continuous.matrix_det (continuous_fst)
  have h2 : Continuous fun q : (Fin r → Fin r → ℂ) × Mt k (r - r) =>
      Q.GGl k (r - r) z z' (Matrix.of q.2) :=
    (Formalism.FourierDecayAlt.P.Qx8.GGl_cont k (r - r) z z').comp continuous_snd
  exact (isOpen_ne_fun h1 continuous_const).inter (isOpen_lt continuous_const h2)
end Formalism.FourierDecayAlt.P.CutEX
