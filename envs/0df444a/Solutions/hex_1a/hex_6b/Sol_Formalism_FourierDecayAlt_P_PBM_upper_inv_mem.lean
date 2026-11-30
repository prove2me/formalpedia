-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.upper_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:38:21.248235+00:00
-- url     : https://prove2.me/submissions/8681271f-52ba-4a02-8def-d45c1c028b56

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Theorems.hex_ed.hex_ac.Thm_Formalism_FourierDecayAlt_P_C2x2_ut_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.SplitM
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution {m : ℕ} (u : G.UT m → ℂ) : (G.upper u)⁻¹ ∈ C2.UTset m :=
  Formalism.FourierDecayAlt.P.C2x2.ut_inv (StabilizerDisintegration.UC.upper_mem u)
end Formalism.FourierDecayAlt.P.PBM
