-- Prove2me | Definitions.hex_f9.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualFromInputs
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualFromInputs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T03:45:57.342055+00:00
-- url     : https://prove2.me/theorems/f945e934-49d4-4464-9f68-1ba9f163f65e
-- title:
--   Thm PActual From Inputs
-- statement:
--   Definitions and structural lemmas for Thm PActual From Inputs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThmPActualFromInputs.lean

import Definitions.hex_c7.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqOfContinuousOffZero
import Definitions.hex_46.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopIdentFromParts
import Definitions.hex_45.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMemMatrixAlgebra
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4d.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteTransposedRMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
end Formalism.FourierDecayAlt.P5


