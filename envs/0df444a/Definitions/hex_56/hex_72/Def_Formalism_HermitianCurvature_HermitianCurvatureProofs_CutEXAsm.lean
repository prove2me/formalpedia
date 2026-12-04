-- Prove2me | Definitions.hex_56.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXAsm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:25:24.299993+00:00
-- url     : https://prove2.me/theorems/5672b188-e22f-538a-ad80-a18ef26c1a10
-- title:
--   Cut EXAsm
-- statement:
--   Definitions and structural lemmas for Cut EXAsm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXAsm.lean

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_6d.hex_2d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXp
import Definitions.hex_ac.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameTransportToLastLevel
import Definitions.hex_3d.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstBasisVectorIsRadialSlice
import Definitions.hex_db.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbRadHeadOf
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Theorems.hex_1b.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr8_asm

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
namespace Formalism.FourierDecayAlt.P.CutEX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section asm
end asm
section closed
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end closed
end Formalism.FourierDecayAlt.P.CutEX


