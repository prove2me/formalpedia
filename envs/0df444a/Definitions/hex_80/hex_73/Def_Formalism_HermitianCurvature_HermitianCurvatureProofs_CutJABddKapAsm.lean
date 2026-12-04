-- Prove2me | Definitions.hex_80.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapAsm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:34:22.704914+00:00
-- url     : https://prove2.me/theorems/80736509-a772-58c6-9b95-2b7803cc75c0
-- title:
--   Cut JABdd Kap Asm
-- statement:
--   Definitions and structural lemmas for Cut JABdd Kap Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddKapAsm.lean

import Definitions.hex_1b.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
import Definitions.hex_e6.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end Formalism.FourierDecayAlt.P.CutMP.JA


