-- Prove2me | Definitions.hex_d5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPJFMem
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPJFMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T14:18:59.126486+00:00
-- url     : https://prove2.me/theorems/d51b38e8-8f3f-5597-880e-cb5e94beb33c
-- title:
--   Cut SERDSPJFMem
-- statement:
--   Definitions and structural lemmas for Cut SERDSPJFMem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPJFMem.lean

import Definitions.hex_76.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPair
import Definitions.hex_2a.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDJNice
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutSE


