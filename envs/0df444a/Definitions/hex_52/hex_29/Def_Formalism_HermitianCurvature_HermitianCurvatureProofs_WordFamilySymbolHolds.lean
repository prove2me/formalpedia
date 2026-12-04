-- Prove2me | Definitions.hex_52.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordFamilySymbolHolds
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_WordFamilySymbolHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:14:43.802304+00:00
-- url     : https://prove2.me/theorems/522937e1-f1cb-5b24-af62-d4520af2b143
-- title:
--   Word Family Symbol Holds
-- statement:
--   Definitions and structural lemmas for Word Family Symbol Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordFamilySymbolHolds.lean

import Definitions.hex_c4.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpCapLOfOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


