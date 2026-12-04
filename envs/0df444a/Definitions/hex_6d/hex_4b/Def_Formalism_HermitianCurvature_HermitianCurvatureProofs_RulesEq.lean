-- Prove2me | Definitions.hex_6d.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RulesEq
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RulesEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:19:30.550155+00:00
-- url     : https://prove2.me/theorems/6d4bc649-f266-5a14-b93e-5b84a5dcdda6
-- title:
--   Rules Eq
-- statement:
--   Definitions and structural lemmas for Rules Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RulesEq.lean

import Definitions.hex_8b.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RulesOnPbT
import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBQ
end Formalism.FourierDecayAlt.P


