-- Prove2me | Definitions.hex_56.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACAsm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:32:45.198005+00:00
-- url     : https://prove2.me/theorems/56bd5c88-1b9e-5f78-8ef2-d4a00fc675a4
-- title:
--   Cut JASAPair LACAsm
-- statement:
--   Definitions and structural lemmas for Cut JASAPair LACAsm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACAsm.lean

import Definitions.hex_f6.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter
open Formalism.FourierDecayAlt
open Formalism.REAL Formalism.QuantumDeterminants
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutMP.JA.SA


