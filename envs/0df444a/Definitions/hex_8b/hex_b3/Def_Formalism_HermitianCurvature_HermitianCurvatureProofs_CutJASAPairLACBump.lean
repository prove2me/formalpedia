-- Prove2me | Definitions.hex_8b.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACBump
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACBump
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:08:32.398876+00:00
-- url     : https://prove2.me/theorems/8bb37a68-5aba-5f4b-9314-f8e15cef8c2d
-- title:
--   Cut JASAPair LACBump
-- statement:
--   Definitions and structural lemmas for Cut JASAPair LACBump, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACBump.lean

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Definitions.hex_f6.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACCut
import Definitions.hex_6b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellOpenDomain
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open Formalism.FourierDecayAlt
open Formalism.REAL Formalism.QuantumDeterminants
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutMP.JA.SA


