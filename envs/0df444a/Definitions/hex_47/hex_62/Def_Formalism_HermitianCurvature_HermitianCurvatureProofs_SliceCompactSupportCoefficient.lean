-- Prove2me | Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:16:36.586174+00:00
-- url     : https://prove2.me/theorems/4762aa8d-8515-5f76-99d0-fc0eb64ab749
-- title:
--   Slice Compact Support Coefficient
-- statement:
--   Definitions and structural lemmas for Slice Compact Support Coefficient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceCompactSupportCoefficient.lean

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.PBE
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


