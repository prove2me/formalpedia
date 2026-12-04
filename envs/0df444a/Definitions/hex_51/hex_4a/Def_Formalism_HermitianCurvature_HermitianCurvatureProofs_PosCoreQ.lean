-- Prove2me | Definitions.hex_51.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PosCoreQ
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PosCoreQ
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:57:47.059534+00:00
-- url     : https://prove2.me/theorems/514a79f2-58d6-5614-a7b0-07eba52d0ff7
-- title:
--   Pos Core Q
-- statement:
--   Definitions and structural lemmas for Pos Core Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PosCoreQ.lean

import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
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
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.JCTx6 Formalism.FourierDecayAlt.P.JCTx6.Pos
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.PBE


