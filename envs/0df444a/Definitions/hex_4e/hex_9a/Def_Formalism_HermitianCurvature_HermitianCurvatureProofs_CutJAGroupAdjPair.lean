-- Prove2me | Definitions.hex_4e.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjPair
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T17:53:04.121162+00:00
-- url     : https://prove2.me/theorems/4e9aa6a5-f01e-510a-868f-5224e0da4948
-- title:
--   Cut JAGroup Adj Pair
-- statement:
--   Definitions and structural lemmas for Cut JAGroup Adj Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGroupAdjPair.lean

import Definitions.hex_67.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjCut
import Definitions.hex_10.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBetaFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
open NumberField
open scoped ContDiff ComplexConjugate
namespace Formalism.FourierDecayAlt.P.CutMP.JA.GA
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.En
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutMP.JA.GA


