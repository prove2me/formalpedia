-- Prove2me | Definitions.hex_f8.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLPlusZeroOfParts
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLPlusZeroOfParts
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:36:13.933474+00:00
-- url     : https://prove2.me/theorems/f8a4ed7d-1a1f-5ebf-8eb3-e482fea71570
-- title:
--   Cut HLPlus Zero Of Parts
-- statement:
--   Definitions and structural lemmas for Cut HLPlus Zero Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLPlusZeroOfParts.lean

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutHLPZ
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.CutHL
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Formalism.FourierDecayAlt.P.CutHLPZ
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.CutHL Formalism.FourierDecayAlt.P.CutHLPZ
end Formalism.FourierDecayAlt.P


