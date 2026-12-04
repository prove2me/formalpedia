-- Prove2me | Definitions.hex_22.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeKeepsCharacter
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeKeepsCharacter
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:40:03.215691+00:00
-- url     : https://prove2.me/theorems/2206f9b1-1d3d-50c9-8174-4f9df6834749
-- title:
--   Derivative Keeps Character
-- statement:
--   Definitions and structural lemmas for Derivative Keeps Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DerivativeKeepsCharacter.lean

import Definitions.hex_8a.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleOfEq
import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.HeadLetterLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5
end Formalism.FourierDecayAlt.P.HeadLetterLemmas


