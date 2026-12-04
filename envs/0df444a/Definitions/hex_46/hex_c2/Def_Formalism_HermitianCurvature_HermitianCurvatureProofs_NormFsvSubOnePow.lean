-- Prove2me | Definitions.hex_46.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormFsvSubOnePow
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NormFsvSubOnePow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:39:38.255412+00:00
-- url     : https://prove2.me/theorems/46c2b701-e389-520c-b82f-d097512e2b0d
-- title:
--   Norm Fsv Sub One Pow
-- statement:
--   Definitions and structural lemmas for Norm Fsv Sub One Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormFsvSubOnePow.lean

import Definitions.hex_71.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralNormLeDecay
import Definitions.hex_b3.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormWaveMDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5
end Formalism.FourierDecayAlt.P.PBO


