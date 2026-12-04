-- Prove2me | Definitions.hex_71.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralNormLeDecay
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralNormLeDecay
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:54:31.539875+00:00
-- url     : https://prove2.me/theorems/713e51fb-8f99-51da-8be4-96aa298a0637
-- title:
--   Integral Norm Le Decay
-- statement:
--   Definitions and structural lemmas for Integral Norm Le Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralNormLeDecay.lean

import Definitions.hex_18.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XiBound
import Definitions.hex_59.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormLeIntegralFsv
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


