-- Prove2me | Definitions.hex_87.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoundOnEarlierRegion
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_BoundOnEarlierRegion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:24:34.623122+00:00
-- url     : https://prove2.me/theorems/87ad7400-6c30-560d-a0d0-f0ca4d2a16ac
-- title:
--   Bound On Earlier Region
-- statement:
--   Definitions and structural lemmas for Bound On Earlier Region, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BoundOnEarlierRegion.lean

import Definitions.hex_9a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLSubOneCcle
import Definitions.hex_f5.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffFormOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.FourierDecayAlt.P.StandardPairingDecay
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.StandardPairingDecay


