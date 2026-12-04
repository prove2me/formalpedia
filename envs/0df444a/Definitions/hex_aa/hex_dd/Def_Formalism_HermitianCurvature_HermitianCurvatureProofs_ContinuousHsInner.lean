-- Prove2me | Definitions.hex_aa.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousHsInner
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousHsInner
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T17:43:19.375513+00:00
-- url     : https://prove2.me/theorems/aadde695-1fa5-5a69-9339-9ff1f2582ba2
-- title:
--   Continuous Hs Inner
-- statement:
--   Definitions and structural lemmas for Continuous Hs Inner, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContinuousHsInner.lean

import Definitions.hex_33.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section cont
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end cont
end Formalism.FourierDecayAlt.P.PBO


