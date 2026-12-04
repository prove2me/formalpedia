-- Prove2me | Definitions.hex_8b.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPRcSmooth
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPRcSmooth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T12:00:17.203133+00:00
-- url     : https://prove2.me/theorems/8b56cf2b-1383-54e0-b6be-b68e35b44d8a
-- title:
--   Cut JAPRCPRc Smooth
-- statement:
--   Definitions and structural lemmas for Cut JAPRCPRc Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRCPRcSmooth.lean

import Definitions.hex_a1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCoreCut
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP


