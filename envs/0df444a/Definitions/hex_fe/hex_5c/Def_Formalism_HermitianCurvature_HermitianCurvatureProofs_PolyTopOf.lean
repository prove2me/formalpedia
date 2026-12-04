-- Prove2me | Definitions.hex_fe.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolyTopOf
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PolyTopOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:20:53.098283+00:00
-- url     : https://prove2.me/theorems/fe5ca015-d6bd-5640-b0e6-e9ce35d730bf
-- title:
--   Poly Top Of
-- statement:
--   Definitions and structural lemmas for Poly Top Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PolyTopOf.lean

import Definitions.hex_03.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothOnHOfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral


