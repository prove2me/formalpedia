-- Prove2me | Definitions.hex_63.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NilpotentOfCharPoly
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NilpotentOfCharPoly
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:46:33.11241+00:00
-- url     : https://prove2.me/theorems/636ec392-d352-5cb3-a170-c274645ded4d
-- title:
--   Nilpotent Of Char Poly
-- statement:
--   Definitions and structural lemmas for Nilpotent Of Char Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NilpotentOfCharPoly.lean

import Definitions.hex_8e.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartSysWOfPartsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix Polynomial
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


