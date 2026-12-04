-- Prove2me | Definitions.hex_b2.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowAsm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T14:14:24.180488+00:00
-- url     : https://prove2.me/theorems/b2086ddb-3e12-53ba-b17f-8d43d3f03012
-- title:
--   Cut Germ Low Asm
-- statement:
--   Definitions and structural lemmas for Cut Germ Low Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermLowAsm.lean

import Definitions.hex_86.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLow
import Definitions.hex_4e.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermPartsCompactSupport
import Definitions.hex_8d.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinLeTruncatedExponential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
section vec
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end vec
end
end Formalism.FourierDecayAlt.P.CutBP


