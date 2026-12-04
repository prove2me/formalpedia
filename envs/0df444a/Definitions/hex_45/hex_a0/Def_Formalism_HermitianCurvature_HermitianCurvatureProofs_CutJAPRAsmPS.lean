-- Prove2me | Definitions.hex_45.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRAsmPS
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRAsmPS
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:27:29.309859+00:00
-- url     : https://prove2.me/theorems/45a063c4-3fc1-5266-ad7e-6af09e01a353
-- title:
--   Cut JAPRAsm PS
-- statement:
--   Definitions and structural lemmas for Cut JAPRAsm PS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRAsmPS.lean

import Definitions.hex_0f.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPolyRadialCut
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
noncomputable section
namespace Asm
def ggP (TT : ℝ) : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (TT : ℂ)
end Asm
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR


