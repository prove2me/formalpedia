-- Prove2me | Definitions.hex_8b.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDtrSGen
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDtrSGen
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T07:14:42.636249+00:00
-- url     : https://prove2.me/theorems/8b5c553f-37ae-5c28-8e12-1f3302bb56f5
-- title:
--   Cut JATCDtr SGen
-- statement:
--   Definitions and structural lemmas for Cut JATCDtr SGen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJATCDtrSGen.lean

import Definitions.hex_a5.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCModConstCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.DT
noncomputable section
variable {n : ℕ}
def cols (x : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun p i => x i p
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.DT


