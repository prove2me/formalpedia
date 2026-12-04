-- Prove2me | Definitions.hex_93.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPDecompDer
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPDecompDer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:48:09.430743+00:00
-- url     : https://prove2.me/theorems/9336cd3c-6c0b-54ac-8376-23947af63f4f
-- title:
--   Cut JAPRCPDecomp Der
-- statement:
--   Definitions and structural lemmas for Cut JAPRCPDecomp Der, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRCPDecompDer.lean

import Definitions.hex_0c.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPDecompDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.Dc
open Formalism.FourierDecayAlt.P.B2x3 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TheSec Formalism.FourierDecayAlt.B2
noncomputable section
variable {k r : ℕ}
def aa (r : ℕ) (G G' X : Mb k) : Q.Mx k r := e0 k r (G * X * G')
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.Dc


