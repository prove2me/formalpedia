-- Prove2me | Definitions.hex_aa.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPDecompNu
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPDecompNu
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:36:34.306567+00:00
-- url     : https://prove2.me/theorems/aa3f6d7d-8c8b-5b9f-983f-5c3755c29c36
-- title:
--   Cut JAPRCPDecomp Nu
-- statement:
--   Definitions and structural lemmas for Cut JAPRCPDecomp Nu, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRCPDecompNu.lean

import Definitions.hex_f5.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPDecompPS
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
set_option linter.unusedSimpArgs false
variable {k : ℕ}
def Su (k : ℕ) (i j : Fin (k + 1)) : Mb k := Matrix.single i j 1
def nuG (k : ℕ) (v s w : ℂ) : Mb k :=
  1 + (v - 1) • Su k 0 0 + s • (Su k 0 (Fin.last k) + Su k (Fin.last k) 0) + (w - 1) • Su k (Fin.last k) (Fin.last k)
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.Dc


