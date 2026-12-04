-- Prove2me | Definitions.hex_bd.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSuppHyp
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSuppHyp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:38:23.831555+00:00
-- url     : https://prove2.me/theorems/bd25ed77-97f2-5d89-965f-f2e20f0e13d7
-- title:
--   Cut EXPb Supp Hyp
-- statement:
--   Definitions and structural lemmas for Cut EXPb Supp Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutEXPbSupp
section hyp
variable {m : ℕ}
def dS (m : ℕ) : Fin (m + 1) → ℂ := fun i => if i = Fin.last m then -1 else 1
end hyp
end Formalism.FourierDecayAlt.P.CutEXPbSupp


