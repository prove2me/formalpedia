-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEXPbSupp.real_of_cs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:09:23.290344+00:00
-- url     : https://prove2.me/submissions/09a179e8-dd07-4b42-93b6-ab320e6236d2

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_bd.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSuppHyp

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXPbSupp
variable {m : ℕ}
namespace Formalism.FourierDecayAlt.P.CutEXPbSupp
theorem _root_.solution {x : ℝ} (h : (x : ℂ) = 1) : x = 1 := by exact_mod_cast h
end Formalism.FourierDecayAlt.P.CutEXPbSupp
