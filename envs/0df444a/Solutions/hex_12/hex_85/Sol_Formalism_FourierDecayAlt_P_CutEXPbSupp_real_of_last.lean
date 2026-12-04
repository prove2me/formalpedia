-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEXPbSupp.real_of_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:56:18.544911+00:00
-- url     : https://prove2.me/submissions/5a281af0-13ad-4800-94fd-b3b0054f53b1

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
theorem _root_.solution {x : ℝ} (h : (x : ℂ) = -1) : x = -1 := by exact_mod_cast h
end Formalism.FourierDecayAlt.P.CutEXPbSupp
