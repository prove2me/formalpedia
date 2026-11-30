-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.hB_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:37:06.838012+00:00
-- url     : https://prove2.me/submissions/380b4078-0f6f-4294-badf-d626349d3373

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_81.hex_95.Thm_P2M_Formalism_MainNotions_TwistedPlaces_eta_le_b__834b4fac9864
import Theorems.hex_a8.hex_8d.Thm_P2M_Formalism_MainNotions_TwistedPlaces_S_le_b__3032aa856e1d
import Theorems.hex_b7.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_t_le_eta
import Theorems.hex_82.hex_25.Thm_P2M_Formalism_MainNotions_TwistedPlaces_b__le_c1102b2fd804

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : hB L ≤ 2 * L.sc.b := by
  unfold hB
  have := b'_le L hC P hPar hL
  have := S_le_b' L P; have := eta_le_b' L P; have := t_le_eta L P
  have hb : 4 ≤ L.sc.b := hL.b4
  linarith
end Formalism.MainNotions.TwistedPlaces
