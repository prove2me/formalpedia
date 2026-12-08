-- Prove2me | solution 2 for PI.AutLzFinite.SlopeTestRemainingChoices.cT_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:12:51.237082+00:00
-- url     : https://prove2.me/submissions/844c52ad-d853-4b77-a92e-f734aa98afc6

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_7a.hex_a4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismFiniteness_SylvesterLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AutLzFinite PI.AutLzFinite.SlopeTestRemainingChoices
open Matrix
theorem solution {m p : Type} (M : Matrix m p ℂ) : Formalism.UG.cT (starRingEnd ℂ) M = Mᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
