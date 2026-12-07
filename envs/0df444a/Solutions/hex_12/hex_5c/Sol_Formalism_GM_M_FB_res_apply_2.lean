-- Prove2me | solution 2 for Formalism.GM.M.FB.res_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:40:28.736707+00:00
-- url     : https://prove2.me/submissions/4c44714d-4ce3-411c-b7c0-987375577086

import Definitions.hex_a2.hex_6e.Def_Formalism_MahlerMeasure_IsFrozenInv
import Definitions.hex_96.hex_0e.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FreezeBij
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.M Formalism.GM.M.FB
open MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {N r : ℕ}
theorem solution (m : Fin (N + 1) × Fin r →₀ ℕ) (v : Fin N × Fin r) :
    res m v = m (Fin.castSucc v.1, v.2) := by 
  rfl
