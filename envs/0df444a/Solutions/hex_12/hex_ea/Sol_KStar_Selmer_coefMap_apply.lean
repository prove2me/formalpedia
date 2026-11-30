-- Prove2me | solution 1 for KStar.Selmer.coefMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:36.829804+00:00
-- url     : https://prove2.me/submissions/0911f173-a325-489d-a6a0-a57d8fc3132a

import Mathlib
import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {R : Type*} [CommRing R] {m n m' n' : Type*}
namespace KStar.Selmer
theorem _root_.solution [Fintype n] (Φ : Matrix m n R) (M : Type*) [AddCommGroup M] [Module R M]
    (v : n → M) (i : m) : coefMap Φ M v i = ∑ j, Φ i j • v j := by
  simp [coefMap, LinearMap.sum_apply]
end KStar.Selmer
