-- Prove2me | solution 1 for GlobalTheory.FrobeniusDefect.nzd_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:04:01.429148+00:00
-- url     : https://prove2.me/submissions/bc95f4c4-35fd-4eb5-9679-6009d12cdd8b

import Mathlib
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEquationOfTwistedCocycleDefect
import Theorems.hex_c5.hex_95.Thm_GlobalTheory_FrobeniusDefect_nzd_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrobeniusDefect
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.FrobeniusDefect
theorem _root_.solution {a : R} (ha : ∀ x : R, a * x = 0 → x = 0) (v : Rˣ) :
    ∀ x : R, (a * v) * x = 0 → x = 0 :=
  nzd_mul ha (fun x h => by simpa using congrArg (fun y => (↑v⁻¹ : R) * y) h)
end GlobalTheory.FrobeniusDefect
