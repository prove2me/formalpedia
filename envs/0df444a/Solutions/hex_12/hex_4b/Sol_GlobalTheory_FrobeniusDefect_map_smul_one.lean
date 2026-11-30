-- Prove2me | solution 1 for GlobalTheory.FrobeniusDefect.map_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:59:22.530783+00:00
-- url     : https://prove2.me/submissions/e4919348-1b12-4a1e-898d-ad0ad97e000a

import Mathlib
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEquationOfTwistedCocycleDefect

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
theorem _root_.solution (f : R →+* R) (c : R) :
    (c • (1 : Matrix (Fin d) (Fin d) R)).map f = f c • (1 : Matrix (Fin d) (Fin d) R) := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
end GlobalTheory.FrobeniusDefect
