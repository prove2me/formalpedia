-- Prove2me | solution 1 for GlobalTheory.PsChar.altMultilinear_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:38.774579+00:00
-- url     : https://prove2.me/submissions/dd561ec5-f90c-4f64-8902-690a93576410

import Mathlib
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_99.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLinearExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsChar
variable {R A : Type*} [CommRing A] [Ring R] [Algebra A R]
namespace GlobalTheory.PsChar
theorem _root_.solution (T : R →ₗ[A] A) (n : ℕ) (x : Fin n → R) :
    altMultilinear T n x = alt (fun r => T r) n x := rfl
end GlobalTheory.PsChar
