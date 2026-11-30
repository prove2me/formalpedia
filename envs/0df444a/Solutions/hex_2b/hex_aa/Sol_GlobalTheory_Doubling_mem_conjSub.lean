-- Prove2me | solution 1 for GlobalTheory.Doubling.mem_conjSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:48:47.064506+00:00
-- url     : https://prove2.me/submissions/fd4584a3-9012-4a7c-ad1f-38b4776aa1d1

import Mathlib
import Definitions.hex_b0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaximalIsotropicDoubled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Doubling
variable {E : Type} [Field E] {r : ℕ}
namespace GlobalTheory.Doubling
theorem _root_.solution (c : E ≃+* E) (S : Submodule E (Fin r → E)) (w : Fin r → E) :
    w ∈ conjSub c S ↔ (fun i => c (w i)) ∈ S := ⟨fun h => h, fun h => h⟩
end GlobalTheory.Doubling
