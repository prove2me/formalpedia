-- Prove2me | solution 2 for GlobalTheory.Doubling.mem_conjSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:17.880076+00:00
-- url     : https://prove2.me/submissions/c2503981-cc2b-4750-8b4f-a2dc6a688dab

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
theorem solution (c : E ≃+* E) (S : Submodule E (Fin r → E)) (w : Fin r → E) :
    w ∈ conjSub c S ↔ (fun i => c (w i)) ∈ S := by 
  exact Iff.rfl
