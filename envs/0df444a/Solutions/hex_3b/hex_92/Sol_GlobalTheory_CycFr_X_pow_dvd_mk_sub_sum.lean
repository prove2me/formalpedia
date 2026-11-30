-- Prove2me | solution 1 for GlobalTheory.CycFr.X_pow_dvd_mk_sub_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:07.711787+00:00
-- url     : https://prove2.me/submissions/2b814081-3ca1-4fbf-b048-9f4886cb3116

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_8c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntAlgebraMapInjectiveOfCharZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr
namespace GlobalTheory.CycFr
theorem _root_.solution {O : Type} [CommRing O] (c : ℕ → O) (N : ℕ) :
    (X : O⟦X⟧) ^ N ∣ PowerSeries.mk c - ∑ k ∈ Finset.range N, C (c k) * X ^ k := by
  rw [X_pow_dvd_iff]
  intro m hm
  simp [map_sum, hm]
end GlobalTheory.CycFr
