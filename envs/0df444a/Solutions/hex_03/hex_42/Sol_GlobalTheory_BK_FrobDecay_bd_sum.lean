-- Prove2me | solution 1 for GlobalTheory.BK.FrobDecay.bd_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:40:35.63581+00:00
-- url     : https://prove2.me/submissions/6e2f84fa-ec5c-4fba-a419-83799b0c63e2

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusRecursionDifferencesDecayGaussNorm
import Theorems.hex_bc.hex_f0.Thm_GlobalTheory_BK_FrobDecay_bd_add
import Theorems.hex_d0.hex_28.Thm_GlobalTheory_BK_FrobDecay_bd_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.FrobDecay
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.BK.FrobDecay
theorem _root_.solution {α : Type} (s : Finset α) (f : α → K⟦X⟧) {ρ b : ℝ} (hρ : 0 ≤ ρ) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, CoeffBd ρ b (f i)) : CoeffBd ρ b (∑ i ∈ s, f i) :=
  Finset.sum_induction f (CoeffBd ρ b) (fun _ _ => bd_add hρ) (bd_zero hb) h
end GlobalTheory.BK.FrobDecay
