-- Prove2me | solution 1 for GlobalTheory.Honda.TwistedDivision.step_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:39:53.053026+00:00
-- url     : https://prove2.me/submissions/7a079bea-1b62-4c47-8b51-39386fcb4e6e

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormSubLeMaxOfUltrametricField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.TwistedDivision
variable {K : Type} [NormedField K]
namespace GlobalTheory.Honda.TwistedDivision
theorem _root_.solution (τ : K →+* K) (π : K) (c : ℕ → K) (t : ℕ → K) (m : ℕ) :
    step τ π c t (m + 1) = (π * t (m + 2) - ∑ i ∈ Finset.range (m + 1), step τ π c t i * (τ ^ i) (c (m + 1 - i))) /
      (τ ^ (m + 1)) (c 0) := by
  rw [step, Fin.sum_univ_eq_sum_range (fun i => step τ π c t i * (τ ^ i) (c (m + 1 - i)))]
end GlobalTheory.Honda.TwistedDivision
