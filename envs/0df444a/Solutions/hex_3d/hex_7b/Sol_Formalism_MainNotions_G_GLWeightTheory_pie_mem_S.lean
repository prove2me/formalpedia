-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.pie_mem_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:18:57.872601+00:00
-- url     : https://prove2.me/submissions/55159f3b-5cc6-4a76-bc72-28991e2bdfc1

import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
import Definitions.hex_a3.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {n : ℕ} {lam : Fin n → ℕ} {b : ℕ} {mu : Fin n → ℕ} :
    mu ∈ pie_S lam b ↔ (∀ j, lam j ≤ mu j) ∧ ∑ j, mu j = ∑ j, lam j + b := by
  unfold pie_S
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, h1, h2⟩
    rw [Finset.mem_range]
    have := Finset.single_le_sum (f := mu) (fun i _ => Nat.zero_le (mu i)) (Finset.mem_univ j)
    omega
end Formalism.MainNotions.G.GLWeightTheory
