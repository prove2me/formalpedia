-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mem_bounded_degree_exponents_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:45:06.993107+00:00
-- url     : https://prove2.me/submissions/8c2e21b5-8c24-4a4a-bbe4-0c6e02fa9f4b

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {σ : Type*} [Fintype σ] {c : ℕ} {j : σ → ℕ} : j ∈ boundedDegreeExponents σ c ↔ ∑ k, j k ≤ 4 * c := by
  classical
  unfold boundedDegreeExponents
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun k => ?_, h⟩
    rw [Finset.mem_range]
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (j i)) (Finset.mem_univ k)
    omega
end Formalism.MainNotions.G.GLWeightTheory
