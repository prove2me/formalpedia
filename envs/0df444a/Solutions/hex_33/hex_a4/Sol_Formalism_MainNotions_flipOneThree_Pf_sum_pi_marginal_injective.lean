-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sum_pi_marginal_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:20:28.469449+00:00
-- url     : https://prove2.me/submissions/d8f08ed1-8f7d-4bb6-bce4-d1264e80f77b

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
import Theorems.hex_b7.hex_e1.Thm_Formalism_MainNotions_flipOneThree_Pf_card_fiber_restriction_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (φ : ι' → ι)
    (hφ : Function.Injective φ) (S : Finset ℕ) (g : (ι' → ℕ) → ℝ) :
    ∑ A ∈ Fintype.piFinset (fun _ : ι => S), g (A ∘ φ) =
      (S.card : ℝ) ^ (Fintype.card ι - Fintype.card ι') * ∑ A' ∈ Fintype.piFinset (fun _ : ι' => S), g A' := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Fintype.piFinset (fun _ : ι => S))
    (t := Fintype.piFinset (fun _ : ι' => S)) (g := fun A => A ∘ φ)
    (fun A hA => Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 hA (φ i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun A' hA' => ?_
  have h1 : ∑ A ∈ (Fintype.piFinset (fun _ : ι => S)).filter (fun A => A ∘ φ = A'), g (A ∘ φ) =
      ∑ A ∈ (Fintype.piFinset (fun _ : ι => S)).filter (fun A => A ∘ φ = A'), g A' :=
    Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.1 hA).2]
  rw [h1, Finset.sum_const, nsmul_eq_mul, card_fiber_restriction_pi φ hφ S A' (Fintype.mem_piFinset.1 hA')]
  push_cast
  rfl
end Formalism.MainNotions.flipOneThree.Pf
