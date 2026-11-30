-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Rel.exists_sub_sum_mem_Tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:36:28.317411+00:00
-- url     : https://prove2.me/submissions/35163bd5-9e56-4748-b689-b24943a45e4c

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a1.hex_61.Thm_UpperTheory_V_Alg_coeff_wcomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel
namespace UpperTheory.V.UnitaryThreeInertia.Rel
theorem _root_.solution {O σ : Type} [CommRing O] [Finite σ] (a : Ideal O) (N : ℕ) (wt : σ → ℤ)
    (f : MvPowerSeries σ O) : ∃ S : Finset ℤ, f - ∑ j ∈ S, wcomp O wt j f ∈ Tr σ a N := by
  classical
  refine ⟨(Finsupp.finite_of_degree_lt (σ := σ) N).toFinset.image (Finsupp.weight wt), fun n => ?_⟩
  by_cases hn : Finsupp.degree n < N
  · rw [map_sub, map_sum]
    simp only [coeff_wcomp]
    rw [Finset.sum_eq_single (Finsupp.weight wt n), if_pos rfl, sub_self]
    · exact zero_mem _
    · exact fun j _ hj => if_neg hj.symm
    · exact fun h => absurd (Finset.mem_image_of_mem _ (by simpa using hn)) h
  · rw [show N - Finsupp.degree n = 0 by omega]
    simp
end UpperTheory.V.UnitaryThreeInertia.Rel
