-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.DivisorCycleSwap.sum_eq_zero_of_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:31:40.478955+00:00
-- url     : https://prove2.me/submissions/bb2ee30b-dedc-45ab-b261-3570b866b321

import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_d5.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection
import Definitions.hex_8f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_SwapLoc
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Theorems.hex_42.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_mem_minimalPrimes_of_mem_divSupp_divSupp
import Theorems.hex_7a.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_mem_divSupp_of_divCycle_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
open SwapLoc
open ReciprocityTheory.ChartRestriction.G.AI.I1.DivisorCycleSwap
namespace ReciprocityTheory.ChartRestriction.G.AI.I1.DivisorCycleSwap
theorem _root_.solution {V Z : Ideal (MRingOver F ι)} {n : ℕ} {f t : MRingOver F ι}
    {α β : K → ℕ} (hV : IsProjVarF V (n + 2)) (hf : IsMultiHomog f α) (ht : IsMultiHomog t β)
    (hfV : f ∉ V) (hft : ∀ W ∈ divSupp V f, t ∉ W)
    (hZ : ¬ (IsRelevant Z ∧ Z ∈ (V ⊔ Ideal.span {f} ⊔ Ideal.span {t}).minimalPrimes)) :
    ∑ W ∈ (divSupp_finite V f).toFinset, divCycle V f W * divCycle W t Z = 0 := by
  refine Finset.sum_eq_zero fun W hW => ?_
  rw [Set.Finite.mem_toFinset] at hW
  by_contra hne
  have hZ' := mem_divSupp_of_divCycle_ne_zero (right_ne_zero_of_mul hne)
  exact hZ ⟨hZ'.2, mem_minimalPrimes_of_mem_divSupp_divSupp hV hf ht hfV hft hW hZ'⟩
end ReciprocityTheory.ChartRestriction.G.AI.I1.DivisorCycleSwap
