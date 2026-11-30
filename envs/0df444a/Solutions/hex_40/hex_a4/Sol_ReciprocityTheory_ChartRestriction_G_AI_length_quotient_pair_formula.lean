-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.length_quotient_pair_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:07:22.534544+00:00
-- url     : https://prove2.me/submissions/6915dd74-2130-4933-9eaa-b0141d214e13

import Definitions.hex_f9.hex_fe.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_LengthCokerEqKerAddDimOneOrderSum
import Definitions.hex_4a.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_HeightOneIffDimOne
import Definitions.hex_13.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_LengthEqOfSurjOfKerEq
import Definitions.hex_85.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_LengthTwoGeneratorQuotient
import Theorems.hex_ee.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_AI_length_quotient_kernel
import Theorems.hex_3b.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_AI_length_quotient_cokernel
import Theorems.hex_73.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_AI_dimension_eq_one_of_add_one
import Theorems.hex_e4.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_AI_length_quotient_sum_ord
import Theorems.hex_2a.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_AI_dimOneFormula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI
open Module
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
namespace ReciprocityTheory.ChartRestriction.G.AI
theorem _root_.solution (h2 : ringKrullDim A = 2) {a : A} (ha : a ≠ 0) (b : A)
    (hfin : length A (A ⧸ Ideal.span {a, b}) ≠ ⊤) :
    length A (A ⧸ Ideal.span {a, b}) =
      length A (LinearMap.ker (LinearMap.lsmul A (A ⧸ Ideal.span {a}) b)) +
        ∑ᶠ (p : PrimeSpectrum A) (_ : p.asIdeal.height = 1 ∧ a ∈ p.asIdeal),
          ordLoc p a * ordMod p b := by
  by_cases hu : IsUnit a
  · have h1 : Subsingleton (A ⧸ Ideal.span {a}) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hu)
    have h3 : Subsingleton (A ⧸ Ideal.span {a, b}) :=
      Ideal.Quotient.subsingleton_iff.2
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) hu)
    have h4 : ∀ p : PrimeSpectrum A, a ∉ p.asIdeal := fun p hp =>
      p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp hu)
    simp [h4]
  · have hm : a ∈ IsLocalRing.maximalIdeal A := hu
    have hnt : Nontrivial (A ⧸ Ideal.span {a}) :=
      Ideal.Quotient.nontrivial_iff.2 (fun h => hu (Ideal.span_singleton_eq_top.1 h))
    have hloc : IsLocalRing (A ⧸ Ideal.span {a}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have hd := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ha) hm
    have hd1 : ringKrullDim (A ⧸ Ideal.span {a}) = 1 := by
      rw [h2] at hd
      exact dimension_eq_one_of_add_one _ hd
    have key := (dimOneFormula (A ⧸ Ideal.span {a}) (A ⧸ Ideal.span {a})
      (Ideal.Quotient.mk (Ideal.span {a}) b) hd1 (by rw [length_quotient_cokernel]; exact hfin)).2
    rw [length_quotient_cokernel, length_quotient_kernel, length_quotient_sum_ord h2 ha] at key
    exact key
end ReciprocityTheory.ChartRestriction.G.AI
