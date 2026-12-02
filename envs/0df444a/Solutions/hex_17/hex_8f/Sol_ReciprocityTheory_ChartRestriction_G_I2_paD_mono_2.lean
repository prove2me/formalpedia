-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.paD_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:40:26.35916+00:00
-- url     : https://prove2.me/submissions/0eb4e319-3a28-42a8-8ffb-c0db47d013a9

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA
import Theorems.hex_9c.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_tm_inj
import Theorems.hex_11.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_I2_paPF_iter
import Theorems.hex_59.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_I2_paPD_monomial
import Theorems.hex_17.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_I2_paPF_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (α β : ι →₀ ℕ) : paD α (paMono β) = if α = β then (paFact α : ℂ) else 0 := by
  unfold paD polyDeriv
  rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl, one_mul]
  have := paPF_iter _ (MvPolynomial.monomial β 1)
    (fun k => (Finsupp.toMultiset α).toList.get (k.cast (Multiset.length_toList _).symm)) 0
  simp only at this ⊢
  rw [paMono, this, paPF_zero, paPD_monomial]
  have hl : List.ofFn (fun k : Fin (Multiset.card (Finsupp.toMultiset α)) =>
      (Finsupp.toMultiset α).toList.get (k.cast (Multiset.length_toList _).symm)) =
      (Finsupp.toMultiset α).toList := by
    apply List.ext_get (by simp)
    intro k h1 h2; simp
  rw [hl, Multiset.coe_toList]
  by_cases h : α = β
  · subst h; simp
  · rw [if_neg (fun h' => h (pa_tm_inj h').symm), if_neg h]
end ReciprocityTheory.ChartRestriction.G.I2
