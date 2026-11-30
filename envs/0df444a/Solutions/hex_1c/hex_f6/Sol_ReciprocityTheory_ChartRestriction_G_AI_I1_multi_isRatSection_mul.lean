-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.multi_isRatSection_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:25:41.876225+00:00
-- url     : https://prove2.me/submissions/af65145f-6a6f-4c1d-8082-31a6c63481e1

import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Theorems.hex_fc.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_mul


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
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {V : Ideal (MRingOver F ι)} (hV : V.IsPrime) {a b : K → ℤ}
    {f g f' g' : MRingOver F ι} (hs : IsRatSection V a f g) (hs' : IsRatSection V b f' g') :
    IsRatSection V (a + b) (f * f') (g * g') := by
  obtain ⟨α, β, hf, hg, hfV, hgV, h⟩ := hs
  obtain ⟨α', β', hf', hg', hfV', hgV', h'⟩ := hs'
  refine ⟨α + α', β + β', isMultiHomog_mul hf hf', isMultiHomog_mul hg hg', ?_, ?_, ?_⟩
  · intro hm
    rcases hV.mem_or_mem hm with h1 | h1
    · exact hfV h1
    · exact hfV' h1
  · intro hm
    rcases hV.mem_or_mem hm with h1 | h1
    · exact hgV h1
    · exact hgV' h1
  · intro k
    have e1 := h k
    have e2 := h' k
    simp only [Pi.add_apply, Nat.cast_add]
    omega
end ReciprocityTheory.ChartRestriction.G.AI.I1
