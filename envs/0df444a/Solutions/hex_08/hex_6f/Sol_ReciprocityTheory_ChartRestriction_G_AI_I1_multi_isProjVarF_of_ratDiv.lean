-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.multi_isProjVarF_of_ratDiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:58:29.86625+00:00
-- url     : https://prove2.me/submissions/0a1acef7-e40a-4fb5-9986-ac6557b623fe

import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Theorems.hex_75.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isProjVarF_of_mem_divSupp
import Theorems.hex_dc.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_mem_of_ratDiv_ne_zero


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
theorem _root_.solution {V W : Ideal (MRingOver F ι)} {n : ℕ} {A : K → ℤ}
    {f g : MRingOver F ι} (hV : IsProjVarF V (n + 1)) (hs : IsRatSection V A f g)
    (hW : ratDiv V f g W ≠ 0) : IsProjVarF W n := by
  obtain ⟨α, β, hα, hβ, hf, hg, -⟩ := hs
  rcases mem_of_ratDiv_ne_zero hW with h | h
  · exact isProjVarF_of_mem_divSupp hV hα hf h
  · exact isProjVarF_of_mem_divSupp hV hβ hg h
end ReciprocityTheory.ChartRestriction.G.AI.I1
