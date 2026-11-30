-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.length_two_generator_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:18:45.430862+00:00
-- url     : https://prove2.me/submissions/8c72332b-fcc1-45f8-8d6c-65aee68faa0f

import Definitions.hex_f9.hex_fe.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_LengthCokerEqKerAddDimOneOrderSum
import Definitions.hex_4a.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_HeightOneIffDimOne
import Definitions.hex_13.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_LengthEqOfSurjOfKerEq
import Definitions.hex_85.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_LengthTwoGeneratorQuotient
import Theorems.hex_40.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_AI_length_quotient_pair_formula
import Theorems.hex_09.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_AI_length_ker_ne_top
import Theorems.hex_1c.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AI_length_ker_swap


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
namespace ReciprocityTheory.ChartRestriction.G.AI
theorem _root_.solution : LocalLengthMultiplicativity := by
  intro A _ _ _ _ a b h2 ha hb hfin
  have hfin' : length A (A ⧸ Ideal.span {b, a}) ≠ ⊤ := by rwa [Set.pair_comm]
  have h1 := length_quotient_pair_formula h2 ha b hfin
  have h1' := length_quotient_pair_formula h2 hb a hfin'
  have hs := length_ker_swap a b ha hb
  have ht := length_ker_ne_top a b ha hb hfin
  refine ⟨h1, ⟨hs, ht⟩, ?_⟩
  rw [Set.pair_comm, h1, ← hs] at h1'
  exact ENat.add_right_injective_of_ne_top ht h1'
end ReciprocityTheory.ChartRestriction.G.AI
