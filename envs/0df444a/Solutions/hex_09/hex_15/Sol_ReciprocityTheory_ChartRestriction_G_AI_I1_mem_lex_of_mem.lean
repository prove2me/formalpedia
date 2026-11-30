-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.mem_lex_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:21:02.637649+00:00
-- url     : https://prove2.me/submissions/efaa25b4-a195-4394-8bf4-b150db561e30

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt
import Theorems.hex_4e.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_weight_lex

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
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {x : MRingOver F ι} {d : K → ℕ}
    (hx : x ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) d) :
    x ∈ weightedHomogeneousSubmodule F (fun p => lexDeg (mw (ι := ι) p)) (lexDeg d) := by
  rw [mem_weightedHomogeneousSubmodule] at hx ⊢
  intro m hm
  rw [weight_lex, hx hm]
end ReciprocityTheory.ChartRestriction.G.AI.I1
