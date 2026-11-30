-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.inhV_projVar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:55:33.205472+00:00
-- url     : https://prove2.me/submissions/75ad829b-9cec-4de9-b8ec-89eddae6e1e3

import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Theorems.hex_e1.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_dim
import Theorems.hex_59.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_homogIdeal
import Theorems.hex_cb.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_relevant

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
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*}
  [Field F]
variable [DecidableEq (Σ k, ι k)]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution (S : Finset (Σ k, ι k)) (d : ℕ) (h : ∀ k, ∃ i, (⟨k, i⟩ : Σ k, ι k) ∉ S)
    (hc : Nat.card {s // s ∉ S} = d + Fintype.card K) : IsProjVarF (inhV F S) d :=
  ⟨⟨inferInstance, inhV_homogIdeal S, inhV_relevant S h⟩, by rw [inhV_dim, hc]⟩
end ReciprocityTheory.ChartRestriction.G.AI.I1
