-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mConeMap_of_homog_5c30ae99bf6e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:14:18.112662+00:00
-- url     : https://prove2.me/submissions/e4055de4-e643-4bfb-b5eb-43c92e4d3b63

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Theorems.hex_39.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_isMultiHomog_iff_a95f2f56ff67
import Theorems.hex_d3.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mConeMap_eq_sum_df03185867c5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
theorem _root_.solution (y : (Σ k, ι k) → Ω) {g : MRing ι} {d : K →₀ ℕ} (hg : IsMultiHomog g ⇑d) :
    mConeMap y g = monomial d (aeval y g) := by
  classical
  rw [isMultiHomog_iff] at hg
  rw [mConeMap_eq_sum]
  conv_rhs => rw [g.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [hg e he, aeval_monomial, algebraMap_int_eq, eq_intCast]
end GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
