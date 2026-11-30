-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_isMultiHomog_iff_a95f2f56ff67
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:39.160011+00:00
-- url     : https://prove2.me/submissions/5d55e458-a3bf-490f-bba3-2dcde878dfdb

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Theorems.hex_8d.hex_20.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mdeg_apply_4e4836a224b0
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
theorem _root_.solution (g : MRing ι) (d : K →₀ ℕ) :
    IsMultiHomog g ⇑d ↔ ∀ e ∈ g.support, mdeg e = d :=
  ⟨fun h e he => Finsupp.ext fun k => by rw [mdeg_apply]; exact h e he k,
    fun h e he k => by rw [← mdeg_apply, h e he]⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
