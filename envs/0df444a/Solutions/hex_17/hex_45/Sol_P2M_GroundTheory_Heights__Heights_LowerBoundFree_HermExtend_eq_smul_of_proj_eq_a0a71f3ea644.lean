-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_eq_smul_of_proj_eq_a0a71f3ea644
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:12:56.804003+00:00
-- url     : https://prove2.me/submissions/37845d5c-a9e2-402b-838b-9a051a880f8b

import Mathlib
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Theorems.hex_30.hex_35.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_secAt_proj_a4ae2ccc7942
import Theorems.hex_6b.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_secAt_proj_self_e134c68e7ce5
import Theorems.hex_db.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_coef_ne_zero_a18ea9446006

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
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
theorem _root_.solution {z w : (Σ k, ι k) → ℂ} (hz : z ∈ blocksNe ι) (h : proj w = proj z) :
    ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ z = torusSmul c w := by
  have e : z = torusSmul (coefAt z w) w := by rw [← secAt_proj, h, secAt_proj_self hz]
  exact ⟨coefAt z w, coef_ne_zero (e ▸ hz), e⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
