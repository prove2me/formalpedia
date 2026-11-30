-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_exists_form_notMem_9e34f112a8d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T07:55:31.783987+00:00
-- url     : https://prove2.me/submissions/4d72d947-5a52-4b07-867a-2b2adb1a076b

import Mathlib
import Definitions.hex_0c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IdDeg
import Definitions.hex_1f.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LocRing
import Definitions.hex_53.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRing
import Theorems.hex_6f.hex_20.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocRing_isMultiHomog_coordPow_1bf5c2991c29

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 IndefiniteRowSideFullHecke.Inter
namespace GroundTheory.Heights₂.Heights.Inter
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {W : Ideal (MRing ι)}
    (hW : IsRelevant W) (hWp : W.IsPrime) (α : K → ℕ) : ∃ t : MRing ι, IsMultiHomog t α ∧ t ∉ W := by
  choose i hi using hW
  refine ⟨∏ k, (X ⟨k, i k⟩ : MRing ι) ^ α k, SemilocRing.isMultiHomog_coordPow i α, fun h => ?_⟩
  obtain ⟨k, -, hk⟩ := hWp.prod_mem_iff.mp h
  exact hi k (hWp.mem_of_pow_mem _ hk)
end GroundTheory.Heights₂.Heights.Inter
