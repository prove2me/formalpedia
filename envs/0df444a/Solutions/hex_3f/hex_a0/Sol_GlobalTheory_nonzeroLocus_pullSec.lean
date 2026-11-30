-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_pullSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:19.472886+00:00
-- url     : https://prove2.me/submissions/07cbc78a-2cc2-454d-8f4f-45a9965fd6eb

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_3f.hex_26.Thm_GlobalTheory_mem_nonzeroLocus_iff_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X}
variable {K K' : Type} [Fintype K] [Fintype K']
namespace GlobalTheory
theorem _root_.solution (φ : K → (Y ⟶ X)) (ε : K → ℤ) (s : (LB.LinComb L φ ε).Sec) (h : Z ⟶ Y) :
    nonzeroLocus (DVR.pullSec L φ ε s h) = h ⁻¹ᵁ nonzeroLocus s := by
  refine SetLike.ext fun y => ?_
  have key : ∀ j : K → L.ι, y ∈ LB.wchart L (fun k => h ≫ φ k) j →
      (y ∈ nonzeroLocus (DVR.pullSec L φ ε s h) ↔ h y ∈ nonzeroLocus s) := fun j hj => by
    have hj' : h y ∈ LB.wchart L φ j := Set.mem_iInter.2 fun k => Set.mem_iInter.1 hj k
    have e : gs (𝟙 Z) y (LB.wchart L (fun k => h ≫ φ k) j) ((DVR.pullSec L φ ε s h).f j) =
        gs h y (LB.wchart L φ j) (s.f j) :=
      (gs_res (𝟙 Z) y _ hj _).trans ((gs_pull (𝟙 Z) h y _ hj' _).trans (by rw [Category.id_comp]))
    rw [mem_nonzeroLocus_iff_isUnit (DVR.pullSec L φ ε s h) hj, mem_nonzeroLocus_iff_pull s h y hj']
    exact (congrArg IsUnit e).to_iff
  constructor
  · intro hy
    obtain ⟨j, hj⟩ := exists_chart_of_mem_nonzeroLocus hy
    exact (key j hj).1 hy
  · intro hy
    obtain ⟨j, hj⟩ := exists_chart_of_mem_nonzeroLocus (show h y ∈ nonzeroLocus s from hy)
    exact (key j (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hj k)).2 hy
end GlobalTheory
