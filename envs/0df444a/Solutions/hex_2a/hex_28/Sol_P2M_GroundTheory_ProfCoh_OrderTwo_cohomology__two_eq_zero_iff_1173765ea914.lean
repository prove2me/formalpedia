-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__two_eq_zero_iff_1173765ea914
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:16:23.192156+00:00
-- url     : https://prove2.me/submissions/cd027385-e4a3-48a3-b0fe-2bfb2eb76576

import Mathlib
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_5f.hex_6d.Def_GroundTheory_ProfiniteCohomology_RealPlaces_OrderTwo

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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology
open GroundTheory.ProfCoh.OrderTwo
variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A]
variable [DiscreteTopology G]
namespace GroundTheory.ProfCoh.OrderTwo
theorem _root_.solution (z : _root_.GroundTheory.ProfCoh.cocycles A 2) :
    cohomologyπ A 2 z = 0 ↔ ∃ f : G → A, ∀ g h : G,
      cochainOf A (cocycleι A 2 z) ![g, h] = A.ρ g (f h) - f (g * h) + f g := by
  change ((cochainsComplex A).homologyπ 2).hom z = 0 ↔ _
  rw [homologyπ_eq_zero_iff, CochainComplex.prev_nat_succ]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun g => cochainOf A w ![g], fun g h => ?_⟩
    have e := congrArg (fun c => cochainOf A c ![g, h]) hw
    rw [cochainOf_d_one] at e
    exact e.symm
  · rintro ⟨f, hfz⟩
    refine ⟨mkCochain A (fun v : Fin 1 → G => f (v 0))
      ((IsLocallyConstant.of_discrete f).comp_continuous (continuous_apply 0)), ?_⟩
    apply cochainOf_injective
    funext v
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv, cochainOf_d_one]
    exact (hfz (v 0) (v 1)).symm
end GroundTheory.ProfCoh.OrderTwo
