-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomology__two_eq_zero_iff_bb08cd7d7273
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:37:25.110199+00:00
-- url     : https://prove2.me/submissions/103c0df2-f5ef-484f-b77e-541f49059f79

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Theorems.hex_a5.hex_d3.Thm_GroundTheory_ProfCoh_cochainOf_d_one_apply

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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (A : Rep.{u} k G) [IsDiscreteRep A] (z : cocycles A 2) :
    cohomologyπ A 2 z = 0 ↔ ∃ f : G → A, IsLocallyConstant f ∧ ∀ g h : G,
      cochainOf A (cocycleι A 2 z) ![g, h] = A.ρ g (f h) - f (g * h) + f g := by
  change ((cochainsComplex A).homologyπ 2).hom z = 0 ↔ _
  rw [homologyπ_eq_zero_iff, CochainComplex.prev_nat_succ]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun g => cochainOf A w ![g],
      (isLocallyConstant_cochainOf w).comp_continuous
        (continuous_pi fun i => by fin_cases i; exact continuous_id), fun g h => ?_⟩
    have e := congrArg (fun c => cochainOf A c ![g, h]) hw
    rw [cochainOf_d_one_apply] at e
    exact e.symm
  · rintro ⟨f, hf, hfz⟩
    refine ⟨mkCochain A (fun v : Fin 1 → G => f (v 0)) (hf.comp_continuous (continuous_apply 0)), ?_⟩
    apply cochainOf_injective
    funext v
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv, cochainOf_d_one_apply]
    exact (hfz (v 0) (v 1)).symm
end GroundTheory.ProfCoh
