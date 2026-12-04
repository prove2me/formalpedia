-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomology__one_eq_zero_iff_of_trivial_bcb2bac54ad5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:37:33.397154+00:00
-- url     : https://prove2.me/submissions/2f9ba9dd-047e-4613-9a4d-639880a4682d

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Theorems.hex_05.hex_f3.Thm_GroundTheory_ProfCoh_cochainsComplex_d_zero_one_eq_zero_of_trivial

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
theorem _root_.solution (A : Rep.{u} k G) [IsDiscreteRep A]
    (hA : ∀ (g : G) (a : A), A.ρ g a = a) (z : cocycles A 1) :
    cohomologyπ A 1 z = 0 ↔ ∀ g : G, cochainOf A (cocycleι A 1 z) ![g] = 0 := by
  change ((cochainsComplex A).homologyπ 1).hom z = 0 ↔ _
  rw [homologyπ_eq_zero_iff, CochainComplex.prev_nat_succ,
    cochainsComplex_d_zero_one_eq_zero_of_trivial A hA]
  constructor
  · rintro ⟨w, hw⟩ g
    have e := congrArg (fun c => cochainOf A c ![g]) hw
    exact e.symm
  · intro h
    refine ⟨0, ?_⟩
    apply cochainOf_injective
    funext v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [hv]
    exact (h (v 0)).symm
end GroundTheory.ProfCoh
