-- Prove2me | solution 1 for GroundTheory.ProfCoh.cocycleOf_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:34:13.5784+00:00
-- url     : https://prove2.me/submissions/3524b2ac-26c0-4f38-8add-082ac217a1c5

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
import Theorems.hex_dd.hex_0d.Thm_GroundTheory_ProfCoh_iCycles_cocycleOf
import Theorems.hex_4a.hex_0e.Thm_GroundTheory_ProfCoh_iCycles_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {B : Rep.{u} k H}
  [IsDiscreteRep B]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (v : locallyConstantCochains B n)
    (hv : ((cochainsComplex B).d n (n + 1)).hom v = 0) (z : cocycles B n) :
    cocycleOf n v hv = z ↔ ((cochainsComplex B).iCycles n).hom z = v :=
  ⟨fun h => h ▸ iCycles_cocycleOf n v hv, fun h =>
    iCycles_injective _ n ((iCycles_cocycleOf n v hv).trans h.symm)⟩
end GroundTheory.ProfCoh
