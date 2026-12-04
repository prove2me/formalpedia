-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyOneRootsEquiv_kummerOpenHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:11:47.338108+00:00
-- url     : https://prove2.me/submissions/8e7b1d33-303c-434b-9798-0d7f627dbd48

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_6a.hex_fa.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_SubsingletonCohomologyOneGalUnitsSubgroupOf
import Definitions.hex_ca.hex_9b.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveDefs
import Definitions.hex_28.hex_0e.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyKummer
import Theorems.hex_9d.hex_5a.Thm_GroundTheory_ProfCoh_cohomologyOneRootsEquiv_symm_mk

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
open CategoryTheory IntermediateField
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
  {U V : OpenSubgroup Gal(Ksep/K)} (h : V ≤ U) {l : ℕ} (hl : (l : K) ≠ 0)
namespace GroundTheory.ProfCoh
theorem _root_.solution (u : Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) :
    cohomologyOneRootsEquiv h hl (kummerOpenHom h hl u) = Submodule.Quotient.mk u := by
  rw [← cohomologyOneRootsEquiv_symm_mk, AddEquiv.apply_symm_apply]
end GroundTheory.ProfCoh
