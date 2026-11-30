-- Prove2me | solution 1 for TunnellMap.sourceRoster_nodup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T16:30:21.958581+00:00
-- url     : https://prove2.me/submissions/fd8b690a-35a1-43ca-b8b2-afbbd9791f49

import Definitions.hex_f6.hex_4d.Def_TunnellMap_RecordDeferredAcceptanceCorrect
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
import Definitions.hex_eb.hex_8b.Def_TunnellMap_Finiteness
import Definitions.hex_74.hex_69.Def_TunnellMap_KernelArith
import Definitions.hex_b6.hex_0b.Def_TunnellMap_ComputableRoster
import Theorems.hex_08.hex_3e.Thm_TunnellMap_orbit_canonicalBResidualRepresentative
attribute [local simp] TunnellMap.orbit_canonicalBResidualRepresentative



set_option autoImplicit true
open TunnellMap
variable {n : ℤ} [Fintype (BOddRep n)]
open RecordDA
namespace TunnellMap
theorem _root_.solution : (sourceRoster n).Nodup := by
  rw [sourceRoster]
  refine List.Nodup.map_on ?_ residualSourceOrder_nodup
  intro q₁ _ q₂ _ heq
  rw [← orbit_canonicalBResidualRepresentative q₁, heq,
    orbit_canonicalBResidualRepresentative]
end TunnellMap
