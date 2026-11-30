-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.mem_intW_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:35:11.580595+00:00
-- url     : https://prove2.me/submissions/6157683b-c276-48e7-a6b7-85f5cc779d11

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
variable {Dx : DivX D} {T : TwForms D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution (w : D.what₂.places.Pl) {a : D.what₂.LL} (ha : a ≠ 0) :
    a ∈ intW D.what₂.places w ↔ 0 ≤ vAdd (D.plEq w) a := by
  show (0 : WithTop ℤ) ≤ D.what₂.places.val w a ↔ _
  rw [D.val_eq w _ ha, ← WithTop.coe_zero, WithTop.coe_le_coe]
end Formalism.MainNotions.OrbitPlaces
