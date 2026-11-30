-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.sum_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:55:40.446955+00:00
-- url     : https://prove2.me/submissions/581ba2cc-6b43-4e30-abf6-a6ec949fb42b

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_7c.hex_10.Thm_Formalism_MainNotions_OrbitPlaces_sum_ite_one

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
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution (D : D7) (f : ℕ → ℝ) (c : ℝ) :
    ∑ j ∈ SizeData₂.lifts D, (f j + (if j = 1 then c else 0)) = (∑ j ∈ SizeData₂.lifts D, f j) + c := by
  rw [Finset.sum_add_distrib, sum_ite_one]
end Formalism.MainNotions.OrbitPlaces
