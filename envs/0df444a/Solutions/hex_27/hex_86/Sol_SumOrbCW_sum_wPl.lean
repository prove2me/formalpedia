-- Prove2me | solution 1 for SumOrbCW.sum_wPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:07:24.324999+00:00
-- url     : https://prove2.me/submissions/cd34824a-ce86-487b-b573-7ff6c646f1ee

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3d.hex_2f.Def_Formalism_TameInertiaTowers_CentralOrderTwo_OrderOfThreeUnitsTwoPow
import Definitions.hex_a1.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitSumCount_TauPlBijective
import Theorems.hex_0d.hex_c9.Thm_SumOrbCW_tauPl_bijective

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
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open SumOrbCW
namespace SumOrbCW
theorem _root_.solution (D : D7) (j : ℕ) : (∑ z : Bool × HH D, wPl D j z) = ∑ τ : D.what₂.Tau, wj D j τ :=
  (tauPl_bijective D).sum_comp (wj D j)
end SumOrbCW
