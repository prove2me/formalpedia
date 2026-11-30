-- Prove2me | solution 1 for GlobalTheory.LB.invertible_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:55:26.381412+00:00
-- url     : https://prove2.me/submissions/f91d6059-59b3-403b-bf7e-ad233dcea36b

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_d7.hex_21.Thm_GlobalTheory_invertible_of_ringEquiv
import Theorems.hex_38.hex_c1.Thm_GlobalTheory_LB_invertible_sec_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.LB
variable {X : Scheme.{0}}
variable {R : Type} [CommRing R] {L M : LB (Sp R)}
namespace GlobalTheory.LB
theorem _root_.solution (hL : L.IsLB) : Module.Invertible R (LB.Sec L) :=
  have := invertible_sec_top hL
  invertible_of_ringEquiv (globalRingEquiv R).symm fun a σ => by
    change a • σ = globalRingEquiv R ((globalRingEquiv R).symm a) • σ
    rw [RingEquiv.apply_symm_apply]
end GlobalTheory.LB
