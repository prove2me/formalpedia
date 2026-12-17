-- Prove2me | solution 1 for GlobalTheory.Mum.Wit.pfac_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:11:32.66407+00:00
-- url     : https://prove2.me/submissions/a1431ecf-ecac-41f4-b07e-dbfb15c52031

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FacAlg
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Theorems.hex_e6.hex_f2.Thm_GlobalTheory_Mum_Wit_fac_e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PolDeg GlobalTheory.TChart
open GlobalTheory GlobalTheory.Mum
variable {R : Type} [CommRing R] [IsDomain R]
attribute [instance] PFactor.ring PFactor.star PFactor.mod
namespace GlobalTheory.Mum
namespace Wit
theorem _root_.solution : Wit.pfac.e ≠ 0 ∧ Wit.pfac.e ≠ 1 := Wit.fac_e
end Wit
end GlobalTheory.Mum
