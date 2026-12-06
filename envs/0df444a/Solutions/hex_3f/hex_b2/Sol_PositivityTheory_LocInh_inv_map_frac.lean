-- Prove2me | solution 1 for PositivityTheory.LocInh.inv_map_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:37:56.055976+00:00
-- url     : https://prove2.me/submissions/8e8b4564-11cc-4a71-b2d3-c74d1234444e

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace PositivityTheory.LocInh
theorem _root_.solution {A B E : Type} [CommRing A] [CommRing B] [Field E] {F : B →+* E} {f : A →+* B}
    {g : A →+* E} (h : Fac F f g) {a t y : A} {m n : ℕ} {x : B} (e : f a ^ m * f t ^ n * x = f y) :
    g y = g a ^ m * (g t ^ n * F x) := by
  have h1 := congrArg F e
  rw [map_mul, map_mul, map_pow, map_pow, h, h, h] at h1
  rw [← h1, mul_assoc]
end PositivityTheory.LocInh
