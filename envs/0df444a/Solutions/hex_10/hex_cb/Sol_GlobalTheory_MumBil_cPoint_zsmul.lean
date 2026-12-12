-- Prove2me | solution 1 for GlobalTheory.MumBil.cPoint_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:02:59.488844+00:00
-- url     : https://prove2.me/submissions/137c56c4-01d7-4be8-9053-97f69f2deac7

import Mathlib
import Definitions.hex_91.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinProdIsGen
import Definitions.hex_e7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordLambdaBilinearIntegralCombinations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumBil
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
namespace GlobalTheory.MumBil
theorem _root_.solution (T : Over (Spec (CommRingCat.of R))) (n : ℤ) (a : D.X) : DVR.cP D T (n • a) = DVR.cP D T a ^ n :=
  congrArg Additive.toMul (map_zsmul (cPm T) n a)
end GlobalTheory.MumBil
