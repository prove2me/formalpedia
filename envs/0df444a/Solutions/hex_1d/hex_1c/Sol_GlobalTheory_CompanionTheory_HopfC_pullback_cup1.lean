-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.pullback_cup1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:51:10.054166+00:00
-- url     : https://prove2.me/submissions/e8493925-a0b2-4354-b127-e525b74e8155

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Theorems.hex_c3.hex_a4.Thm_GlobalTheory_CompanionTheory_HopfC_pulln_mul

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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
variable (F)
variable {F}
variable (F)
variable {F} {D : Type} [Category.{0} D] {G : D ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution (m : CoefMap (RingHom.id R) F G) (n : ℕ) (x : Cn F 1) (z : Cn F n) :
    pulln m (n + 1) (cup1 F n x z) = cup1 G n (pulln m 1 x) (pulln m n z) := by
  rw [cup1_apply, cup1_apply, pulln_mul, pulln_pr, pulln_pr]
end GlobalTheory.CompanionTheory.HopfC
