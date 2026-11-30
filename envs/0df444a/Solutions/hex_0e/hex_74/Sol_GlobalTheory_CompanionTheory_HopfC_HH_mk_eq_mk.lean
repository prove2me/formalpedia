-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.HH.mk_eq_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:23:02.607759+00:00
-- url     : https://prove2.me/submissions/a14d1c2d-186b-41ef-b734-19683392d0c4

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries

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
namespace GlobalTheory.CompanionTheory.HopfC
namespace HH
theorem _root_.solution {n : ℕ} {z z' : Zc F n} : HH.mk F n z = HH.mk F n z' ↔ z.1 - z'.1 ∈ Bd F n := by
  rw [← sub_eq_zero, ← map_sub, HH.mk_eq_zero]; rfl
end HH
end GlobalTheory.CompanionTheory.HopfC
