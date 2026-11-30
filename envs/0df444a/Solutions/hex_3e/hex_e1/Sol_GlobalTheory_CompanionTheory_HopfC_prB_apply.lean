-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.prB_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:28:46.251957+00:00
-- url     : https://prove2.me/submissions/7490548e-987d-470b-ad66-92356cb1ccbf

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
variable (F)
variable {F}
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution {p q q' : ℕ} (e : Fin (q + 1) →o Fin (q' + 1)) (B : Bi F p q) (a : Fin (p + 1) ⥤ C)
    (b : Fin (q' + 1) ⥤ C) :
    prB F e B a b = Algebra.TensorProduct.map (AlgHom.id R _) (mp F (b.map (homOfLE (Fin.le_last (e (Fin.last q))))))
      (B a (e.monotone.functor ⋙ b)) := rfl
end GlobalTheory.CompanionTheory.HopfC
