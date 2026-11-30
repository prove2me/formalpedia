-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.Prism.lab_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:17:45.217354+00:00
-- url     : https://prove2.me/submissions/c61603d4-6827-44c7-b16e-ec4810d241b4

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HtpyStOfCxSt
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp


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
open Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Prism
variable {R : Type} [CommRing R] {D : Type} [Category.{0} D] (G : D ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CompanionTheory.Hodge.Prism
theorem _root_.solution {m : ℕ} (i : Fin (m + 1)) (k k' : ℕ)
    (h : ∀ x : Fin m, k ≤ (i.succAbove x).val ↔ k' ≤ x.val) :
    (lab (m + 1) k).comp (Fin.succAboveOrderEmb i).toOrderHom = lab m k' := by
  ext x
  exact decide_eq_decide.2 (h x)
end GlobalTheory.CompanionTheory.Hodge.Prism
