-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Formal.IsoThick.isIso_pullback_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:19:27.726236+00:00
-- url     : https://prove2.me/submissions/e9b854fb-698c-4fd5-999b-dc605b973a6a

import Mathlib
import Definitions.hex_6d.hex_1e.Def_PositivityTheory_PublishedTheorems_TowerLemmas_FormalTowerLemmas_Imports
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_55.hex_5f.Def_PositivityTheory_PublishedTheorems_UnitKilling_UnitAnnihilation_UnitAnnihilators_ExistsUnitKillsOfIdempotent
import Definitions.hex_5c.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsoOfThickenings

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Formal GlobalTheory.CompanionTheory.Formal.IsoThick
namespace GlobalTheory.CompanionTheory.Formal.IsoThick
theorem _root_.solution {S T : Scheme.{0}} (t : T ⟶ S) {P Q P' Q' : Over S} (g : P ⟶ Q)
    (eP : P ≅ P') (eQ : Q ≅ Q') (h : IsIso ((Over.pullback t).map g).left) :
    IsIso ((Over.pullback t).map (eP.inv ≫ g ≫ eQ.hom)).left := by
  haveI : IsIso ((Over.forget _).map ((Over.pullback t).map g)) := h
  haveI : IsIso ((Over.pullback t).map g) := isIso_of_reflects_iso _ (Over.forget _)
  haveI : IsIso ((Over.pullback t).map (eP.inv ≫ g ≫ eQ.hom)) := by
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  exact inferInstanceAs (IsIso ((Over.forget T).map ((Over.pullback t).map (eP.inv ≫ g ≫ eQ.hom))))
end GlobalTheory.CompanionTheory.Formal.IsoThick
