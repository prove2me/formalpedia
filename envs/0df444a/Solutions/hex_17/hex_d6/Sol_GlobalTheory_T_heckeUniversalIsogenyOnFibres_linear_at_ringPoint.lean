-- Prove2me | solution 1 for GlobalTheory.T.heckeUniversalIsogenyOnFibres_linear_at_ringPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:27:06.85866+00:00
-- url     : https://prove2.me/submissions/b968cc17-deb5-45c1-a75f-e6d96b5db177

import Mathlib
import Definitions.hex_de.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeUniversalIsogenyOnFibresLinearAtRingPoint
import Definitions.hex_74.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HkLiftIsPullback
import Definitions.hex_77.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeUniversalIsogenyOnFibresLinearAtRingPointStatement
import Theorems.hex_0e.hex_00.Thm_GlobalTheory_HeckeEx_isLinHom_hkMap_target


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (P : Ideal (𝓞 E)) (p i : ℕ) (Z : Corr Xo P p i) (T : Type) [CommRing T] (h : Sp T ⟶ Z.Hk) (x x' : Sp T ⟶ Xo.X) (hx : x = h ≫ Z.π₁) (hx' : x' = h ≫ Z.π₂), IsLinHom (hkMap Z hx hx') := by
  first | exact @GlobalTheory.HeckeEx.isLinHom_hkMap_target | exact GlobalTheory.HeckeEx.isLinHom_hkMap_target | (intros; apply GlobalTheory.HeckeEx.isLinHom_hkMap_target <;> assumption)
end _root_.GlobalTheory.T
