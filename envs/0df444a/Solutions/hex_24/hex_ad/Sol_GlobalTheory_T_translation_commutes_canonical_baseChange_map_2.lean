-- Prove2me | solution 2 for GlobalTheory.T.translation_commutes_canonical_baseChange_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:14:19.281237+00:00
-- url     : https://prove2.me/submissions/674825d1-c5a0-4ec0-a5f6-876312a9987e

import Mathlib
import Definitions.hex_6c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslationCommutesCanonicalBaseChangeMap
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_eb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslationCommutesCanonicalBaseChangeMapStatement
import Theorems.hex_d9.hex_ab.Thm_GlobalTheory_HeckeEx_translT_comp_isCan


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
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {T Ω : Type} [CommRing T] [CommRing Ω] (χ : T →+* Ω) {x : Sp T ⟶ Xo.X} {x₁ : Sp Ω ⟶ Xo.X} {pm : Gx x₁ ⟶ Gx x} (c : Over.mk x ⟶ Xo.univ.t.G) (c₁ : Over.mk x₁ ⟶ Xo.univ.t.G), IsCan χ pm → c₁.left = spMap χ ≫ c.left → (translT Xo.univ.t.G c₁).left ≫ pm = pm ≫ (translT Xo.univ.t.G c).left := by
  first | exact @GlobalTheory.HeckeEx.translT_comp_isCan | exact GlobalTheory.HeckeEx.translT_comp_isCan | (intros; apply GlobalTheory.HeckeEx.translT_comp_isCan <;> assumption)
end _root_.GlobalTheory.T
