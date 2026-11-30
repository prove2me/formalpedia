-- Prove2me | solution 1 for ModelDimension.genMap_eq_of_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:22.776563+00:00
-- url     : https://prove2.me/submissions/3f481df8-058e-4918-831e-ec1af4f1f8c6

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_1f.hex_fc.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GenMapEqOfFactor
import Theorems.hex_1f.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_LieFib_stalk_hom_ext
import Theorems.hex_6f.hex_07.Thm_PositivityTheory_HtPt_Htat_Lie_SmChart_base
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory.CompanionTheory.Ar
noncomputable section
open ModelDimension
namespace ModelDimension
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    {R : Type} [CommRing R] [IsLocalRing R] (φ : R →+* Ω) (z : Spec (CommRingCat.of R) ⟶ X)
    (hz : Spec.map (CommRingCat.ofHom φ) ≫ z = ξ) (hc : genPt ξ ⤳ centre z) :
    genMap ξ ⟨centre z, hc⟩ = φ.comp (Scheme.stalkClosedPointTo z).hom := by
  subst hz
  have hs : (Spec.map (CommRingCat.ofHom φ)) (IsLocalRing.closedPoint Ω) ⤳ IsLocalRing.closedPoint R :=
    IsLocalRing.specializes_closedPoint _
  have key : (Spec (CommRingCat.of R)).presheaf.stalkSpecializes hs ≫
      Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ)) =
      (stalkClosedPointIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom φ := by
    refine TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
    obtain rfl : U = ⊤ := IsLocalRing.closed_point_mem_iff.mp hU
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.germ_stalkClosedPointTo_Spec,
      germ_stalkClosedPointIso_hom_assoc]
  change (X.presheaf.stalkSpecializes (z.base.hom.map_specializes hs) ≫
      Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ) ≫ z)).hom = _
  erw [Scheme.stalkClosedPointTo_comp, Scheme.Hom.stalkSpecializes_stalkMap_assoc, key,
    ← Category.assoc]
  · rfl
  · exact hs
end ModelDimension
