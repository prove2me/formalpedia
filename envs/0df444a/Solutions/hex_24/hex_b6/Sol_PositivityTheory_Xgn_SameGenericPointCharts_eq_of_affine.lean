-- Prove2me | solution 1 for PositivityTheory.Xgn.SameGenericPointCharts.eq_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:31:12.843513+00:00
-- url     : https://prove2.me/submissions/4c5bf160-1a5a-442b-99bf-0a1d86801759

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_47.hex_fe.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SameGenericPointCharts
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_2d.hex_04.Thm_GlobalTheory_AugCot_map_surjective
import Theorems.hex_29.hex_f5.Thm_GlobalTheory_CartierDual_map_injective
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SameGenericPointCharts
namespace PositivityTheory.Xgn.SameGenericPointCharts
theorem _root_.solution {Y : Scheme.{0}} [IsAffine Y] {Ω B : Type} [CommRing Ω] [CommRing B] (i : B →+* Ω)
    (hi : Function.Injective i) (l l' : Spec (CommRingCat.of B) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom i) ≫ l = Spec.map (CommRingCat.ofHom i) ≫ l') : l = l' := by
  rw [← cancel_mono Y.isoSpec.hom]
  obtain ⟨f, hf⟩ := Spec.map_surjective (l ≫ Y.isoSpec.hom)
  obtain ⟨g, hg⟩ := Spec.map_surjective (l' ≫ Y.isoSpec.hom)
  have : f ≫ CommRingCat.ofHom i = g ≫ CommRingCat.ofHom i := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hf, hg, reassoc_of% h]
  have hfg : f = g := by
    ext a
    exact hi (congrArg (fun t => CommRingCat.Hom.hom t a) this)
  rw [← hf, ← hg, hfg]
end PositivityTheory.Xgn.SameGenericPointCharts
