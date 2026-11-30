-- Prove2me | solution 1 for PositivityTheory.Xgn.SameGenericPointCharts.chart_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:09:35.071483+00:00
-- url     : https://prove2.me/submissions/29f91376-6e1f-4172-87d7-86dab3cd24f0

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_47.hex_fe.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SameGenericPointCharts
import Theorems.hex_c2.hex_cb.Thm_PositivityTheory_Xgn_SameGenericPointCharts_chart_local
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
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
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    {κ : Type} (x : κ → Ω) (T : CoordTie ℤ ξ x) (c : κ) (hc : x c ≠ 0)
    {B : Type} [CommRing B] [IsDomain B] (i : B →+* Ω) (hi : Function.Injective i)
    (hx : ∀ c', x c' / x c ∈ i.range) (z : Spec (CommRingCat.of B) ⟶ X)
    (hz : Spec.map (CommRingCat.ofHom i) ≫ z = ξ) (P : Spec (CommRingCat.of B)) :
    ∃ h : GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ z P, InChart ξ x c ⟨_, h⟩ := by
  let Q : PrimeSpectrum B := P
  have hun : ∀ y : Q.asIdeal.primeCompl, IsUnit (i y) := by
    intro y
    refine isUnit_iff_ne_zero.2 fun h => y.2 ?_
    have : (y : B) = 0 := hi (by rw [h, map_zero])
    rw [this]; exact Q.asIdeal.zero_mem
  let R := Localization.AtPrime Q.asIdeal
  let φ : R →+* Ω := IsLocalization.lift hun
  have hφi : φ.comp (algebraMap B R) = i := IsLocalization.lift_comp hun
  have hφ : Function.Injective φ := by
    rw [IsLocalization.lift_injective_iff]
    intro a b
    constructor
    · intro h
      rw [← hφi]; exact congrArg φ h
    · intro h; rw [hi h]
  have hx' : ∀ c', x c' / x c ∈ φ.range := by
    intro c'
    obtain ⟨b, hb⟩ := hx c'
    exact ⟨algebraMap B R b, by rw [← hb, ← hφi]; rfl⟩
  have := chart_local ξ x T c hc φ hφ hx' (Spec.map (CommRingCat.ofHom (algebraMap B R)) ≫ z) (by
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφi, hz])
  have e : (Spec.map (CommRingCat.ofHom (algebraMap B R)) ≫ z) (IsLocalRing.closedPoint R) = z P := by
    have e1 : Spec.map (CommRingCat.ofHom (algebraMap B R)) (IsLocalRing.closedPoint R) = P :=
      PrimeSpectrum.ext (Localization.AtPrime.under_maximalIdeal (I := Q.asIdeal))
    rw [← e1]; rfl
  generalize (Spec.map (CommRingCat.ofHom (algebraMap B R)) ≫ z) (IsLocalRing.closedPoint R) = q at this e
  subst e
  exact this
end PositivityTheory.Xgn.SameGenericPointCharts
