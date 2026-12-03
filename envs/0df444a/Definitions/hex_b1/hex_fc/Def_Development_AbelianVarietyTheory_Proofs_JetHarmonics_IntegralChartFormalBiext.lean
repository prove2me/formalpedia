-- Prove2me | Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T07:06:07.507843+00:00
-- url     : https://prove2.me/theorems/b1fccf22-93db-5f6e-bdc7-363af5a10e29
-- title:
--   Integral Chart Formal Biext
-- statement:
--   Definitions and structural lemmas for Integral Chart Formal Biext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartFormalBiext.lean

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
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
namespace GlobalTheory.FBDescent
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FBMap
variable {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {d : ℕ}
theorem map_inj (hf : Function.Injective f) {σ : Type} {a b : MvPowerSeries σ R}
    (h : MvPowerSeries.map f a = MvPowerSeries.map f b) : a = b := by
  ext m
  apply hf
  have := congrArg (coeff m) h
  simpa only [coeff_map] using this
variable {O : Type} [CommRing O]
def descFB [StarRing O] (hf : Function.Injective f) (B : FB k d O) (G' : FGLaw R d) (A' : OAct O G')
    (ph1 ph2 : PS R 3 d) (sy : PS R 2 d) (ad : O → PS R 2 d)
    (hF : B.G.F = mapPt f G'.F) (hA : ∀ a, B.A.act a = mapPt f (A'.act a))
    (h1 : B.ph1 = MvPowerSeries.map f ph1) (h2 : B.ph2 = MvPowerSeries.map f ph2)
    (hs : B.sy = MvPowerSeries.map f sy) (ha : ∀ a, B.ad a = MvPowerSeries.map f (ad a)) : FB R d O where
  G := G'
  A := A'
  ph1 := ph1
  ph2 := ph2
  sy := sy
  ad := ad
  cocycleLeft_zero_fst := by
    have h := B.cocycleLeft_zero_fst
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  cocycleLeft_zero_snd := by
    have h := B.cocycleLeft_zero_snd
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  cocycleLeft_zero_thd := by
    have h := B.cocycleLeft_zero_thd
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  cocycleRight_zero_fst := by
    have h := B.cocycleRight_zero_fst
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  cocycleRight_zero_snd := by
    have h := B.cocycleRight_zero_snd
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  cocycleRight_zero_thd := by
    have h := B.cocycleRight_zero_thd
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  symmetry_zero_fst := by
    have h := B.symmetry_zero_fst
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  symmetry_zero_snd := by
    have h := B.symmetry_zero_snd
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  adjoint_zero_fst a := by
    have h := B.adjoint_zero_fst a
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  adjoint_zero_snd a := by
    have h := B.adjoint_zero_snd a
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  cocycleLeft_assoc := by
    have h := B.cocycleLeft_assoc
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  cocycleLeft_comm := by
    have h := B.cocycleLeft_comm
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  cocycleRight_assoc := by
    have h := B.cocycleRight_assoc
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  cocycleRight_comm := by
    have h := B.cocycleRight_comm
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  interchange := by
    have h := B.interchange
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  sy_inv := by
    have h := B.sy_inv
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  sy_law := by
    have h := B.sy_law
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  adjoint_compat_left a := by
    have h := B.adjoint_compat_left a
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  adjoint_compat_right a := by
    have h := B.adjoint_compat_right a
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  ad_one := by
    have h := B.ad_one
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  ad_mul a b := by
    have h := B.ad_mul a b
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  ad_add a b := by
    have h := B.ad_add a b
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
  ad_sy a := by
    have h := B.ad_sy a
    simp only [FGLaw.add, hF, hA, h1, h2, hs, ha] at h
    apply map_inj hf
    (simp (disch := (repeat' first | exact nc_zero | exact nc_pt _ | exact nc_law _ | exact nc_act _ _ | assumption | apply nc_comp1 | apply nc_addOf)) only [map_mul, map_one, map_ev1, map_ev2, map_ev3, mapPt_zero, mapPt_pt, mapPt_comp1, mapPt_addOf, FGLaw.add])
    exact h
end GlobalTheory.FBDescent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory
end GlobalTheory


