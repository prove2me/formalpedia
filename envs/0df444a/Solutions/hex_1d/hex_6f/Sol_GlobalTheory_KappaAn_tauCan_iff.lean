-- Prove2me | solution 1 for GlobalTheory.KappaAn.tauCan_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:47:41.257296+00:00
-- url     : https://prove2.me/submissions/17554133-9b9f-4b7a-98ce-11e7ef208768

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_c2.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTauCanonicalTrivialisationIffNormalisedArc
import Theorems.hex_d2.hex_db.Thm_GlobalTheory_KappaAn_pow_eq_one_iff
import Theorems.hex_7a.hex_95.Thm_GlobalTheory_KappaAn_kappa_eq
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.KappaAn
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D₀ : Out.DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)
namespace GlobalTheory.KappaAn
theorem _root_.solution (n : ℕ) : TauCan D₀ n ↔
    (∀ y, n • d.A.ct y ∈ d.A.abelian₂) ∧
      ∀ y y', eTwoPi (d.A.T (n • y) (n • y')) * Complex.exp (Real.pi * d.A.H (n • d.A.ct y) (n • d.A.ct y')) = 1 := by
  constructor
  · rintro ⟨hc, hk⟩
    refine ⟨fun y => (pow_eq_one_iff d n y).1 (hc _), fun y y' => ?_⟩
    rw [← kappa_eq d hc, hk]
    exact map_one _
  · rintro ⟨h₁, h₂⟩
    have hc : ∀ y, D₀.c y ^ n = 1 := fun y => by
      obtain ⟨y, rfl⟩ := d.eX.surjective y
      exact (pow_eq_one_iff d n y).2 (h₁ y)
    refine ⟨hc, fun y y' => ?_⟩
    obtain ⟨y, rfl⟩ := d.eX.surjective y
    obtain ⟨y', rfl⟩ := d.eX.surjective y'
    exact Units.ext ((algebraMap (FractionRing ℂ) ℂ).injective (((kappa_eq d hc y y').trans (h₂ y y')).trans
      (map_one _).symm))
end GlobalTheory.KappaAn
