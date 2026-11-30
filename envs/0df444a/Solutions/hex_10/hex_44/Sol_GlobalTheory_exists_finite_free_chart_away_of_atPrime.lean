-- Prove2me | solution 1 for GlobalTheory.exists_finite_free_chart_away_of_atPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:34:01.783157+00:00
-- url     : https://prove2.me/submissions/3eeb5e0d-314a-4cb2-ab0f-0fe1db9c1c25

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenPullbackLocalizationSpreadsStatement
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeSpreadsOutFromLocalizationStatement
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenInfBasicOpenIsoTensor
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOpenLocalization
import Theorems.hex_ee.hex_ab.Thm_GlobalTheory_T_affine_open_pullback_localization_spreads
import Theorems.hex_b7.hex_93.Thm_GlobalTheory_T_finite_free_spreads_out_from_localization
import Theorems.hex_d2.hex_c1.Thm_GlobalTheory_affineOpen_inf_basicOpen_iso_tensor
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] (q : PrimeSpectrum R) (T : Scheme.{0}) (π : T ⟶ Sp R)
    [LocallyOfFinitePresentation π] [QuasiCompact π] [QuasiSeparated π]
    (C' : Type) [CommRing C'] [Algebra (Localization.AtPrime q.asIdeal) C']
    [Module.Finite (Localization.AtPrime q.asIdeal) C'] [Module.Free (Localization.AtPrime q.asIdeal) C']
    (U' : (pullback π (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))).Opens) (e' : Sp C' ≅ U'.toScheme),
    e'.hom ≫ U'.ι ≫ pullback.snd π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) =
      spMap (algebraMap (Localization.AtPrime q.asIdeal) C') →
    (∀ t, pullback.snd π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) t =
      IsLocalRing.closedPoint (Localization.AtPrime q.asIdeal) → t ∈ U') →
    ∃ (r : R) (_ : r ∉ q.asIdeal) (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra (Localization.Away r) C)
      (_ : IsScalarTower R (Localization.Away r) C) (_ : Module.Finite (Localization.Away r) C)
      (_ : Module.Free (Localization.Away r) C) (U : T.Opens) (e : Sp C ≅ U.toScheme),
      e.hom ≫ U.ι ≫ π = spMap (algebraMap R C) ∧ ∀ t : T, π t = q → t ∈ U := by
  intro R _ q T π _ _ _ C' _ _ _ _ U' e' he' hU'
  obtain ⟨B, _, _, _, U₁, e₁, he₁, hpre, ⟨ψ⟩⟩ := GlobalTheory.T.affine_open_pullback_localization_spreads R q T π C' U' e' he'
  obtain ⟨r, hr, hfin, hfree⟩ := GlobalTheory.T.finite_free_spreads_out_from_localization R q B (Module.Finite.equiv ψ.symm.toLinearEquiv)
    (Module.Free.of_equiv ψ.symm.toLinearEquiv)
  obtain ⟨e, he⟩ := GlobalTheory.affineOpen_inf_basicOpen_iso_tensor R T π B U₁ e₁ he₁ r
  refine ⟨r, hr, Localization.Away r ⊗[R] B, inferInstance, inferInstance, inferInstance, inferInstance, hfin, hfree,
    _, e, he, fun t ht => ⟨?_, ?_⟩⟩
  · have hy : spMap (algebraMap R (Localization.AtPrime q.asIdeal))
        (IsLocalRing.closedPoint (Localization.AtPrime q.asIdeal)) = q :=
      PrimeSpectrum.ext (Localization.AtPrime.under_maximalIdeal (I := q.asIdeal))
    obtain ⟨z, rfl, hz⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback π (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))) t _ (ht.trans hy.symm)
    have h := hU' z hz
    rw [← hpre] at h
    exact h
  · change π t ∈ (PrimeSpectrum.basicOpen r : (Sp R).Opens)
    rw [ht]
    exact hr
end GlobalTheory
