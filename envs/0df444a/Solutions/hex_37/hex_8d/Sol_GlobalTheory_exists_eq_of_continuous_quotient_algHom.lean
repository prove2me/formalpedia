-- Prove2me | solution 1 for GlobalTheory.exists_eq_of_continuous_quotient_algHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T17:48:08.647601+00:00
-- url     : https://prove2.me/submissions/b8457cfc-9519-4a29-80b8-80f29f9c9f40

import Mathlib
import Definitions.hex_a5.hex_7d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SerreHolomorphicSections_4138b238f6add6c7
import Definitions.hex_43.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEqMulOfContinuousOnQuotient
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNeZeroIsStandardSmoothOfRelativeDimension
import Definitions.hex_5c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOfContinuousQuotientAlgHom
import Theorems.hex_ff.hex_34.Thm_GlobalTheory_AffinePoints_dense_nonvanishing
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_8f.hex_02.Thm_GlobalTheory_ContinuousQuotient_exists_prime_of_not_dvd
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_4b.hex_25.Thm_GlobalTheory_eq_zero_of_forall_algHom_complex
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CxPts
open GlobalTheory
open AffinePoints
namespace GlobalTheory
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [IsIntegrallyClosed A] {ψ : (A →ₐ[ℂ] ℂ) → ℂ} (hψ : Continuous ψ)
    {a b : A} (hb : b ≠ 0) (hab : ∀ e : A →ₐ[ℂ] ℂ, e b * ψ e = e a) :
    ∃ c : A, ∀ e : A →ₐ[ℂ] ℂ, e c = ψ e := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have key (s r : A) (h : b * s = a * r) (e : A →ₐ[ℂ] ℂ) : e s = ψ e * e r := by
    refine congrFun (Continuous.ext_on (dense_nonvanishing hb) (continuous_eval s)
      (hψ.mul (continuous_eval r)) fun w hw => mul_left_cancel₀ hw ?_) e
    have h1 := congrArg w h
    rw [map_mul, map_mul, ← hab w] at h1
    exact h1.trans (_root_.mul_assoc _ _ _)
  by_cases H : b ∣ a
  · obtain ⟨c, hc⟩ := H
    exact ⟨c, fun e => by rw [key c 1 (by rw [hc, _root_.mul_one]) e, map_one, _root_.mul_one]⟩
  obtain ⟨p, hp, s, r, hs, hr, h⟩ := ContinuousQuotient.exists_prime_of_not_dvd hb H
  have h0 : Ideal.Quotient.mkₐ ℂ p s ≠ 0 := fun h => hs (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨e, he⟩ := not_forall.mp fun h => h0 (eq_zero_of_forall_algHom_complex _ h)
  refine (he ((key s r h (e.comp (Ideal.Quotient.mkₐ ℂ p))).trans ?_)).elim
  change _ * e (Ideal.Quotient.mk p r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero, mul_zero]
end GlobalTheory
