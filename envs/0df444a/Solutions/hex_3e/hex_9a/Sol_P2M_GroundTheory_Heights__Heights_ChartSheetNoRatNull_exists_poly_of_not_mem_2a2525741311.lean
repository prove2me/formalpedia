-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_poly_of_not_mem_2a2525741311
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:06:20.841571+00:00
-- url     : https://prove2.me/submissions/7e27a545-81b3-4e6e-a46d-085c89950e3d

import Mathlib
import Definitions.hex_70.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSheetNoRatNull
import Definitions.hex_33.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCriticalFibreInfinite
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_be.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSheetNoRatNull
import Theorems.hex_07.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_eval_pullback_94d345000549
import Theorems.hex_29.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_MassFinite_eval_pullback_5b08183849b8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {q : MvPolynomial (Fin n) ℂ} (hJ : J.IsPrime) (hA : IsFiniteProjection J A) (hq : q ∉ J) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧ ∀ x ∈ zeroSet J, eval x q = 0 → eval (A *ᵥ x) c = 0 := by
  classical
  have hv0 : Ideal.Quotient.mk J q ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hq
  have hex : ∃ k, ∃ P : Polynomial (MvPolynomial (Fin d) ℂ), P.Monic ∧ P.natDegree = k ∧
      P.eval₂ (projHom J A).toRingHom (Ideal.Quotient.mk J q) = 0 := by
    obtain ⟨P, hPm, hP⟩ := hA.finite.to_isIntegral (Ideal.Quotient.mk J q)
    exact ⟨_, P, hPm, rfl, hP⟩
  obtain ⟨P, hPm, hPk, hP⟩ := Nat.find_spec hex
  have hc0 : P.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.2 h0
    have hQm : Q.Monic := Polynomial.monic_X.of_mul_monic_left hPm
    have hdeg : (Polynomial.X * Q).natDegree = Q.natDegree + 1 :=
      Polynomial.natDegree_X_mul hQm.ne_zero
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, mul_eq_zero] at hP
    refine Nat.find_min hex (m := Q.natDegree) (by omega) ⟨Q, hQm, rfl, ?_⟩
    exact hP.resolve_left hv0
  have hQ : Ideal.Quotient.mk J (P.eval₂ (pullback A).toRingHom q) = 0 := by
    rw [Polynomial.hom_eval₂]; exact hP
  have hQJ := Ideal.Quotient.eq_zero_iff_mem.1 hQ
  refine ⟨P.coeff 0, hc0, fun x hx hqx => ?_⟩
  have h1 : eval x (P.eval₂ (pullback A).toRingHom q) = 0 := hx _ hQJ
  rw [Polynomial.hom_eval₂, hqx, Polynomial.eval₂_at_zero] at h1
  have h2 : eval x (pullback A (P.coeff 0)) = 0 := h1
  rwa [ComplexSets.eval_pullback] at h2
end GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
