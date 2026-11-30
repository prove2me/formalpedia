-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau.component
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:20:42.889873+00:00
-- url     : https://prove2.me/submissions/31ac70ef-0f43-479e-a416-4c4943518c8f

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Definitions.hex_33.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodHermitianTypeCompatibility
import Theorems.hex_df.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_sum_embeddings_eq_trace
import Theorems.hex_df.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_coeff_eq_zero
import Theorems.hex_7f.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_trace_mul_sesq
import Theorems.hex_0c.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_hermForm_smul_eq_sum
import Theorems.hex_88.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RiemannTau_conjugate_involutive
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
theorem _root_.solution (D : Datum H) {g : ℕ} (ty : Fin g → (E →+* ℂ)) (P : D.La →+ (Fin g → ℂ))
    (hlin : ∀ (a : 𝓞 E) x i, P (a • x) i = ty i (a : E) * P x i) (Hm : Matrix (Fin g) (Fin g) ℂ)
    (hEF : ∀ x y, (hermForm Hm (P x) (P y)).im = D.EF x y)
    (hb : ∀ j k, ty j ≠ ty k → Hm j k = 0) (τ : E →+* ℂ) (x y : D.La) :
    hermForm Hm (tyPart ty τ (P x)) (tyPart ty τ (P y)) -
        star (hermForm Hm (tyPart ty (ComplexEmbedding.conjugate τ) (P x))
          (tyPart ty (ComplexEmbedding.conjugate τ) (P y))) =
      2 * Complex.I * τ (sesq D x y) := by
  set h : (E →+* ℂ) → ℂ := fun σ => hermForm Hm (tyPart ty σ (P x)) (tyPart ty σ (P y)) with hh
  have key : ∀ a : 𝓞 E, ∑ σ : E →+* ℂ,
      (h σ - star (h (ComplexEmbedding.conjugate σ)) - 2 * Complex.I * σ (sesq D x y)) * σ (a : E) = 0 := by
    intro a
    have hA : hermForm Hm (P (a • x)) (P y) = ∑ σ : E →+* ℂ, σ (a : E) * h σ := by
      rw [← hermForm_smul_eq_sum ty Hm hb (a : E) (P x) (P y)]
      congr 1
      funext j
      exact hlin a x j
    have hstar : star (∑ σ : E →+* ℂ, σ (a : E) * h σ) =
        ∑ σ : E →+* ℂ, σ (a : E) * star (h (ComplexEmbedding.conjugate σ)) := by
      rw [star_sum, ← Equiv.sum_comp (conjugate_involutive (E := E)).toPerm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Function.Involutive.coe_toPerm, star_mul', ComplexEmbedding.conjugate_coe_eq,
        Complex.star_def, Complex.conj_conj]
    have hIm : (hermForm Hm (P (a • x)) (P y)) - star (hermForm Hm (P (a • x)) (P y)) =
        2 * Complex.I * ((D.EF (a • x) y : ℤ) : ℂ) := by
      have := Complex.sub_conj (hermForm Hm (P (a • x)) (P y))
      rw [Complex.star_def, this, hEF]
      push_cast
      ring
    have hTr : ((D.EF (a • x) y : ℤ) : ℂ) = ∑ σ : E →+* ℂ, σ (a : E) * σ (sesq D x y) := by
      have := sum_embeddings_eq_trace ((a : E) * sesq D x y)
      rw [trace_mul_sesq] at this
      simp only [map_mul] at this
      rw [this]
      push_cast
      rfl
    rw [hA, hstar, hTr, Finset.mul_sum, ← Finset.sum_sub_distrib, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at hIm
    rw [← hIm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  exact sub_eq_zero.1 (coeff_eq_zero _ key τ)
end GlobalTheory.CompanionTheory.Ar.Flat.RiemannTau
