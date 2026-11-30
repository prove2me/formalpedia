-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HS.SphereMean.map_radial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:01:35.856826+00:00
-- url     : https://prove2.me/submissions/141921f8-6f56-473a-8dc9-4e0de5d8a392

import Mathlib
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_fb.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler
import Theorems.hex_0c.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_measurable_radial
import Theorems.hex_24.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_radial_preimage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.HS NumberField MeasureTheory Matrix GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HS GlobalTheory.CompanionTheory.Ar.HS.SphereMean
open Metric Set
open scoped ENNReal Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
namespace GlobalTheory.CompanionTheory.Ar.HS.SphereMean
theorem _root_.solution (μ : Measure E) [μ.IsAddHaarMeasure] (p : sphere (0 : E) 1) :
    (ballP μ).map (radial p) = (μ.toSphere univ)⁻¹ • μ.toSphere := by
  ext s hs
  have hd0 : ((Module.finrank ℝ E : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Module.finrank_pos.ne'
  have hdt : ((Module.finrank ℝ E : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hnull : μ (radial p ⁻¹' s ∩ ball 0 1) = μ (Ioo (0 : ℝ) 1 • ((↑) '' s : Set E)) := by
    rw [← radial_preimage, measure_sdiff_null (measure_singleton 0)]
  rw [Measure.map_apply (measurable_radial p) hs, ballP, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurable_radial p hs), hnull, Measure.smul_apply, smul_eq_mul,
    Measure.toSphere_apply' μ hs, Measure.toSphere_apply_univ,
    ENNReal.mul_inv (Or.inl hd0) (Or.inl hdt), mul_comm (((Module.finrank ℝ E : ℕ) : ℝ≥0∞)⁻¹) _,
    mul_assoc, ← mul_assoc (((Module.finrank ℝ E : ℕ) : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel hd0 hdt, one_mul]
end GlobalTheory.CompanionTheory.Ar.HS.SphereMean
