-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HS.SphereMean.pi_ballP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:44:52.202926+00:00
-- url     : https://prove2.me/submissions/b48491e6-f692-4223-ae6e-0a44ea7b665b

import Mathlib
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_fb.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler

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
theorem _root_.solution (μ : Measure E) [μ.IsAddHaarMeasure] (k : ℕ) :
    Measure.pi (fun _ : Fin k => ballP μ) =
      ((Measure.pi fun _ : Fin k => μ) (Set.pi univ fun _ => ball (0 : E) 1))⁻¹ •
        (Measure.pi fun _ : Fin k => μ).restrict (Set.pi univ fun _ => ball (0 : E) 1) := by
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' (MeasurableSet.univ_pi (fun _ => measurableSet_ball)),
    ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi]
  simp only [ballP, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_ball]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
end GlobalTheory.CompanionTheory.Ar.HS.SphereMean
