-- Prove2me | solution 1 for GlobalTheory.SW.InvKill.exists_absorb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:58:23.486072+00:00
-- url     : https://prove2.me/submissions/a159fbb9-4e81-48b4-acf5-8b08657db674

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolynomialEqAevalPairingsStatement
import Definitions.hex_38.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivPairingEqZeroOfIsHeatStatement
import Definitions.hex_a6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolyDerivKillsDoubledHeatSolution
import Theorems.hex_ad.hex_4a.Thm_GlobalTheory_SCV_analyticOnNhd_of_differentiable
import Theorems.hex_b9.hex_cc.Thm_GlobalTheory_coeff_taylor
import Theorems.hex_e7.hex_f5.Thm_GlobalTheory_dirPolyDeriv_eq_sum_coeff_taylor
import Theorems.hex_9d.hex_44.Thm_GlobalTheory_taylor_mul
import Theorems.hex_49.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_I2_jof_polyDeriv_sum
import Theorems.hex_5b.hex_6b.Thm_ReciprocityTheory_ChartRestriction_G_I2_polyDeriv_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.InvKill
noncomputable section
open MvPolynomial
variable {ι σ W : Type} [Fintype σ] [DecidableEq σ] [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.SW.InvKill
theorem _root_.solution {K : (σ → ℂ) → ℂ} (hK : Differentiable ℂ K) (Q : MvPolynomial σ ℂ) :
    ∃ p : MvPolynomial σ ℂ, ∀ F : (σ → ℂ) → ℂ, Differentiable ℂ F →
      polyDeriv Q (crdDir σ) (fun x => K x * F x) 0 = polyDeriv p (crdDir σ) F 0 := by
  refine ⟨∑ m ∈ Q.support, ∑ c ∈ Finset.HasAntidiagonal.antidiagonal m,
    (Q.coeff m * ((∏ i, (m i).factorial : ℕ) : ℂ) * MvPowerSeries.coeff c.1 (taylor K) *
      ((∏ i, (c.2 i).factorial : ℕ) : ℂ)⁻¹) • monomial c.2 1, fun F hF => ?_⟩
  have hK' := SCV.analyticOnNhd_of_differentiable hK Set.univ 0 trivial
  have hF' := SCV.analyticOnNhd_of_differentiable hF Set.univ 0 trivial
  rw [dirPolyDeriv_eq_sum_coeff_taylor, show (fun x => K x * F x) = K * F from rfl,
    taylor_mul hK' hF', I2.jof_polyDeriv_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [I2.jof_polyDeriv_sum, MvPowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [I2.polyDeriv_smul, coeff_taylor F]
  ring
end GlobalTheory.SW.InvKill
