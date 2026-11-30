-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:16:55.084165+00:00
-- url     : https://prove2.me/submissions/c909e4ca-eba8-4d2c-aae7-92b4c16ad4ce

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
import Theorems.hex_51.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GramPot_selM_conjTranspose_mul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
theorem _root_.solution : ∀ (N : ℕ) (S : Finset (Fin N)) (G A : Matrix (Fin N) (Fin N) ℂ) (t a₀ : ℝ), 0 < t → (((t : ℝ) : ℂ) • G - 1).PosSemidef → (Aᴴ * A - (a₀ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef → ((A * selM S)ᴴ * G * (A * selM S) - ((a₀ / t : ℝ) : ℂ) • (1 : Matrix (Fin S.card) (Fin S.card) ℂ)).PosSemidef := by
  intro N S G A t a₀ ht hG hA
  have hS : (selM S)ᴴ * selM S = 1 := by
    have h := GramPot.selM_conjTranspose_mul_mul (1 : Matrix (Fin N) (Fin N) ℂ) S
    rw [Matrix.mul_one] at h
    rw [h]
    exact Matrix.submatrix_one _ (S.orderEmbOfFin rfl).injective
  have M1 := hG.conjTranspose_mul_mul_same (A * selM S)
  have M2 := hA.conjTranspose_mul_mul_same (selM S)
  have h1 : (A * selM S)ᴴ * (((t : ℝ) : ℂ) • G - 1) * (A * selM S) =
      ((t : ℝ) : ℂ) • ((A * selM S)ᴴ * G * (A * selM S)) - (A * selM S)ᴴ * (A * selM S) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have h2 : (selM S)ᴴ * (Aᴴ * A - (a₀ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * selM S =
      (A * selM S)ᴴ * (A * selM S) - (a₀ : ℂ) • (1 : Matrix (Fin S.card) (Fin S.card) ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h1] at M1
  rw [h2] at M2
  have hsum := (M1.add M2).smul (show (0 : ℂ) ≤ (((t⁻¹ : ℝ)) : ℂ) by exact_mod_cast (inv_pos.2 ht).le)
  have htc : ((t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  convert hsum using 1
  rw [sub_add_sub_cancel, smul_sub, smul_smul]
  congr 1
  · rw [Complex.ofReal_inv, inv_mul_cancel₀ htc, one_smul]
  · rw [smul_smul]
    congr 1
    push_cast
    field_simp
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
