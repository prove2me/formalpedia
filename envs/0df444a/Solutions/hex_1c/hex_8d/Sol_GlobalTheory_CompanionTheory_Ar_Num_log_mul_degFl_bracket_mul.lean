-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.log_mul_degFl_bracket_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:52:41.935326+00:00
-- url     : https://prove2.me/submissions/0af0e727-b68a-4483-9cb6-f61a6e9abd3a

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_f6.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CoSeriesThreeStep
import Definitions.hex_9f.hex_39.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogMulDegFlBracketMul
import Theorems.hex_6e.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Num_DeltaTermLin_degFl_C_mul
import Theorems.hex_8d.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Num_DeltaTermLin_degFl_sum
import Theorems.hex_29.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Num_co_series_three_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j p k : ℕ), 2 ≤ p → 1 ≤ k → ∀ (φ : Equiv.Perm (Ψ ⊕ Ψ)) (τ : Ψ) (Q : RP Ψ N), Real.log p * degFl (bracket j φ p k τ * Q) = deltaTerm j p τ (fun n => (φ ^ (n + 1)) (Sum.inl τ)) k Q := by
  intro Ψ _ _ N j p k hp hk φ τ Q
  have hlie : ∀ σ : Ψ ⊕ Ψ, liePs (N := N) j (k - 1) σ = pLie j (k - 1) σ := by
    rintro (s | s) <;> rfl
  have hco := co_series_three_step.1 (Ψ ⊕ Ψ) φ p k hp hk
    (fun σ => degFl (pLie (N := N) j (k - 1) σ * Q)) (Sum.inl τ)
  have hb : degFl (bracket j φ p k τ * Q) =
      (k : ℝ) * ∑ σ, co φ p k (Sum.inl τ) σ * degFl (pLie (N := N) j (k - 1) σ * Q) := by
    unfold bracket
    rw [mul_assoc, DeltaTermLin.degFl_C_mul, Finset.sum_mul, DeltaTermLin.degFl_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_assoc, DeltaTermLin.degFl_C_mul, hlie]
  rw [hb, hco]
  simp only [deltaTerm, pLie]
  ring
end GlobalTheory.CompanionTheory.Ar.Num
