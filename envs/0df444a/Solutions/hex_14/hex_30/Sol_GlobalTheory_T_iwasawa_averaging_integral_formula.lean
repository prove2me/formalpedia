-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_averaging_integral_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:54.133168+00:00
-- url     : https://prove2.me/submissions/0a8f8c07-0a6c-452e-8a09-01c47b4a901a

import Mathlib
import Definitions.hex_67.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaAveragingIntegralFormula
import Mathlib
import Definitions.hex_b3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureIwasawaQuotient
import Definitions.hex_b1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaAveragingIntegralFormulaStatement
import Theorems.hex_44.hex_f4.Thm_GlobalTheory_IwasawaAE_lintegral_mul_right_eq_of_equivariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (P K : Subgroup G) (μG : Measure G) (μP : Measure P) (μK : Measure K) (δ : P → ℝ≥0) (b : G → ℝ≥0∞),
    IsClosed (P : Set G) → IsCompact (K : Set G) → μG.IsHaarMeasure → μP.IsHaarMeasure → μK.IsHaarMeasure →
    (∀ h : G, μG.map (· * h) = μG) → (∀ p : P, μP.map (· * p) = δ p • μP) →
    (∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) → Measurable b →
    (∀ g : G, (∫⁻ q : P, b ((q : G) * g) ∂μP) ≠ 0 ∧ (∫⁻ q : P, b ((q : G) * g) ∂μP) ≠ ∞) →
    ∀ Φ : G → ℝ≥0∞, AEMeasurable Φ μG → (∀ (p : P) (g : G), Φ ((p : G) * g) = (δ p : ℝ≥0∞) * Φ g) →
    ∀ g : G, ∫⁻ k : K, Φ ((k : G) * g) ∂μK = ∫⁻ k : K, Φ (k : G) ∂μK := by
  first | exact @GlobalTheory.IwasawaAE.lintegral_mul_right_eq_of_equivariant | exact GlobalTheory.IwasawaAE.lintegral_mul_right_eq_of_equivariant | (intros; apply GlobalTheory.IwasawaAE.lintegral_mul_right_eq_of_equivariant <;> assumption)
end _root_.GlobalTheory.T
