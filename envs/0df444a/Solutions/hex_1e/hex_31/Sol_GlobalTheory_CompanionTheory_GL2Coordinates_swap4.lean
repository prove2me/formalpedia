-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Coordinates.swap4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:36:14.250624+00:00
-- url     : https://prove2.me/submissions/7afa0293-b689-492c-ad81-8ad85a400d0e

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Coordinates
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable (ν : Measure F) [ν.IsAddHaarMeasure]
namespace GlobalTheory.CompanionTheory.GL2Coordinates
theorem _root_.solution (P : F → F → F → F → ℝ≥0∞)
    (hP : Measurable fun p : F × F × F × F => P p.1 p.2.1 p.2.2.1 p.2.2.2) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, P a b c d ∂ν ∂ν ∂ν ∂ν = ∫⁻ c, ∫⁻ d, ∫⁻ a, ∫⁻ b, P a b c d ∂ν ∂ν ∂ν ∂ν := by
  let R : F × F → F × F → ℝ≥0∞ := fun p q => P p.1 p.2 q.1 q.2
  have hR : Measurable (Function.uncurry R) :=
    hP.comp (f := fun z : (F × F) × (F × F) => (z.1.1, z.1.2, z.2.1, z.2.2)) (by fun_prop)
  have hR1 : ∀ p, Measurable (R p) := fun p => hR.of_uncurry_left
  have hR2 : ∀ q, Measurable fun p => R p q := fun q => hR.of_uncurry_right
  calc ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, P a b c d ∂ν ∂ν ∂ν ∂ν
      = ∫⁻ a, ∫⁻ b, ∫⁻ q, R (a, b) q ∂ν.prod ν ∂ν ∂ν := by
        refine lintegral_congr fun a => lintegral_congr fun b => ?_
        rw [lintegral_prod _ (hR1 (a, b)).aemeasurable]
    _ = ∫⁻ p, ∫⁻ q, R p q ∂ν.prod ν ∂ν.prod ν := by
        exact (lintegral_prod (fun p => ∫⁻ q, R p q ∂ν.prod ν) (Measurable.aemeasurable hR.lintegral_prod_right')).symm
    _ = ∫⁻ q, ∫⁻ p, R p q ∂ν.prod ν ∂ν.prod ν := lintegral_lintegral_swap hR.aemeasurable
    _ = ∫⁻ c, ∫⁻ d, ∫⁻ p, R p (c, d) ∂ν.prod ν ∂ν ∂ν := by
        exact lintegral_prod (fun q => ∫⁻ p, R p q ∂ν.prod ν) (Measurable.aemeasurable hR.lintegral_prod_left')
    _ = ∫⁻ c, ∫⁻ d, ∫⁻ a, ∫⁻ b, P a b c d ∂ν ∂ν ∂ν ∂ν := by
        refine lintegral_congr fun c => lintegral_congr fun d => ?_
        rw [lintegral_prod _ (hR2 (c, d)).aemeasurable]
end GlobalTheory.CompanionTheory.GL2Coordinates
