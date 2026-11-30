-- Prove2me | solution 1 for GlobalTheory.T.constant_term_k_finite_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:23:07.856144+00:00
-- url     : https://prove2.me/submissions/01256f3f-5d9d-4795-8398-d2227de14d6e

import Mathlib
import Definitions.hex_9b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermKFiniteCoefficient
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_d0.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermKFiniteCoefficientStatement
import Theorems.hex_60.hex_5c.Thm_GlobalTheory_CompanionTheory_CTFin_KType_ct_mem_coeffSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a r : ℕ) (φ : Sm E a), (∀ (γ : GL (Fin a) E) (g : GA E a), φ.1 (ratGL E a γ * g) = φ.1 g) → IsOpen {k | finRep E a k φ = φ} → ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ (Kinf E a) W), (∀ g : GA E a, (fun k : Kinf E a => (cptRep E a k φ).1 g) ∈ GlobalTheory.Published.AutFin.coeffSpan ρ) → ∀ [MeasurableSpace (BlockIx a r → Ad E)] [BorelSpace (BlockIx a r → Ad E)] (μ : Measure (BlockIx a r → Ad E)) (𝓕 : Set (BlockIx a r → Ad E)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratN E a r) 𝓕 μ → ∀ g : GA E a, (fun k : Kinf E a => ∫ x in 𝓕, φ.1 (unip x * (g * infGL E a (Unitary.toUnits k))) ∂μ) ∈ GlobalTheory.Published.AutFin.coeffSpan ρ := by
  first | exact @GlobalTheory.CompanionTheory.CTFin.KType.ct_mem_coeffSpan | exact GlobalTheory.CompanionTheory.CTFin.KType.ct_mem_coeffSpan | (intros; apply GlobalTheory.CompanionTheory.CTFin.KType.ct_mem_coeffSpan <;> assumption)
end _root_.GlobalTheory.T
