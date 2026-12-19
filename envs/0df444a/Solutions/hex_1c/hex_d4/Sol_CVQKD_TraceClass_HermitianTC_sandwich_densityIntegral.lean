-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.sandwich_densityIntegral
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:30.253485+00:00
-- url     : https://prove2.me/submissions/f53ff588-ec50-4976-99ba-a5b862e5b809

import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_7e.hex_7a.Def_CVQKD_VirtualSymmetry_Compression
import Definitions.hex_db.hex_fb.Def_CVQKD_VirtualSymmetry_CompressionIntegral

noncomputable section

/-! Positive density integration for the actual fixed-copy compression.
All operator integrals below are identified in the complete ambient bounded
operators. The source trace class is never assumed complete. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ENNReal
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {X H G : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution [SeparableSpace H] [SeparableSpace G]
    (A : H →L[ℂ] G) {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    sandwichMap A (densityIntegral f μ) =
      densityIntegral (fun x => sandwichMap A (f x)) μ := by
  have hi : Integrable (fun x => sandwichMap A (f x)) μ :=
    (sandwichCLM A).integrable_comp hf
  have hq : ∀ᵐ x ∂μ, Positive (sandwichMap A (f x)) :=
    hp.mono fun _ h => sandwichMap_positive A h
  apply operator_injective
  rw [sandwichMap_operator, densityIntegral_operator hf hp,
    densityIntegral_operator hi hq]
  change ambientSandwichCLM A (∫ x, operator (f x) ∂μ) =
    ∫ x, ambientSandwichCLM A (operator (f x)) ∂μ
  exact ((ambientSandwichCLM A).integral_comp_comm (ambient_integrable hf)).symm
