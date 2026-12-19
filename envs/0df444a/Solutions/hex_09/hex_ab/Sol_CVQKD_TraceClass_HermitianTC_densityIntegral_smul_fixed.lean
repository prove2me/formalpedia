-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.densityIntegral_smul_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:36.315726+00:00
-- url     : https://prove2.me/submissions/de93a8d5-db8c-4ab5-8721-d6e96b89b3b4

import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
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

theorem solution [SeparableSpace H]
    (T : HermitianTC H) (hT : Positive T) {c : X → ℝ}
    (hc : Integrable c μ) (hp : ∀ᵐ x ∂μ, 0 ≤ c x) :
    densityIntegral (fun x => c x • T) μ = (∫ x, c x ∂μ) • T := by
  have hi : Integrable (fun x => c x • T) μ := hc.smul_const T
  apply operator_injective
  rw [densityIntegral_operator hi (hp.mono fun _ h => hT.smul h), map_smul]
  simp only [ambientIntegral, map_smul]
  exact integral_smul_const _ _
