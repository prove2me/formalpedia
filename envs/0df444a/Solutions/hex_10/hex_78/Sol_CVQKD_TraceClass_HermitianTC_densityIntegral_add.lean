-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.densityIntegral_add
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:25.023626+00:00
-- url     : https://prove2.me/submissions/1d7262e9-4187-4465-bbd5-4a83a2144b01

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_2c.hex_5a.Def_CVQKD_TraceClass_Separable
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section

/-! A narrow, genuine integration interface for positive trace-norm
integrable density fields. Integrals are taken in the complete ambient
bounded-operator space. Positivity and Tonelli's theorem identify their
trace and prove that they belong to the actual trace class. No completeness
of the trace-class subtype in either norm is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder Classical
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem solution [SeparableSpace H] {f g : X → HermitianTC H}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (hq : ∀ᵐ x ∂μ, Positive (g x)) :
    densityIntegral (fun x => f x + g x) μ = densityIntegral f μ + densityIntegral g μ := by
  apply operator_injective
  rw [densityIntegral_operator (f := fun x => f x + g x) (hf.add hg)
      (hp.and hq |>.mono fun _ h => h.1.add h.2),
    map_add, densityIntegral_operator hf hp, densityIntegral_operator hg hq]
  simp only [ambientIntegral, map_add]
  exact integral_add (ambient_integrable hf) (ambient_integrable hg)
