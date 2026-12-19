-- Prove2me | Definitions.hex_31.hex_8e.Def_CVQKD_TraceClass_PositiveFields
-- name    : CVQKD_TraceClass_PositiveFields
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:25.345497+00:00
-- url     : https://prove2.me/theorems/318e5b4b-d936-5cc1-affd-eafa3df11163
-- title:
--   CVQKD definitions for TraceClass / PositiveFields
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.PositiveFields` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Positive operator fields lift from ambient operator-norm strong measurability to the genuine trace norm by fixed square-root columns. No completeness instance for `HermitianTC` is used. Specifically, it provides `aestronglyMeasurable_columnApprox`, `aestronglyMeasurable_densityIntegral_right`, `aestronglyMeasurable_of_positive_operator_field`, `aestronglyMeasurable_positive_sqrt` (4 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.PositiveFields` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/PositiveFields.lean#L18-L75

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_2c.hex_5a.Def_CVQKD_TraceClass_Separable
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-! Positive operator fields lift from ambient operator-norm strong
measurability to the genuine trace norm by fixed square-root columns.
No completeness instance for `HermitianTC` is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The globally continuous square root of the absolute value agrees with
the positive square root on the positive cone. It supplies a representative
without imposing any condition on exceptional parameter values. -/
theorem aestronglyMeasurable_positive_sqrt {f : X → HermitianTC H}
    (hm : AEStronglyMeasurable (fun x => operator (f x)) μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    AEStronglyMeasurable (fun x => CFC.sqrt (operator (f x))) μ := by
  have hc : Continuous (fun T : H →L[ℂ] H => CFC.sqrt (CFC.abs T)) :=
    CFC.continuousOn_sqrt.comp_continuous CFC.continuous_abs (fun T => CFC.abs_nonneg T)
  apply (hc.comp_aestronglyMeasurable hm).congr
  filter_upwards [hp] with x hx
  rw [CFC.abs_of_nonneg _ ((nonneg_iff_isPositive _).mpr hx)]

theorem aestronglyMeasurable_columnApprox {ι : Type*} (b : HilbertBasis ι ℂ H)
    {f : X → HermitianTC H}
    (hm : AEStronglyMeasurable (fun x => operator (f x)) μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (s : Finset ι) :
    AEStronglyMeasurable (fun x => columnApprox b (f x) s) μ := by
  classical
  have hs := aestronglyMeasurable_positive_sqrt hm hp
  change AEStronglyMeasurable (fun x => ∑ i ∈ s,
    rankOneHermitian (CFC.sqrt (operator (f x)) (b i))) μ
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : X => (0 : HermitianTC H)) μ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (continuous_rankOneHermitian.comp_aestronglyMeasurable
      ((ContinuousLinearMap.apply ℂ H (b i)).continuous.comp_aestronglyMeasurable hs)).add ih

/-- Positive actual trace-class fields inherit genuine trace-norm strong
measurability from the complete ambient bounded-operator space. -/
theorem aestronglyMeasurable_of_positive_operator_field [SeparableSpace H]
    {f : X → HermitianTC H}
    (hm : AEStronglyMeasurable (fun x => operator (f x)) μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) : AEStronglyMeasurable f μ := by
  let b := chosenBasis H
  let : Countable (basisIndex H) := hilbertBasis_countable b
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (basisIndex H)))
    (fun s => aestronglyMeasurable_columnApprox b hm hp s)
  exact hp.mono fun _ hx => columnApprox_tendsto b hx

/-- Parameter integration is carried out only in the complete ambient
operators, then lifted back by positivity and square-root columns. -/
theorem aestronglyMeasurable_densityIntegral_right [SeparableSpace H]
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {f : X × Y → HermitianTC H}
    (hm : AEStronglyMeasurable f (μ.prod ν))
    (hi : ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, Positive (f (x,y))) :
    AEStronglyMeasurable (fun x => densityIntegral (fun y => f (x,y)) ν) μ := by
  apply aestronglyMeasurable_of_positive_operator_field
  · have ha := (operatorCLM.continuous.comp_aestronglyMeasurable hm).integral_prod_right'
    apply ha.congr
    filter_upwards [hi, hp] with x hx hpx
    exact (densityIntegral_operator hx hpx).symm
  · filter_upwards [hi, hp] with x hx hpx
    exact densityIntegral_positive hx hpx

end CVQKD.TraceClass.HermitianTC


