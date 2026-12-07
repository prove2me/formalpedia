-- Prove2me | solution 2 for PositivityTheory.AdelicQuotientData.WeightCoefficients.lintegral_rhoB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T13:21:26.169487+00:00
-- url     : https://prove2.me/submissions/eb29d466-c72a-4b68-a2ce-277f20d739e9

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightCoefficients
import Theorems.hex_4b.hex_15.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_meas_blkU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.WeightCoefficients
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
theorem solution {m : ℕ} {Φ : GA E k → ℝ≥0∞} (hΦ : Measurable Φ) (g : GA E k) :
    ∫⁻ r, Φ (r * g) ∂rhoB m = ∫⁻ x in vecDomain E (UnipotentBlockColumnIndex k m m), Φ (blkU x * g) ∂vecMeasure E (UnipotentBlockColumnIndex k m m) := by
  exact lintegral_map (hΦ.comp (measurable_mul_const g)) (meas_blkU m)
