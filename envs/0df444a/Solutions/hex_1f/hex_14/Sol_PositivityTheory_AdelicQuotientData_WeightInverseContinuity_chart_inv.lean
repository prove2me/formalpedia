-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.WeightInverseContinuity.chart_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:07:12.770022+00:00
-- url     : https://prove2.me/submissions/13ff4f6d-38e4-413b-bb72-862356fd0cae

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_2f.hex_be.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightInverseContinuity
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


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
open PositivityTheory.AdelicQuotientData.WeightInverseContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
namespace PositivityTheory.AdelicQuotientData.WeightInverseContinuity
theorem _root_.solution (g : GA E a) {x : Lie E a} (hx : x ∈ invSet E a) :
    ∃ h : GA E a, ∀ f : GA E a → ℂ, chart f g x = f h :=
  ⟨g * infGL E a (show IsUnit (Matrix.of x) from hx).unit, fun f => by
    rw [chart, dif_pos (show IsUnit (Matrix.of x) from hx)]⟩
end PositivityTheory.AdelicQuotientData.WeightInverseContinuity
