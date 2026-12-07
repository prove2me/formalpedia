-- Prove2me | solution 2 for PositivityTheory.AdelicQuotientData.MeasureInverseInduction.blk_ratGL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:00:22.349556+00:00
-- url     : https://prove2.me/submissions/9fbf1dd2-f6d1-4e97-941d-6adea1fb69f5

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_45.hex_c8.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_MeasureInverseInduction
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9e.hex_bf.Thm_GlobalTheory_CompanionTheory_RS_ColN_blk_ratGL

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
open PositivityTheory.AdelicQuotientData.MeasureInverseInduction
set_option synthInstance.maxHeartbeats 400000
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
theorem _root_.solution {j : ℕ} {γ : GL (Fin k) E} (h : GlobalTheory j γ) : GlobalTheory j (ratGL E k γ) := by
  first
  | exact (GlobalTheory.CompanionTheory.RS.ColN.blk_ratGL h)
  | (intros; exact (GlobalTheory.CompanionTheory.RS.ColN.blk_ratGL h))
  | (apply GlobalTheory.CompanionTheory.RS.ColN.blk_ratGL <;> first | assumption | infer_instance)
