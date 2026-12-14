-- Prove2me | solution 2 for PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.meas_rmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:26:30.811211+00:00
-- url     : https://prove2.me/submissions/85a5c77c-db5b-415f-9a64-df793a9b9acd

import Mathlib
import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_c2.hex_80.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentBlockMeasure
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
open PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
attribute [local instance] sc_GA
attribute [local instance] borel_GA
attribute [local instance] sf_adele
attribute [local instance] neg_adele
attribute [local instance] PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_sf PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_add PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_neg
theorem solution (u : GA E k) : Measurable (fun h : GA E k => h * u) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
