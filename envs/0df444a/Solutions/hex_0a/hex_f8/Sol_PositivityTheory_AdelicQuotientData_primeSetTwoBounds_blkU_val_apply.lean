-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.primeSetTwoBounds.blkU_val_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:05:11.602229+00:00
-- url     : https://prove2.me/submissions/6592ff23-5d9f-4bd2-b93c-74fa72fc7b27

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_14.hex_a7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PrimePairSetSecond
import Theorems.hex_4b.hex_cb.Thm_GlobalTheory_CuspGeneric_posU_val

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
open PositivityTheory.AdelicQuotientData.primeSetTwoBounds
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
theorem solution {R : Type} [CommRing R] {r m : ℕ} (x : UnipotentBlockColumnIndex k r m → R) (i c : Fin k) :
    (blkU x : GL (Fin k) R).val i c = (1 : Matrix (Fin k) (Fin k) R) i c +
      ∑ t : UnipotentBlockColumnIndex k r m, if t.1.1 = i ∧ t.1.2 = c then x t else 0 := by
  rw [blkU, posU_val, Matrix.add_apply, posM, Matrix.sum_apply]
  simp only [Matrix.single_apply]
