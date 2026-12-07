-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.primeSetTwoBounds.blkU_unipotent_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:10:18.617025+00:00
-- url     : https://prove2.me/submissions/c15f0622-98f8-4992-9ff4-1ad84c165055

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_14.hex_a7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PrimePairSetSecond
import Theorems.hex_c9.hex_a3.Thm_PositivityTheory_AdelicQuotientData_primeSetTwoBounds_blkU_val_of_not_lt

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
theorem solution {r m : ℕ} (x : UnipotentBlockColumnIndex k r m → Ad E) : UU 0 (blkU x : GA E k) := by
  refine ⟨fun i c hc => ?_, fun i => ?_, fun i c hc => absurd hc (Nat.not_lt_zero _)⟩
  · rw [blkU_val_of_not_lt _ _ _ (by omega), Matrix.one_apply_ne]
    rintro rfl; exact lt_irrefl _ hc
  · rw [blkU_val_of_not_lt _ _ _ (lt_irrefl _), Matrix.one_apply_eq]
