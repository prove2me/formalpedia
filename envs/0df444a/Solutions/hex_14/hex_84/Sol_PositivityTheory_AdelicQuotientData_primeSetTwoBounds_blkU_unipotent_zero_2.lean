-- Prove2me | solution 2 for PositivityTheory.AdelicQuotientData.primeSetTwoBounds.blkU_unipotent_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:32.072767+00:00
-- url     : https://prove2.me/submissions/9bf0632c-b7a9-4d73-a8f9-074471d25913

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_14.hex_a7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PrimePairSetSecond
import Theorems.hex_c9.hex_a3.Thm_PositivityTheory_AdelicQuotientData_primeSetTwoBounds_blkU_val_of_not_lt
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
open PositivityTheory.AdelicQuotientData.primeSetTwoBounds
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.primeSetTwoBounds
theorem _root_.solution {r m : ℕ} (x : UnipotentBlockColumnIndex k r m → Ad E) : UU 0 (blkU x : GA E k) := by
  refine ⟨fun i c hc => ?_, fun i => ?_, fun i c hc => absurd hc (Nat.not_lt_zero _)⟩
  · rw [blkU_val_of_not_lt _ _ _ (by omega), Matrix.one_apply_ne]
    rintro rfl; exact lt_irrefl _ hc
  · rw [blkU_val_of_not_lt _ _ _ (lt_irrefl _), Matrix.one_apply_eq]
end PositivityTheory.AdelicQuotientData.primeSetTwoBounds
