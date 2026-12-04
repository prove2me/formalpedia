-- Prove2me | solution 1 for GlobalTheory.CoreHt.RowsRangeS.nu_numRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:58:11.964206+00:00
-- url     : https://prove2.me/submissions/6e165cf4-93d5-4f8e-af28-2f626a94c5df

import Mathlib
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockPartitionRowsNumericDatumMemIcc
import Theorems.hex_04.hex_b7.Thm_GlobalTheory_CoreHt_RowsRangeS_uW_numRec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Core GlobalTheory.Core.Ht2 GlobalTheory.CoreHt
open GlobalTheory.ColumnNormCompare (numDatumOfParameters codeRec plRec)
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.CoreHt GlobalTheory.CoreHt.RowsRangeS
variable {D : D7}
variable {D : D7}
namespace GlobalTheory.CoreHt.RowsRangeS
theorem _root_.solution (large₂ : SizeData₂ D) (hD : ∃ n : ℕ, D.s.Del = n) (u : D.what₂.Word) (j : ℕ) (z : RPl D.R) (i : ℕ) :
    (((numDatumOfParameters D large₂).nu (codeRec large₂ u) j z i : ℚ) : ℝ) = DV.nuRow D u j (tauPl D z) i := by
  have e1 : (numDatumOfParameters D large₂).srcPar (codeRec large₂ u) z i = DV.srcPar D u (tauPl D z) i := by
    unfold NumDatum.srcPar DV.srcPar
    by_cases h : i < D.R.k
    · rw [dif_pos h, dif_pos h]
      exact uW_numRec large₂ hD u z ⟨i, h⟩
    · rw [dif_neg h, dif_neg h, D.hcW_e]
  have e2 : (((numDatumOfParameters D large₂).eQ j z : ℚ) : ℝ) = DV.wSz D j (tauPl D z) := by
    unfold NumDatum.eQ DV.wSz
    by_cases h : 1 ≤ j ∧ j ≤ D.R.m
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, Rat.cast_zero]
  unfold NumDatum.nu DV.nuRow
  rw [e1, ← e2]
  push_cast
  rfl
end GlobalTheory.CoreHt.RowsRangeS
