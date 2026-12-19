-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.diagonalBlock_norm_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:10.109524+00:00
-- url     : https://prove2.me/submissions/72ef6bc0-513c-4c97-82bc-347fac378ae8

import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section

section
/-! Actual trace norm of finite classical flag blocks, with arbitrary Hilbert
entries. All sums are finite and no completeness in operator norm is asserted. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 800000 in
private theorem diagonalBlock_norm_le (j : J) (T : HermitianTC (Blocks J E)) :
    ‖diagonalBlock j T‖ ≤ ‖T‖ := by
  have hc : ‖coord (F := E) j‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa only [one_mul, coord_apply] using PiLp.norm_apply_le x j
  have h := sandwichMap_contraction (H := Blocks J E) (G := E) (coord (F := E) j) hc T
  have he : diagonalBlock j T = sandwichMap (coord (F := E) j) T := rfl
  rw [he]
  exact h
end CVQKD.TraceClass.HermitianTC
end

/-! Actual trace norm of finite classical flag blocks, with arbitrary Hilbert
entries. All sums are finite and no completeness in operator norm is asserted. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (j : J) (T S : HermitianTC (Blocks J E)) :
    ‖diagonalBlock j T - diagonalBlock j S‖ ≤ ‖T - S‖ := by
  rw [← map_sub]
  exact diagonalBlock_norm_le j _
