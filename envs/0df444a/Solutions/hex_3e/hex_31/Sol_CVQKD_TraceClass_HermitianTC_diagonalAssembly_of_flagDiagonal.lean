-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.diagonalAssembly_of_flagDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:09.25503+00:00
-- url     : https://prove2.me/submissions/b1d88ab5-612d-4274-ae42-ebb1d1024a0e

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section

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

theorem solution (T : HermitianTC (Blocks J E))
    (hT : FlagDiagonal (toTC T)) : diagonalAssembly (fun j => diagonalBlock j T) = T := by
  apply operator_injective
  have he : toTC (diagonalAssembly (fun j => diagonalBlock j T)) = toTC T := by
    apply block_ext
    intro a b
    rw [block_diagonalAssembly]
    split_ifs with hab
    · subst b
      rfl
    · exact (hT a b hab).symm
  exact congrArg (fun S : TC (Blocks J E) => S.val) he
