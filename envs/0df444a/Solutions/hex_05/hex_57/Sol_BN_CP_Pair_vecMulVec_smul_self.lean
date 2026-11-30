-- Prove2me | solution 1 for BN.CP.Pair.vecMulVec_smul_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:22.378082+00:00
-- url     : https://prove2.me/submissions/688ceb4b-5887-44cd-9678-361268b073ec

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair

set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution (c : ℝ) (x : n → ℝ) :
    vecMulVec (c • x) (c • x) = (c * c) • vecMulVec x x := by
  rw [smul_vecMulVec, vecMulVec_smul, smul_smul]
end BN
