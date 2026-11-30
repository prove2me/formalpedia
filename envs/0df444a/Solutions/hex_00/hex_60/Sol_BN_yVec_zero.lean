-- Prove2me | solution 1 for BN.yVec_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:23:47.259187+00:00
-- url     : https://prove2.me/submissions/b2e662ba-5384-489b-84af-f228665843ce

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (ρ x : Fin p → ℝ) (j : Fin p) :
    yVec ρ x j 0 = Real.sqrt (ρ j) * x j := rfl
end BN
