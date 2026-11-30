-- Prove2me | solution 1 for BN.Xconfig_z0_z0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:53:01.041838+00:00
-- url     : https://prove2.me/submissions/17d879d9-f396-4aca-b60a-fa09019360fe

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_50.hex_22.Thm_BN_configVec_z0
import Theorems.hex_a9.hex_fc.Thm_BN_Xconfig_apply
import Theorems.hex_fa.hex_52.Thm_BN_z0_dot_z0

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Xconfig s t ρ x idxZ0 idxZ0 = 1 := by
  rw [Xconfig_apply, configVec_z0, z0_dot_z0]
end BN
