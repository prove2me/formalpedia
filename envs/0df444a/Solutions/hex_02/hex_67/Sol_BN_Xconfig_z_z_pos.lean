-- Prove2me | solution 1 for BN.Xconfig_z_z_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:45:35.543448+00:00
-- url     : https://prove2.me/submissions/5436664d-6270-4a10-b747-fc4f45d7d0fe

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_e4.hex_aa.Thm_BN_Xconfig_z_z

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (i h : Fin k) :
    0 < Xconfig s t ρ x (idxZ i) (idxZ h) := by
  rw [Xconfig_z_z]
  have h1 : 0 < Real.sqrt (s i) := Real.sqrt_pos.mpr (hs i)
  have h2 : 0 < Real.sqrt (s h) := Real.sqrt_pos.mpr (hs h)
  have h3 : 0 < 1 + t i * t h := by nlinarith [ht i, ht h]
  positivity
end BN
