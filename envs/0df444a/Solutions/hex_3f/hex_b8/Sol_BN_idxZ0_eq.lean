-- Prove2me | solution 1 for BN.idxZ0_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T20:32:31.865157+00:00
-- url     : https://prove2.me/submissions/727eeb21-5c90-4e57-b30f-cd1bd730b605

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

set_option maxHeartbeats 400000 in
theorem solution : (idxZ0 : ConfigIdx k p) = 0 := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [ConfigIdx, idxZ0]; done)
  | (simp [ConfigIdx, idxZ0] <;> ring)
  | (unfold ConfigIdx idxZ0 <;> simp)
  | (simp only [ConfigIdx, idxZ0] <;> rfl)
