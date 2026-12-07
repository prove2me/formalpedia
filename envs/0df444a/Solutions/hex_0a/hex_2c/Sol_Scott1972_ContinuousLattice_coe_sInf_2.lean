-- Prove2me | solution 2 for Scott1972.ContinuousLattice.coe_sInf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:08.775518+00:00
-- url     : https://prove2.me/submissions/94e40d3f-0c88-4509-b566-b294578dbc95

import Definitions.hex_39.hex_a4.Def_Scott1972_ContinuousLattice_Theorem212
import Mathlib.Order.GaloisConnection.Basic
import Definitions.hex_7d.hex_fa.Def_Scott1972_ContinuousLattice_InverseLimits
set_option autoImplicit true
open Scott1972 Scott1972.ContinuousLattice
open Set
universe u
variable (D : ℕ → Type u) [∀ n, CompleteLattice (D n)]
variable (P : ∀ n, IsContinuousLatticeProjection (D n) (D (n + 1)))
theorem solution (S : Set (InverseLimit D P)) :
    ((sInf S : InverseLimit D P) : ∀ n, D n) = inverseLimitSInfCoe D P S := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
