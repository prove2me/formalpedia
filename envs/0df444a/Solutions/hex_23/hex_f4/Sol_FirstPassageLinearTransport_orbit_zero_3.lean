-- Prove2me | solution 3 for FirstPassageLinearTransport.orbit_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:38:16.506871+00:00
-- url     : https://prove2.me/submissions/7a3558b0-138a-4577-9040-b7c1deccc49d

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Instances.Nat
import Definitions.hex_9e.hex_97.Def_FirstPassageLinearTransport_Basic
set_option autoImplicit true
open FirstPassageLinearTransport
theorem solution (n : ℕ) : orbit 0 n = n := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold orbit; first | rfl | simp_all | ring | omega | grind | aesop)
