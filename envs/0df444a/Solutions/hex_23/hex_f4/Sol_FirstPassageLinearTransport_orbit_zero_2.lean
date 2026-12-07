-- Prove2me | solution 2 for FirstPassageLinearTransport.orbit_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:13:49.243842+00:00
-- url     : https://prove2.me/submissions/9a518615-a1d7-45e9-a751-f253a251e396

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Instances.Nat
import Definitions.hex_9e.hex_97.Def_FirstPassageLinearTransport_Basic
set_option autoImplicit true
open FirstPassageLinearTransport
theorem solution (n : ℕ) : orbit 0 n = n := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
