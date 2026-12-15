-- Prove2me | solution 1 for WassermanFaust.SignedGraph.sgn_add_self
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:48.534737+00:00
-- url     : https://prove2.me/submissions/a4f9ed72-75e4-426e-8947-7ea1ff18f984

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}
theorem solution (e : Sym2 V) : S.sgn e + S.sgn e = 0 := by
  unfold sgn; split_ifs <;> decide
