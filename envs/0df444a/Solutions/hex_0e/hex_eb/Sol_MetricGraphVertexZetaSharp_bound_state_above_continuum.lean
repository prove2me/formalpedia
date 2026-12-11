-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.bound_state_above_continuum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:23:22.830942+00:00
-- url     : https://prove2.me/submissions/5d5008d9-338b-410e-a315-d4114de157ce

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F
import Theorems.hex_a7.hex_db.Thm_MetricGraphVertexZetaSharp_hypergeom_arg_perfect_square

open MetricGraphVertexZetaSharp

theorem solution (d : Nat) (hd : d >= 3) :
    d * d > 4 * (d - 1) := by
  have hsq := hypergeom_arg_perfect_square d (by omega)
  have hpos : (d - 2) * (d - 2) >= 1 := by
    have h1 : d - 2 >= 1 := by omega
    exact Nat.mul_le_mul h1 h1
  omega
