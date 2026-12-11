-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.star_d1_d2_reduces_to_path
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:27:09.038153+00:00
-- url     : https://prove2.me/submissions/0288bbcd-15f8-433e-b8bf-9565fc43d1d3

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (k : Int) :
    (1 * k * (k + 1) * (1 * k + 2) = (k * k + 2 * k) * (k + 1)) ∧
    (2 * k * (k + 1) * (4 * k + 2) = (4 * k * k + 4 * k) * (2 * k + 1)) := by
  constructor <;> ring
