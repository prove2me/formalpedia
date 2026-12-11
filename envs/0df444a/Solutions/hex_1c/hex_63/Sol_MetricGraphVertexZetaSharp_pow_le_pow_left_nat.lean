-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.pow_le_pow_left_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:26:09.01203+00:00
-- url     : https://prove2.me/submissions/9d9071ed-4a76-4406-9ab7-aa0769d3c2db

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution {a b : Nat} (h : a <= b) : ∀ n : Nat, a ^ n <= b ^ n := by
  intro n; exact Nat.pow_le_pow_left h n
