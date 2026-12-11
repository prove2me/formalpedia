-- Prove2me | solution 1 for NazarovShcheglovaSharp.T24_n5_contraction_margin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:23:47.625363+00:00
-- url     : https://prove2.me/submissions/715f9bc2-8415-40c7-a60a-7b20805e07eb

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution : 94 < 105 ∧ 15 * (2 * 4 - 1) = 105 := ⟨by omega, rfl⟩
