-- Prove2me | solution 1 for NazarovShcheglovaSharp.T40_n3_envelope_margin_at_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:27:59.675536+00:00
-- url     : https://prove2.me/submissions/dd5ab2ce-9ee3-4b81-9233-818cf448dd57

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution :
    30 * 27 - 34 * 9 - 45 * 3 - 15 = 354 ∧ 354 = 3 * 118 := ⟨rfl, rfl⟩
