-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.cycle_prism_r4_D3_L_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:24:59.614594+00:00
-- url     : https://prove2.me/submissions/f063cda9-03c2-4fd8-9bce-254316b6934a

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution :
    let d := (3 : Int)
    let y := d
    let b00 := d + chebS y 1
    let b01 := -(chebS y 2 + 1)
    let b11 := chebS y 3
    b00 * b11 - b01 * b01 = 45 := by decide
