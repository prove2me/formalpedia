-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.cycle_prism_r3_D3_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:24:48.243936+00:00
-- url     : https://prove2.me/submissions/e1af6570-c064-4f27-8b13-b80cdaee793d

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution :
    let d := (3 : Int)
    let y := -d
    let b00 := d - chebS y 0
    let b01 := chebS y 1 + 1
    let b11 := -chebS y 2
    b00 * b11 - b01 * b01 = -20 := by decide
