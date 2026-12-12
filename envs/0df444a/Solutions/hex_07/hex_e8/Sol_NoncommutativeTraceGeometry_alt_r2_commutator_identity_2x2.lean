-- Prove2me | solution 1 for NoncommutativeTraceGeometry.alt_r2_commutator_identity_2x2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:20:02.376702+00:00
-- url     : https://prove2.me/submissions/994453f2-b387-4d85-b382-1eb04ac220d9

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg

open NoncommutativeTraceGeometry

theorem solution (a0 a1 a2 b0 b1 b2 : Int) :
    let a2_00 := a0 ^ 2 + a1 ^ 2
    let a2_01 := a1 * (a0 + a2)
    let a2_11 := a1 ^ 2 + a2 ^ 2
    let b2_00 := b0 ^ 2 + b1 ^ 2
    let b2_01 := b1 * (b0 + b2)
    let b2_11 := b1 ^ 2 + b2 ^ 2
    let trA2B2 := a2_00 * b2_00 + 2 * a2_01 * b2_01 + a2_11 * b2_11
    let ab00 := a0 * b0 + a1 * b1
    let ab01 := a0 * b1 + a1 * b2
    let ab10 := a1 * b0 + a2 * b1
    let ab11 := a1 * b1 + a2 * b2
    let trAB2 := ab00 ^ 2 + 2 * ab01 * ab10 + ab11 ^ 2
    let c01 := ab01 - ab10
    let commSq := 2 * c01 ^ 2
    2 * (trA2B2 - trAB2) = commSq ∧ 0 ≤ trA2B2 - trAB2 := by
  intro a2_00 a2_01 a2_11 b2_00 b2_01 b2_11 trA2B2 ab00 ab01 ab10 ab11 trAB2 c01 commSq
  have hid : 2 * (trA2B2 - trAB2) = commSq := by grind
  have hsq : 0 ≤ c01 ^ 2 := sq_nonneg c01
  exact ⟨hid, by omega⟩
