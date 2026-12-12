-- Prove2me | solution 2 for NoncommutativeTraceGeometry.polar_matrix_young_deficit_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:21:42.156004+00:00
-- url     : https://prove2.me/submissions/5de04b17-8455-4311-862f-eaba5b8df8de

import Mathlib
import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution (a0 a1 a2 b0 b1 b2 c t s : Int) (horth : c ^ 2 + t ^ 2 = s ^ 2) :
    let trA2 := a0 ^ 2 + 2 * a1 ^ 2 + a2 ^ 2
    let trB2 := b0 ^ 2 + 2 * b1 ^ 2 + b2 ^ 2
    let ab00 := a0 * b0 + a1 * b1
    let ab01 := a0 * b1 + a1 * b2
    let ab10 := a1 * b0 + a2 * b1
    let ab11 := a1 * b1 + a2 * b2
    let trUtAB := c * (ab00 + ab11) + t * (ab10 - ab01)
    let d00 := c * a0 + t * a1 - s * b0
    let d01 := c * a1 + t * a2 - s * b1
    let d10 := -t * a0 + c * a1 - s * b1
    let d11 := -t * a1 + c * a2 - s * b2
    let frobSq := d00 ^ 2 + d01 ^ 2 + d10 ^ 2 + d11 ^ 2
    s ^ 2 * (trA2 + trB2) - 2 * s * trUtAB = frobSq ∧
    0 ≤ s ^ 2 * (trA2 + trB2) - 2 * s * trUtAB := by
  intro trA2 trB2 ab00 ab01 ab10 ab11 trUtAB d00 d01 d10 d11 frobSq
  have h : s ^ 2 * (trA2 + trB2) - 2 * s * trUtAB = frobSq := by
    simp only [trA2, trB2, trUtAB, ab00, ab01, ab10, ab11, frobSq, d00, d01, d10, d11]
    have : s ^ 2 = c ^ 2 + t ^ 2 := horth.symm
    rw [this]
    ring_nf
    rw [this]; ring
  refine ⟨h, ?_⟩
  rw [h]; simp only [frobSq]; positivity
