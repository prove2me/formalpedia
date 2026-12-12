-- Prove2me | solution 1 for NoncommutativeTraceGeometry.polar_matrix_young_deficit_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:21:08.889774+00:00
-- url     : https://prove2.me/submissions/b3ae7c80-133f-4e55-9141-a8f9e6292113

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg

open NoncommutativeTraceGeometry

theorem solution
    (a0 a1 a2 b0 b1 b2 c t s : Int) (horth : c ^ 2 + t ^ 2 = s ^ 2) :
    let trA2 := a0 ^ 2 + 2 * a1 ^ 2 + a2 ^ 2
    let trB2 := b0 ^ 2 + 2 * b1 ^ 2 + b2 ^ 2
    let ab00 := a0 * b0 + a1 * b1
    let ab01 := a0 * b1 + a1 * b2
    let ab10 := a1 * b0 + a2 * b1
    let ab11 := a1 * b1 + a2 * b2
    -- s * U^T = [[c, t], [-t, c]]
    let trUtAB := c * (ab00 + ab11) + t * (ab10 - ab01)
    let d00 := c * a0 + t * a1 - s * b0
    let d01 := c * a1 + t * a2 - s * b1
    let d10 := -t * a0 + c * a1 - s * b1
    let d11 := -t * a1 + c * a2 - s * b2
    let frobSq := d00 ^ 2 + d01 ^ 2 + d10 ^ 2 + d11 ^ 2
    s ^ 2 * (trA2 + trB2) - 2 * s * trUtAB = frobSq ∧
    0 ≤ s ^ 2 * (trA2 + trB2) - 2 * s * trUtAB := by
  intro trA2 trB2 ab00 ab01 ab10 ab11 trUtAB d00 d01 d10 d11 frobSq
  have hid : s ^ 2 * (trA2 + trB2) - 2 * s * trUtAB = frobSq := by
    have h1 : (c ^ 2 + t ^ 2) * (trA2 + trB2) - 2 * s * trUtAB = frobSq + (c ^ 2 + t ^ 2 - s ^ 2) * trB2 := by
      grind
    rw [horth] at h1
    grind
  have h00 := sq_nonneg d00
  have h01 := sq_nonneg d01
  have h10 := sq_nonneg d10
  have h11 := sq_nonneg d11
  exact ⟨hid, by omega⟩
