-- Prove2me | solution 2 for NoncommutativeTraceGeometry.kubo_ando_gap_ratio_exact_kantorovich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:21:42.120737+00:00
-- url     : https://prove2.me/submissions/57122d59-78ee-4729-864d-eaea45f53e75

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_d9.hex_45.Thm_NoncommutativeTraceGeometry_pow4_nonneg
import Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg

open NoncommutativeTraceGeometry

theorem solution
    (s u r : Int)
    (hlo : s ≤ r * u) (hhi : u ≤ r * s) :
    let mMinusG := (s - u) ^ 2 * (s ^ 2 + u ^ 2)
    let gMinusH := 2 * s * u * (s - u) ^ 2
    gMinusH ≤ mMinusG ∧
    2 * r * mMinusG ≤ (r ^ 2 + 1) * gMinusH := by
  intro mMinusG gMinusH
  have hsq : 0 ≤ (s - u) ^ 2 := sq_nonneg (s - u)
  have h1 : gMinusH ≤ mMinusG := by
    have hid : mMinusG - gMinusH = (s - u) ^ 4 := by grind
    have h4 : 0 ≤ (s - u) ^ 4 := pow4_nonneg (s - u)
    omega
  have h2 : 2 * r * mMinusG ≤ (r ^ 2 + 1) * gMinusH := by
    have hid :
        (r ^ 2 + 1) * gMinusH - 2 * r * mMinusG
          = 2 * (s - u) ^ 2 * ((r * u - s) * (r * s - u)) := by
      grind
    have hprod : 0 ≤ (r * u - s) * (r * s - u) := Int.mul_nonneg (by omega) (by omega)
    have htot : 0 ≤ (s - u) ^ 2 * ((r * u - s) * (r * s - u)) := Int.mul_nonneg hsq hprod
    have h2tot : 2 * (s - u) ^ 2 * ((r * u - s) * (r * s - u))
                   = 2 * ((s - u) ^ 2 * ((r * u - s) * (r * s - u))) := by grind
    omega
  exact ⟨h1, h2⟩
