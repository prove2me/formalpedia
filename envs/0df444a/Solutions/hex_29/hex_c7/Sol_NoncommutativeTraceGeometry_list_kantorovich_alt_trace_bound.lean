-- Prove2me | solution 1 for NoncommutativeTraceGeometry.list_kantorovich_alt_trace_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:16:19.098126+00:00
-- url     : https://prove2.me/submissions/db533930-9b98-4cd9-87d7-433f529488c2

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg

open NoncommutativeTraceGeometry

theorem solution
    (kA kB TrAB2 : Int) (modes : List (Int × Int × Int))
    (hmodes : ∀ t ∈ modes, 0 ≤ t.1 ∧ 4 * kB * t.2.1 ≤ (kB + 1) ^ 2 * t.2.2)
    (hoff :
      2 * kA * weightedSum modes (fun t => t.2.1)
        + (kA - 1) ^ 2 * weightedSum modes (fun t => t.2.2)
      ≤ (kA ^ 2 + 1) * TrAB2) :
    ((kA ^ 2 + 1) * (kB + 1) ^ 2 - (kA - 1) ^ 2 * (kB - 1) ^ 2)
      * weightedSum modes (fun t => t.2.1)
    ≤ (kA ^ 2 + 1) * (kB + 1) ^ 2 * TrAB2 := by
  have hsum_kant :
      4 * kB * weightedSum modes (fun t => t.2.1)
        ≤ (kB + 1) ^ 2 * weightedSum modes (fun t => t.2.2) := by
    clear hoff
    induction modes with
    | nil => simp [weightedSum]
    | cons hd tl ih =>
      simp only [weightedSum]
      have hhd := hmodes hd (List.mem_cons_self ..)
      have htl := ih (fun t ht => hmodes t (List.mem_cons_of_mem hd ht))
      have hmul : hd.1 * (4 * kB * hd.2.1) ≤ hd.1 * ((kB + 1) ^ 2 * hd.2.2) :=
        Int.mul_le_mul_of_nonneg_left hhd.2 hhd.1
      have h1 : 4 * kB * (hd.1 * hd.2.1) = hd.1 * (4 * kB * hd.2.1) := by grind
      have h2 : (kB + 1) ^ 2 * (hd.1 * hd.2.2) = hd.1 * ((kB + 1) ^ 2 * hd.2.2) := by grind
      have h3 : 4 * kB * (hd.1 * hd.2.1 + weightedSum tl (fun t => t.2.1))
                  = 4 * kB * (hd.1 * hd.2.1) + 4 * kB * weightedSum tl (fun t => t.2.1) := by grind
      have h4 : (kB + 1) ^ 2 * (hd.1 * hd.2.2 + weightedSum tl (fun t => t.2.2))
                  = (kB + 1) ^ 2 * (hd.1 * hd.2.2) + (kB + 1) ^ 2 * weightedSum tl (fun t => t.2.2) := by grind
      rw [h3, h4, h1, h2]
      exact Int.add_le_add hmul htl
  have hkA_sq : 0 ≤ (kA - 1) ^ 2 := sq_nonneg (kA - 1)
  have hkB_sq : 0 ≤ (kB + 1) ^ 2 := sq_nonneg (kB + 1)
  have hcomb1 :
      (kB + 1) ^ 2 * (2 * kA * weightedSum modes (fun t => t.2.1)
        + (kA - 1) ^ 2 * weightedSum modes (fun t => t.2.2))
      ≤ (kB + 1) ^ 2 * ((kA ^ 2 + 1) * TrAB2) :=
    Int.mul_le_mul_of_nonneg_left hoff hkB_sq
  have hcomb2 :
      (kA - 1) ^ 2 * (4 * kB * weightedSum modes (fun t => t.2.1))
      ≤ (kA - 1) ^ 2 * ((kB + 1) ^ 2 * weightedSum modes (fun t => t.2.2)) :=
    Int.mul_le_mul_of_nonneg_left hsum_kant hkA_sq
  have hid_lhs :
      ((kA ^ 2 + 1) * (kB + 1) ^ 2 - (kA - 1) ^ 2 * (kB - 1) ^ 2)
        * weightedSum modes (fun t => t.2.1)
      = (kB + 1) ^ 2 * (2 * kA * weightedSum modes (fun t => t.2.1))
        + (kA - 1) ^ 2 * (4 * kB * weightedSum modes (fun t => t.2.1)) := by
    grind
  have hid_mid :
      (kB + 1) ^ 2 * (2 * kA * weightedSum modes (fun t => t.2.1)
        + (kA - 1) ^ 2 * weightedSum modes (fun t => t.2.2))
      = (kB + 1) ^ 2 * (2 * kA * weightedSum modes (fun t => t.2.1))
        + (kA - 1) ^ 2 * ((kB + 1) ^ 2 * weightedSum modes (fun t => t.2.2)) := by
    grind
  have hid_rhs :
      (kB + 1) ^ 2 * ((kA ^ 2 + 1) * TrAB2) = (kA ^ 2 + 1) * (kB + 1) ^ 2 * TrAB2 := by
    grind
  omega
