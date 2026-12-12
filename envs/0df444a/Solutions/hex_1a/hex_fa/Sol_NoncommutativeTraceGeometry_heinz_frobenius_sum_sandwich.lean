-- Prove2me | solution 1 for NoncommutativeTraceGeometry.heinz_frobenius_sum_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:17:53.42693+00:00
-- url     : https://prove2.me/submissions/a1d07770-780e-47f7-bbee-9411a4790efa

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution
    (cLo cHi D : Int) (entries : List (Int × Int × Int))
    (hentries : ∀ e ∈ entries, 0 ≤ e.1 ∧ cLo * e.2.2 ≤ D * e.2.1 ∧ D * e.2.1 ≤ cHi * e.2.2) :
    cLo * weightedSum entries (fun e => e.2.2) ≤ D * weightedSum entries (fun e => e.2.1) ∧
    D * weightedSum entries (fun e => e.2.1) ≤ cHi * weightedSum entries (fun e => e.2.2) := by
  induction entries with
  | nil => simp [weightedSum]
  | cons hd tl ih =>
    simp only [weightedSum]
    have hhd := hentries hd (List.mem_cons_self ..)
    have htl := ih (fun e he => hentries e (List.mem_cons_of_mem hd he))
    have hlo := Int.mul_le_mul_of_nonneg_left hhd.2.1 hhd.1
    have hhi := Int.mul_le_mul_of_nonneg_left hhd.2.2 hhd.1
    have h1 : cLo * (hd.1 * hd.2.2 + weightedSum tl (fun e => e.2.2))
                = hd.1 * (cLo * hd.2.2) + cLo * weightedSum tl (fun e => e.2.2) := by grind
    have h2 : D * (hd.1 * hd.2.1 + weightedSum tl (fun e => e.2.1))
                = hd.1 * (D * hd.2.1) + D * weightedSum tl (fun e => e.2.1) := by grind
    have h3 : cHi * (hd.1 * hd.2.2 + weightedSum tl (fun e => e.2.2))
                = hd.1 * (cHi * hd.2.2) + cHi * weightedSum tl (fun e => e.2.2) := by grind
    exact ⟨by omega, by omega⟩
