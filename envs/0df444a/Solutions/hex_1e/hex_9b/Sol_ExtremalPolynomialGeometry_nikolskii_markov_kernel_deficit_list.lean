-- Prove2me | solution 1 for ExtremalPolynomialGeometry.nikolskii_markov_kernel_deficit_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:35:44.43352+00:00
-- url     : https://prove2.me/submissions/454b3b88-875a-4567-8e65-b0a453dc2e52

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution
    (modes : List (Int × Int × Int))
    (hmodes : ∀ t ∈ modes, 0 ≤ t.1 ∧ -t.2.1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1) :
    modes.foldr (fun t acc => t.1 * t.2.1 ^ 2 + acc) 0
      - modes.foldr (fun t acc => t.1 * t.2.2 ^ 2 + acc) 0
      = modes.foldr (fun t acc => t.1 * ((t.2.1 - t.2.2) * (t.2.1 + t.2.2)) + acc) 0 ∧
    0 ≤ modes.foldr (fun t acc => t.1 * t.2.1 ^ 2 + acc) 0
          - modes.foldr (fun t acc => t.1 * t.2.2 ^ 2 + acc) 0 := by
  induction modes with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    have hhd := hmodes hd (List.mem_cons_self ..)
    have htl := ih (fun t ht => hmodes t (List.mem_cons_of_mem hd ht))
    have hterm_id : hd.1 * hd.2.1 ^ 2 - hd.1 * hd.2.2 ^ 2
                      = hd.1 * ((hd.2.1 - hd.2.2) * (hd.2.1 + hd.2.2)) := by grind
    have hterm_nn : 0 ≤ hd.1 * ((hd.2.1 - hd.2.2) * (hd.2.1 + hd.2.2)) :=
      Int.mul_nonneg hhd.1 (Int.mul_nonneg (by omega) (by omega))
    omega
