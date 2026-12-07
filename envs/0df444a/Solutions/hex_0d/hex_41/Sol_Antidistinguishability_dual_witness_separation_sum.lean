-- Prove2me | solution 1 for Antidistinguishability.dual_witness_separation_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:50:27.209092+00:00
-- url     : https://prove2.me/submissions/36ec6118-d618-4b74-a52d-8b13f6751861

theorem solution (terms : List Int)
    (hnonneg : ∀ x ∈ terms, 0 ≤ x) :
    0 ≤ terms.foldl Int.add 0 := by
  have aux : ∀ (acc : Int) (xs : List Int), 0 ≤ acc → (∀ x ∈ xs, 0 ≤ x) →
      0 ≤ xs.foldl Int.add acc := by
    intro acc xs hacc hxs
    induction xs generalizing acc with
    | nil => exact hacc
    | cons hd tl ih =>
      apply ih
      · have hhd : 0 ≤ hd := hxs hd (List.Mem.head tl)
        change 0 ≤ acc + hd
        omega
      · intro y hy
        exact hxs y (List.Mem.tail hd hy)
  exact aux 0 terms (by decide) hnonneg
