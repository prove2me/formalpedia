-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.bucket_recover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:02:30.052284+00:00
-- url     : https://prove2.me/submissions/7cf47988-183b-43ef-a7df-0ee28f01b319

import Mathlib
set_option autoImplicit false
theorem solution (B : Finset ℤ) (p a b : ℤ) :
    (({a} : Finset ℤ) ×ˢ B).filter (fun x => (x.1 + x.2) % p = (a + b) % p) =
      ({a} : Finset ℤ) ×ˢ B.filter (fun b' => b' % p = b % p) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨rfl, hy⟩, h⟩
    exact ⟨rfl, hy, Int.ModEq.add_left_cancel' x h⟩
  · rintro ⟨rfl, hy, h⟩
    exact ⟨⟨rfl, hy⟩, Int.ModEq.add_left x h⟩
