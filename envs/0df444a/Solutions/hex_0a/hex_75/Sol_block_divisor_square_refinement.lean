-- Prove2me | solution 1 for block_divisor_square_refinement
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T13:02:07.474228+00:00
-- url     : https://prove2.me/submissions/e511def1-b707-41bb-ad0d-a03b28733b3a

import Mathlib

theorem solution (blocks : List (List ℕ × Fin 3)) :
    let coarse := (blocks.map fun b => b.1.prod ^ (b.2 : ℕ)).prod
    let fine := blocks.flatMap fun b => b.1.map fun v => (v,b.2)
    (fine.map fun u => u.1 ^ (u.2 : ℕ)).prod = coarse ∧
    coarse ∣ ((blocks.map fun b => b.1.prod).prod)^2 := by
  dsimp only
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    rcases b with ⟨vs,k⟩
    have hmap : (vs.map fun v => v ^ (k : ℕ)).prod = vs.prod^(k:ℕ) := by
      induction vs with
      | nil => simp
      | cons a xs h => simp [h,mul_pow]
    have hd : vs.prod^(k:ℕ) ∣ vs.prod^2 :=
      pow_dvd_pow _ (by have := k.isLt; omega)
    constructor
    · simpa [List.map_append,List.prod_append,List.map_map,Function.comp_def,hmap,ih.1]
    · simpa only [List.map_cons,List.prod_cons,mul_pow] using Nat.mul_dvd_mul hd ih.2
