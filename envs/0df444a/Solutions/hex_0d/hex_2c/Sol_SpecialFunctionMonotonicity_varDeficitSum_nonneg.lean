-- Prove2me | solution 1 for SpecialFunctionMonotonicity.varDeficitSum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:02:50.848758+00:00
-- url     : https://prove2.me/submissions/cdf97a3f-5338-4ec1-b87e-c33da11d6977

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Theorems.hex_d5.hex_0c.Thm_SpecialFunctionMonotonicity_sq_nonneg

open SpecialFunctionMonotonicity

theorem solution (D uBar : Int) (hD : 0 < D) (huBar : 0 ≤ uBar)
    (pts : List (Int × Int)) (hpts : ∀ x ∈ pts, 0 ≤ x.1 ∧ 0 ≤ x.2) :
    0 ≤ (varDeficitSum D uBar pts).1 ∧ 0 < (varDeficitSum D uBar pts).2 := by
  induction pts with
  | nil => simp [varDeficitSum]
  | cons hd tl ih =>
    simp only [varDeficitSum, addFrac]
    have hhd := hpts hd (List.mem_cons_self ..)
    have htl := ih (fun x hx => hpts x (List.mem_cons_of_mem hd hx))
    have hden1 : 0 < (D + uBar) ^ 2 * (D + hd.2) := by
      have h1 : 0 < (D + uBar) * (D + uBar) := Int.mul_pos (by omega) (by omega)
      have h2 : (D + uBar) ^ 2 = (D + uBar) * (D + uBar) := by grind
      rw [h2]; exact Int.mul_pos h1 (by omega)
    have hnum1 : 0 ≤ hd.1 * D * (hd.2 - uBar) ^ 2 :=
      Int.mul_nonneg (Int.mul_nonneg hhd.1 (by omega)) (sq_nonneg _)
    exact ⟨Int.add_nonneg (Int.mul_nonneg hnum1 (by omega)) (Int.mul_nonneg htl.1 (by omega)),
           Int.mul_pos hden1 htl.2⟩
