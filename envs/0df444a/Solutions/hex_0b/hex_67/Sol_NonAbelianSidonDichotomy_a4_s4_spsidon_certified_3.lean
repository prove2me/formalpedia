-- Prove2me | solution 3 for NonAbelianSidonDichotomy.a4_s4_spsidon_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.491934+00:00
-- url     : https://prove2.me/submissions/8fdd0f6e-9d23-4440-b39a-b7a18904b6e0

import Mathlib
import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy
theorem solution :
    (∀ i : Fin 3, isPerm4 (a4Wit i) = true ∧ isEvenPerm4 (a4Wit i) = true) ∧
    (∀ i j k l : Fin 3, p4Eq (p4Comp (a4Wit i) (a4Wit j)) (p4Comp (a4Wit k) (a4Wit l)) = true →
      i = k ∧ j = l) ∧
    (∀ i : Fin 4, isPerm4 (s4Wit i) = true) ∧
    (∀ i j k l : Fin 4, p4Eq (p4Comp (s4Wit i) (s4Wit j)) (p4Comp (s4Wit k) (s4Wit l)) = true →
      i = k ∧ j = l) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
