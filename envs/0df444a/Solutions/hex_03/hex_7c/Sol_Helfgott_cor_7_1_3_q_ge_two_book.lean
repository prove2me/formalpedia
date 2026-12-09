-- Prove2me | solution 1 for Helfgott.cor_7_1_3_q_ge_two_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T07:09:39.260976+00:00
-- url     : https://prove2.me/submissions/9287bdb4-51be-4a49-96f6-968dae6fe312
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError
import Theorems.hex_d8.hex_56.Thm_Helfgott_cor_9_3_3_char_new_book
import Theorems.hex_c9.hex_24.Thm_Helfgott_err933New_le_book
import Theorems.hex_12.hex_62.Thm_Helfgott_cor_7_1_3_char_T0_book

open MeasureTheory FourierTransform
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem cor_7_1_3_q_ge_two_glue {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hq : (q : ℝ) ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {δ : ℝ}
    (hδ : |δ| ≤ 4 * 300000 / q) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ))
        ((δ / y : ℝ) : AddCircle (1 : ℝ))‖ ≤
      (1e-17 + 4.7e6 / Real.sqrt q / Real.sqrt y) * y := by
  have hT0 := cor_7_1_3_char_T0_book hy hq2 hq hδ
  have hb := cor_9_3_3_char_new_book (by linarith : (4 : ℝ) ≤ y) δ hq2 χ hχ hT0
  have hn := err933New_le_book hy hq2 hq hδ
  refine hb.trans ?_
  exact mul_le_mul_of_nonneg_right hn (by linarith)

end Helfgott

open Helfgott in
/-- [H, Cor 7.1.3], `q ≥ 2`: `|S_χ(δ/y)| ≤ (10⁻¹⁷ + 4.7·10⁶/(√q√y)) y`. -/
theorem solution {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hq : (q : ℝ) ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {δ : ℝ}
    (hδ : |δ| ≤ 4 * 300000 / q) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ))
        ((δ / y : ℝ) : AddCircle (1 : ℝ))‖ ≤
      (1e-17 + 4.7e6 / Real.sqrt q / Real.sqrt y) * y :=
  cor_7_1_3_q_ge_two_glue hy hq2 hq χ hχ hδ
