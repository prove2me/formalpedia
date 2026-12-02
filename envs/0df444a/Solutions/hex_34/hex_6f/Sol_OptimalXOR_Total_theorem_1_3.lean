-- Prove2me | solution 1 for OptimalXOR.Total.theorem_1_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:19:24.669602+00:00
-- url     : https://prove2.me/submissions/0fced3c3-157f-4013-9db5-3d401688f78a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7e.hex_b3.Def_CaiZhuInfo_Matrix_Protocol
import Definitions.hex_f5.hex_00.Def_OptimalXOR_Total_Problems
import Definitions.hex_d8.hex_88.Def_OptimalXOR_Total_InformationComplexity
import Theorems.hex_2f.hex_06.Thm_OptimalXOR_Total_proposition_2_8
import Theorems.hex_55.hex_14.Thm_OptimalXOR_Total_theorem_3_9
import Theorems.hex_2a.hex_07.Thm_OptimalXOR_Total_lemma_3_11

section
open CaiZhuInfo.Matrix
open scoped ENNReal

namespace OptimalXOR.Dev.T13

lemma H2_third_lt : SelectiveDPT.H2 (1/3) < 1 := by
  unfold SelectiveDPT.H2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_one h2]
  exact (Real.binEntropy_lt_log_two.2 (by norm_num))

lemma key (A B : ℝ≥0∞) (n : ℕ) (hn : 1 ≤ n) (κ : ℝ) (hκ : 0 < κ)
    (h1 : A ≤ 480 / (n : ℝ≥0∞) * B + 64) (h2 : ENNReal.ofReal (n * κ) ≤ B) :
    ENNReal.ofReal (1 / (480 + 64 / κ)) * n * A ≤ B := by
  by_cases hB : B = ⊤
  · simp [hB]
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hA : A ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ h1
    refine ENNReal.add_ne_top.2 ⟨?_, by simp⟩
    exact ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp; omega)) hB
  lift A to NNReal using hA
  lift B to NNReal using hB
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by simp; omega
  have hR : (480 / (n : ℝ≥0∞) * (B : ℝ≥0∞) + 64) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) hn0) (by simp), by simp⟩
  have h1' : (A:ℝ) ≤ 480 / n * B + 64 := by
    have := ENNReal.toReal_mono hR h1
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) hn0) (by simp)) (by simp),
      ENNReal.toReal_mul, ENNReal.toReal_div] at this
    simpa using this
  have h2' : (n:ℝ) * κ ≤ B := by
    have := ENNReal.toReal_mono (by simp) h2
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hd : (0:ℝ) < 480 + 64 / κ := by positivity
  have : (1 / (480 + 64 / κ)) * n * (A:ℝ) ≤ B := by
    have h3 : (64:ℝ) * n ≤ 64 / κ * B := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_iff₀ hd]
    have : (n:ℝ) * A ≤ 480 * B + 64 * n := by
      have := mul_le_mul_of_nonneg_left h1' hnpos.le
      calc (n:ℝ) * A ≤ n * (480 / n * B + 64) := this
        _ = 480 * B + 64 * n := by field_simp
    nlinarith
  have h4 : ENNReal.ofReal (1 / (480 + 64 / κ)) * n * (A : ℝ≥0∞) = ENNReal.ofReal ((1 / (480 + 64 / κ)) * n * A) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    simp
  rw [h4]
  calc _ ≤ ENNReal.ofReal (B:ℝ) := ENNReal.ofReal_le_ofReal this
    _ = B := ENNReal.ofReal_coe_nnreal

end OptimalXOR.Dev.T13

namespace OptimalXOR

theorem chk_theorem_1_3 :
    ∃ c : ℝ, 0 < c ∧
      ∀ (X Y : Type) [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (F : X → Y → ℤˣ),
        ¬ Total.XORReducible F → ∀ n : ℕ, 1 ≤ n →
          ENNReal.ofReal c * n * Total.IC (Total.total F) (1 / (3 * n)) ≤
              Total.IC (Total.xorPow (Total.total F) n) (1 / 3) ∧
            Total.IC (Total.xorPow (Total.total F) n) (1 / 3) ≤ n * Total.IC (Total.total F) (1 / (3 * n)) := by
  have hH := Dev.T13.H2_third_lt
  set κ : ℝ := (1 - SelectiveDPT.H2 (1/3)) / 48 with hκdef
  have hκ : 0 < κ := by rw [hκdef]; linarith
  refine ⟨1 / (480 + 64 / κ), by positivity, ?_⟩
  intro X Y _ _ _ _ F hF n hn
  have hne : (Total.dom (Total.total F)).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨y⟩ := ‹Nonempty Y›
    exact ⟨(x, y), by simp [Total.dom, Total.total]⟩
  have h39 := Total.theorem_3_9 (Total.total F) hne n hn
  have h311 := Total.lemma_3_11 F hF n hn
  have h28 := Total.proposition_2_8 (Total.total F) hne n hn
  refine ⟨Dev.T13.key _ _ n hn κ hκ h39 ?_, h28.1.trans h28.2⟩
  convert h311 using 2
  rw [hκdef]; ring

end OptimalXOR
end

theorem solution : type_of% @OptimalXOR.chk_theorem_1_3 := @OptimalXOR.chk_theorem_1_3
