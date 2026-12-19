-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_ejr_plus_two_three_four_projects_near_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:50:26.28331+00:00
-- url     : https://prove2.me/submissions/5a4b67cb-9aa3-4b61-9883-01be2b8debd3

import Theorems.hex_5f.hex_a0.Thm_MixedPB_theorem_3_equal_split_ejr_plus_k_rate_chain_condition

set_option autoImplicit false

namespace MixedPB.T3ChainOpt

theorem chain_of_poly (a u : ℝ) (ha : 0 < a) (j : ℕ)
    (h1 : a ^ (j + 1) ≤ (a - u) ^ j)
    (h2 : ((j : ℝ) + 2) * u * a ^ (j + 1) ≤ a ^ (j + 1) - (a - u) ^ (j + 1)) :
    ∃ m : ℕ, 1 ≤ m ∧ a ≤ (1 - u / a) ^ (m - 1) ∧ ((m : ℝ) + 1) * u ≤ 1 - (1 - u / a) ^ m := by
  have hfr : 1 - u / a = (a - u) / a := by field_simp
  refine ⟨j + 1, by omega, ?_, ?_⟩
  · rw [Nat.add_sub_cancel, hfr, div_pow, le_div_iff₀ (pow_pos ha j)]
    calc a * a ^ j = a ^ (j + 1) := by ring
      _ ≤ (a - u) ^ j := h1
  · rw [hfr, div_pow]
    have hpos : 0 < a ^ (j + 1) := pow_pos ha _
    have : 1 - (a - u) ^ (j + 1) / a ^ (j + 1) = (a ^ (j + 1) - (a - u) ^ (j + 1)) / a ^ (j + 1) := by
      field_simp
    rw [this, le_div_iff₀ hpos]
    push_cast
    linarith

theorem cond_k2 : ∀ u : ℝ, 0 < u → ((2 : ℕ) : ℝ) * u ≤ (1451 / 2000 : ℝ) →
    ∃ m : ℕ, 1 ≤ m ∧
      (1451 / 2000 : ℝ) - (((2 : ℕ) : ℝ) - 1) * u ≤ (1 - u / ((1451 / 2000 : ℝ) - (((2 : ℕ) : ℝ) - 1) * u)) ^ (m - 1) ∧
      ((m : ℝ) + 1) * u ≤ 1 - (1 - u / ((1451 / 2000 : ℝ) - (((2 : ℕ) : ℝ) - 1) * u)) ^ m := by
  intro u hu hku
  push_cast at hku ⊢
  have ha : (1451 / 2000 : ℝ) - (2 - 1) * u = (1451 / 2000 : ℝ) - 1 * u := by ring
  rw [ha]
  generalize hadef : (1451 / 2000 : ℝ) - 1 * u = a
  have ha0 : 0 < a := by rw [← hadef]; linarith
  have hu' : a = (1451 / 2000 : ℝ) - 1 * u := hadef.symm
  by_cases h0 : (451/2000 : ℝ) ≤ u
  · have ht : 0 ≤ u - (451/2000 : ℝ) := by linarith
    have hs : 0 ≤ (1451/4000 : ℝ) - u := by linarith
    refine chain_of_poly a u ha0 0 ?_ ?_
    · subst hu'
      linear_combination (2000/549 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 1) +
          (2549/549 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 0)
    · subst hu'
      push_cast
      linear_combination (1804/549 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 1) +
          (2902/549 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 0)
  push Not at h0
  by_cases h1 : (541/4000 : ℝ) ≤ u
  · have ht : 0 ≤ u - (541/4000 : ℝ) := by linarith
    have hs : 0 ≤ (451/2000 : ℝ) - u := by linarith [h0]
    refine chain_of_poly a u ha0 1 ?_ ?_
    · subst hu'
      linear_combination (1705679/130321 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 2) +
          (2228000/130321 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 1) +
          (392000/130321 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 0)
    · subst hu'
      push_cast
      linear_combination (561017/47045881 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 3) +
          (425079374/47045881 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 2) +
          (919240000/47045881 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 1) +
          (353584000/47045881 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 0)
  push Not at h1
  · have ht : 0 ≤ u - (0 : ℝ) := by linarith
    have hs : 0 ≤ (541/4000 : ℝ) - u := by linarith [h1]
    refine chain_of_poly a u ha0 2 ?_ ?_
    · subst hu'
      linear_combination (9246921192/158340421 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 3) +
          (16289314868/158340421 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 2) +
          (6972681374/158340421 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 1) +
          (88628119/158340421 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 0)
    · subst hu'
      push_cast
      linear_combination (3301268768/158340421 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 3) +
          (8057507472/158340421 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 2) +
          (4213953496/158340421 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 1) +
          (91076476/158340421 : ℝ) * mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 0)

theorem cond_k3 : ∀ u : ℝ, 0 < u → ((3 : ℕ) : ℝ) * u ≤ (329 / 400 : ℝ) →
    ∃ m : ℕ, 1 ≤ m ∧
      (329 / 400 : ℝ) - (((3 : ℕ) : ℝ) - 1) * u ≤ (1 - u / ((329 / 400 : ℝ) - (((3 : ℕ) : ℝ) - 1) * u)) ^ (m - 1) ∧
      ((m : ℝ) + 1) * u ≤ 1 - (1 - u / ((329 / 400 : ℝ) - (((3 : ℕ) : ℝ) - 1) * u)) ^ m := by
  intro u hu hku
  push_cast at hku ⊢
  have ha : (329 / 400 : ℝ) - (3 - 1) * u = (329 / 400 : ℝ) - 2 * u := by ring
  rw [ha]
  generalize hadef : (329 / 400 : ℝ) - 2 * u = a
  have ha0 : 0 < a := by rw [← hadef]; linarith
  have hu' : a = (329 / 400 : ℝ) - 2 * u := hadef.symm
  by_cases h0 : (129/800 : ℝ) ≤ u
  · have ht : 0 ≤ u - (129/800 : ℝ) := by linarith
    have hs : 0 ≤ (329/1200 : ℝ) - u := by linarith
    refine chain_of_poly a u ha0 0 ?_ ?_
    · subst hu'
      linear_combination (1200/271 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 1) +
          (1742/271 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 0)
    · subst hu'
      push_cast
      linear_combination (1548/271 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 1) +
          (2632/271 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 0)
  push Not at h0
  by_cases h1 : (43/400 : ℝ) ≤ u
  · have ht : 0 ≤ u - (43/400 : ℝ) := by linarith
    have hs : 0 ≤ (129/800 : ℝ) - u := by linarith [h0]
    refine chain_of_poly a u ha0 1 ?_ ?_
    · subst hu'
      linear_combination (83804/1849 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 2) +
          (148000/1849 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 1) +
          (56800/1849 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 0)
    · subst hu'
      push_cast
      linear_combination (424/1849 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 3) +
          (159036/1849 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 2) +
          (351200/1849 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 1) +
          (170400/1849 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 0)
  push Not at h1
  by_cases h2 : (317/4000 : ℝ) ≤ u
  · have ht : 0 ≤ u - (317/4000 : ℝ) := by linarith
    have hs : 0 ≤ (43/400 : ℝ) - u := by linarith [h1]
    refine chain_of_poly a u ha0 2 ?_ ?_
    · subst hu'
      linear_combination (3147367584/1442897 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 3) +
          (7881574560/1442897 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 2) +
          (6373756800/1442897 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 1) +
          (1651093000/1442897 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 0)
    · subst hu'
      push_cast
      linear_combination (1679572512/163047361 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 4) +
          (726891542560/163047361 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 3) +
          (2218689945600/163047361 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 2) +
          (2203768420000/163047361 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 1) +
          (715507960000/163047361 : ℝ) * mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 0)
  push Not at h2
  by_cases h3 : (57/1000 : ℝ) ≤ u
  · have ht : 0 ≤ u - (57/1000 : ℝ) := by linarith
    have hs : 0 ≤ (317/4000 : ℝ) - u := by linarith [h2]
    refine chain_of_poly a u ha0 3 ?_ ?_
    · subst hu'
      linear_combination (6285952282864/62742241 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 4) +
          (19590826936704/62742241 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 3) +
          (21759285799104/62742241 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 2) +
          (9877695496224/62742241 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 1) +
          (1422280475104/62742241 : ℝ) * mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 0)
    · subst hu'
      push_cast
      linear_combination (3304863264960/5584059449 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 5) +
          (567537399222000/5584059449 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 4) +
          (2196198631174400/5584059449 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 3) +
          (3147782657075200/5584059449 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 2) +
          (1971587141813600/5584059449 : ℝ) * mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 1) +
          (455323855199840/5584059449 : ℝ) * mul_nonneg (pow_nonneg ht 5) (pow_nonneg hs 0)
  push Not at h3
  · have ht : 0 ≤ u - (0 : ℝ) := by linarith
    have hs : 0 ≤ (57/1000 : ℝ) - u := by linarith [h3]
    refine chain_of_poly a u ha0 4 ?_ ?_
    · subst hu'
      linear_combination (2599512811721875/19254145824 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 5) +
          (9166234503321875/19254145824 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 4) +
          (6076939217024375/9627072912 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 3) +
          (3626830896780875/9627072912 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 2) +
          (1718196678541775/19254145824 : ℝ) * mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 1) +
          (52307760095143/19254145824 : ℝ) * mul_nonneg (pow_nonneg ht 5) (pow_nonneg hs 0)
    · subst hu'
      push_cast
      linear_combination (475967134540625/9627072912 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 5) +
          (2049986108340625/9627072912 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 4) +
          (1590016790648125/4813536456 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 3) +
          (1084983901437625/4813536456 : ℝ) * mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 2) +
          (588900534780325/9627072912 : ℝ) * mul_nonneg (pow_nonneg ht 5) (pow_nonneg hs 1) +
          (26795737400429/9627072912 : ℝ) * mul_nonneg (pow_nonneg ht 6) (pow_nonneg hs 0)

theorem cond_k4 : ∀ u : ℝ, 0 < u → ((4 : ℕ) : ℝ) * u ≤ (869 / 1000 : ℝ) →
    ∃ m : ℕ, 1 ≤ m ∧
      (869 / 1000 : ℝ) - (((4 : ℕ) : ℝ) - 1) * u ≤ (1 - u / ((869 / 1000 : ℝ) - (((4 : ℕ) : ℝ) - 1) * u)) ^ (m - 1) ∧
      ((m : ℝ) + 1) * u ≤ 1 - (1 - u / ((869 / 1000 : ℝ) - (((4 : ℕ) : ℝ) - 1) * u)) ^ m := by
  intro u hu hku
  push_cast at hku ⊢
  have ha : (869 / 1000 : ℝ) - (4 - 1) * u = (869 / 1000 : ℝ) - 3 * u := by ring
  rw [ha]
  generalize hadef : (869 / 1000 : ℝ) - 3 * u = a
  have ha0 : 0 < a := by rw [← hadef]; linarith
  have hu' : a = (869 / 1000 : ℝ) - 3 * u := hadef.symm
  by_cases h0 : (123/1000 : ℝ) ≤ u
  · have ht : 0 ≤ u - (123/1000 : ℝ) := by linarith
    have hs : 0 ≤ (869/4000 : ℝ) - u := by linarith
    refine chain_of_poly a u ha0 0 ?_ ?_
    · subst hu'
      linear_combination (2000/377 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 1) +
          (3131/377 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 0)
    · subst hu'
      push_cast
      linear_combination (2952/377 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 1) +
          (5214/377 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 0)
  push Not at h0
  by_cases h1 : (123/2000 : ℝ) ≤ u
  · have ht : 0 ≤ u - (123/2000 : ℝ) := by linarith
    have hs : 0 ≤ (123/1000 : ℝ) - u := by linarith [h0]
    refine chain_of_poly a u ha0 2 ?_ ?_
    · subst hu'
      linear_combination (539305591/1860867 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 3) +
          (413495000/620289 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 2) +
          (29184000/68921 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 1) +
          (137032000/1860867 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 0)
    · subst hu'
      push_cast
      linear_combination (1996364/1860867 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 4) +
          (1569350728/1860867 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 3) +
          (570904000/206763 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 2) +
          (4659872000/1860867 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 1) +
          (1290064000/1860867 : ℝ) * mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 0)
  push Not at h1
  by_cases h2 : (81/2000 : ℝ) ≤ u
  · have ht : 0 ≤ u - (81/2000 : ℝ) := by linarith
    have hs : 0 ≤ (123/2000 : ℝ) - u := by linarith [h1]
    refine chain_of_poly a u ha0 4 ?_ ?_
    · subst hu'
      linear_combination (527140287447625/130691232 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 5) +
          (1983079441395875/130691232 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 4) +
          (1403805816450125/65345616 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 3) +
          (893416343655875/65345616 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 2) +
          (447155938484525/130691232 : ℝ) * mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 1) +
          (12027488094151/130691232 : ℝ) * mul_nonneg (pow_nonneg ht 5) (pow_nonneg hs 0)
    · subst hu'
      push_cast
      linear_combination (8805418317875/33882912 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 6) +
          (6492111048687875/457419312 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 5) +
          (61410083020101875/914838624 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 4) +
          (29648221701561625/228709656 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 3) +
          (114070065527070775/914838624 : ℝ) * mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 2) +
          (27232317701157403/457419312 : ℝ) * mul_nonneg (pow_nonneg ht 5) (pow_nonneg hs 1) +
          (10325183298895573/914838624 : ℝ) * mul_nonneg (pow_nonneg ht 6) (pow_nonneg hs 0)
  push Not at h2
  by_cases h3 : (63/2000 : ℝ) ≤ u
  · have ht : 0 ≤ u - (63/2000 : ℝ) := by linarith
    have hs : 0 ≤ (81/2000 : ℝ) - u := by linarith [h2]
    refine chain_of_poly a u ha0 5 ?_ ?_
    · subst hu'
      linear_combination (678205232012073799/34012224 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 6) +
          (574630174115222245/5668704 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 5) +
          (2384741163363894875/11337408 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 4) +
          (1924602225037030625/8503056 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 3) +
          (1491570346170201875/11337408 : ℝ) * mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 2) +
          (216902650533971125/5668704 : ℝ) * mul_nonneg (pow_nonneg ht 5) (pow_nonneg hs 1) +
          (140466062634007375/34012224 : ℝ) * mul_nonneg (pow_nonneg ht 6) (pow_nonneg hs 0)
    · subst hu'
      push_cast
      linear_combination (64845693352738151/68024448 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 7) +
          (723354663396787789/22674816 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 6) +
          (3823475685765945745/22674816 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 5) +
          (26961217344178043875/68024448 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 4) +
          (11430449934403474375/22674816 : ℝ) * mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 3) +
          (8206875216315910375/22674816 : ℝ) * mul_nonneg (pow_nonneg ht 5) (pow_nonneg hs 2) +
          (9426433147223980625/68024448 : ℝ) * mul_nonneg (pow_nonneg ht 6) (pow_nonneg hs 1) +
          (166794263404453625/7558272 : ℝ) * mul_nonneg (pow_nonneg ht 7) (pow_nonneg hs 0)
  push Not at h3
  · have ht : 0 ≤ u - (0 : ℝ) := by linarith
    have hs : 0 ≤ (63/2000 : ℝ) - u := by linarith [h3]
    refine chain_of_poly a u ha0 6 ?_ ?_
    · subst hu'
      linear_combination (7221042881090715495808/3938980639167 : ℝ) * mul_nonneg (pow_nonneg ht 0) (pow_nonneg hs 7) +
          (5579452747294853166784/562711519881 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 6) +
          (4199154017052468545632/187570506627 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 5) +
          (310788917120408574320/11483908569 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 4) +
          (10442560362686691835640/562711519881 : ℝ) * mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 3) +
          (1300284978403431785644/187570506627 : ℝ) * mul_nonneg (pow_nonneg ht 5) (pow_nonneg hs 2) +
          (657013837811067590662/562711519881 : ℝ) * mul_nonneg (pow_nonneg ht 6) (pow_nonneg hs 1) +
          (137552907391348138651/3938980639167 : ℝ) * mul_nonneg (pow_nonneg ht 7) (pow_nonneg hs 0)
    · subst hu'
      push_cast
      linear_combination (881959435858407999488/1312993546389 : ℝ) * mul_nonneg (pow_nonneg ht 1) (pow_nonneg hs 7) +
          (786050153132723815424/187570506627 : ℝ) * mul_nonneg (pow_nonneg ht 2) (pow_nonneg hs 6) +
          (668380095289186852352/62523502209 : ℝ) * mul_nonneg (pow_nonneg ht 3) (pow_nonneg hs 5) +
          (2700335482331608084480/187570506627 : ℝ) * mul_nonneg (pow_nonneg ht 4) (pow_nonneg hs 4) +
          (2046154063204809543040/187570506627 : ℝ) * mul_nonneg (pow_nonneg ht 5) (pow_nonneg hs 3) +
          (281644719775694648384/62523502209 : ℝ) * mul_nonneg (pow_nonneg ht 6) (pow_nonneg hs 2) +
          (161261403289654046432/187570506627 : ℝ) * mul_nonneg (pow_nonneg ht 7) (pow_nonneg hs 1) +
          (50634110987753731736/1312993546389 : ℝ) * mul_nonneg (pow_nonneg ht 8) (pow_nonneg hs 0)

end MixedPB.T3ChainOpt

open MixedPB MixedPB.T3ChainOpt in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJRPlusK I (αE * (1451 / 2000)) 2 Pstar ∧
    EJRPlusK I (αE * (329 / 400)) 3 Pstar ∧
    EJRPlusK I (αE * (869 / 1000)) 4 Pstar :=
  ⟨theorem_3_equal_split_ejr_plus_k_rate_chain_condition I v B_G hBG pre Pstar α αE π b
      hgreedy hequal hprofile hmin hmes 2 (by norm_num) (1451 / 2000) (by norm_num) cond_k2,
    theorem_3_equal_split_ejr_plus_k_rate_chain_condition I v B_G hBG pre Pstar α αE π b
      hgreedy hequal hprofile hmin hmes 3 (by norm_num) (329 / 400) (by norm_num) cond_k3,
    theorem_3_equal_split_ejr_plus_k_rate_chain_condition I v B_G hBG pre Pstar α αE π b
      hgreedy hequal hprofile hmin hmes 4 (by norm_num) (869 / 1000) (by norm_num) cond_k4⟩
