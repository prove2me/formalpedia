-- Prove2me | solution 1 for ImprovedSteinerForest.Main.large_block_coefficients_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:37:42.695266+00:00
-- url     : https://prove2.me/submissions/c6c9527c-3d64-4ada-8e50-32d2ef64c2f7

import Definitions.hex_79.hex_bf.Def_ImprovedSteinerForest_Main_Certificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

open ImprovedSteinerForest.Main.Certificate
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem g_nonneg : 0 ≤ g := by norm_num [g]

private theorem maxIcc_upper (hi : ℕ) (f : ℕ → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (h : ∀ r ∈ Finset.Icc 1 hi, f r ≤ a) :
    maxIcc 1 hi f ≤ a := by
  unfold maxIcc
  split_ifs with hn
  · exact Finset.sup'_le hn f h
  · exact ha

private theorem score_upper (n r v : ℕ) (x : ℝ) (hr : r ≤ v) :
    min (n : ℝ) (2 * r) - g * pos x ≤ 2 * v := by
  have hrv : (r : ℝ) ≤ v := by exact_mod_cast hr
  have hp : 0 ≤ pos x := le_max_right _ _
  have hm := min_le_right (n : ℝ) (2 * (r : ℝ))
  nlinarith [mul_nonneg g_nonneg hp]

private theorem ellF_upper (v n k : ℕ) : ellF v n k ≤ 2 * v := by
  apply maxIcc_upper _ _ _ (by positivity)
  intro r hr
  apply score_upper
  exact le_trans (Finset.mem_Icc.mp hr).2 (min_le_left _ _)

private theorem ellS_upper (v d0 n k : ℕ) : ellS v d0 n k ≤ 2 * v := by
  apply maxIcc_upper _ _ _ (by positivity)
  intro r hr
  apply score_upper
  exact le_trans (Finset.mem_Icc.mp hr).2 (min_le_left _ _)

private theorem ellF_tail (v n : ℕ) (hv : 1 ≤ v) (hn : 2 * v + 2 ≤ n) :
    ellF v n 0 = 2 * v := by
  apply le_antisymm (ellF_upper v n 0)
  have hvn : v ≤ n - 1 := by omega
  have hmem : v ∈ Finset.Icc 1 (min v (n - 1)) := by simp [min_eq_left hvn, hv]
  have hne : (Finset.Icc 1 (min v (n - 1))).Nonempty := ⟨v, hmem⟩
  have hnR : 2 * (v : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have h2vn : 2 * (v : ℝ) ≤ n := by linarith
  have hp : 2 * (v : ℝ) + 2 - n - 0 ≤ 0 := by linarith
  have heq : min (n : ℝ) (2 * v) - g * pos (2 * v + 2 - n - 0) = 2 * v := by
    rw [min_eq_right h2vn, pos, max_eq_right hp]
    ring
  rw [ellF, maxIcc, dif_pos hne]
  rw [← heq]
  simpa only [Nat.cast_zero] using
    (Finset.le_sup'
      (fun r : ℕ => min (n : ℝ) (2 * (r : ℝ)) - g * pos (2 * (r : ℝ) + 2 - n - 0)) hmem)

theorem zeta_tail (D : Rule) (u v n j : ℕ) (hv : 1 ≤ v)
    (hn : 2 * v + 2 ≤ n) (hj : v < n - j) :
    zeta D u v n j = -(2 * (v : ℝ)) / n := by
  have hnR : 2 * (v : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (show (0 : ℕ) < n by omega)
  have hratio : (2 * (v : ℝ)) / n ≤ 1 := (div_le_one hnpos).2 (by linarith)
  have hp : pos (2 * (v : ℝ) + 2 - n) = 0 := by
    rw [pos, max_eq_right (by linarith : 2 * (v : ℝ) + 2 - n ≤ 0)]
  have hjnot : ¬n - j ≤ v := not_le.mpr hj
  have hm : zetaM u v n j = -(2 * (v : ℝ)) / n := by
    by_cases hju : j ≤ u
    · simp [zetaM, hju, hjnot, hp, min_eq_right hratio] <;> ring
    · simp [zetaM, hju, ellF_tail v n hv hn]
  cases D with
  | M => exact hm
  | H =>
      by_cases hju : j ≤ u
      · simpa [zeta, hju] using hm
      · simp [zeta, hju, hjnot, min_eq_right hratio] <;> ring
  | S d0 =>
      simp only [zeta, hjnot, and_false, false_and, if_false]
      rw [ellF_tail v n hv hn, max_eq_left (ellS_upper v d0 n 0)]
      ring


private theorem menu_v_bounds : ∀ i ∈ menuRows, 1 ≤ i.v ∧ i.v ≤ 39 := by
  norm_num [menuRows]

private theorem omegaLo_tail (n : ℕ) (hn : 82 ≤ n) : omegaLo n = 0 := by
  have hnR : (82 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (4 : ℝ) - n ≤ 0 := by linarith
  have h8 : (8 : ℝ) - n ≤ 0 := by linarith
  simp [omegaLo, pos, max_eq_right h4, max_eq_right h8]

private theorem sum_row_tail (rows : List MenuRow) (n : ℝ) :
    (rows.map (fun i => i.w / (i.u : ℝ) * (-(2 * (i.v : ℝ)) / n))).sum =
      -(rows.map (fun i => i.w / (i.u : ℝ) * (2 * (i.v : ℝ)))).sum / n := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring

private noncomputable def tailA : ℝ :=
  ws - 2 * ε * wb + (-aHi - η + 2 * b) * wr

private noncomputable def tailB : ℝ :=
  2 * b * wr + 2 * wp +
    (menuRows.map (fun i => i.w / (i.u : ℝ) * (2 * (i.v : ℝ)))).sum

private theorem cG_tail_formula (n j : ℕ) (hn : 82 ≤ n) (hj : 2 * j ≤ n) :
    cG n j = tailA - tailB / n := by
  have hsum :
      (menuRows.map (fun i => i.w / (i.u : ℝ) * zeta i.rule i.u i.v n j)).sum =
        -(menuRows.map (fun i => i.w / (i.u : ℝ) * (2 * (i.v : ℝ)))).sum / n := by
    calc
      _ = (menuRows.map (fun i => i.w / (i.u : ℝ) * (-(2 * (i.v : ℝ)) / n))).sum := by
        congr 1
        apply List.map_congr_left
        intro i hi
        rcases menu_v_bounds i hi with ⟨hv1, hv39⟩
        rw [zeta_tail i.rule i.u i.v n j hv1 (by omega) (by omega)]
      _ = _ := sum_row_tail menuRows (n : ℝ)
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  unfold cG
  simp only [h2, h3, if_false, omegaLo_tail n hn, zero_div, zero_add]
  rw [hsum]
  unfold tailA tailB
  ring

private theorem tailB_nonneg : 0 ≤ tailB := by
  norm_num [tailB, b, wr, wp, menuRows, MenuRow.w]

private theorem tail_at_82_nonneg : 0 ≤ tailA - tailB / 82 := by
  norm_num [tailA, tailB, ws, ε, wb, aHi, η, b, wr, wp, menuRows, MenuRow.w]

private theorem good_tail_nonneg (n j : ℕ) (hn : 82 ≤ n) (hj : 2 * j ≤ n) : 0 ≤ cG n j := by
  rw [cG_tail_formula n j hn hj]
  have hnR : (82 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiv : tailB / (n : ℝ) ≤ tailB / 82 :=
    div_le_div_of_nonneg_left tailB_nonneg (by norm_num) hnR
  linarith [tail_at_82_nonneg]



open ImprovedSteinerForest.Main.Certificate
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem bad_tail_formula (n : ℕ) (hn : 162 ≤ n) :
    cB n = (187547422482920207808292153303741381990006908541 / 6370332367807071801115053075000000000000000000000) -
      (100109973550790802514688174322334768640294544573109 / 63703323678070718011150530750000000000000000000000) / (n : ℝ) := by
  have hn162 : ¬ n < 162 := by omega
  have hn2 : ¬ n = 2 := by omega
  have hn3 : ¬ n = 3 := by omega
  have hn4 : 4 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  norm_num [cB, beta, lamD, beta1Inf, hn162, hn2, hn3, hn4,
    ws, ε, wb, aHi, η, b, wr, g, wp, menuRows, MenuRow.w]
  field_simp [ne_of_gt hnpos]
  <;> ring

private theorem bad_tail_nonneg (n : ℕ) (hn : 162 ≤ n) : 0 ≤ cB n := by
  have hncast : (162 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hnum :
      0 ≤ (187547422482920207808292153303741381990006908541 / 6370332367807071801115053075000000000000000000000) * (n : ℝ) -
        (100109973550790802514688174322334768640294544573109 / 63703323678070718011150530750000000000000000000000) := by nlinarith [hncast]
  calc
    0 ≤ ((187547422482920207808292153303741381990006908541 / 6370332367807071801115053075000000000000000000000) * (n : ℝ) - (100109973550790802514688174322334768640294544573109 / 63703323678070718011150530750000000000000000000000)) / (n : ℝ) :=
      div_nonneg hnum hnpos.le
    _ = cB n := by
      rw [bad_tail_formula n hn]
      field_simp [ne_of_gt hnpos]
      <;> ring


theorem solution :
    (∀ n j : ℕ, 82 ≤ n → 1 ≤ j → 2 * j ≤ n → 0 ≤ cG n j) ∧
    (∀ n : ℕ, 162 ≤ n → 0 ≤ cB n) := by
  constructor
  · intro n j hn _hjpos hj
    exact good_tail_nonneg n j hn hj
  · intro n hn
    exact bad_tail_nonneg n hn

#print axioms solution
