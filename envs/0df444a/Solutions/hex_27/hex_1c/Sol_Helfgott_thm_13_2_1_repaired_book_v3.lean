-- Prove2me | solution 1 for Helfgott.thm_13_2_1_repaired_book_v3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T16:05:32.64193+00:00
-- url     : https://prove2.me/submissions/3e509a32-2874-45ff-b66d-d5df0f588459
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_5a.hex_f2.Def_Helfgott_Thm1321Data
import Theorems.hex_27.hex_3a.Thm_Helfgott_prop_13_1_2_book
import Theorems.hex_f9.hex_ea.Thm_Helfgott_measurableSet_majorArcs_book
import Theorems.hex_52.hex_b4.Thm_Helfgott_majorArcs_div_book
import Theorems.hex_f1.hex_d2.Thm_Helfgott_majorArcs_subset_book
import Theorems.hex_24.hex_78.Thm_Helfgott_expSum_l2_book
import Theorems.hex_e6.hex_69.Thm_Helfgott_integrable_expSum_sq_book
import Theorems.hex_3f.hex_4c.Thm_Helfgott_integrable_expSum_sq_mul_etaStar_book
import Theorems.hex_01.hex_aa.Thm_Helfgott_cor_12_2_5_book_v2
open MeasureTheory Set Finset
open scoped BigOperators
open Helfgott

theorem solution (x : ℝ) (hx : 0 < x) {a : ℕ → ℂ} (ha : PrimeSupportedBook x a)
    {g : ℕ → ℝ} {r₀ r₁ : ℕ} (h01 : r₀ ≤ r₁) (hr₀ : 1e5 ≤ (r₀ : ℝ))
    (hx1 : (20000 * (r₁ : ℝ)) ^ 2 ≤ x / 784)
    (hρ : 2 * (r₁ : ℝ) ≤ (2 * √(x / 784)) ^ (0.6 : ℝ))
    (hg : ∀ n, r₀ ≤ n → n < r₁ → g (n + 1) ≤ g n) (hg0 : 0 ≤ g r₁)
    (hv₀ : ∀ α ∉ majorArcs 8 r₀ x, ‖coordinatedExpSum etaStar x α‖ ≤ g r₀)
    (hv : ∀ n, r₀ < n → n ≤ r₁ → ∀ α ∉ majorArcs 8 n (x / (κ : ℝ)),
      ‖coordinatedExpSum etaStar x α‖ ≤ g n) :
    (∫ α in (majorArcs 8 r₀ x)ᶜ,
      ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 * ‖coordinatedExpSum etaStar x α‖
        ∂AddCircle.haarAddCircle) ≤
      g r₀ * (Hl2yBook x (∑' n, ‖a n‖ ^ 2) r₁ r₀ -
          ∫ α in majorArcs 8 r₀ x,
            ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 ∂AddCircle.haarAddCircle) +
        ∑ n ∈ Finset.Ioc r₀ r₁, g n * (Hl2yBook x (∑' n, ‖a n‖ ^ 2) r₁ n -
          Hl2yBook x (∑' n, ‖a n‖ ^ 2) r₁ (n - 1)) := by
  set T : ℝ := ∑' n, ‖a n‖ ^ 2 with hT
  set M : ℕ → Set (AddCircle (1 : ℝ)) := MmixBook x r₀ with hMdef
  have hM : ∀ n, MeasurableSet (M n) := fun n => by
    simp only [hMdef, MmixBook]; split_ifs <;> exact measurableSet_majorArcs_book _ _ _
  have hMr₀ : M r₀ = majorArcs 8 r₀ x := by simp only [hMdef, MmixBook, le_refl, ite_true]
  have hMy : ∀ n, r₀ < n → M n = majorArcs 392 n x := fun n hn => by
    simp only [hMdef, MmixBook, show ¬ n ≤ r₀ by omega, ite_false]
    rw [majorArcs_div_book]
    norm_num [Helfgott.κ]
  have hmono : Monotone M := by
    have hκ : (κ : ℝ) = 49 := rfl
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    simp only [hMdef, MmixBook]
    split_ifs with h1 h2 h2
    · exact majorArcs_subset_book (by norm_num) le_rfl hmn' hx
    · rw [majorArcs_div_book]
      exact majorArcs_subset_book (by norm_num) (by rw [hκ]; norm_num) hmn' hx
    · omega
    · rw [majorArcs_div_book, majorArcs_div_book]
      exact majorArcs_subset_book (by rw [hκ]; norm_num) le_rfl hmn' hx
  have hu_int : Integrable (fun α : AddCircle (1 : ℝ) =>
      ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2) AddCircle.haarAddCircle :=
    integrable_expSum_sq_book ha.2
  have huv_int : Integrable (fun α : AddCircle (1 : ℝ) =>
      ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 * ‖coordinatedExpSum etaStar x α‖)
      AddCircle.haarAddCircle := integrable_expSum_sq_mul_etaStar_book hx ha.2
  have hv' : ∀ n, r₀ ≤ n → n ≤ r₁ → ∀ α ∉ M n, ‖coordinatedExpSum etaStar x α‖ ≤ g n := by
    intro n hn hn1 α hα
    rcases eq_or_lt_of_le hn with h | h
    · subst h; rw [hMr₀] at hα; exact hv₀ α hα
    · refine hv n h hn1 α fun h' => hα ?_
      rw [hMy n h, ← show (8 : ℝ) * κ = 392 by norm_num [Helfgott.κ], ← majorArcs_div_book]
      exact h'
  have key := prop_13_1_2_book (μ := AddCircle.haarAddCircle)
    (u := fun α => ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2)
    (v := fun α => ‖coordinatedExpSum etaStar x α‖)
    hu_int huv_int (fun _ => by positivity)
    hM hmono (H := Hl2yBook x T r₁) h01 hg hg0 hv' ?_ ?_
  · rw [hMr₀] at key
    exact key
  · intro n hn hn1
    rw [hMy (n + 1) (by omega)]
    have hn1' : ((n : ℝ) + 1) ≤ (r₁ : ℝ) := by exact_mod_cast hn1
    have hcas : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hx1' : (20000 * (r₁ : ℝ)) ^ 2 ≤ x / (2 * (392 : ℝ)) := by
      rw [show 2 * (392 : ℝ) = 784 by norm_num]; exact hx1
    have hxarg : (20000 * ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ x / (2 * (392 : ℝ)) := by
      rw [hcas]
      refine le_trans ?_ hx1'
      have h0 : (0 : ℝ) ≤ 20000 * ((n : ℝ) + 1) := by positivity
      exact pow_le_pow_left₀ h0 (by nlinarith [hn1']) 2
    have hρarg : 2 * ((n + 1 : ℕ) : ℝ) ≤ (2 * √(x / (2 * (392 : ℝ)))) ^ (0.6 : ℝ) := by
      rw [hcas, show 2 * (392 : ℝ) = 784 by norm_num]
      nlinarith [hn1']
    have h := cor_12_2_5_book_v2 (x := x) (δ₀ := 392) (Q₀ := n + 1) (a := a)
        ha.1 ha.2 (by
          have hr₀5 : (100000 : ℝ) ≤ (r₀ : ℝ) := by
            have h : (1e5 : ℝ) = 100000 := by norm_num
            linarith [hr₀, h]
          have : 100000 ≤ r₀ := by exact_mod_cast hr₀5
          omega) (by norm_num) hxarg hρarg
    simp only [Hl2yBook, if_pos hn1, hT]
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring] at h
    rw [show 2 * (392 : ℝ) = 784 by norm_num] at h
    exact h
  · simp only [Hl2yBook, lt_irrefl, ite_false]
    rw [expSum_l2_book ha.2]
