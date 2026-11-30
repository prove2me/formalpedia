-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:16:56.691576+00:00
-- url     : https://prove2.me/submissions/03ba55b8-d304-4cef-8243-d4640b9c0c0a

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets
import Theorems.hex_58.hex_79.Thm_TarskiQuasiFPT_UpperBound_appendix_A_claim
import Theorems.hex_24.hex_2d.Thm_TarskiQuasiFPT_UpperBound_CLY_tarskiStar_of_safe
import Theorems.hex_59.hex_e1.Thm_TarskiQuasiFPT_UpperBound_BinSearch_tarski_of_star

set_option autoImplicit false

open QAlgorithms

namespace TQFMain
open TarskiQuasiFPT.UpperBound

noncomputable def EE (r : ℕ) : ℕ := (⌈Real.logb 2 (((r : ℝ) + 3) / 3)⌉).toNat

theorem EE_le_iff (r j : ℕ) : EE r ≤ j ↔ r + 3 ≤ 3 * 2 ^ j := by
  unfold EE
  rw [Int.toNat_le, Int.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  rw [show (((j : ℤ) : ℝ)) = ((j : ℕ) : ℝ) by norm_cast, Real.rpow_natCast,
    div_le_iff₀ (by norm_num)]
  constructor
  · intro h
    have : ((r + 3 : ℕ) : ℝ) ≤ ((3 * 2 ^ j : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : ((r + 3 : ℕ) : ℝ) ≤ ((3 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith

theorem EE_spec (r : ℕ) : r + 3 ≤ 3 * 2 ^ (EE r) := (EE_le_iff r _).1 le_rfl

theorem EE_mono {a b : ℕ} (h : a ≤ b) : EE a ≤ EE b :=
  (EE_le_iff a _).2 (by have := EE_spec b; omega)

noncomputable def GG (k : ℕ) : ℕ := (⌈Real.logb 2 (k : ℝ)⌉).toNat

theorem GG_ge {k : ℕ} (hk : 3 ≤ k) : 1 + EE (k - 1) ≤ GG k := by
  have hk2 : (k : ℝ) ≤ 2 ^ (GG k) := by
    have h1 : Real.logb 2 (k : ℝ) ≤ ((GG k : ℕ) : ℝ) := by
      have a := Int.le_ceil (Real.logb 2 (k : ℝ))
      have b : (⌈Real.logb 2 (k : ℝ)⌉ : ℤ) ≤ ((GG k : ℕ) : ℤ) := Int.self_le_toNat _
      have b' : ((⌈Real.logb 2 (k : ℝ)⌉ : ℤ) : ℝ) ≤ (((GG k : ℕ) : ℤ) : ℝ) := by exact_mod_cast b
      push_cast at b'; linarith
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast] at h1
    exact h1
  have hk2' : k ≤ 2 ^ (GG k) := by exact_mod_cast hk2
  obtain ⟨e, he⟩ : ∃ e, GG k = e + 2 := by
    rcases Nat.lt_or_ge (GG k) 2 with h | h
    · interval_cases h2 : GG k <;> simp at hk2' <;> omega
    · exact ⟨GG k - 2, by omega⟩
  rw [he] at hk2' ⊢
  have : EE (k - 1) ≤ e + 1 := by
    rw [EE_le_iff]
    have h4 : 2 ^ (e + 2) = 4 * 2 ^ e := by ring
    have h5 : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
    have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    omega
  omega

theorem geom5 (k : ℕ) : ∑ d ∈ Finset.range k, (5 : ℝ) ^ d ≤ 5 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : (0 : ℝ) ≤ 5 ^ k := by positivity
    linarith

end TQFMain

open TarskiQuasiFPT.UpperBound in
theorem solution :
    ∃ C : ℝ, ∀ n k : ℕ, 1 ≤ n → 3 ≤ k →
      ∃ T : DecisionTree (Point n k) (Point n k) (Point n k),
        ∀ f : Point n k → Point n k, Monotone f →
          f (T.eval f) = T.eval f ∧
          (T.queries f : ℝ) ≤
            C * 5 ^ k * Real.logb 2 n ^ (1 + (⌈Real.logb 2 (((k : ℝ) + 2) / 3)⌉).toNat) ∧
          (T.queries f : ℝ) ≤ C * 5 ^ k * Real.logb 2 n ^ (⌈Real.logb 2 (k : ℝ)⌉).toNat := by
  obtain ⟨A, hA1, hA⟩ := appendix_A_claim
  refine ⟨2 * (A + 2), ?_⟩
  intro n k hn hk
  have hC : (0 : ℝ) ≤ 2 * (A + 2) := by linarith
  have hexp1 : (⌈Real.logb 2 (((k : ℝ) + 2) / 3)⌉).toNat = TQFMain.EE (k - 1) := by
    have : (((k - 1 : ℕ) : ℝ) + 3) = (k : ℝ) + 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    simp only [TQFMain.EE, this]
  rw [hexp1]
  change ∃ T : DecisionTree (Point n k) (Point n k) (Point n k),
        ∀ f : Point n k → Point n k, Monotone f →
          f (T.eval f) = T.eval f ∧
          (T.queries f : ℝ) ≤
            2 * (A + 2) * 5 ^ k * Real.logb 2 n ^ (1 + TQFMain.EE (k - 1)) ∧
          (T.queries f : ℝ) ≤ 2 * (A + 2) * 5 ^ k * Real.logb 2 n ^ (TQFMain.GG k)
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    refine ⟨DecisionTree.leaf (fun _ => 0), fun f _ => ⟨Subsingleton.elim _ _, ?_, ?_⟩⟩
    · simp only [DecisionTree.queries, Nat.cast_zero, Nat.cast_one, Real.logb_one]
      have : (0 : ℝ) ≤ 5 ^ k := by positivity
      have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ (1 + TQFMain.EE (k - 1)) := by positivity
      exact mul_nonneg (mul_nonneg hC this) h0
    · simp only [DecisionTree.queries, Nat.cast_zero, Nat.cast_one, Real.logb_one]
      have : (0 : ℝ) ≤ 5 ^ k := by positivity
      have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ (TQFMain.GG k) := by positivity
      exact mul_nonneg (mul_nonneg hC this) h0
  · set l := Real.logb 2 (n : ℝ) with hl
    have hl1 : 1 ≤ l := by
      rw [hl, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      simp; exact_mod_cast h
    have hL : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ 2 * l := by
      have h2 : ((Nat.log 2 n : ℕ) : ℝ) ≤ l := by
        rw [hl, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      linarith
    set B : ℕ → ℕ := fun d => ⌊A * 5 ^ d * l ^ (TQFMain.EE d)⌋₊ + 1 with hBdef
    have hB : ∀ d, 1 ≤ d → d < k → ∃ T : DecisionTree (Point n d) (Point n d × Label) (Point n d),
        ∀ f : Point n d → Point n d × Label, Monotone f →
          IsSolution f (T.eval f) ∧ T.queries f ≤ B d := by
      intro d hd _
      obtain ⟨U, hU⟩ := hA n d hn hd
      exact CLY.tarskiStar_of_safe _ ⟨U, fun g hg => ⟨(hU g hg).1, Nat.le_floor (hU g hg).2⟩⟩
    obtain ⟨T, hT⟩ := BinSearch.tarski_of_star (k := k) (by omega) B hB
    set P := l ^ (TQFMain.EE (k - 1)) with hP
    have hP1 : 1 ≤ P := one_le_pow₀ hl1
    have hsum : ((∑ d ∈ Finset.range k, ((if d = 0 then 0 else B d) + 1) : ℕ) : ℝ) ≤
        (A + 2) * P * 5 ^ k := by
      push_cast
      calc ∑ d ∈ Finset.range k, ((if d = 0 then (0 : ℝ) else ((B d : ℕ) : ℝ)) + 1)
          ≤ ∑ d ∈ Finset.range k, (A + 2) * P * (5 : ℝ) ^ d := by
            apply Finset.sum_le_sum
            intro d hd
            rw [Finset.mem_range] at hd
            have h5 : (1 : ℝ) ≤ 5 ^ d := one_le_pow₀ (by norm_num)
            have hP5 : 1 ≤ P * 5 ^ d := by nlinarith
            by_cases hd0 : d = 0
            · simp only [hd0, if_true, zero_add]
              nlinarith
            · simp only [hd0, if_false, hBdef]
              have hx : 0 ≤ A * 5 ^ d * l ^ (TQFMain.EE d) := by
                have : (0 : ℝ) ≤ l := by linarith
                positivity
              have f1 := Nat.floor_le hx
              have pe : l ^ (TQFMain.EE d) ≤ P :=
                pow_le_pow_right₀ hl1 (TQFMain.EE_mono (by omega))
              have : A * 5 ^ d * l ^ (TQFMain.EE d) ≤ A * 5 ^ d * P :=
                mul_le_mul_of_nonneg_left pe (by positivity)
              push_cast
              nlinarith
        _ = (A + 2) * P * ∑ d ∈ Finset.range k, (5 : ℝ) ^ d := by rw [Finset.mul_sum]
        _ ≤ (A + 2) * P * 5 ^ k :=
            mul_le_mul_of_nonneg_left (TQFMain.geom5 k) (by nlinarith)
    have main : ∀ f : Point n k → Point n k, Monotone f →
        (T.queries f : ℝ) ≤ 2 * (A + 2) * 5 ^ k * l ^ (1 + TQFMain.EE (k - 1)) := by
      intro f hf
      have hq : (T.queries f : ℝ) ≤ (((Nat.log 2 n + 1) *
          ∑ d ∈ Finset.range k, ((if d = 0 then 0 else B d) + 1) : ℕ) : ℝ) := by
        exact_mod_cast (hT f hf).2
      rw [Nat.cast_mul] at hq
      push_cast at hq
      have hs0 : (0 : ℝ) ≤ ((∑ d ∈ Finset.range k, ((if d = 0 then 0 else B d) + 1) : ℕ) : ℝ) :=
        by positivity
      have hsum' := hsum
      push_cast at hsum' hs0
      calc (T.queries f : ℝ) ≤ _ := hq
        _ ≤ (2 * l) * ((A + 2) * P * 5 ^ k) := mul_le_mul hL hsum' hs0 (by linarith)
        _ = 2 * (A + 2) * 5 ^ k * l ^ (1 + TQFMain.EE (k - 1)) := by rw [hP]; ring
    refine ⟨T, fun f hf => ⟨(hT f hf).1, main f hf, ?_⟩⟩
    calc (T.queries f : ℝ) ≤ 2 * (A + 2) * 5 ^ k * l ^ (1 + TQFMain.EE (k - 1)) := main f hf
      _ ≤ 2 * (A + 2) * 5 ^ k * l ^ (TQFMain.GG k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (TQFMain.GG_ge hk)) (by positivity)
