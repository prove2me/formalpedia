-- Prove2me | solution 1 for RamanujanNested.rollUp_geomBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:58:20.510797+00:00
-- url     : https://prove2.me/submissions/4989fc79-1fea-47f2-adbf-041eb87c2f6a

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
public import Theorems.hex_54.hex_4f.Thm_RamanujanNested_one_le_pow_of_one_lt
public import Theorems.hex_bc.hex_36.Thm_RamanujanNested_rollUp_succ


set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {r A : ℝ} (hr : 1 < r) (hA : 0 ≤ A) (hAr : 1 ≤ A * (A - r ^ 2)) :
    ∀ (d i : ℕ) (b : ℕ → ℝ) (T : ℝ),
      (∀ k, 0 ≤ b k) → (∀ k, b k ≤ r ^ (i + k)) → 0 ≤ T → T ≤ A * r ^ i →
      0 ≤ rollUp b T d ∧ rollUp b T d ≤ A * r ^ i := by
  intro d
  induction d with
  | zero =>
    intro i b T _ _ hT0 hTle
    exact ⟨hT0, hTle⟩
  | succ n ih =>
    intro i b T hb_nonneg hb_le hT0 hTle
    have hri_pos : (0 : ℝ) < r ^ i := pow_pos (by linarith : (0 : ℝ) < r) i
    have hpow_mono : r ^ i ≤ r ^ (i + 1) := by
      rw [pow_succ]
      nlinarith [mul_pos hri_pos (show (0 : ℝ) < r - 1 by linarith)]
    have hTle' : T ≤ A * r ^ (i + 1) := by
      have hAmono : A * r ^ i ≤ A * r ^ (i + 1) := mul_le_mul_of_nonneg_left hpow_mono hA
      linarith
    have hshift_nonneg : ∀ k, 0 ≤ (fun k => b (k + 1)) k := fun k => hb_nonneg (k + 1)
    have hshift_le : ∀ k, (fun k => b (k + 1)) k ≤ r ^ (i + 1 + k) := by
      intro k
      have h := hb_le (k + 1)
      have heq : i + (k + 1) = i + 1 + k := by ring
      rwa [heq] at h
    obtain ⟨hlo, hhi⟩ := ih (i + 1) (fun k => b (k + 1)) T hshift_nonneg hshift_le hT0 hTle'
    have hb1_le : b 1 ≤ r ^ (i + 1) := hb_le 1
    have hb1_nonneg : 0 ≤ b 1 := hb_nonneg 1
    have hri1_nonneg : (0 : ℝ) ≤ r ^ (i + 1) := le_of_lt (pow_pos (by linarith : (0 : ℝ) < r) (i + 1))
    have hY1 : (1 : ℝ) ≤ r ^ i * r ^ i := by
      have hri : (1 : ℝ) ≤ r ^ i := one_le_pow_of_one_lt hr i
      nlinarith [hri]
    have hrad_le : 1 + b 1 * rollUp (fun k => b (k + 1)) T n ≤ (A * r ^ i) ^ 2 := by
      have hstep1 : b 1 * rollUp (fun k => b (k + 1)) T n ≤ r ^ (i + 1) * (A * r ^ (i + 1)) :=
        mul_le_mul hb1_le hhi hlo hri1_nonneg
      have hRHS_eq : r ^ (i + 1) * (A * r ^ (i + 1)) = A * r ^ 2 * (r ^ i * r ^ i) := by
        have e1 : r ^ (i + 1) = r ^ i * r := pow_succ r i
        rw [e1]; ring
      have hgoalRHS_eq : (A * r ^ i) ^ 2 = A ^ 2 * (r ^ i * r ^ i) := by ring
      have hkey : (1 : ℝ) ≤ A * (A - r ^ 2) * (r ^ i * r ^ i) := by
        have hb : (0 : ℝ) ≤ A * (A - r ^ 2) := by linarith [hAr]
        nlinarith [mul_le_mul hAr hY1 (by norm_num : (0 : ℝ) ≤ 1) hb]
      have hexpand : A * (A - r ^ 2) * (r ^ i * r ^ i) =
          A ^ 2 * (r ^ i * r ^ i) - A * r ^ 2 * (r ^ i * r ^ i) := by ring
      rw [hRHS_eq] at hstep1
      rw [hgoalRHS_eq]
      linarith [hstep1, hkey, hexpand]
    rw [rollUp_succ]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    calc Real.sqrt (1 + b 1 * rollUp (fun k => b (k + 1)) T n)
        ≤ Real.sqrt ((A * r ^ i) ^ 2) := Real.sqrt_le_sqrt hrad_le
      _ = A * r ^ i := Real.sqrt_sq (mul_nonneg hA (le_of_lt hri_pos))
end RamanujanNested
