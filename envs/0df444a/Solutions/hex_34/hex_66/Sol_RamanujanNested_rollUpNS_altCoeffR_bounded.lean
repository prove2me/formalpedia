-- Prove2me | solution 1 for RamanujanNested.rollUpNS_altCoeffR_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:56:37.831524+00:00
-- url     : https://prove2.me/submissions/31e039f1-d776-4ee3-be0a-05e7fdf1993d

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_c3.hex_95.Thm_RamanujanNested_altSum_identity
public import Theorems.hex_d9.hex_c9.Thm_RamanujanNested_altSum_nonneg
public import Theorems.hex_89.hex_85.Thm_RamanujanNested_altSum_shift_ge_one
public import Theorems.hex_35.hex_71.Thm_RamanujanNested_rollUpNS_succ

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    ∀ (d : ℕ) (N T : ℝ), 2 ≤ N → 1 ≤ T → T ≤ N →
      1 ≤ rollUpNS n (altCoeffR n N) T d ∧ rollUpNS n (altCoeffR n N) T d ≤ N := by
  intro d
  induction d with
  | zero => intro N T _ hT1 hTN; exact ⟨hT1, hTN⟩
  | succ m ih =>
    intro N T hN hT1 hTN
    have hN1 : 2 ≤ N + 1 := by linarith
    have hTN1 : T ≤ N + 1 := by linarith
    obtain ⟨hlo, hhi⟩ := ih (N + 1) T hN1 hT1 hTN1
    have hshift : (fun k => altCoeffR n N (k + 1)) = altCoeffR n (N + 1) := by
      funext k; unfold altCoeffR; congr 1; push_cast; ring
    have ha1_eq : altCoeffR n N 1 = altSum n N := by
      unfold altCoeffR; congr 1; push_cast; ring
    have ha1_nonneg : 0 ≤ altCoeffR n N 1 := by
      rw [ha1_eq]; exact altSum_nonneg (by linarith : (1 : ℝ) ≤ N)
    rw [rollUpNS_succ, hshift]
    have hradicand_le :
        (-1 : ℝ) ^ n + altCoeffR n N 1 * rollUpNS n (altCoeffR n (N + 1)) T m ≤ N ^ n := by
      rw [ha1_eq]
      have hmul : altSum n N * rollUpNS n (altCoeffR n (N + 1)) T m ≤ altSum n N * (N + 1) :=
        mul_le_mul_of_nonneg_left hhi (altSum_nonneg (by linarith : (1 : ℝ) ≤ N))
      have hid := altSum_identity n N
      linarith [hmul, hid]
    have hradicand_ge_one :
        (1 : ℝ) ≤ (-1 : ℝ) ^ n + altCoeffR n N 1 * rollUpNS n (altCoeffR n (N + 1)) T m := by
      rw [ha1_eq]
      have hmul : altSum n N * 1 ≤ altSum n N * rollUpNS n (altCoeffR n (N + 1)) T m :=
        mul_le_mul_of_nonneg_left hlo (altSum_nonneg (by linarith : (1 : ℝ) ≤ N))
      have hkey := altSum_shift_ge_one hn hN
      linarith [hmul, hkey]
    have hn_ne : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      linarith
    have hradicand_nonneg :
        (0 : ℝ) ≤ (-1 : ℝ) ^ n + altCoeffR n N 1 * rollUpNS n (altCoeffR n (N + 1)) T m := by
      linarith [hradicand_ge_one]
    constructor
    · calc (1 : ℝ) = (1 : ℝ) ^ (1 / (n : ℝ)) := (Real.one_rpow _).symm
        _ ≤ ((-1 : ℝ) ^ n + altCoeffR n N 1 * rollUpNS n (altCoeffR n (N + 1)) T m) ^
              (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hradicand_ge_one (by positivity)
    · calc ((-1 : ℝ) ^ n + altCoeffR n N 1 * rollUpNS n (altCoeffR n (N + 1)) T m) ^
              (1 / (n : ℝ))
          ≤ (N ^ n) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow hradicand_nonneg hradicand_le (by positivity)
        _ = N := by
            rw [← Real.rpow_natCast N n, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ N),
              mul_one_div, div_self hn_ne, Real.rpow_one]
end RamanujanNested
