-- Prove2me | solution 1 for SumsDifferences.MultiScale.card_sub_pow_mul_le_telescope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:38:20.093391+00:00
-- url     : https://prove2.me/submissions/3e260c79-4857-4b2b-b7d2-c32f852b3346

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Theorems.hex_f2.hex_b5.Thm_SumsDifferences_MultiScale_card_nsmul_sub_nsmul_mono
public import Theorems.hex_61.hex_65.Thm_SumsDifferences_MultiScale_card_sub_mul_le_scale

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.MultiScale
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
namespace SumsDifferences.MultiScale
theorem _root_.solution {A B : Finset G} (hB : B.Nonempty) {lam C : ℝ}
    (hlam : 1 ≤ lam) (hC : 0 < C)
    (hpair : ∀ X ⊆ A, (#(X - B) : ℝ) ≤ C * (#(X + B) : ℝ) ^ lam) (J : ℕ) :
    (#(A - B) : ℝ) ^ J * #(1 • B - 1 • B) ≤
      (C ^ (1 / lam) * #(A + B)) ^ J *
        (#((4 ^ J) • B - (4 ^ J) • B) : ℝ) ^ (1 + J * (1 - 1 / lam)) := by
  have hlam0 : 0 < lam := by linarith
  have ha : 0 ≤ 1 - 1 / lam := by rw [sub_nonneg, div_le_one hlam0]; exact hlam
  set c : ℝ := C ^ (1 / lam) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg hC.le _
  set d : ℝ := (#(A - B) : ℝ)
  set s : ℝ := (#(A + B) : ℝ)
  have hd0 : 0 ≤ d := by positivity
  have hs0 : 0 ≤ s := by positivity
  let m : ℕ → ℝ := fun j => (#((4 ^ j) • B - (4 ^ j) • B) : ℝ)
  have hmpos : ∀ j, 0 < m j := fun j => by
    have : ((4 ^ j) • B - (4 ^ j) • B).Nonempty := hB.nsmul.sub hB.nsmul
    show (0 : ℝ) < #((4 ^ j) • B - (4 ^ j) • B)
    exact_mod_cast this.card_pos
  have hmono : ∀ j, m j ≤ m (j + 1) := fun j => by
    have : 4 ^ j ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)
    show (#((4 ^ j) • B - (4 ^ j) • B) : ℝ) ≤ #((4 ^ (j + 1)) • B - (4 ^ (j + 1)) • B)
    exact_mod_cast card_nsmul_sub_nsmul_mono hB this this
  have hstep : ∀ j, d * m j ≤ c * m (j + 1) ^ (2 - 1 / lam) * s := fun j => by
    have := card_sub_mul_le_scale hB hlam hC hpair (h := 4 ^ j) (Nat.one_le_pow _ _ (by norm_num))
    simp only [m, pow_succ']
    exact this
  have key : ∀ j : ℕ, d ^ j * m 0 ≤ (c * s) ^ j * m j ^ (1 + j * (1 - 1 / lam)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hmj := hmpos j
      have hmj1 := hmpos (j + 1)
      have hja : 0 ≤ (j : ℝ) * (1 - 1 / lam) := mul_nonneg (Nat.cast_nonneg _) ha
      have e1 : m j ^ (1 + j * (1 - 1 / lam)) = m j * m j ^ ((j : ℝ) * (1 - 1 / lam)) := by
        rw [Real.rpow_add hmj, Real.rpow_one]
      have e2 : m (j + 1) ^ (1 + ((j + 1 : ℕ) : ℝ) * (1 - 1 / lam)) =
          m (j + 1) ^ (2 - 1 / lam) * m (j + 1) ^ ((j : ℝ) * (1 - 1 / lam)) := by
        rw [← Real.rpow_add hmj1]; push_cast; ring_nf
      have hle : m j ^ ((j : ℝ) * (1 - 1 / lam)) ≤ m (j + 1) ^ ((j : ℝ) * (1 - 1 / lam)) :=
        Real.rpow_le_rpow hmj.le (hmono j) hja
      calc d ^ (j + 1) * m 0 = d * (d ^ j * m 0) := by ring
        _ ≤ d * ((c * s) ^ j * m j ^ (1 + j * (1 - 1 / lam))) := by gcongr
        _ = (c * s) ^ j * (d * m j) * m j ^ ((j : ℝ) * (1 - 1 / lam)) := by rw [e1]; ring
        _ ≤ (c * s) ^ j * (c * m (j + 1) ^ (2 - 1 / lam) * s) *
              m (j + 1) ^ ((j : ℝ) * (1 - 1 / lam)) := by
            have hcsj : 0 ≤ (c * s) ^ j := pow_nonneg (mul_nonneg hc0 hs0) j
            have hY : 0 ≤ (c * s) ^ j * (c * m (j + 1) ^ (2 - 1 / lam) * s) :=
              mul_nonneg hcsj (le_trans (by positivity) (hstep j))
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hstep j) hcsj) hle
              (Real.rpow_nonneg hmj.le _) hY
        _ = (c * s) ^ (j + 1) * m (j + 1) ^ (1 + ((j + 1 : ℕ) : ℝ) * (1 - 1 / lam)) := by
            rw [e2]; ring
  simpa [m] using key J
end SumsDifferences.MultiScale
