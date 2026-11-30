-- Prove2me | solution 1 for Auto.sub_capSector_subset_Eband
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:42:36.891581+00:00
-- url     : https://prove2.me/submissions/6bb63bc8-3ace-486a-87e9-df445811d6ab

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_2e.hex_a6.Thm_Auto_Qform_bounds_of_mem_sub
public import Theorems.hex_ab.hex_55.Thm_Auto_sub_bounds_capInterval

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open scoped Pointwise
namespace Auto
theorem _root_.solution {w D d : ℝ} (hw : 0 < w) (hd : 11 * w ≤ d)
    {s : ℕ} (hlo : 2 ^ s * D / 2 ≤ d) (hhi : d ≤ 2 * (2 ^ s * D)) {t t' : ℝ}
    (hdd : |t - t'| = d) :
    capSector w (capInterval w t) - capSector w (capInterval w t') ⊆ Eband D s := by
  intro ξ hξ
  have hIJ : ∀ x ∈ capInterval w t, ∀ y ∈ capInterval w t',
      d - w ≤ |x - y| ∧ |x - y| ≤ d + w := by
    intro x hx y hy
    have h := sub_bounds_capInterval hw x hx y hy
    rw [hdd] at h
    exact h
  obtain ⟨h1, h2⟩ := Qform_bounds_of_mem_sub hw hd hIJ ξ hξ
  have hdnn : 0 ≤ d := by linarith
  have hpow : (0:ℝ) < 2 ^ s := by positivity
  have hsq : ((2:ℝ) ^ s) ^ 2 = 4 ^ s := by
    rw [← pow_mul, show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  constructor
  · have hlo2 : (2 ^ s * D / 2) ^ 2 ≤ d ^ 2 := by nlinarith [hlo, hpow, hdnn]
    have hexp : (2 ^ s * D / 2 : ℝ) ^ 2 = (1 / 4) * D ^ 2 * 4 ^ s := by
      rw [div_pow, mul_pow, hsq]
      ring
    rw [hexp] at hlo2
    nlinarith [h1, hlo2]
  · have hhi2 : d ^ 2 ≤ (2 * (2 ^ s * D)) ^ 2 := by nlinarith [hhi, hpow, hdnn]
    have hexp : (2 * (2 ^ s * D) : ℝ) ^ 2 = 4 * D ^ 2 * 4 ^ s := by
      rw [mul_pow, mul_pow, hsq]
      ring
    rw [hexp] at hhi2
    nlinarith [h2, hhi2]
end Auto
