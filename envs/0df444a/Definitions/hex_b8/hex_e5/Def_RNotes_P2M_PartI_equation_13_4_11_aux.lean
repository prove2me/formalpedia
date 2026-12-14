-- Prove2me | Definitions.hex_b8.hex_e5.Def_RNotes_P2M_PartI_equation_13_4_11_aux
-- name    : RNotes_P2M_PartI_equation_13_4_11_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:05:18.357624+00:00
-- url     : https://prove2.me/theorems/b8e559e0-09ed-55da-9467-692c5d6e4420
-- title:
--   Lost Notebook formalization support module P2M.PartI.equation_13_4_11_aux
-- statement:
--   Support module `RNotes.P2M.PartI.equation_13_4_11_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.equation_13_4_11_aux of the rnote repository at d8d674d3.

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta
import Definitions.hex_08.hex_30.Def_RNotes_P2M_PartI_equation_13_4_8_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Auxiliary lemmas for `equation_13_4_11` (theta shift identity, `k = 3`).
-/
namespace RamanujanLostNotebook.PartI

noncomputable section

/-- Termwise differentiability of `ch13Theta 1 1`. -/
lemma theta13_one_hasDeriv (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasDerivAt (fun z : ℂ => ch13Theta 1 1 z)
      (∑' n : ℤ, (-1 : ℂ) ^ n * (n : ℂ) * ((n : ℂ)^2 + (n : ℂ)) * q ^ (n * n + 1 * n - 1)) q := by
  obtain ⟨r, hqr, hr1⟩ := exists_between hq
  have hr : 0 < r := (norm_nonneg q).trans_lt hqr
  have hqmem : q ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hqr
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hr
  let u : ℤ → ℝ := fun n => (2 / r) * (n.natAbs : ℝ) ^ 3 * r ^ n.natAbs
  have hu : Summable u := by
    have hs : Summable (fun j : ℕ => (j : ℝ) ^ 3 * r ^ j) :=
      summable_pow_mul_geometric_of_norm_lt_one 3 (r := r)
        (by rwa [Real.norm_eq_abs, abs_of_pos hr])
    have hz : Summable (fun n : ℤ => (n.natAbs : ℝ) ^ 3 * r ^ n.natAbs) := by
      apply Summable.of_nat_of_neg
      · simpa using hs
      · simpa using hs
    refine (hz.mul_left (2 / r)).congr ?_
    intro n
    dsimp [u]
    ring
  unfold ch13Theta
  simp only [ch13Falling, Finset.prod_range_succ, Finset.range_one,
    Finset.prod_singleton, Nat.cast_zero, sub_zero, mul_one]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℤ) (z : ℂ) => (-1 : ℂ) ^ n * (n : ℂ) * z ^ (n * n + 1 * n))
    (g' := fun (n : ℤ) (z : ℂ) => (-1 : ℂ) ^ n * (n : ℂ) * ((n : ℂ)^2 + (n : ℂ)) * z ^ (n * n + 1 * n - 1))
    hu Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    ?_ ?_ h0mem ?_ hqmem
  · intro n z _
    have hm : 0 ≤ n * n + 1 * n := by
      by_cases h : 0 ≤ n
      · nlinarith
      · have h2 : n ≤ -1 := by omega
        nlinarith
    have h := (hasDerivAt_zpow (n * n + 1 * n) z (Or.inr hm)).const_mul
      ((-1 : ℂ) ^ n * (n : ℂ))
    refine h.congr_deriv ?_
    have hc : (((n * n + 1 * n : ℤ)) : ℂ) = (n : ℂ) ^ 2 + (n : ℂ) := by
      push_cast; ring
    rw [hc, ← mul_assoc]
  · intro n z hz
    have hzr : ‖z‖ ≤ r := by
      exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
    by_cases hn : n = 0 ∨ n = -1
    · rcases hn with rfl | rfl <;> simp [u] <;> positivity
    · have hn0 : n ≠ 0 := fun h => hn (Or.inl h)
      have hnn1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn0
      have hnon : 0 ≤ n * n + 1 * n - 1 := by
        rcases lt_trichotomy n 0 with hneg | hzero | hpos
        · have : n ≤ -2 := by omega
          nlinarith
        · exact absurd hzero (fun h => hn (Or.inl h))
        · have : 1 ≤ n := by omega
          nlinarith
      have hzpow : ‖z‖ ^ (n * n + 1 * n - 1) = ‖z‖ ^ ((n * n + 1 * n - 1).toNat) := by
        rw [← zpow_natCast]
        congr 1
        exact (Int.toNat_of_nonneg hnon).symm
      have hpoly : ‖(n : ℂ)^2 + (n : ℂ)‖ ≤ 2 * (n.natAbs : ℝ)^2 := by
        have hnreal : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
          rw [← norm_natAbs n, Complex.norm_natCast]
        have hsq : ‖(n : ℂ)^2‖ = (n.natAbs : ℝ)^2 := by
          rw [norm_pow, hnreal]
        calc
          ‖(n : ℂ)^2 + (n : ℂ)‖ ≤ ‖(n : ℂ)^2‖ + ‖(n : ℂ)‖ := norm_add_le _ _
          _ = (n.natAbs : ℝ)^2 + (n.natAbs : ℝ) := by rw [hsq, hnreal]
          _ ≤ 2 * (n.natAbs : ℝ)^2 := by
            have h2 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hnn1
            nlinarith
      have hpow : ‖z‖ ^ ((n * n + 1 * n - 1).toNat) ≤ r ^ n.natAbs / r := by
        have hle' : n.natAbs - 1 ≤ (n * n + 1 * n - 1).toNat := by
          have hcast : ((n * n + 1 * n - 1).toNat : ℤ) = n * n + 1 * n - 1 := Int.toNat_of_nonneg hnon
          have hcast2 : ((n.natAbs - 1 : ℕ) : ℤ) = (n.natAbs : ℤ) - 1 := by
            have : (1 : ℤ) ≤ (n.natAbs : ℤ) := by exact_mod_cast hnn1
            omega
          have hnat : ((n.natAbs - 1 : ℕ) : ℤ) ≤ ((n * n + 1 * n - 1).toNat : ℤ) := by
            rw [hcast, hcast2]
            rcases lt_trichotomy n 0 with hneg | hzero | hpos
            · have h2 : n ≤ -2 := by omega
              rw [Int.ofNat_natAbs_of_nonpos hneg.le]
              nlinarith
            · exact absurd hzero (fun h => hn (Or.inl h))
            · rw [Int.natAbs_of_nonneg hpos.le]
              nlinarith
          exact_mod_cast hnat
        calc
          ‖z‖ ^ ((n * n + 1 * n - 1).toNat) ≤ r ^ ((n * n + 1 * n - 1).toNat) :=
            pow_le_pow_left₀ (norm_nonneg z) hzr _
          _ ≤ r ^ (n.natAbs - 1) := pow_le_pow_of_le_one hr.le hr1.le hle'
          _ = r ^ n.natAbs / r := by
            rw [eq_div_iff hr.ne', ← pow_succ, Nat.sub_add_cancel hnn1]
      have hnorm : ‖(-1 : ℂ) ^ n * (n : ℂ) * ((n : ℂ)^2 + (n : ℂ)) * z ^ (n * n + 1 * n - 1)‖
          = (n.natAbs : ℝ) * ‖(n : ℂ)^2 + (n : ℂ)‖ * ‖z‖ ^ ((n * n + 1 * n - 1).toNat) := by
        have hznorm : ‖z ^ (n * n + 1 * n - 1)‖ = ‖z‖ ^ ((n * n + 1 * n - 1).toNat) := by
          rw [Complex.norm_zpow, hzpow]
        rw [norm_mul, norm_mul, norm_mul, hznorm]
        simp only [norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
        rw [show ‖(n : ℂ)‖ = (n.natAbs : ℝ) from by
          rw [← norm_natAbs n, Complex.norm_natCast]]
      rw [hnorm]
      calc
        (n.natAbs : ℝ) * ‖(n : ℂ)^2 + (n : ℂ)‖ * ‖z‖ ^ ((n * n + 1 * n - 1).toNat)
            ≤ (n.natAbs : ℝ) * (2 * (n.natAbs : ℝ)^2) * (r ^ n.natAbs / r) := by
              gcongr
        _ = (2 / r) * (n.natAbs : ℝ)^3 * r ^ n.natAbs := by ring
  · apply summable_of_ne_finset_zero (s := {0, -1})
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hnn : n * n + 1 * n ≠ 0 := by
      intro h
      have : n * (n + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h3 | h4
      · exact hn.1 h3
      · exact hn.2 (by linarith)
    have hnn' : n * n + n ≠ 0 := by simpa using hnn
    simp [zero_zpow, hnn']

end
end RamanujanLostNotebook.PartI


