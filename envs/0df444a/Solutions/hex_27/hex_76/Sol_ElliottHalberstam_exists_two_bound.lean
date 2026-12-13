-- Prove2me | solution 1 for ElliottHalberstam.exists_two_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:01.631751+00:00
-- url     : https://prove2.me/submissions/4b993e98-d3ed-4e0e-b29f-087650e524a2

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem
import Theorems.hex_14.hex_1c.Thm_ElliottHalberstam_exists_norm_LFunction_le_of_half_le_re
import Theorems.hex_cb.hex_4b.Thm_ElliottHalberstam_exists_residue_lower_bound
import Theorems.hex_8a.hex_b2.Thm_ElliottHalberstam_LFunction_one_pos
import Theorems.hex_c0.hex_51.Thm_ElliottHalberstam_sphere_re_norm

section
open Finset Filter Topology

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- The same for a non-principal Dirichlet character. -/
theorem exists_norm_LFunction_char_le_of_half_le_re :
    ∃ K > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 / 2 ≤ s.re → ‖DirichletCharacter.LFunction χ s‖ ≤ K * q * ‖s‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_LFunction_le_of_half_le_re
  exact ⟨K, hK, fun q _ χ hχ s hs ↦
    h q (fun i ↦ χ i) (MulChar.sum_eq_zero_of_ne_one hχ) (fun i ↦ χ.norm_le_one i) s hs⟩

end ElliottHalberstam
end

section
open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation

namespace ElliottHalberstam

variable {q1 q2 q3 : ℕ}

theorem LSeriesSummable_toArithmeticFunction {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable ↗(toArithmeticFunction (χ ·)) s :=
  (LSeriesSummable_congr _ fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr
    (χ.LSeriesSummable_of_one_lt_re hs)

theorem LSeries_toArithmeticFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeries ↗(toArithmeticFunction (χ ·)) s = LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

/-- `∑ (1 ⋆ χ)(n) n^{-s} = ζ(s) L(s, χ)`. -/
theorem LSeries_zetaMul {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeries ↗(zetaMul χ) s = riemannZeta s * LFunction χ s := by
  have hz : LSeriesSummable ↗((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s :=
    LSeriesSummable_zeta_iff.mpr hs
  rw [zetaMul, ArithmeticFunction.LSeries_mul' hz (LSeriesSummable_toArithmeticFunction χ hs),
    LSeries_toArithmeticFunction χ hs]
  congr 1
  exact LSeries_zeta_eq_riemannZeta hs

end ElliottHalberstam
end

section
open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter

namespace ElliottHalberstam

theorem mul_rpow_le {A x e : ℝ} (hA : 1 ≤ A) (hx : 0 ≤ x) (he1 : e ≤ 1) :
    (A * x) ^ e ≤ A * x ^ e := by
  rw [Real.mul_rpow (by linarith) hx]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hA he1).trans_eq (Real.rpow_one A))
    (Real.rpow_nonneg hx _)

end ElliottHalberstam
end

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
theorem solution :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → (riemannZeta β * LFunction χ β).re ≤ 0 →
      1 - β ≤ C * (q : ℝ) ^ (8 * (1 - β)) * ‖LFunction χ 1‖ := by
  obtain ⟨C0, hC0, h0⟩ := exists_residue_lower_bound
  obtain ⟨K, hK, hKb⟩ := exists_norm_LFunction_char_le_of_half_le_re
  set K' : ℝ := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hKK' : K ≤ K' := le_max_left _ _
  refine ⟨C0 * (4 * K'), by positivity, fun q _ χ hχ hχ2 β hβ hβ1 hneg ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  obtain ⟨l, hl, hl1⟩ := LFunction_one_pos hχ hχ2
  have hnorm : ‖LFunction χ 1‖ = l := by
    rw [hl1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
  have hbd : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖s‖ ≤ 7 / 2 → ‖LFunction χ s‖ ≤ 4 * K' * q := by
    intro s hs hs2
    refine (hKb q χ hχ s hs).trans ?_
    have h1 : K * q * ‖s‖ ≤ K' * q * (7 / 2) := by gcongr
    have h2 : (0 : ℝ) ≤ K' * q := by positivity
    linarith
  have hlB : l ≤ 4 * K' * q := by
    rw [← hnorm]; exact hbd 1 (by norm_num) (by norm_num)
  have hB1 : 1 ≤ 4 * K' * q := by nlinarith
  have h := h0 (zetaMul χ) (zetaMul_nonneg hχ2) (isMultiplicative_zetaMul χ).map_one
    (fun s hs ↦ LSeriesSummable_zetaMul χ hs) (LFunction χ) (differentiable_LFunction hχ)
    (fun s hs ↦ LSeries_zetaMul χ hs) l (4 * K' * q) hl.le hl1 hB1 hlB
    (fun s hs ↦ hbd s (sphere_re_norm hs).1 (sphere_re_norm hs).2) β hβ hβ1 hneg
  have hpow := mul_rpow_le (A := 4 * K') (x := q) (e := 8 * (1 - β)) (by linarith)
    (by linarith) (by linarith)
  rw [hnorm]
  have hl0 := hl.le
  calc 1 - β ≤ C0 * (4 * K' * q) ^ (8 * (1 - β)) * l := h
    _ ≤ C0 * (4 * K' * (q : ℝ) ^ (8 * (1 - β))) * l := by gcongr
    _ = C0 * (4 * K') * (q : ℝ) ^ (8 * (1 - β)) * l := by ring
