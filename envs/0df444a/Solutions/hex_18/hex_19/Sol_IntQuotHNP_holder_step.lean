-- Prove2me | solution 1 for IntQuotHNP.holder_step
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:14:02.590235+00:00
-- url     : https://prove2.me/submissions/60df03f2-b592-49cd-910c-875f00df0606

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

set_option autoImplicit false

theorem solution (L N : ℕ) (c r : Fin L → ℝ) (X u : ℝ) (hc : ∀ l, 0 < c l) (hr : ∀ l, 0 ≤ r l) (hX : 1 < X) (hu1 : 1 < u) (huX : u < X) : (u ^ N * (∑ l, c l * (u) ^ (-r l)) = ∑ l, c l ^ (1 - (Real.log u / Real.log X)) * (c l * X ^ ((N : ℝ) - r l)) ^ (Real.log u / Real.log X)) ∧ u ^ N * (∑ l, c l * (u) ^ (-r l)) ≤ (∑ l, c l * (1) ^ (-r l)) ^ (1 - (Real.log u / Real.log X)) * (X ^ N * (∑ l, c l * (X) ^ (-r l))) ^ (Real.log u / Real.log X) ∧ ∀ B : ℝ, (∑ l, c l * (1) ^ (-r l)) ≤ B → X ^ N * (∑ l, c l * (X) ^ (-r l)) ≤ B → u ^ N * (∑ l, c l * (u) ^ (-r l)) ≤ B := by
  let t := Real.log u / Real.log X
  let ψ : ℝ → ℝ := fun s => ∑ l, c l * s ^ (-r l)
  change (u ^ N * ψ u = ∑ l, c l ^ (1 - t) * (c l * X ^ ((N : ℝ) - r l)) ^ t) ∧
    u ^ N * ψ u ≤ ψ 1 ^ (1 - t) * (X ^ N * ψ X) ^ t ∧
    ∀ B : ℝ, ψ 1 ≤ B → X ^ N * ψ X ≤ B → u ^ N * ψ u ≤ B
  have hXp : 0 < X := zero_lt_one.trans hX
  have hup : 0 < u := zero_lt_one.trans hu1
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have ht0 : 0 < t := div_pos (Real.log_pos hu1) hlogX
  have ht1 : t < 1 := (div_lt_one hlogX).mpr (Real.log_lt_log hup huX)
  have hs0 : 0 < 1 - t := sub_pos.mpr ht1
  have hXt : X ^ t = u := by
    rw [Real.rpow_def_of_pos hXp]
    have he : Real.log X * t = Real.log u := by
      dsimp only [t]
      field_simp
    rw [he, Real.exp_log hup]
  have hpower (z : ℝ) : u ^ z = (X ^ z) ^ t := by
    rw [← hXt, ← Real.rpow_mul hXp.le, ← Real.rpow_mul hXp.le, mul_comm]
  have hterm (s : ℝ) (hs : 0 < s) (l : Fin L) :
      s ^ N * (c l * s ^ (-r l)) = c l * s ^ ((N : ℝ) - r l) := by
    rw [← Real.rpow_natCast, sub_eq_add_neg, Real.rpow_add hs]
    ring
  have hsum (s : ℝ) (hs : 0 < s) : s ^ N * ψ s = ∑ l, c l * s ^ ((N : ℝ) - r l) := by
    dsimp only [ψ]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => hterm s hs l)
  have hinterm (l : Fin L) : c l * u ^ ((N : ℝ) - r l) =
      c l ^ (1 - t) * (c l * X ^ ((N : ℝ) - r l)) ^ t := by
    rw [Real.mul_rpow (hc l).le (Real.rpow_nonneg hXp.le _)]
    rw [← mul_assoc, ← Real.rpow_add (hc l), sub_add_cancel, Real.rpow_one, ← hpower]
  have heq : u ^ N * ψ u = ∑ l, c l ^ (1 - t) * (c l * X ^ ((N : ℝ) - r l)) ^ t := by
    rw [hsum u hup]
    exact Finset.sum_congr rfl (fun l _ => hinterm l)
  have hψone : ψ 1 = ∑ l, c l := by simp [ψ]
  have hbase (l : Fin L) : 0 ≤ c l * X ^ ((N : ℝ) - r l) :=
    mul_nonneg (hc l).le (Real.rpow_nonneg hXp.le _)
  have hfinv (l : Fin L) : (c l ^ (1 - t)) ^ (1 - t)⁻¹ = c l :=
    Real.rpow_rpow_inv (hc l).le hs0.ne'
  have hginv (l : Fin L) : ((c l * X ^ ((N : ℝ) - r l)) ^ t) ^ t⁻¹ =
      c l * X ^ ((N : ℝ) - r l) := Real.rpow_rpow_inv (hbase l) ht0.ne'
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun l : Fin L => c l ^ (1 - t))
    (g := fun l : Fin L => (c l * X ^ ((N : ℝ) - r l)) ^ t)
    (Real.HolderConjugate.one_sub_inv_inv ht0 ht1)
    (fun l _ => Real.rpow_nonneg (hc l).le _)
    (fun l _ => Real.rpow_nonneg (hbase l) _)
  simp only [one_div, inv_inv, hfinv, hginv] at hholder
  have hineq : u ^ N * ψ u ≤ ψ 1 ^ (1 - t) * (X ^ N * ψ X) ^ t := by
    rw [heq, hψone, hsum X hXp]
    exact hholder
  refine ⟨heq, hineq, ?_⟩
  intro B hB1 hBX
  have hψpos : 0 ≤ ψ 1 := by
    rw [hψone]
    exact Finset.sum_nonneg (fun l _ => (hc l).le)
  have hBXpos : 0 ≤ X ^ N * ψ X := by
    rw [hsum X hXp]
    exact Finset.sum_nonneg (fun l _ => hbase l)
  have hBpos : 0 ≤ B := hψpos.trans hB1
  calc
    u ^ N * ψ u ≤ ψ 1 ^ (1 - t) * (X ^ N * ψ X) ^ t := hineq
    _ ≤ B ^ (1 - t) * B ^ t :=
      mul_le_mul (Real.rpow_le_rpow hψpos hB1 hs0.le)
        (Real.rpow_le_rpow hBXpos hBX ht0.le)
        (Real.rpow_nonneg hBXpos _) (Real.rpow_nonneg hBpos _)
    _ = B := by
      rw [← Real.rpow_add_of_nonneg hBpos hs0.le ht0.le, sub_add_cancel, Real.rpow_one]
