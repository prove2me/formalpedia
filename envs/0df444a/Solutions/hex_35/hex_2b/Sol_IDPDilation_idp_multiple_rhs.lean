-- Prove2me | solution 1 for IDPDilation.idp_multiple_rhs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:10:57.180024+00:00
-- url     : https://prove2.me/submissions/efdfcedb-8631-4303-8c47-5538dc573186

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

open FourBlockIP.FPT

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (N M : ℕ) (hN : 0 < N)
    (hNM : N ∣ M)
    (hA : ∀ b : Fin m → ℤ, HasIDP ((N : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b}))
    (c : Fin m → ℤ) :
    HasIDP {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec ((M : ℤ) • c)} := by
  obtain ⟨q, rfl⟩ := hNM
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have key : (N : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec ((q : ℤ) • c)} =
      {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec (((N * q : ℕ) : ℤ) • c)} := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy0, hyA⟩, rfl⟩
      refine ⟨fun j => ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (Nat.cast_nonneg N) (hy0 j)
      · funext i
        have := congrFun hyA i
        simp only [castVec, Pi.smul_apply, smul_eq_mul] at this ⊢
        push_cast at this ⊢
        rw [mul_assoc, ← this, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    · rintro ⟨hx0, hxA⟩
      refine ⟨(1 / (N : ℝ)) • x, ⟨fun j => ?_, ?_⟩, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (by positivity) (hx0 j)
      · funext i
        have := congrFun hxA i
        simp only [castVec, Pi.smul_apply, smul_eq_mul] at this ⊢
        push_cast at this ⊢
        have h2 : ∑ j, (A i j : ℝ) * (1 / (N : ℝ) * x j) =
            (1 / (N : ℝ)) * ∑ j, (A i j : ℝ) * x j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          ring
        rw [h2, this]
        field_simp
      · show (N : ℝ) • ((1 / (N : ℝ)) • x) = x
        rw [smul_smul, mul_one_div_cancel hNr, one_smul]
  rw [← key]
  exact hA _
