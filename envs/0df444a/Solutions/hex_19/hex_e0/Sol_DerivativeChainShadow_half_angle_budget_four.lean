-- Prove2me | solution 1 for DerivativeChainShadow.half_angle_budget_four
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:45:48.014887+00:00
-- url     : https://prove2.me/submissions/6b9f2912-1f7d-450d-b35f-6adb99137695

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped BigOperators
namespace SprintBudgetHelpers
theorem half_angle_pair_identity (x₀ y₀ r₀ x₁ y₁ r₁ : ℝ)
    (h₀ : r₀^2=x₀^2+y₀^2) (h₁ : r₁^2=x₁^2+y₁^2)
    (hw₀ : r₀+x₀ ≠ 0) (hw₁ : r₁+x₁ ≠ 0) :
    (r₀+x₀)*(r₁+x₁)*(y₀/(r₀+x₀)-y₁/(r₁+x₁))^2 =
      2*(r₀*r₁-x₀*x₁-y₀*y₁) := by
  field_simp
  linear_combination -(r₁+x₁)^2*h₀-(r₀+x₀)^2*h₁

theorem forward_half_angle_identity {n : ℕ} (v : Fin n → ℂ)
    (hforward : ∀ i, 0 ≤ (v i).re) :
    (∑ i, ‖v i‖)^2 = (∑ i, (v i).re)^2 + (∑ i, (v i).im)^2 +
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        (‖v i‖ + (v i).re) * (‖v j‖ + (v j).re) *
          ((v i).im / (‖v i‖ + (v i).re) -
            (v j).im / (‖v j‖ + (v j).re))^2 := by
  have hw (i : Fin n) (hi : v i ≠ 0) : ‖v i‖ + (v i).re ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hi) (hforward i))
  have hn (i : Fin n) : ‖v i‖^2 = (v i).re^2 + (v i).im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hp (i j : Fin n) :
      (‖v i‖ + (v i).re) * (‖v j‖ + (v j).re) *
        ((v i).im / (‖v i‖ + (v i).re) - (v j).im / (‖v j‖ + (v j).re))^2 =
        2 * (‖v i‖ * ‖v j‖ - (v i).re * (v j).re - (v i).im * (v j).im) := by
    by_cases hi : v i = 0
    · simp [hi]
    by_cases hj : v j = 0
    · simp [hj]
    exact half_angle_pair_identity
      (v i).re (v i).im ‖v i‖ (v j).re (v j).im ‖v j‖
      (hn i) (hn j) (hw i hi) (hw j hj)
  simp_rw [hp]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
    pow_two]
  simp only [mul_comm]
  ring

theorem edge_sum_endpoint {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ i : Fin n, (z i.succ - z i.castSucc)) = z (Fin.last n) - z 0 := by
  have h₀ := Fin.sum_univ_succ z
  have h₁ := Fin.sum_univ_castSucc z
  rw [Finset.sum_sub_distrib]
  linear_combination h₁ - h₀

theorem chainCost_edge_sum {n : ℕ} (z : Fin (n + 1) → ℂ) :
    DerivativeChainPrivate.chainCost z =
      ∑ i : Fin n, ‖z i.succ - z i.castSucc‖ := by
  simp only [DerivativeChainPrivate.chainCost]
  rfl

theorem forward_chain_half_angle_identity {n : ℕ} (z : Fin (n + 1) → ℂ)
    (e : ℂ) (he : ‖e‖ = 1)
    (hforward : ∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).re) :
    (DerivativeChainPrivate.chainCost z)^2 =
      ‖z (Fin.last n) - z 0‖^2 + (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) *
        (‖z j.succ - z j.castSucc‖ + (e * (z j.succ - z j.castSucc)).re) *
        ((e * (z i.succ - z i.castSucc)).im /
            (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) -
          (e * (z j.succ - z j.castSucc)).im /
            (‖z j.succ - z j.castSucc‖ + (e * (z j.succ - z j.castSucc)).re))^2 := by
  let v : Fin n → ℂ := fun i => e * (z i.succ - z i.castSucc)
  have hc : (∑ i, ‖v i‖) = DerivativeChainPrivate.chainCost z := by
    rw [chainCost_edge_sum]
    simp [v, he]
  have hs : (∑ i, v i) = e * (z (Fin.last n) - z 0) := by
    simp only [v, ← Finset.mul_sum, edge_sum_endpoint]
  have hn : (∑ i, (v i).re)^2 + (∑ i, (v i).im)^2 =
      ‖z (Fin.last n) - z 0‖^2 := by
    have hh : (∑ i, (v i).re)^2 + (∑ i, (v i).im)^2 = ‖∑ i, v i‖^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.re_sum, Complex.im_sum, pow_two]
    rw [hh, hs, norm_mul, he, one_mul]
  have h := forward_half_angle_identity v hforward
  rw [hc, hn] at h
  simpa only [v, norm_mul, he, one_mul] using h
end SprintBudgetHelpers
open SprintBudgetHelpers
theorem solution {n : ℕ} (z : Fin (n + 1) → ℂ)
    (e : ℂ) (he : ‖e‖ = 1) (o : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hdisk : ∀ i, ‖z i - o‖ ≤ R)
    (hf : ∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).re)
    (hbudget : (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
        (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) *
        (‖z j.succ - z j.castSucc‖ + (e * (z j.succ - z j.castSucc)).re) *
        ((e * (z i.succ - z i.castSucc)).im /
            (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) -
          (e * (z j.succ - z j.castSucc)).im /
            (‖z j.succ - z j.castSucc‖ + (e * (z j.succ - z j.castSucc)).re))^2) ≤ 12 * R^2) :
    DerivativeChainPrivate.chainCost z ≤ 4 * R := by
  have hi := forward_chain_half_angle_identity z e he hf
  have hd : ‖z (Fin.last n) - z 0‖ ≤ 2 * R := by
    calc
      _ = ‖(z (Fin.last n) - o) - (z 0 - o)‖ := by congr 1; ring
      _ ≤ ‖z (Fin.last n) - o‖ + ‖z 0 - o‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith [hdisk (Fin.last n), hdisk 0]
  have hs := mul_self_le_mul_self (norm_nonneg (z (Fin.last n) - z 0)) hd
  have hc : (DerivativeChainPrivate.chainCost z)^2 ≤ (4 * R)^2 := by
    nlinarith only [hi, hbudget, hs]
  by_contra hb
  have hstrict := mul_self_lt_mul_self (by positivity : 0 ≤ 4 * R) (lt_of_not_ge hb)
  nlinarith
