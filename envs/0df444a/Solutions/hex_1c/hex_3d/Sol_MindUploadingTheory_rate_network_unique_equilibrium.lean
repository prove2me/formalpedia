-- Prove2me | solution 1 for MindUploadingTheory.rate_network_unique_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:05:34.850798+00:00
-- url     : https://prove2.me/submissions/a03ea0ce-183b-4d66-943f-71b94772a296

import Mathlib.Topology.MetricSpace.Contracting
import Definitions.hex_78.hex_41.Def_MUT_RateNetwork
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open MindUploadingTheory
open scoped BigOperators

private noncomputable def rateAct {n : ℕ} (W : Fin n → Fin n → ℝ)
    (b : Fin n → ℝ) (σ : ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  σ ((∑ j, W i j * x j) + b i)

private theorem rateAct_bound {n : ℕ} (L ρ : ℝ) (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    (W : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (σ : ℝ → ℝ)
    (hLip : ∀ s t, |σ s - σ t| ≤ L * |s-t|)
    (hrows : ∀ i, L * (∑ j, |W i j|) ≤ ρ) (x y : Fin n → ℝ) :
    ‖rateAct W b σ x - rateAct W b σ y‖ ≤ ρ * ‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hρ (norm_nonneg _))).mpr
  intro i
  have hdiff : ((∑ j, W i j * x j) + b i) - ((∑ j, W i j * y j) + b i) =
      ∑ j, W i j * (x j - y j) := by
    calc
      _ = (∑ j, W i j * x j) - (∑ j, W i j * y j) := by ring
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have h := hLip ((∑ j, W i j * x j) + b i) ((∑ j, W i j * y j) + b i)
  rw [hdiff] at h
  have hsum : |∑ j, W i j * (x j - y j)| ≤ (∑ j, |W i j|) * ‖x-y‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x-y) j
  rw [Real.norm_eq_abs, Pi.sub_apply]
  apply h.trans
  calc
    _ ≤ L * ((∑ j, |W i j|) * ‖x-y‖) := mul_le_mul_of_nonneg_left hsum hL
    _ = (L * (∑ j, |W i j|)) * ‖x-y‖ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hrows i) (norm_nonneg _)

open scoped NNReal

theorem solution (n : ℕ)
    (tau L rho : ℝ) (htau : 0 < tau) (hL : 0 ≤ L)
    (hrho : 0 ≤ rho ∧ rho < 1)
    (W : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (sigma : ℝ → ℝ)
    (hsigma : ∀ s, 0 ≤ sigma s ∧ sigma s ≤ 1)
    (hLip : ∀ s t, |sigma s - sigma t| ≤ L * |s-t|)
    (hrows : ∀ i, L * (∑ j, |W i j|) ≤ rho) :
    ∃! x : Fin n → ℝ, InRateCube x ∧ ∀ i, rateVector tau W b sigma x i = 0 := by
  let F := rateAct W b sigma
  let K : ℝ≥0 := ⟨rho, hrho.1⟩
  have hk : K < 1 := by exact_mod_cast hrho.2
  have hC : ContractingWith K F := ⟨hk, LipschitzWith.of_dist_le_mul (fun x y => by
    simp only [dist_eq_norm]
    exact rateAct_bound L rho hL hrho.1 W b sigma hLip hrows x y)⟩
  let z := ContractingWith.fixedPoint F hC
  have hz : Function.IsFixedPt F z := hC.fixedPoint_isFixedPt
  have hzEq (i : Fin n) : F z i = z i := congrFun hz i
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rw [← hzEq i]
    exact hsigma _
  · intro i
    change (-z i + F z i) / tau = 0
    rw [hzEq, neg_add_cancel, zero_div]
  · intro x hx
    have hfx : Function.IsFixedPt F x := by
      funext i
      have hi := hx.2 i
      change (-x i + F x i) / tau = 0 at hi
      have he := (div_eq_zero_iff.mp hi).resolve_right htau.ne'
      linarith
    exact hC.fixedPoint_unique hfx
