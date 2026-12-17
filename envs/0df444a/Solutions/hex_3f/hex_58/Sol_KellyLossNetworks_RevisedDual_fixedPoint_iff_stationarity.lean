-- Prove2me | solution 1 for KellyLossNetworks.RevisedDual.fixedPoint_iff_stationarity
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-07T10:01:07.180642+00:00
-- url     : https://prove2.me/submissions/30600cf2-b8a5-46ef-ad0d-b351a9b9b953

import Mathlib
import Definitions.hex_44.hex_02.Def_KellyStochasticNetworks_Erlang
import Definitions.hex_cf.hex_40.Def_KellyStochasticNetworks_LossNetwork
import Definitions.hex_87.hex_39.Def_KellyLossNetworks_RevisedDual_Problem
import Theorems.hex_3f.hex_cb.Thm_KellyLossNetworks_RevisedDual_utilization_wellDefined

namespace FixedPointStatAux

open KellyStochasticNetworks

theorem one_sub_erlang_pos (C : ℕ) (hC : 1 ≤ C) (ν : ℝ) (hν : 0 ≤ ν) : 0 < 1 - erlang ν C := by
  obtain ⟨n, rfl⟩ : ∃ n, C = n + 1 := ⟨C - 1, by omega⟩
  unfold erlang
  set D := ∑ j ∈ Finset.range (n + 1 + 1), ν ^ j / (Nat.factorial j : ℝ) with hD
  set T := ∑ j ∈ Finset.range (n + 1), ν ^ j / (Nat.factorial j : ℝ) with hT
  have hsplit : D = T + ν ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
    rw [hD, Finset.sum_range_succ]
  have hT1 : 1 ≤ T := by
    rw [hT, Finset.sum_range_succ']
    have : 0 ≤ ∑ j ∈ Finset.range n, ν ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) :=
      Finset.sum_nonneg fun j _ => by positivity
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith
  have hN : 0 ≤ ν ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by positivity
  have hDpos : 0 < D := by linarith
  rw [sub_pos, div_lt_one hDpos]
  linarith

theorem erlang_zero (C : ℕ) (hC : 1 ≤ C) : erlang 0 C = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, C = n + 1 := ⟨C - 1, by omega⟩
  simp [erlang]

end FixedPointStatAux

open FixedPointStatAux KellyLossNetworks.RevisedDual in
theorem solution {J R : ℕ} (A : Fin J → Fin R → ℕ) (ν : Fin R → ℝ)
    (C : Fin J → ℕ) (hν : ∀ r, 0 < ν r) (hC : ∀ j, 1 ≤ C j) :
    (∀ E : Fin J → ℝ, (∀ j, E j ∈ Set.Icc (0 : ℝ) 1) →
      KellyStochasticNetworks.ErlangFixedPoint A ν C E → ∀ j, E j < 1) ∧
    (∀ y : Fin J → ℝ, (∀ j, 0 ≤ y j) →
      (KellyStochasticNetworks.ErlangFixedPoint A ν C (fun j => 1 - Real.exp (-y j)) ↔
        StationarityConditions A ν C y)) := by
  constructor
  · intro E hE hfp j
    by_contra h
    push Not at h
    have hE1 : E j = 1 := le_antisymm (hE j).2 h
    have := hfp j
    rw [hE1, sub_self, inv_zero, zero_mul, erlang_zero _ (hC j)] at this
    norm_num at this
  · intro y hy
    set L : Fin J → ℝ := fun j => ∑ r, (A j r : ℝ) * ν r * Real.exp (-∑ i, y i * (A i r : ℝ))
      with hL
    have hL0 : ∀ j, 0 ≤ L j := fun j => Finset.sum_nonneg fun r _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hν r).le) (Real.exp_pos _).le
    have key : ∀ j, (1 - (1 - Real.exp (-y j)))⁻¹ *
        ∑ r, (A j r : ℝ) * ν r * ∏ i, (1 - (1 - Real.exp (-y i))) ^ (A i r) =
        Real.exp (y j) * L j := by
      intro j
      simp only [sub_sub_cancel, hL]
      rw [Real.exp_neg, inv_inv]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    unfold KellyStochasticNetworks.ErlangFixedPoint StationarityConditions
    apply forall_congr'
    intro j
    rw [key j]
    obtain ⟨-, -, hbij, hU, -⟩ := utilization_wellDefined (C j) (hC j)
    have hρ0 : 0 ≤ Real.exp (y j) * L j := mul_nonneg (Real.exp_pos _).le (hL0 j)
    show 1 - Real.exp (-y j) = KellyStochasticNetworks.erlang (Real.exp (y j) * L j) (C j) ↔
      L j = U (y j) (C j)
    constructor
    · intro h
      have h1 : 1 - KellyStochasticNetworks.erlang (Real.exp (y j) * L j) (C j) =
          Real.exp (-y j) := by linarith
      have hf : -Real.log (1 - KellyStochasticNetworks.erlang (Real.exp (y j) * L j) (C j)) = y j := by
        rw [h1, Real.log_exp]; ring
      have := hU _ hρ0
      rw [hf, h1] at this
      rw [this, mul_comm (Real.exp (y j)), mul_assoc, ← Real.exp_add]
      simp
    · intro h
      obtain ⟨μ, hμ, hfμ⟩ := hbij.surjOn (show y j ∈ Set.Ici (0 : ℝ) from hy j)
      have hμ0 : (0 : ℝ) ≤ μ := hμ
      have hpos := one_sub_erlang_pos (C j) (hC j) μ hμ0
      have h1 : 1 - KellyStochasticNetworks.erlang μ (C j) = Real.exp (-y j) := by
        have : Real.log (1 - KellyStochasticNetworks.erlang μ (C j)) = -y j := by
          have := hfμ; simp only at this; linarith
        rw [← this, Real.exp_log hpos]
      have hUy := hU μ hμ0
      simp only at hfμ
      rw [hfμ, h1] at hUy
      have hμeq : μ = Real.exp (y j) * L j := by
        rw [h, hUy, mul_comm μ, ← mul_assoc, ← Real.exp_add]
        simp
      rw [← hμeq]
      linarith
