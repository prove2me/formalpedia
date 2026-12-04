-- Prove2me | solution 1 for almost_nav_theorem4_sampling_step
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:50:40.720912+00:00
-- url     : https://prove2.me/submissions/192faef5-78a4-4fd9-b136-3c92d716f7c2

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

lemma almostnav_sum_half_pow {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) (w : ℕ) :
    ∑ f : Fin w → V, ((1:ℝ)/2) ^ (Finset.univ.filter fun i => f i ∈ U).card
      = ((Fintype.card V : ℝ) - U.card / 2) ^ w := by
  have h1 : ∀ f : Fin w → V, ((1:ℝ)/2) ^ (Finset.univ.filter fun i => f i ∈ U).card
      = ∏ i, (if f i ∈ U then (1:ℝ)/2 else 1) := by
    intro f; rw [Finset.prod_ite]; simp
  simp_rw [h1]
  have h3 := (Finset.prod_univ_sum (fun _ : Fin w => (Finset.univ : Finset V))
    (fun (_ : Fin w) (v : V) => if v ∈ U then (1:ℝ)/2 else 1)).symm
  rw [Fintype.piFinset_univ] at h3
  rw [h3]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h2 : ∀ v : V, (if v ∈ U then (1:ℝ)/2 else 1) = 1 - (if v ∈ U then (1:ℝ)/2 else 0) := by
    intro v; split_ifs <;> norm_num
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem]
  simp
  ring

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (γ δ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hU : (1 - γ) * (Fintype.card V : ℝ) < U.card) (w : ℕ)
    (hw : 16 * Real.log ((Fintype.card V : ℝ) / δ) / (1 - γ) ≤ (w : ℝ)) :
    (((Finset.univ : Finset (Fin w → V)).filter fun f =>
        ((Finset.univ.filter fun i => f i ∈ U).card : ℝ) ≤ (1 - γ) * w / 2).card : ℝ)
      ≤ δ / (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ w := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  set p : ℝ := 1 - γ with hp_def
  have hp : 0 < p := by linarith
  have hu_le : (U.card : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast Finset.card_le_univ U
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hn : 0 < n := by nlinarith
  have hn1 : 1 ≤ n := by
    have : 0 < Fintype.card V := by rw [hn_def] at hn; exact_mod_cast hn
    rw [hn_def]; exact_mod_cast this
  set θ : ℝ := Real.log 2 with hθ
  have hθ0 : 0 ≤ θ := Real.log_nonneg (by norm_num)
  have hθ1 : θ < 0.7 := by have := Real.log_two_lt_d9; linarith
  have hexpθ : Real.exp (-θ) = 1/2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  set C : ℝ := Real.exp (θ * (p * w / 2)) with hC
  -- Markov step
  have hmark : (((Finset.univ : Finset (Fin w → V)).filter fun f =>
        ((Finset.univ.filter fun i => f i ∈ U).card : ℝ) ≤ p * w / 2).card : ℝ)
      ≤ C * ((n : ℝ) - U.card / 2) ^ w := by
    rw [← almostnav_sum_half_pow, Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum (g := fun f : Fin w → V =>
      C * ((1:ℝ)/2) ^ (Finset.univ.filter fun i => f i ∈ U).card) ?_) ?_
    · intro f hf
      simp only [Finset.mem_filter] at hf
      rw [← hexpθ, ← Real.exp_nat_mul, hC, ← Real.exp_add, Nat.cast_one]
      apply Real.one_le_exp
      nlinarith [hf.2]
    · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro f _ _
      positivity
  refine le_trans hmark ?_
  -- final estimate
  have hbase0 : 0 ≤ n - U.card / 2 := by linarith
  have hbase : n - U.card / 2 ≤ n * Real.exp (-(p / 2)) := by
    have := Real.add_one_le_exp (-(p / 2))
    nlinarith
  have hpow : (n - U.card / 2) ^ w ≤ n ^ w * Real.exp (-(p / 2)) ^ w := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hbase0 hbase w
  rw [← Real.exp_nat_mul] at hpow
  set L : ℝ := Real.log (n / δ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; nlinarith)
  have hpw : 16 * L ≤ p * w := by
    rw [div_le_iff₀ hp] at hw; linarith
  have hδn : δ / n = Real.exp (-L) := by
    rw [Real.exp_neg, hL, Real.exp_log (by positivity), inv_div]
  have hCw : C * Real.exp (w * -(p / 2)) ≤ δ / n := by
    rw [hδn, hC, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc C * (n - U.card / 2) ^ w ≤ C * (n ^ w * Real.exp (w * -(p / 2))) := by
        gcongr
    _ = (C * Real.exp (w * -(p / 2))) * n ^ w := by ring
    _ ≤ δ / n * n ^ w := by gcongr
