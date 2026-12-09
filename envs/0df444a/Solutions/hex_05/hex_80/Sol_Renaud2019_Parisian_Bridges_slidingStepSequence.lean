-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.slidingStepSequence
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:07:59.086069+00:00
-- url     : https://prove2.me/submissions/9b0d1167-fcc9-446e-a3ff-0aabd6eb8047

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed

open Set Filter
open scoped Topology
set_option autoImplicit false


theorem solution (A : ℝ → ℝ → Prop)
    (hA : ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), A ε h) :
    ∃ h ε : ℕ → ℝ, (∀ n, 0 < h n ∧ h n ≤ 1) ∧ Tendsto h atTop (𝓝 0) ∧
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ n, A (ε n) (h n) := by
  have hex : ∀ n : ℕ, ∃ h : ℝ, h ∈ Set.Ioc 0 (1/((n:ℝ)+1)) ∧ A (1/((n:ℝ)+1)) h := fun n =>
    (Filter.Eventually.and (Ioc_mem_nhdsGT (Nat.one_div_pos_of_nat (n := n))) (hA _ Nat.one_div_pos_of_nat)).exists
  choose h hh using hex
  have hle : ∀ n : ℕ, 1/((n:ℝ)+1) ≤ 1 := fun n => by
    have := (n.cast_nonneg : (0:ℝ) ≤ n)
    rw [div_le_one (by linarith)]; linarith
  refine ⟨h, fun n => 1/((n:ℝ)+1), fun n => ⟨(hh n).1.1, (hh n).1.2.trans (hle n)⟩, ?_,
    fun n => Nat.one_div_pos_of_nat, tendsto_one_div_add_atTop_nhds_zero_nat, fun n => (hh n).2⟩
  exact squeeze_zero (fun n => (hh n).1.1.le) (fun n => (hh n).1.2) tendsto_one_div_add_atTop_nhds_zero_nat
#print axioms solution
