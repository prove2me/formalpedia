-- Prove2me | solution 1 for Besicovitch.Example.tendsto_sum_Ioc_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:01.667164+00:00
-- url     : https://prove2.me/submissions/6192e16c-3692-43d2-8272-020fbb594ce1

module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SumOverResidueClass
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion

set_option autoImplicit false
@[expose] public section
public section
open Filter Finset Topology
open Besicovitch Besicovitch.Example
variable {u a e : ℕ → ℝ}
namespace Besicovitch.Example
theorem _root_.solution (ha : ∀ n, 0 ≤ a n)
    (hasum : Tendsto (fun n ↦ ∑ k ∈ range n, a k) atTop atTop) (N : ℕ) :
    Tendsto (fun n ↦ ∑ k ∈ Ioc N n, a k) atTop atTop := by
  have hsplit : ∀ n, N ≤ n →
      ∑ k ∈ Ioc N n, a k = ∑ k ∈ range (n + 1), a k - ∑ k ∈ range (N + 1), a k := by
    intro n hn
    have hIoc : Ioc N n = Ico (N + 1) (n + 1) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hIoc, Finset.sum_Ico_eq_sub _ (by omega)]
  have h1 : Tendsto (fun n ↦ ∑ k ∈ range (n + 1), a k - ∑ k ∈ range (N + 1), a k)
      atTop atTop := by
    have h0 : Tendsto (fun n ↦ ∑ k ∈ range (n + 1), a k) atTop atTop :=
      hasum.comp (tendsto_add_atTop_nat 1)
    have := tendsto_atTop_add_const_right atTop (-∑ k ∈ range (N + 1), a k) h0
    exact this.congr fun n ↦ (sub_eq_add_neg _ _).symm
  exact h1.congr' ((eventually_ge_atTop N).mono fun n hn ↦ (hsplit n hn).symm)
end Besicovitch.Example
