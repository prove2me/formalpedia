-- Prove2me | solution 1 for MindUploadingTheory.functional_information_bound_attained
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T20:05:29.5515+00:00
-- url     : https://prove2.me/submissions/a8a89645-156d-4745-a639-02ac88062216

import Definitions.hex_a9.hex_91.Def_MUT_FunctionalInformation

open MindUploadingTheory

theorem solution
    {X C : Type} [Fintype X] [Fintype C] [DecidableEq C]
    (p : X → ℝ) (task : X → C) (hp : IsFiniteLaw p) :
    (∀ x, IsFiniteLaw (fun c => if task x = c then (1:ℝ) else 0)) ∧
    finiteMutualInformation p (fun x c => if task x = c then 1 else 0) =
      finiteEntropy (fun c => ∑ x, if task x = c then p x else 0) := by
  constructor
  · intro x
    constructor
    · intro c
      dsimp only
      split
      · exact zero_le_one
      · exact le_rfl
    · simp
  · let E (x : X) (c : C) : ℝ := if task x = c then 1 else 0
    let q (c : C) := ∑ x, if task x = c then p x else 0
    have hq (c : C) : finiteChannelOutput p E c = q c := by
      simp [finiteChannelOutput, E, q, mul_ite]
    have term (x : X) (c : C) :
        p x * E x c * Real.log (E x c / finiteChannelOutput p E c) =
        -(p x * E x c * Real.log (q c)) := by
      rw [hq]
      by_cases hc : task x = c
      · simp [E, hc, one_div, Real.log_inv]
      · simp [E, hc]
    change finiteMutualInformation p E = finiteEntropy q
    unfold finiteMutualInformation finiteEntropy
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c _
    simp_rw [term]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← hq c]
    rfl
