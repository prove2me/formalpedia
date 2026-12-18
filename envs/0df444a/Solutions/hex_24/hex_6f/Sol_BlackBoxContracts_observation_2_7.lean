-- Prove2me | solution 1 for BlackBoxContracts.observation_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:58:05.710132+00:00
-- url     : https://prove2.me/submissions/51d50c66-ebf6-4e3a-afe2-e6c305662347

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model

set_option autoImplicit false
open BlackBoxContracts

theorem solution {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (α : ι → ℝ) (D : PMF (Finset T))
    (hD : (Model.additive owner f c).IsCCE α D) :
    (Model.additive owner f c).IsDropoutStable α D := by
  intro i
  have h := hD i ∅ (Finset.empty_subset _)
  have h1 : ∀ S : Finset T, (Model.additive owner f c).others S i ∪
      (Model.additive owner f c).own S i = S := by
    intro S
    simp only [Model.others, Model.own, Model.additive]
    rw [Finset.union_comm]
    exact Finset.filter_union_filter_not_eq _ _
  simp only [h1, Finset.union_empty] at h
  simpa [Model.additive] using h
