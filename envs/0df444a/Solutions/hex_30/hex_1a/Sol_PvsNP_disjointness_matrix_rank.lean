-- Prove2me | solution 1 for PvsNP.disjointness_matrix_rank
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T19:56:06.191971+00:00
-- url     : https://prove2.me/submissions/fc0e97d8-6e34-4f5f-8031-db16b5a5d004

import Mathlib

set_option autoImplicit false

private theorem subset_sums_determine_zero {R I : Type*} [AddCommGroup R] [DecidableEq I]
    (f : Finset I → R) (zero : ∀ s : Finset I, (∑ t ∈ s.powerset, f t) = 0) :
    ∀ s : Finset I, f s = 0 := by
  intro s
  refine Finset.strongInductionOn s ?_
  intro s ih
  have self : s ∈ s.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  have preceding : (∑ t ∈ s.powerset.erase s, f t) = 0 := by
    apply Finset.sum_eq_zero
    intro t member
    have data := Finset.mem_erase.mp member
    exact ih t (ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp data.2, data.1⟩)
  have split := Finset.sum_erase_add (s := s.powerset) f self
  rw [preceding, zero_add, zero s] at split
  exact split

theorem solution {F I : Type*} [Field F] [Fintype I] [DecidableEq I] :
    (Matrix.of (fun s t : Finset I => if Disjoint s t then (1 : F) else 0)).rank =
      2 ^ Fintype.card I := by
  let D : Matrix (Finset I) (Finset I) F :=
    Matrix.of (fun s t : Finset I => if Disjoint s t then 1 else 0)
  have injective : Function.Injective D.mulVecLin := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    rw [LinearMap.ker_eq_bot']
    intro f hf
    apply funext
    apply subset_sums_determine_zero
    intro s
    have row := congrFun hf sᶜ
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, D, Matrix.of_apply,
      Pi.zero_apply] at row
    have condition (t : Finset I) : Disjoint sᶜ t ↔ t ⊆ s := by
      rw [← Finset.subset_compl_iff_disjoint_left, compl_compl]
    simp_rw [condition, ite_mul, one_mul, zero_mul] at row
    rw [← Finset.sum_filter] at row
    have setEq : Finset.univ.filter (fun t : Finset I => t ⊆ s) = s.powerset := by
      ext t
      simp
    rwa [setEq] at row
  change D.rank = _
  rw [Matrix.rank, LinearMap.finrank_range_of_inj injective, Module.finrank_pi]
  exact Fintype.card_finset

#print axioms solution
