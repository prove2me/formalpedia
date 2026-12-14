-- Prove2me | solution 1 for GlobalTheory.T.totalDegree_le_of_mem_dualWeylLattice
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:52:22.624734+00:00
-- url     : https://prove2.me/submissions/b7b4733e-d984-491f-a530-b45ca2d9cb02

import Mathlib
import Definitions.hex_89.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfMemDualWeylLattice
import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_10.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfMemDualWeylLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option maxHeartbeats 1000000

theorem solution : ∀ (O : Type) [CommRing O] (N : ℕ) (ν : Fin N → ℕ) (f : MvPolynomial (Fin N × Fin N) O), f ∈ dualWeyl O N N ν → f.totalDegree ≤ ∑ a, ν a := by
  intro O _ N ν f hf
  have hw : f.IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.colW N N) ν :=
    (Submodule.mem_inf.1 hf).1
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun d hd => ?_
  have hwd := hw (MvPolynomial.mem_support_iff.1 hd)
  rw [← hwd, Finsupp.weight_apply]
  apply le_of_eq
  simp only [Finsupp.sum]
  symm
  calc ∑ a, (∑ i ∈ d.support, d i • Formalism.GradedWeylDivisibility.colW N N i) a
      = ∑ a, ∑ i ∈ d.support, d i * Formalism.GradedWeylDivisibility.colW N N i a := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_apply]
        rfl
    _ = ∑ i ∈ d.support, ∑ a, d i * Formalism.GradedWeylDivisibility.colW N N i a := Finset.sum_comm
    _ = ∑ i ∈ d.support, d i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum]
        simp only [Formalism.GradedWeylDivisibility.colW]
        rw [Finset.sum_pi_single']
        simp only [Finset.mem_univ, if_true, _root_.mul_one]
