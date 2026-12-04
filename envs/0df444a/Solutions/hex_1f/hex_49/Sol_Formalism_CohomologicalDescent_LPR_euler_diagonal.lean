-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LPR.euler_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:48:58.305613+00:00
-- url     : https://prove2.me/submissions/31ad1440-b983-4120-b6fb-289e31f6d9c4

import Definitions.hex_6f.hex_64.Def_Formalism_PieriBlockIdeals_StatementLPR
import Definitions.hex_f9.hex_93.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PieriGenerated
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Definitions.hex_1b.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_IrreducibleGeneration
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LPR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample Formalism.CohomologicalDescent.LP Formalism.CohomologicalDescent.LR
namespace Formalism.CohomologicalDescent.LPR
theorem _root_.solution : EulerDiag := by
  intro r n a
  classical
  have hsum : ∀ m : Fin r × Fin n →₀ ℕ, ∑ i ∈ m.support.filter (fun i => i.1 = a), m i = ∑ s, m (a, s) := by
    intro m
    rw [Finset.sum_filter]
    rw [Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by
      rw [show m i = 0 from by simpa using hi]
      simp)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have key : ∀ (m : Fin r × Fin n →₀ ℕ) (c : ℚ),
      der r n a a (monomial m c) = ((∑ s, m (a, s) : ℕ) : ℚ) • monomial m c := by
    intro m c
    unfold der
    rw [MvPolynomial.mkDerivation_monomial, Finsupp.sum]
    have hterm : ∀ i ∈ m.support, (monomial (m - Finsupp.single i 1)) ((m i : ℕ) : ℚ) •
        (if i.1 = a then (X (a, i.2) : MvPolynomial (Fin r × Fin n) ℚ) else 0) =
        if i.1 = a then monomial m ((m i : ℚ)) else 0 := by
      intro i hi
      split_ifs with h
      · rw [smul_eq_mul, show (a, i.2) = i from Prod.ext h.symm rfl, X, monomial_mul, mul_one,
          tsub_add_cancel_of_le]
        exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
      · rw [smul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← map_sum (monomial m), smul_monomial, smul_monomial,
      smul_eq_mul, smul_eq_mul]
    congr 1
    rw [mul_comm, ← hsum m]
    push_cast
    rfl
  rw [eq_top_iff]
  intro p _
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  apply Submodule.mem_iSup_of_mem (((∑ s, m (a, s) : ℕ) : ℚ))
  rw [Module.End.mem_eigenspace_iff]
  exact key m _
end Formalism.CohomologicalDescent.LPR
