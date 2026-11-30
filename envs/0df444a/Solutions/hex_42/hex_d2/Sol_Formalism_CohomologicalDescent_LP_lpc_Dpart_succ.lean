-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lpc_Dpart_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:39:06.992143+00:00
-- url     : https://prove2.me/submissions/16cb9062-8be4-490e-9acd-ad3e7f3db4e0

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable (K : Type*) {R P M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P] {n : ℕ}
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution (EM : R → R → Module.End K M) (j : ℕ) (a b : R) :
    (Dpart K EM (j + 1) a b : Module.End K (Tens R P M n)) = Dpart K EM j a b + epsY K n j a b := by
  unfold Dpart
  rw [add_assoc]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  have key : ∀ s : Fin n, (if s.val < j + 1 then unitY K s a b else 0 : Module.End K (Tens R P M n)) =
      (if s.val < j then unitY K s a b else 0) + (if s.val = j then unitY K s a b else 0) := by
    intro s
    rcases lt_trichotomy s.val j with h | h | h
    · have h1 : s.val < j + 1 := by omega
      have h3 : ¬ s.val = j := by omega
      simp [h, h1, h3]
    · simp [h]
    · have h1 : ¬ s.val < j + 1 := by omega
      have h2 : ¬ s.val < j := by omega
      have h3 : ¬ s.val = j := by omega
      simp [h1, h2, h3]
  rw [Finset.sum_congr rfl (fun s _ => key s), Finset.sum_add_distrib]
  congr 1
  unfold epsY
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j, h⟩ : Fin n)]
    · simp
    · intro s _ hs
      rw [if_neg]
      intro e
      exact hs (Fin.ext e)
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro s _
    rw [if_neg]
    have := s.2
    omega
end Formalism.CohomologicalDescent.LP
