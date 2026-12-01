-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LC.commute_casimir_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T23:28:00.733418+00:00
-- url     : https://prove2.me/submissions/44dda88c-d97e-4998-a76c-88d5d229b7c2

import Definitions.hex_e3.hex_a6.Def_Formalism_PieriBlockIdeals_StatementLC
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_cb.hex_95.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PermutationWeightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample

theorem solution {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P]
    [Fintype R] {n : ℕ} (EM : R → R → Module.End k M) (T : Module.End k (Tens R P M n))
    (h0 : ∀ a b, Commute T (onM k (EM a b))) : Commute T (Cas k EM 0) := by
  have hD : ∀ b b' : R, Dpart k EM 0 b b' = onM k (EM b b') (P := P) (n := n) := by
    intro b b'
    unfold Dpart
    have : (Finset.univ.filter (fun s : Fin n => s.val < 0)) = ∅ := by
      ext s; simp
    rw [this, Finset.sum_empty, add_zero]
  unfold Cas
  refine Commute.sum_right _ _ _ fun b _ => Commute.sum_right _ _ _ fun b' _ => ?_
  rw [hD, hD]
  exact (h0 b b').mul_right (h0 b' b)

