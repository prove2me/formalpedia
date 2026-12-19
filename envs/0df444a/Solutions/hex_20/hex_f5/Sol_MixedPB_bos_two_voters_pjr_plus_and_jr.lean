-- Prove2me | solution 1 for MixedPB.bos_two_voters_pjr_plus_and_jr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:59:42.811784+00:00
-- url     : https://prove2.me/submissions/c9f320dc-2b90-4642-b933-2d76d3c88102

import Theorems.hex_18.hex_d3.Thm_MixedPB_ejr_plus_implies_pjr_plus_implies_jr
import Theorems.hex_46.hex_51.Thm_MixedPB_bos_two_voters_ejr_plus
set_option autoImplicit false
open MixedPB

theorem solution {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance 2 P) (Q : Finset P)
    (hQ : IsBOSOutcome I I.budget (fun _ => I.budget / 2) ∅ Q) :
    (∀ N' : Finset (Fin 2), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
        (N'.card : ℝ) * I.budget / (2 : ℕ)
          < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p) ∧
    (∀ N' : Finset (Fin 2), N'.Nonempty → (∀ i ∈ N', I.approvals i ∩ Q = ∅) →
        ∀ p ∈ commonApproved I N' \ Q, (N'.card : ℝ) * I.budget / (2 : ℕ) < I.cost p) := by
  have h := ejr_plus_implies_pjr_plus_implies_jr I 1 Q
  have hpjr := h.1 (bos_two_voters_ejr_plus I Q hQ)
  have hjr := h.2 hpjr
  refine ⟨fun N' hN' p hp => ?_, fun N' hN' hN p hp => ?_⟩
  · simpa using hpjr N' hN' p hp
  · simpa using hjr N' hN' hN p hp
