-- Prove2me | solution 1 for V7.Stage1E03.fullShape_failure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:22:44.831518+00:00
-- url     : https://prove2.me/submissions/e84d1d9e-2fa4-46ec-b2c5-b6182472acff

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness

set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable
namespace V7.Stage1E03
theorem _root_.solution {inst : PositiveInstance 2 d x0}
    {eps M : ℝ} {n : ℕ} {report : TrialReport d}
    (hshape : FullReportShape inst eps M n report)
    {failed : ObservableGuardCheck d} (hout : report.outcome = .scale failed) :
    FailureLedger 2 M report failed := by
  rcases hshape with hA | hI | hT | hS | hR
  · rcases hA with ⟨r, hr, g, hledger, rest⟩
    have heq : g = failed := by
      rw [hledger.1] at hout
      injection hout
    subst g
    exact hledger
  · rcases hI with ⟨g, hledger, rest⟩
    have heq : g = failed := by rw [hledger.1] at hout; injection hout
    subst g
    exact hledger
  · rcases hT with ⟨g, hledger, rest⟩
    have heq : g = failed := by rw [hledger.1] at hout; injection hout
    subst g
    exact hledger
  · rcases hS with ⟨terminal, hs, rest⟩
    rw [hs] at hout
    cases hout
  · rcases hR with ⟨terminal, hr, rest⟩
    rw [hr] at hout
    cases hout
end V7.Stage1E03
