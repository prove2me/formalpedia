-- Prove2me | solution 1 for OptCorrEqEFG.encode_qbf_game
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:25:17.317457+00:00
-- url     : https://prove2.me/submissions/4c972c84-4dbf-43f6-9f33-8847bac6ed23

import Theorems.hex_98.hex_c2.Thm_OptCorrEqEFG_flat_threshold_correct
import Theorems.hex_4e.hex_92.Thm_OptCorrEqEFG_write_qbf_bits
open OptCorrEqEFG

theorem solution :
    ∃ f : QBFBackdoor.CNFInst → ThrInst,
      Nonempty (Turing.TM2ComputableInPolyTime QBFBackdoor.encCNF
        (fun x : ThrInst => x.val.encBool) f) ∧
      ∀ x, (dualGameFormula x).Represents (f x) := by
  classical
  have h (x : QBFBackdoor.CNFInst) := flat_threshold_correct (dualGameFormula x)
    (Nat.succ_pos _) (Nat.succ_pos _)
  let f (x : QBFBackdoor.CNFInst) : ThrInst :=
    ⟨(dualGameFormula x).flatThreshold,Classical.choose (h x)⟩
  obtain ⟨mach⟩ := write_qbf_bits
  exact ⟨f,⟨{mach with outputsFun := mach.outputsFun}⟩,fun x => Classical.choose_spec (h x)⟩
