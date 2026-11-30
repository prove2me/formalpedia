-- Prove2me | solution 1 for PeterfalviProblem.not_hypothesisB_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:04:02.334889+00:00
-- url     : https://prove2.me/submissions/ac9f60b3-945c-4613-94e4-069104a52c9f

import Definitions.hex_27.hex_16.Def_PeterfalviProblem_Proof_Endgame
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Definitions.hex_7f.hex_61.Def_PeterfalviProblem_Main
import Theorems.hex_00.hex_b2.Thm_PeterfalviProblem_HypothesisB_nonempty_witness
import Theorems.hex_1f.hex_b9.Thm_PeterfalviProblem_false_of_witness


set_option autoImplicit false
open PeterfalviProblem
namespace PeterfalviProblem
theorem _root_.solution (q : ℕ) (hq : q.Prime) (hA : ¬ q ∣ 3 - 1) (G : Type*) [Group G] :
    ¬ HypothesisB 3 q G := by
  intro hB
  obtain ⟨data⟩ := hB.nonempty_witness hq hA
  exact false_of_witness data rfl
end PeterfalviProblem
