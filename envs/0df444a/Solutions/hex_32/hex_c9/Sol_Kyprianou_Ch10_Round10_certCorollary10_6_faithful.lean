-- Prove2me | solution 1 for Kyprianou.Ch10.Round10.certCorollary10_6_faithful
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T18:24:50.329333+00:00
-- url     : https://prove2.me/submissions/abcaacb2-0704-4ca5-a8f6-b289ac240116

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_1c.hex_d2.Thm_Kyprianou_Ch10_result_10_6_v2

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10.StageD (extinctionProbability MechanismGrows GreyAtInfinity)
-- CARD-PREAMBLE-END

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.HasBranching Y →
        Kyprianou.Ch10.HasPathMarkov Y →
        Kyprianou.Ch10.HasCadlagPaths Y →
        Kyprianou.Ch10.StageD.corollary10_6_source_type Y T := by
  intro Ω m Y T hB hM hCd
  exact Kyprianou.Ch10.result_10_6_v2 Ω m Y T hM hCd
