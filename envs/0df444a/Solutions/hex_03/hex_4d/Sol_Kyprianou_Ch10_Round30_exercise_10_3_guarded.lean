-- Prove2me | solution 1 for Kyprianou.Ch10.Round30.exercise_10_3_guarded
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T09:46:30.970787+00:00
-- url     : https://prove2.me/submissions/46f1f069-432d-437c-932b-765640ff5ca4

import Definitions.hex_e6.hex_6d.Def_Kyprianou_Ch10_Round30
import Definitions.hex_e1.hex_9f.Def_Kyprianou_Ch10_Core05
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_ba.hex_bf.Thm_Kyprianou_Ch10_Draft_exercise_10_3_i
import Theorems.hex_21.hex_69.Thm_Kyprianou_Ch10_Draft_exercise_10_3_iv
import Theorems.hex_c0.hex_23.Thm_Kyprianou_Ch10_Exercise103Repair_exercise_10_3_critical_regular
import Theorems.hex_28.hex_32.Thm_Kyprianou_Ch10_Draft_exercise_10_3_iii_repaired

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The guarded Exercise 10.3 of Kyprianou (2006), Chapter 10.

Each conjunct is a published Proved card:

* part (i) is `Kyprianou.Ch10.Draft.exercise_10_3_i`;
* part (ii) is `Kyprianou.Ch10.Exercise103Repair.exercise_10_3_critical_regular`,
  the critical regular reading of the escape statement, which adds the
  almost-sure right-continuity of the population path under the tilted law
  and the growth of the mechanism;
* part (iii) is `Kyprianou.Ch10.Draft.exercise_10_3_iii_repaired`, which
  asserts the Bochner identity of clause (A) only under `FiniteXLogX T`,
  because without that hypothesis the identity is false;
* part (iv) is `Kyprianou.Ch10.Draft.exercise_10_3_iv`.

The published parent `certExercise10_3` is not discharged and is not retired:
part (ii) is not derivable from its own hypotheses and part (iii) clause (A) is
false as printed.  This card states the guarded reading that is machine
checked, and the deviation is recorded in the natural-language statement. -/
theorem solution : Kyprianou.Ch10.Round30.certExercise10_3_v2 := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y T rho hB hM hCd hCons hT hRho hrho hk hderiv hG
  refine ⟨
    (fun hB2 hM2 hCd2 hCons2 hT2 hRho2 hrho2 hk2 hderiv2 hG2 =>
      Kyprianou.Ch10.Draft.exercise_10_3_i Ω m Y T rho hB2 hM2 hCd2 hCons2 hT2 hRho2
        hrho2 hk2 hderiv2 hG2),
    ?_,
    ?_,
    (fun hB2 hM2 hCd2 hCons2 hT2 hRho2 hrho2 hk2 hderiv2 hG2 =>
      Kyprianou.Ch10.Draft.exercise_10_3_iv Ω m Y T rho hB2 hM2 hCd2 hCons2 hT2 hRho2
        hrho2 hk2 hderiv2 hG2)⟩
  · intro hB2 hM2 hCd2 hCons2 hT2 hRho2 hrho2 hk2 hderiv2 hG2 hzero hgrow x hx C hC hRC
    have hcrit : HasRightSlope (Mechanism.psi T) (0 : EReal) := by
      simpa [hzero] using hRho2
    have hC0 : Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y 0 x C := by
      simpa [hzero] using hC
    have hG2' : Kyprianou.Ch10.StageD.GreyAtInfinity T := by
      rcases hG2 with ⟨a, ha, h⟩
      refine ⟨a, ha, ?_⟩
      have hfun : (fun s : ℝ => Kyprianou.Ch10.StageD.inversePositiveMechanism T
          (Real.toNNReal s)) =
          (fun s : ℝ => (if 0 < Mechanism.psi T (Real.toNNReal s) then
              ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s)) else (⊤ : Mass))) := by
        funext s
        by_cases hp : Mechanism.psi T (Real.toNNReal s) ≤ 0
        · have hn : ¬(0 < Mechanism.psi T (Real.toNNReal s)) := not_lt_of_ge hp
          simp [Kyprianou.Ch10.StageD.inversePositiveMechanism, hp, hn]
        · have hpos : 0 < Mechanism.psi T (Real.toNNReal s) := lt_of_not_ge hp
          simp [Kyprianou.Ch10.StageD.inversePositiveMechanism, hp, hpos]
      simpa [hfun] using h
    exact Kyprianou.Ch10.Exercise103Repair.exercise_10_3_critical_regular Y T hB2 hM2 hCd2
      hT2 hk2 hcrit hgrow hG2' x hx C hC0 hRC
  · intro hB2 hM2 hCd2 hCons2 hT2 hRho2 hrho2 hk2 hderiv2 hG2
    exact Kyprianou.Ch10.Draft.exercise_10_3_iii_repaired Ω m Y T rho hB2 hM2 hCd2 hCons2 hT2
      hRho2 hrho2 hk2 hderiv2 hG2
