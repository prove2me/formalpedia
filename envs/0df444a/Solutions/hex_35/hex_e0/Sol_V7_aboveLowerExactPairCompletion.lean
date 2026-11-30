-- Prove2me | solution 1 for V7.aboveLowerExactPairCompletion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:59:32.721463+00:00
-- url     : https://prove2.me/submissions/196d9730-1c6d-4069-875d-797dc8e78fa1

import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Theorems.hex_f5.hex_6f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_convex_oneLipschitz
import Theorems.hex_a2.hex_f9.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_final_eq_at_nearby_query

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
namespace _root_.V7
theorem _root_.solution : AboveLowerExactPairCompletionStatement := by
  intro p hp d T data hassum t ht
  rcases hassum with
    ⟨hp', hd, hT, hTd, hx0, hkernel, hDelta, hdelta, hchi, hbeta,
      hqueries, hsteps, hcompletedValue, hcompletedGradient⟩
  have hpOne : 1 ≤ p := by linarith
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hDeltaPos : 0 < data.Delta := by
    rw [hDelta]
    exact Real.rpow_pos_of_pos hTreal _
  have hdeltaPos : 0 < data.delta := by
    rw [hdelta]
    positivity
  have hchiPos : 0 < data.chi := by
    rw [hchi]
    positivity
  have hdeltachi : data.delta = 2 * data.chi := by
    rw [hchi]
    ring
  have hlast : T - 1 < T := by omega
  let shortSteps : ∀ s < T,
      (data.xi s = 1 ∨ data.xi s = -1) ∧ ResistingMaximumAt data s :=
    fun s hs => ⟨(hsteps s hs).2.2.2.1, (hsteps s hs).2.2.2.2.2.1⟩
  have hpartialLast := partialH_convex_oneLipschitz data hpOne hlast shortSteps
    (hsteps (T - 1) hlast).2.2.2.2.2.2.1
  have hpartialT := partialH_convex_oneLipschitz data hpOne ht shortSteps
    (hsteps t ht).2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hlocal, -⟩ := hkernel
  have hsmoothObserve := hlocal data.chi hchiPos
    (data.partialH (T - 1)) (data.partialH t)
    hpartialLast.1 hpartialLast.2 hpartialT.1 hpartialT.2 (data.queries t)
    (fun v hv => partialH_final_eq_at_nearby_query data hpOne hT hdeltaPos
      hdeltachi hsteps ht v hv)
  have hsmoothValue := congrArg O3.Observation.value hsmoothObserve
  have hsmoothGradient := congrArg O3.Observation.gradient hsmoothObserve
  change (data.kernel.smooth data.chi (data.partialH (T - 1))).value
      (data.queries t) =
    (data.kernel.smooth data.chi (data.partialH t)).value
      (data.queries t) at hsmoothValue
  change (data.kernel.smooth data.chi (data.partialH (T - 1))).gradient
      (data.queries t) =
    (data.kernel.smooth data.chi (data.partialH t)).gradient
      (data.queries t) at hsmoothGradient
  change (⟨data.queries t, data.completedOracle.value (data.queries t),
      data.completedOracle.gradient (data.queries t)⟩ : O3.Observation d) =
    ⟨data.queries t, (data.partialOracle t).value (data.queries t),
      (data.partialOracle t).gradient (data.queries t)⟩
  rw [O3.Observation.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hcompletedValue, (hsteps t ht).2.2.2.2.2.2.2.1]
    exact congrArg (fun z : ℝ => data.beta * z) hsmoothValue
  ·
    rw [hcompletedGradient, (hsteps t ht).2.2.2.2.2.2.2.2]
    exact congrArg (fun z : Point d => data.beta • z) hsmoothGradient
end _root_.V7
end V7.Stage5AboveTwoLowerS5A2Envelope
