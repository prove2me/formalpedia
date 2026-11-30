-- Prove2me | solution 1 for O3.anchorPrefixMethod_early_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:54:16.694479+00:00
-- url     : https://prove2.me/submissions/6ee02d45-7888-47db-a535-09cc79e98ab3

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
import Theorems.hex_ba.hex_5e.Thm_O3_anchorPrefixMethod_early_run
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (oracle : PairOracle d)
    (input : MethodInput d)
    (hsmall : lpNorm (conjugateExponent input.p)
      (oracle.gradient input.x0) ≤ input.eps) :
    ∃ result,
      (anchorPrefixMethod d).run oracle input 2 = some result ∧
      result.returned = input.x0 ∧
      result.queries = [oracle.observe input.x0] ∧
      result.callCount = 1 ∧
      TraceExact oracle result.queries ∧
      result.returnedWasQueried := by
  refine ⟨{ returned := input.x0, queries := [oracle.observe input.x0] },
    anchorPrefixMethod_early_run oracle input hsmall,
    rfl, rfl, ?_, ?_, ?_⟩
  · rfl
  · intro o ho
    simp only [List.mem_singleton] at ho
    subst o
    rfl
  · simp [RunResult.returnedWasQueried, PairOracle.observe]
end O3
