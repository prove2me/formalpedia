-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.causalTrace_runConsistent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:17.667464+00:00
-- url     : https://prove2.me/submissions/d6a46ec6-fdb7-427b-98ec-21834ca33f04

import Definitions.hex_3c.hex_be.Def_V7_Proofs_Stage6StrictDeterministic_Closure
import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
import Theorems.hex_a2.hex_68.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_take
import Theorems.hex_5c.hex_a6.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_get
import Theorems.hex_ef.hex_ca.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_exact
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_7f.hex_48.Thm_V7_Stage6StrictDeterministic_hardMinimizer_apply
import Theorems.hex_e8.hex_13.Thm_V7_Stage6StrictDeterministic_scalarPairingCLM_apply
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.hardMinimizer_apply
attribute [local simp] V7.Stage6StrictDeterministic.scalarPairingCLM_apply
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil



set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1)
    (hx0 : ∀ ω, (method ω).x0 = x0) (n : ℕ) (ω : Ω) :
    StrictRunConsistent (method ω) oracle (causalTrace method x0 oracle n ω) := by
  refine ⟨causalTrace_exact method x0 oracle n ω, ?_⟩
  intro t ht
  rw [causalTrace_get method x0 oracle n t (by simpa using ht) ω]
  simp only [O3.PairOracle.observe]
  rw [causalTrace_take method x0 oracle (Nat.le_of_lt (by simpa using ht)) ω]
  by_cases ht0 : t = 0
  · simp [causalQuery, ht0, hx0 ω]
  · simp [causalQuery, ht0]
end V7.Stage7StrictRandomizedExpected
