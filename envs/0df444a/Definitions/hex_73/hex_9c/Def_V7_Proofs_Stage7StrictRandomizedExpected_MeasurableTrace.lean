-- Prove2me | Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
-- name    : V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:22:51.1773+00:00
-- url     : https://prove2.me/theorems/739ca25e-67b7-49b4-bfce-151aa499a478
-- title:
--   Measurable Trace
-- statement:
--   Definitions and structural lemmas for Measurable Trace, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/MeasurableTrace.lean

import Definitions.hex_3c.hex_be.Def_V7_Proofs_Stage6StrictDeterministic_Closure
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
namespace V7.Stage7StrictRandomizedExpected
def causalQuery {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (ω : Ω) (t : ℕ) (trace : StrictTranscript) : StrictPoint :=
  if t = 0 then x0 else (method ω).nextQuery trace
noncomputable def causalTrace {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) : ℕ → Ω → StrictTranscript
  | 0 => fun _ => []
  | n + 1 => fun ω =>
      let trace := causalTrace method x0 oracle n ω
      trace ++ [oracle.observe (causalQuery method x0 ω n trace)]
@[simp] theorem causalTrace_zero {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (ω : Ω) :
    causalTrace method x0 oracle 0 ω = [] := rfl
theorem causalTrace_succ {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (n : ℕ) (ω : Ω) :
    causalTrace method x0 oracle (n + 1) ω =
      causalTrace method x0 oracle n ω ++
        [oracle.observe (causalQuery method x0 ω n
          (causalTrace method x0 oracle n ω))] := rfl
@[simp] theorem causalTrace_length {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (n : ℕ) (ω : Ω) :
    (causalTrace method x0 oracle n ω).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [causalTrace_succ, ih]
end V7.Stage7StrictRandomizedExpected


