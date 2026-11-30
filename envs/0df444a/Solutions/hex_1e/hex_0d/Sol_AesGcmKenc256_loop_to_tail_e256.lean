-- Prove2me | solution 1 for AesGcmKenc256.loop_to_tail_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:36:21.782936+00:00
-- url     : https://prove2.me/submissions/dabb8e00-09d3-45f2-97a1-c267efd9fadc

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000
import Theorems.hex_c9.hex_ae.Thm_AesGcmKenc256_after_loop_e256
import Theorems.hex_e1.hex_68.Thm_AesGcmKenc256_loop_run_e256

section
-- module Solutions.AesGcmKencC256.Fw_Exec
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj

theorem Steps.trans' {p : Program} {a b c : State} (h1 : Steps p a b) (h2 : Steps p b c) :
    Steps p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact Steps.step h (ih h2)

theorem Reach.steps {p : Program} {s s' : State} {Q : State → Prop} (h1 : Steps p s s')
    (h : Reach p s' Q) : Reach p s Q := by
  obtain ⟨sf, hst, hq⟩ := h
  exact ⟨sf, Steps.trans' h1 hst, hq⟩

theorem Reach.trans {p : Program} {s : State} {M Q : State → Prop} (h : Reach p s M)
    (hq : ∀ s, M s → Reach p s Q) : Reach p s Q := by
  obtain ⟨sf, hst, h⟩ := h; exact Reach.steps hst (hq _ h)

/-! ## Loops -/

end AesGcmFw
end

section
-- module Solutions.AesGcmKencC256.Kenc256_Loop
/-! # The main loop of the 256-bit encrypt kernel and the segment after it

`body_step` (one iteration, `+0x390 … +0x7f4`), `loop_run` (from `+0x390` to `+0x7f8`),
`after_loop` (`+0x7f8 … +0xbe0`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- From the loop entry at `+0x390` to the tail at `+0xbe0`. -/
theorem loop_to_tail_e256_oai (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {s : State}
    {k : Nat} (I : At pl ex g m0 1176 k s) (h8 : 8 ∣ k) (hk : k < 8 * g.B) :
    Reach (P pl ex) s (AtTail pl ex g m0 (8 * g.B)) :=
  Reach.trans (loop_run_e256 hP L I h8 hk) fun _ I' =>
    after_loop_e256 hP L I' (by unfold LG.B at hk ⊢; omega)

end

end AesGcmKenc256
end

theorem solution : type_of% @AesGcmKenc256.loop_to_tail_e256_oai := @AesGcmKenc256.loop_to_tail_e256_oai
