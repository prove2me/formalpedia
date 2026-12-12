-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_text_init
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T08:15:06.345555+00:00
-- url     : https://prove2.me/submissions/7fe7bc0f-e91f-4beb-b7b5-e7e114578d7e

import Definitions.hex_cb.hex_b4.Def_DynApproxIdx_Main_NativeParseLevelsTextInit

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsTextInit DynApproxIdx.Main.NativeEditFringes

theorem solution : DynApproxIdx.Main.NativeParseLevelsTextInit.Spec := by
  intro H ops decs j hj
  have h : ∀ j, emptyTextAt ops j = [] := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
        cases hOp : ops j <;>
          simp [emptyTextAt, FragmentPass.apply, hOp, ih, runLevel, halfLevel, parseRuns]
  rw [h j]
  simp [NativeEditFringes.sequence, DualPatchFringes.form]

