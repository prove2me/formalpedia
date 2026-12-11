-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_aligned_plan
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T16:16:18.111822+00:00
-- url     : https://prove2.me/submissions/4ecfcfaa-6ebd-4700-817d-45b01dd86574

import Definitions.hex_d6.hex_1a.Def_DynApproxIdx_Main_NativeParseLevelsAlignedPlan
import Theorems.hex_ed.hex_d4.Thm_DynApproxIdx_Main_native_decode_measured_edit_tree

open DynApproxIdx.Main.NativeParseLevelsAlignedPlan
open DynApproxIdx.Main.NativeParseLevelsSoundAdvance (ImageWithSound)
open DynApproxIdx.Main.NativeParseLevelsSound (Family)
open DynApproxIdx.Main.NativeExecuteEditLayer (Plan)
open DynApproxIdx.Main.NativeEditLayerMeaning (Aligned)
open DynApproxIdx.Main.MeasuredSequence (Sound)
open DynApproxIdx.Main.OrderedNameTable (orderOps)

theorem solution : DynApproxIdx.Main.NativeParseLevelsAlignedPlan.Spec := by
  intro ops arenas D H top U rows xs dones decs names s j p edit image hj hop horiginal hdecode
    hcut hold hnew hbefore hremove hrows
  rcases image with ⟨_, hsound⟩
  have oldSound : Sound orderOps p.current.original := by
    rw [horiginal]
    exact hsound j hj
  have decoded := (DynApproxIdx.Main.native_decode_measured_edit_tree).1 p p.current.original oldSound
  rcases decoded with ⟨hSound, hFlatten⟩
  refine ⟨?_, hFlatten, hcut, hold, hnew, hbefore, hremove, hrows⟩
  simpa [hop] using hSound
