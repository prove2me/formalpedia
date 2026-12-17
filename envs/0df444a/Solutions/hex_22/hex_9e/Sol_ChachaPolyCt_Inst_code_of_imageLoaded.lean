-- Prove2me | solution 1 for ChachaPolyCt.Inst.code_of_imageLoaded
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:34.501811+00:00
-- url     : https://prove2.me/submissions/76e6bcd0-7f7a-4d80-a1a2-4f2485d69d4b

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

section
section
/-!
# Instance layer, part A: the loaded image, the shared environment, the static layout

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about `ImageLoaded`, code at
`0x1001000`, `EnvOk`/`EnvKept`, the image's fixed static regions and the return-site table.
Lifted from q770 (Env), q772 (Common), q789 (Compose, SealErrBase), q793, q794 (Bridge) and
q812 (Wrap, Calloc4, ReallocC, Frame2, AllocMetaV3_A, Realloc3W).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## Helpers -/

theorem h_len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem h_getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-! ## Layout facts -/

/-! ## Return sites -/

/-! ## Code and the loaded image -/

theorem code_of_imageLoaded_dev {s : State} (h : ImageLoaded s) :
    Arm64Ct.CodeAt s.mem 0x1001000#64 scriptElfAt 0xe000 := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, h_len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, h_getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

/-! ## The shared environment -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {s : State} (h : ImageLoaded s) :
    Arm64Ct.CodeAt s.mem 0x1001000#64 scriptElfAt 0xe000 := by
  apply ChachaPolyCt.Inst.code_of_imageLoaded_dev <;> assumption

end
