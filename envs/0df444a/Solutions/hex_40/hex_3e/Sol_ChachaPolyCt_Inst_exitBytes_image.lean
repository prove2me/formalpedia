-- Prove2me | solution 1 for ChachaPolyCt.Inst.exitBytes_image
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:11.841522+00:00
-- url     : https://prove2.me/submissions/05043aba-ca6f-431d-8318-896b50e7523e

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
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

/-! ## Layout facts -/

theorem exitBytes_image_dev {a : BitVec 64} (h : ExitBytes a) : InImage a := by
  simp only [ExitBytes, InRange, ExitStatics, InImage, finiBoundsAddr, oflHeadAddr,
    oflLockAddr, stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr, libcAddr,
    BitVec.toNat_ofNat] at *
  rcases h with h | h
  · omega
  · have : (0x1010f78#64 + 3#64).toNat = 0x1010f7b := by decide
    rw [this] at h; omega

/-! ## Return sites -/

/-! ## Code and the loaded image -/

/-! ## The shared environment -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {a : BitVec 64} (h : ExitBytes a) : InImage a := by
  apply ChachaPolyCt.Inst.exitBytes_image_dev <;> assumption

end
