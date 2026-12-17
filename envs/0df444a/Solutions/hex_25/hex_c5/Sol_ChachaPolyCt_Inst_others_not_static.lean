-- Prove2me | solution 1 for ChachaPolyCt.Inst.others_not_static
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:15.950983+00:00
-- url     : https://prove2.me/submissions/11d7b569-1b2f-44df-b31d-d26e8ae5c759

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

theorem errno_image_dev {a : BitVec 64} (h : InErrno a) : InImage a := by
  simp only [InErrno, InRange, InImage, errnoAddr, BitVec.toNat_ofNat] at *; omega

theorem frozenStatic_image_dev {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InThreadDesc, InErrno, InVmlock, InRange, InImage, gotAddr,
    gotLen, libcAddr, vmlockAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem heapStatic_image_dev {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InRange, InImage, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem errStatic_image_dev {a : BitVec 64} (h : ErrStatic a) : InImage a := by
  simp only [ErrStatic, InRange, InImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

theorem drvGlobals_image_dev {a : BitVec 64} (h : DrvGlobals a) : InImage a := by
  simp only [InRange, DrvGlobals, InImage, slotsAddr, BitVec.toNat_ofNat] at *; omega

theorem exitStatics_image_dev {a : BitVec 64} (h : ExitStatics a) : InImage a := by
  simp only [InRange, ExitStatics, InImage, finiBoundsAddr, oflHeadAddr,
    oflLockAddr, stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr,
    BitVec.toNat_ofNat] at *; omega

theorem others_not_static_dev (env : HeapEnv) {a : BitVec 64} (h : env.others a) :
    ¬ HeapStatic a ∧ ¬ ErrStatic a ∧ ¬ DrvGlobals a ∧ ¬ InErrno a ∧ ¬ ExitStatics a ∧
      ¬ FrozenStatic a ∧ ¬ InImage a :=
  have hi := env.others_offImage a h
  ⟨fun c => hi (heapStatic_image_dev c), fun c => hi (errStatic_image_dev c),
    fun c => hi (drvGlobals_image_dev c), fun c => hi (errno_image_dev c),
    fun c => hi (exitStatics_image_dev c), fun c => hi (frozenStatic_image_dev c), hi⟩

/-! ## Return sites -/

/-! ## Code and the loaded image -/

/-! ## The shared environment -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution (env : HeapEnv) {a : BitVec 64} (h : env.others a) :
    ¬ HeapStatic a ∧ ¬ ErrStatic a ∧ ¬ DrvGlobals a ∧ ¬ InErrno a ∧ ¬ ExitStatics a ∧
      ¬ FrozenStatic a ∧ ¬ InImage a := by
  apply ChachaPolyCt.Inst.others_not_static_dev <;> assumption

end
