-- Prove2me | Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2
-- name    : ChachaPolyCt_Sys_v2
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T02:18:07.204516+00:00
-- url     : https://prove2.me/theorems/9bfbf1d0-491f-5da2-aec9-e56ad887f1ba
-- title:
--   musl's start to main, with the allocator environment of HeapEnvOk_v2 (MainLayout_v2, MainEntry_v2, StartOk_v2)
-- statement:
--   A companion of bundle `ChachaPolyCt_Heap_v2` for the start of the process (bundle `ChachaPolyCt_Sys`). `main`'s entry asked for an allocator environment meeting `HeapEnvOk`; the allocator's start clause now asks for `HeapEnvOk_v2` (the `auxv` vector and its `AT_RANDOM` seed off the executable's image), so the entry asks for that.
--
--   - `MainLayout_v2 args s`: `MainLayout` with `HeapEnvOk_v2` in place of `HeapEnvOk`: there is an allocator environment meeting `HeapEnvOk_v2` whose `others` holds `main`'s stack and `argv`, these two disjoint.
--   - `MainEntry_v2 p s₀ s`: `MainEntry` with `MainLayout_v2` in place of `MainLayout`; every other conjunct unchanged.
--   - `StartOk_v2 prog`: `StartOk` with `MainEntry_v2` as the postcondition: from the loaded image to `main`'s entry, a constant-time run with nothing secret.
-- source:
--   musl 1.2.5 (https://musl.libc.org/releases/musl-1.2.5.tar.gz), crt/crt1.c, src/env/__libc_start_main.c, src/exit, src/unistd/read.c, src/unistd/write.c; main entry with the allocator environment of ChachaPolyCt_Heap_v2

import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2

/-!
# Start to `main` with the allocator environment of `HeapEnvOk_v2` (milestone of `startOk_and_exitOk`, second form)

`Def_ChachaPolyCt_Sys`'s `main` entry asks for an allocator environment meeting `HeapEnvOk`.
The allocator's start clause now asks for `HeapEnvOk_v2` (the `auxv` vector and its `AT_RANDOM`
seed off the executable's image, bundle `Def_ChachaPolyCt_Heap_v2`), so the entry asks for that
too. `MainLayout_v2`, `MainEntry_v2` and `StartOk_v2` are `MainLayout`, `MainEntry` and `StartOk`
with that one change.
-/

namespace ChachaPolyCt

open Arm64 Arm64.Process

/-- `MainLayout` with `HeapEnvOk_v2`: there is an allocator environment (`HeapEnvOk_v2`) whose `others`
(off the executable's image) holds the stack and `argv`, these two disjoint. -/
def MainLayout_v2 (args : List Bytes) (s : State) : Prop :=
  ∃ env, HeapEnvOk_v2 env s ∧
    (∀ a, MainStack s a ∨ MainArgvMem s args a → env.others a) ∧
    RegionsDisjoint (MainStack s) (MainArgvMem s args)

/-- `MainEntry` with `MainLayout_v2` in place of `MainLayout`. -/
def MainEntry_v2 (p : CtPub) (s₀ s : State) : Prop :=
  s.status = .Running ∧ s.pc = mainAddr ∧ s.regs.read 30 = mainRet ∧
  -- the shared environment, the allocator, the error queue, the weak hooks, the exit path, the
  -- driver's globals
  EnvOk s ∧ HeapInit s ∧ ErrInit s ∧ ExitView s ∧
  (∀ a, OsslHookBytes a → IsReadable s.mem a ∧ s.mem.read8 a = 0#8) ∧
  (∀ a, DrvGlobals a → IsRw s.mem a ∧ s.mem.read8 a = 0#8) ∧
  -- the arguments
  s.regs.read 0 = BitVec.ofNat 64 p.argv.length ∧ MainArgv s p.argv ∧
  -- the layout
  MainLayout_v2 p.argv s ∧
  -- the operating system: nothing read or written, no memory used
  StdinAt s 0 ∧ StdoutOk s ∧ s.os.fs.stdin = s₀.os.fs.stdin ∧ s.os.trace = [] ∧
  s.physMemAvail = s₀.physMemAvail ∧ s.exclFails = s₀.exclFails ∧
  MappedWithin s.mem startIntervals (startBytes p.init.stackSize) ∧
  -- the stack
  s.sp.toNat % 16 = 0 ∧ driverStackNeed ≤ s.sp.toNat ∧ s.sp.toNat ≤ 2 ^ 48 ∧
  StackOk (s.sp - BitVec.ofNat 64 driverStackNeed) driverStackNeed s

/-- `StartOk` with `MainEntry_v2` in place of `MainEntry`. -/
def StartOk_v2 (prog : Program) : Prop :=
  CtRun prog startAddr MainStop StartPre (fun _ => Secrets.none) (fun _ (_ : Unit) _ _ => Secrets.none)
    (fun p _ s₀ s => MainEntry_v2 p s₀ s)

end ChachaPolyCt


