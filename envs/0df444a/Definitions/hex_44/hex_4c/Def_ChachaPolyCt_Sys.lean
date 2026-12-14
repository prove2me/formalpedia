-- Prove2me | Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
-- name    : ChachaPolyCt_Sys
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:28:01.761639+00:00
-- url     : https://prove2.me/theorems/444cbc4c-e75c-5686-abe0-fa65a5072dbe
-- title:
--   musl's read, write, start and exit as constant-time runs (IoOk, StartOk, ExitOk)
-- statement:
--   - **`IoOk prog`.** `read(0, buf, n)` with standard input at the public offset `off` (`StdinAt`) and `buf` writable below $2^{48}$: copies the next `readCount` bytes ($\min(n, \mathtt{0x7ffff000}, |\text{stdin}| - \mathit{off})$), returns that count, advances the offset, changes nothing else; the bytes read are secret afterwards. `write(1, buf, n)` with standard output writable (`StdoutOk`) and the bytes readable: appends the first $\min(n, \mathtt{0x7ffff000})$ bytes to the output trace and returns their number; the bytes may be secret. Both use the leaf shape (`PlainPre`, bundle `ChachaPolyCt_Leaf`) and `SysPost` (an AAPCS64 return, memory unchanged outside the buffer and the stack below the entry `sp`).
--   - **`StartOk prog`.** A `CtRun` from `_start` (`startAddr`) to the entry of `main` (`MainStop`) with nothing secret, from any start state `StartPre p`: the image `scriptImg` loaded for an input meeting `ctPre` with public view `p`. Its postcondition `MainEntry` is the state at `main`: return address `mainRet`, the allocator's, error queue's and exit path's start states (`HeapInit`, `ErrInit`, `ExitView`), the weak-hook words and the driver's globals zero, `argc` in `x0` and `argv` in `x1` (`MainArgv`: the pointers, the C strings, all readable below $2^{48}$), the shared environment (`EnvOk`), the layout (`MainLayout`: an allocator environment, `HeapEnvOk`, whose `others` holds the stack `MainStack` and `argv` `MainArgvMem`, these two disjoint), standard input at offset 0 and unchanged, standard output writable, an empty output trace, the physical budget and store-exclusive schedule unchanged, the mappings within `startIntervals` and `startBytes`, and `driverStackNeed` bytes (`StackOk`) below a 16-byte aligned `sp`.
--   - **`ExitOk prog`.** `exit(code)` from `ExitView` (bundle `ChachaPolyCt_Driver`), the bytes it reads (`ExitBytes`) and `w0` public, `exitStackNeed` = 1024 bytes below `sp` (`StackOk`): the process ends with status `code`, sign-extended from 32 bits.
--
--   Addresses are those of `driver/script.elf` (`nm` and disassembly); `mainRet` is the `bl exit` after `main` returns in `libc_start_main_stage2`.
--
--   **Repaired 2026-12-14.** `HeapEnvOk` keeps the auxv vector and the AT_RANDOM seed off `others` only, so they may lie in writable image memory, which `HeapFrame` lets other code rewrite; the first allocation then faults, and no representation meets `HeapOk` ([`exists_heapOk`](https://prove2.me/theorems/f027d288-c762-5c28-b325-5a0f89310008) is disproved). The start layout now asks for `HeapEnvOk_v2`: `MainLayout_v2`, `MainEntry_v2` and `StartOk_v2` in bundle [`ChachaPolyCt_Sys_v2`](https://prove2.me/theorems/9bfbf1d0-491f-5da2-aec9-e56ad887f1ba), stated by milestone [`startOk_and_exitOk_v2`](https://prove2.me/theorems/bb588be8-27d9-5ace-b961-3b6a3b616f7f).
-- source:
--   musl 1.2.5 (https://musl.libc.org/releases/musl-1.2.5.tar.gz), crt/crt1.c, src/env/__libc_start_main.c, src/exit, src/unistd/read.c, src/unistd/write.c

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_48.hex_b0.Def_ChachaPolyCt_Goal

/-!
# System calls, start and exit (milestones M3, M5)

- M3: musl's `read` and `write` (`src/unistd/read.c`, `write.c`: `__syscall_cp` → `sccp` → `svc`,
  then `__syscall_ret`, which sets `errno` only for a failing call) on standard input and standard
  output, as the driver uses them (`read_all`, `write_all`). Under a deterministic kernel
  (`KernelOk`) these are upstream's `execRead` and `execWrite`.
- M5, start: from the loaded image (`ElfImage.loadState` of an input meeting the goal's `ctPre`)
  to the entry of `main`: musl's `_start` → `_start_c` → `__libc_start_main` (`__init_libc`, the
  static TLS, `__init_tp`) → `libc_start_main_stage2` (`libc_start_init`: `_init`, an empty
  `.init_array`) → `main`. Two inputs with the same public view (`ctPub`) differ only in the
  contents of standard input, which startup does not read, so nothing is secret on this run.
  The postcondition (`MainEntry`) is what the goal's proof needs at `main`: the allocator's,
  the error queue's and the exit path's start states, the weak hooks absent, the driver's globals
  zero, `argc` and `argv`, the layout (`MainLayout`: an allocator environment owning the driver's
  regions, which are pairwise disjoint), standard input at offset 0, standard output writable, nothing written,
  the address space within the goal's interval bound, and the stack.
- M5, exit: `exit(code)` (`src/exit/exit.c`): `libc_exit_fini` (an empty `.fini_array`, then
  `_fini`), `__stdio_exit` (nothing to flush: the driver never uses stdio; only `stderr` is
  linked, unbuffered and unused) and `_Exit` (`exit_group`). It reads only the bytes `ExitBytes`
  names (`Def_ChachaPolyCt_Driver`), so the process ends with status `code` whatever the secrets
  are.

`main` returns to `libc_start_main_stage2` at `mainRet`, where the next instruction is
`bl exit` with `main`'s result in `w0`.

Executed before stating (`checks/calls/`, the pilot's `callprobe` with its MAIN and EXIT reports):
`MainEntry` and `ExitView` on every battery script, `read`/`write` on every call of the battery.
-/

namespace ChachaPolyCt

open Arm64 Arm64.Process

/-! ## Addresses (`nm` and disassembly of `driver/script.elf`) -/

def readAddr : BitVec 64 := 0x100ed88#64
def writeAddr : BitVec 64 := 0x100edbc#64
def exitAddr : BitVec 64 := 0x100b1b8#64
/-- `_start`, the ELF entry point. -/
def startAddr : BitVec 64 := 0x10016c0#64
def mainAddr : BitVec 64 := 0x1001704#64
/-- Where `main` returns in `libc_start_main_stage2`: `bl exit`. -/
def mainRet : BitVec 64 := 0x100adac#64

/-- Upstream's `MAX_RW_COUNT` (`0x7ffff000`): the most one `read` or `write` transfers. -/
def maxRwCount : Nat := 0x7ffff000

/-! ## M3: `read` and `write` -/

/-- `read(0, buf, n)` and `write(1, buf, n)`: the public arguments. -/
structure IoArgs where
  buf : BitVec 64
  n : Nat
  /-- `read`: the offset of standard input. -/
  off : Nat

/-- Standard input is open for reading at offset `off`. -/
def StdinAt (s : State) (off : Nat) : Prop :=
  ∃ e, s.os.fs.fds 0#64 = some e ∧ e.kind = .stdio ∧ e.accMode.canRead = true ∧ e.offset = off

/-- Standard output is open for writing. -/
def StdoutOk (s : State) : Prop :=
  ∃ e, s.os.fs.fds 1#64 = some e ∧ e.kind = .stdio ∧ e.accMode.canWrite = true

/-- How many bytes `read(0, buf, n)` returns at offset `off` of standard input `stdin`. -/
def readCount (stdin : Bytes) (off n : Nat) : Nat :=
  min (min n maxRwCount) (stdin.length - off)

def readShape (p : PlainArgs IoArgs) : PlainShape :=
  { args := [0#64, p.arg.buf, len64 p.arg.n], nregs := 3, ins := [],
    outs := [(p.arg.buf, p.arg.n)], need := 256 }

def writeShape (p : PlainArgs IoArgs) : PlainShape :=
  { args := [1#64, p.arg.buf, len64 p.arg.n], nregs := 3, ins := [(p.arg.buf, p.arg.n)],
    outs := [], need := 256 }

/-- The postcondition `read` and `write` share with the leaf functions, except for the operating
system state: an AAPCS64 return; memory unchanged outside the bytes `M` and the stack below the
entry `sp`, every permission and VM metadata unchanged; `TPIDR_EL0`, `PSTATE.DIT` and the store-exclusive schedule unchanged. -/
def SysPost (stackLo : BitVec 64) (M : BitVec 64 → Prop) (s₀ s : State) : Prop :=
  AbiReturn s₀ s ∧ MemFrame (fun a => M a ∨ stackBelow stackLo s₀.sp a) s₀ s ∧
  PermKept (fun _ => True) s₀ s ∧
  s.tpidrEl0 = s₀.tpidrEl0 ∧ s.dit = s₀.dit ∧ s.exclFails = s₀.exclFails

/-- `read` and `write` over `prog`. -/
structure IoOk (prog : Program) : Prop where
  /-- `read(0, buf, n)`, standard input at the public offset `off`, the buffer writable and in
  user space: copies the next `readCount` bytes of standard input to `buf`, returns their number
  and advances the offset; nothing else changes. The bytes read are secret. -/
  read : CtCall prog readAddr
    (fun (p : PlainArgs IoArgs) s => PlainPre p.sec p.stackLo (readShape p) s ∧
      StdinAt s p.arg.off ∧ p.arg.buf.toNat + p.arg.n ≤ 2 ^ 48)
    (fun p => p.sec)
    (fun p s₀ _ => Secrets.afterCall p.sec (fun i => i = 0#5)
      (fun a => InBuf (p.arg.buf, readCount s₀.os.fs.stdin p.arg.off p.arg.n) a ∨
        stackBelow p.stackLo s₀.sp a))
    (fun p s₀ s =>
      let r := readCount s₀.os.fs.stdin p.arg.off p.arg.n
      SysPost p.stackLo (InBuf (p.arg.buf, r)) s₀ s ∧ s.regs.read 0 = len64 r ∧
      readBytes s.mem p.arg.buf r = (s₀.os.fs.stdin.drop p.arg.off).take r ∧
      ∃ e, s₀.os.fs.fds 0#64 = some e ∧
        s.os = { s₀.os with fs := s₀.os.fs.setFd 0#64 (some { e with offset := p.arg.off + r }) })
  /-- `write(1, buf, n)`, standard output writable, the buffer readable and in user space: appends
  its first `min n maxRwCount` bytes to the output trace and returns their number; memory and
  everything else unchanged. The bytes may be secret (the trace comparison erases written
  values). -/
  write : CtCall prog writeAddr
    (fun (p : PlainArgs IoArgs) s => PlainPre p.sec p.stackLo (writeShape p) s ∧ StdoutOk s ∧
      s.mem.canRead p.arg.buf (min p.arg.n maxRwCount) = true ∧ p.arg.buf.toNat + p.arg.n ≤ 2 ^ 48)
    (fun p => p.sec)
    (fun p s₀ _ => Secrets.afterCall p.sec (fun i => i = 0#5) (stackBelow p.stackLo s₀.sp))
    (fun p s₀ s =>
      let w := min p.arg.n maxRwCount
      SysPost p.stackLo (fun _ => False) s₀ s ∧ s.regs.read 0 = len64 w ∧
      s.os = { s₀.os with trace := s₀.os.trace ++
        TraceEvent.ofBytes .stdout (readBytes s₀.mem p.arg.buf w) })

/-! ## M5: exit -/

/-- Stack bytes below `sp` the exit path may use (ours; measured 112). -/
def exitStackNeed : Nat := 1024

/-- `exit(code)` over `prog`: from `ExitView`, those bytes and `w0` public, the process ends with
status `code` (sign-extended, as `_Exit` passes it to `exit_group`). -/
def ExitOk (prog : Program) : Prop :=
  CtCall prog exitAddr
    (fun (p : PlainArgs Unit) s => ExitView s ∧ (∀ a, ExitBytes a → ¬ p.sec.mem a) ∧
      ¬ p.sec.regs 0 ∧ StackOk p.stackLo exitStackNeed s)
    (fun p => p.sec)
    (fun p s₀ _ => Secrets.afterCall p.sec (fun _ => False) (stackBelow p.stackLo s₀.sp))
    (fun _ s₀ s => s.status = .Exited (((s₀.regs.read 0).setWidth 32).signExtend 64))

/-! ## M5: start -/

/-- The run stops at `main`'s entry or at the end of the process. -/
def MainStop (_ s : State) : Prop :=
  (s.status = .Running ∧ s.pc = mainAddr) ∨ Terminated s

/-- A start state: the image loaded (`scriptImg`, what `ElfImage.parse scriptElf` gives, statement
`scriptElf_parse`) for an input meeting the goal's precondition, with public view `p`. -/
def StartPre (p : CtPub) (s : State) : Prop :=
  ∃ i, ctPub i = p ∧ ctPre i ∧ scriptImg.loadState i = .ok s

/-- `argv` at `main`: `x1` points to `argc + 1` words, the arguments' addresses and a null
pointer, each argument a C string (its bytes up to the first zero) followed by a zero byte; all
readable, at or above `sp`, below `2^48`. -/
def MainArgv (s : State) (args : List Bytes) : Prop :=
  ∃ argp : List (BitVec 64), argp.length = args.length ∧
    let argv := s.regs.read 1
    readLe s.mem (argv + BitVec.ofNat 64 (8 * args.length)) 8 = 0 ∧
    s.sp.toNat ≤ argv.toNat ∧ argv.toNat + 8 * (args.length + 1) ≤ 2 ^ 48 ∧
    (∀ j < 8 * (args.length + 1), IsReadable s.mem (argv + BitVec.ofNat 64 j)) ∧
    ∀ (j : Nat) (h : j < argp.length),
      readLe s.mem (argv + BitVec.ofNat 64 (8 * j)) 8 = (argp[j]'h).toNat ∧
      CStrAt s.mem (argp[j]'h) ((args.getD j []).takeWhile (· ≠ 0#8)) ∧
      s.sp.toNat ≤ (argp[j]'h).toNat ∧
      (argp[j]'h).toNat + ((args.getD j []).takeWhile (· ≠ 0#8)).length + 1 ≤ 2 ^ 48

/-- The bytes of `argv` at `main`'s entry (`x1`): the array of `args.length + 1` pointers and
each argument's C string, with its terminator. -/
def MainArgvMem (s : State) (args : List Bytes) (a : BitVec 64) : Prop :=
  InRange (s.regs.read 1) (8 * (args.length + 1)) a ∨
  ∃ j < args.length,
    InRange (BitVec.ofNat 64 (readLe s.mem (s.regs.read 1 + BitVec.ofNat 64 (8 * j)) 8))
      (((args.getD j []).takeWhile (· ≠ 0#8)).length + 1) a

/-- The stack `main` and the driver may use: `driverStackNeed` bytes below the entry `sp`. -/
def MainStack (s : State) (a : BitVec 64) : Prop :=
  stackBelow (s.sp - BitVec.ofNat 64 driverStackNeed) s.sp a

/-- The layout at `main`'s entry: there is an allocator environment (`HeapEnvOk`) whose `others`
(off the executable's image) holds the stack and `argv`, these two disjoint. -/
def MainLayout (args : List Bytes) (s : State) : Prop :=
  ∃ env, HeapEnvOk env s ∧
    (∀ a, MainStack s a ∨ MainArgvMem s args a → env.others a) ∧
    RegionsDisjoint (MainStack s) (MainArgvMem s args)

/-- The state at `main`'s entry, for the public view `p`, reached from the start state `s₀`. -/
def MainEntry (p : CtPub) (s₀ s : State) : Prop :=
  s.status = .Running ∧ s.pc = mainAddr ∧ s.regs.read 30 = mainRet ∧
  -- the shared environment, the allocator, the error queue, the weak hooks, the exit path, the
  -- driver's globals
  EnvOk s ∧ HeapInit s ∧ ErrInit s ∧ ExitView s ∧
  (∀ a, OsslHookBytes a → IsReadable s.mem a ∧ s.mem.read8 a = 0#8) ∧
  (∀ a, DrvGlobals a → IsRw s.mem a ∧ s.mem.read8 a = 0#8) ∧
  -- the arguments
  s.regs.read 0 = BitVec.ofNat 64 p.argv.length ∧ MainArgv s p.argv ∧
  -- the layout
  MainLayout p.argv s ∧
  -- the operating system: nothing read or written, no memory used
  StdinAt s 0 ∧ StdoutOk s ∧ s.os.fs.stdin = s₀.os.fs.stdin ∧ s.os.trace = [] ∧
  s.physMemAvail = s₀.physMemAvail ∧ s.exclFails = s₀.exclFails ∧
  MappedWithin s.mem startIntervals (startBytes p.init.stackSize) ∧
  -- the stack
  s.sp.toNat % 16 = 0 ∧ driverStackNeed ≤ s.sp.toNat ∧ s.sp.toNat ≤ 2 ^ 48 ∧
  StackOk (s.sp - BitVec.ofNat 64 driverStackNeed) driverStackNeed s

/-- Start over `prog`: from the loaded image to `main`'s entry, nothing secret. -/
def StartOk (prog : Program) : Prop :=
  CtRun prog startAddr MainStop StartPre (fun _ => Secrets.none) (fun _ (_ : Unit) _ _ => Secrets.none)
    (fun p _ s₀ s => MainEntry p s₀ s)

end ChachaPolyCt


