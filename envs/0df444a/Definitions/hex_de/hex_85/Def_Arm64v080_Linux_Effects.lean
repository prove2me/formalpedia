-- Prove2me | Definitions.hex_de.hex_85.Def_Arm64v080_Linux_Effects
-- name    : Arm64v080_Linux_Effects
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:13:37.818786+00:00
-- url     : https://prove2.me/theorems/de850c1d-281d-520e-8a7a-4541010beab1
-- title:
--   Arm64.Trusted.Linux.Effects (v0.80.0) — Minimal Execution Effect Traces
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Linux/Effects.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Linux/Effects.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Linux/Effects.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Linux/Effects.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Linux/Effects.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_a4.hex_62.Def_Arm64v080_ISA_Semantics
public import Definitions.hex_53.hex_ad.Def_Arm64v080_Linux_Program
public import Definitions.hex_19.hex_b3.Def_Arm64v080_Syscalls_Include_Uapi

/-!
# Minimal Execution Effect Traces (`Arm64.Trusted.Linux.Effects`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems). Imports **only** `Arm64.Trusted.ISA.Semantics`, `Arm64.Trusted.Linux.Program`, and
  `Arm64.Trusted.Syscalls.Include.Uapi` (no syscall handler implementations).
- **Purpose**: Tracks the minimal per-step `Effect` trace over `Arm64.Step` shared simultaneously
  by three properties, without modifying `State`, `Eval`, or `Step`:
  1. **Constant-time crypto** (`ctTrace?`, `ctTraceEquiv`): fetched `pc`, memory read/write
     addresses and widths (CPU loads/stores and kernel user-buffer transfers), data values read or
     written while `PSTATE.DIT = 0` or by instructions outside Armv8.4-A `FEAT_DIT` (`.nonDit`,
     matching the official ARM A64 XML `ISA_A64_xml_A_profile-2026-06` `<operationalnotes>` for
     `ARMARM_BEICCDDAB3` "About PSTATE.DIT": `CRC32*`/`CRC32C*` are DIT-covered, while `CAS*`,
     `SWP*`, literal loads, `MRS`/`MSR`, `DC ZVA`, and saturating/rounding-halving/reciprocal-
     estimate AdvSIMD ops are not), integer division opcode and operands (`.divOp` for
     `UDIV`/`SDIV`), modeled syscall scalar arguments and dereferenced pointer metadata (`.svcObs`),
     external syscall metadata (with written output byte values erased), and `.varTime` for
     unmodeled variable-latency steps (scalar & vector floating-point ops including `FMOV`,
     unmodeled/pointer-blind syscalls). `ctTraceEquiv` is a partial equivalence relation in which
     `.varTime` never compares equivalent to any event, including itself.
  2. **Equivalence including external syscalls** (`syscallTrace`): logical per-syscall events
     (`SyscallEvent`) where physical pointers are replaced by pointed-to logical data (`write`
     bytes, `openat` pathname), environment-input syscalls (`read`, `pread64`, `fstat`,
     `clock_gettime`, `getrandom`) omit returned input data so equal-length reads are equal even
     when input bytes differ, and process-internal syscalls (`brk`, `mmap`, signals, `futex`, ...)
     are omitted. Plain equality `syscallTrace tr₁ = syscallTrace tr₂` expresses logical syscall
     equivalence.
  3. **Memory-access volume bounds** (`memAccessBytes`): total bytes read or written across
     `.memRead` and `.memWrite` events (the suggested projection for algorithmic performance bounds).
-/

set_option autoImplicit false

@[expose] public section

namespace Arm64

/-! ## 1. Logical External Syscall Events (`SyscallEvent`) -/

/-- Logical record of an externally observable Linux AArch64 syscall.
    Physical user-space pointers are erased and replaced with logical payloads on a per-syscall
    basis so plain equality `e₁ = e₂` captures logical syscall equivalence:
    - `write` records pointed-to logical bytes (not the buffer address);
    - `read` / `pread64` / `fstat` / `clock_gettime` / `getrandom` record request lengths and
      return values (omitting environment-supplied input data so equal-length reads are equal even
      when input bytes differ);
    - `openat` records the dereferenced pathname string;
    - process-internal syscalls (`brk`, `mmap`, `munmap`, `mprotect`, `mremap`, `madvise`,
      `set_tid_address`, `futex`, `getpid`, `gettid`, `sched_getaffinity`, signal setup) produce
      no external `SyscallEvent`. -/
inductive SyscallEvent where
  | read (fd : BitVec 32) (count : Nat) (ret : BitVec 64)
  | write (fd : BitVec 32) (data : Option (List (BitVec 8))) (ret : BitVec 64)
  | pread64 (fd : BitVec 32) (count : Nat) (pos : BitVec 64) (ret : BitVec 64)
  | openat (dfd : BitVec 32) (path : Option String) (flags mode : BitVec 32) (ret : BitVec 64)
  | close (fd : BitVec 32) (ret : BitVec 64)
  | lseek (fd : BitVec 32) (offset : BitVec 64) (whence : BitVec 32) (ret : BitVec 64)
  | fstat (fd : BitVec 32) (ret : BitVec 64)
  | clockGettime (clkId : BitVec 32) (ret : BitVec 64)
  | getrandom (count : Nat) (flags : BitVec 32) (ret : BitVec 64)
  | exit (code : BitVec 64)
  | signaled (sig : BitVec 7)
  | other (nr : BitVec 64) (ret : BitVec 64)
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## 2. Minimal Architectural Effect (`Effect`) -/

/-- Minimal effect event emitted by one `Arm64.Step` transition, shared simultaneously by
    constant-time noninterference (`ctTraceEquiv`), observational syscall equivalence
    (`syscallTrace`), and memory-access volume bounds (`memAccessBytes`). -/
inductive Effect where
  /-- Instruction fetched at `pc` (records dynamic control flow). -/
  | pc (addr : BitVec 64)
  /-- Memory read of `bytes` contiguous bytes at `addr` (CPU load or kernel `copy_from_user`). -/
  | memRead (addr : BitVec 64) (bytes : Nat)
  /-- Memory write of `bytes` contiguous bytes at `addr` (CPU store or kernel `copy_to_user`). -/
  | memWrite (addr : BitVec 64) (bytes : Nat)
  /-- Non-DIT data observation: records data values (source register values, read-modify-write
      destination values, NZCV flags, or loaded/stored memory words) accessed either while
      `PSTATE.DIT = 0` or by a modeled non-FP instruction outside Armv8.4-A `FEAT_DIT`
      (`isDitCovered inst = false`), where Arm does not guarantee data-independent timing (e.g.,
      value-dependent ALU optimizations or data memory-dependent prefetchers). Retained by
      `ctTraceEquiv` (so public startup with `DIT = 0` or public non-DIT ops compare equal while
      secret data touched without `FEAT_DIT` coverage fails); ignored by `syscallTrace` and
      `memAccessBytes`. -/
  | nonDit (vals : List (BitVec 64))
  /-- Variable-latency integer division (`UDIV`/`SDIV`): records register width, signedness, and
      width-masked `(rn, rm)` operands so public-operand division compares equal while differing
      operands or differing opcodes (`UDIV` vs `SDIV`, 32-bit vs 64-bit) fail `ctTraceEquiv`.
      Retained by `ctTraceEquiv`; ignored by `syscallTrace` and `memAccessBytes`. -/
  | divOp (w : RegWidth) (signed : Bool) (rn rm : BitVec 64)
  /-- Variable-time / unmodeled-timing execution (scalar & vector floating-point ops, or syscalls
      whose timing or dereferenced inputs are not modeled for constant-time). Scoped strictly to
      timing: `ctTraceEquiv` fails closed (`.varTime` never compares equivalent to any effect,
      including itself), while `syscallTrace` and `memAccessBytes` ignore it. -/
  | varTime
  /-- Constant-time-observable syscall metadata for a modeled `SVC #0`: syscall number `nr` plus
      the syscall's actual scalar arguments (and dereferenced pointer metadata where applicable,
      never only an un-dereferenced input pointer). Retained by `ctTraceEquiv`; ignored by
      `syscallTrace` and `memAccessBytes`. -/
  | svcObs (nr : BitVec 64) (vals : List (BitVec 64))
  /-- Externally observable logical Linux syscall event (physical pointers erased). -/
  | syscall (ev : SyscallEvent)
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## 3. Extracting Syscall & Instruction Effects (`stepEffects`) -/

/-- Read a logical write buffer `[buf, buf + min count MAX_RW_COUNT)` from `m`, or `none` if
    outside `USER_VA_LIMIT` or not readable. -/
def readLogicalWriteBuf (m : Memory) (buf count : BitVec 64) : Option (List (BitVec 8)) :=
  if decide (buf.toNat + count.toNat > USER_VA_LIMIT) then none
  else
    let count' := min count.toNat MAX_RW_COUNT
    if m.canRead buf count' then some (m.readBytes buf count') else none

/-- Read a NUL-terminated pathname string (up to `fuel` bytes) from `m`, or `none` on fault. -/
def readLogicalCStringAux (m : Memory) (ptr : BitVec 64) : Nat → List Char → Option String
  | 0, _ => none
  | fuel + 1, acc =>
    if !m.canRead ptr 1 then none
    else
      let b := m.read8 ptr
      if b == 0#8 then some (String.ofList acc.reverse)
      else readLogicalCStringAux m (ptr + 1#64) fuel (Char.ofNat b.toNat :: acc)

/-- Read `n` 16-byte `struct iovec` entries `(base, len)` from `m`. -/
def readLogicalIovecsAux (m : Memory) (vec : BitVec 64) : Nat → Option (List (BitVec 64 × BitVec 64))
  | 0 => some []
  | n + 1 =>
    if !m.canRead vec 16 then none
    else
      let base := m.read64 vec
      let len := m.read64 (vec + 8#64)
      if len.slt 0#64 then none
      else (readLogicalIovecsAux m (vec + 16#64) n).map ((base, len) :: ·)

/-- Concatenate the pointed-to bytes of a `writev` iovec array from `m`. -/
def readLogicalIovWriteBytes (m : Memory) : List (BitVec 64 × BitVec 64) → Option (List (BitVec 8))
  | [] => some []
  | (base, len) :: rest =>
    match readLogicalWriteBuf m base len, readLogicalIovWriteBytes m rest with
    | some bs, some bss => some (bs ++ bss)
    | _, _ => none

/-- Per-segment kernel memory read/write events for `readv` (`isWrite = true`, kernel writes user
    buffers) or `writev` (`isWrite = false`, kernel reads user buffers) transferring `rem` bytes. -/
def iovTransferEvents (isWrite : Bool) : List (BitVec 64 × BitVec 64) → Nat → List Effect
  | _, 0 => []
  | [], _ => []
  | (base, len) :: rest, rem =>
    let n := min len.toNat rem
    let ev := if n > 0 then [if isWrite then .memWrite base n else .memRead base n] else []
    ev ++ iovTransferEvents isWrite rest (rem - n)

/-- Per-syscall constant-time metadata, kernel user-buffer memory transfers, and logical external
    syscall effects for a Linux `SVC #0` transition `(s, s')`.
    - Register-only and write-only-buffer syscalls emit `.svcObs nr <actual args>` plus any kernel
      `.memWrite` transfer.
    - Pointer-reading syscalls (`openat`, `readv`, `writev`, `sigaltstack`, `rt_sigaction`,
      `rt_sigprocmask`) dereference their pointed-to metadata/payloads and emit `.memRead`/
      `.memWrite`, failing closed with `.varTime` if a non-null input pointer is unreadable.
    - `write` copies bytes linearly without branching on byte values: `.syscall (.write ...)`
      retains exact bytes for `syscallTrace` while `ctEffect?` erases byte values and preserves
      `(fd, buf, count, ret)` via `.svcObs` + `.memRead`.
    - Syscalls with unmodeled pointer-dependent or kernel-queue timing (`ppoll`, `futex`, and any
      unrecognized syscall) fail closed for constant-time with `.varTime`. -/
def linuxSvcEffects (s s' : State) : List Effect :=
  let nr := s.readReg64 Reg.x8
  let a0 := s.readReg64 Reg.x0
  let a1 := s.readReg64 Reg.x1
  let a2 := s.readReg64 Reg.x2
  let a3 := s.readReg64 Reg.x3
  let a4 := s.readReg64 Reg.x4
  let a5 := s.readReg64 Reg.x5
  match s'.status with
  | .Exited code =>
    match nr.toNat with
    | 93 | 94 => [.svcObs nr [a0], .syscall (.exit code)]
    | _ => [.varTime, .syscall (.exit code)]
  | .Signaled sig =>
    match nr.toNat with
    | 130 => [.svcObs nr [a0, a1], .syscall (.signaled sig)]
    | 131 => [.svcObs nr [a0, a1, a2], .syscall (.signaled sig)]
    | _ => [.varTime, .syscall (.signaled sig)]
  | .Running =>
    let w0 := s.readReg32 Reg.x0
    let w1 := s.readReg32 Reg.x1
    let w2 := s.readReg32 Reg.x2
    let w3 := s.readReg32 Reg.x3
    let ret := s'.readReg64 Reg.x0
    match nr.toNat with
    | 25 => [.svcObs nr [a0, a1, a2], .syscall (.other nr ret)]
    | 29 =>
      let memEv := if w1 == 0x541B#32 && ret == 0#64 then [.memWrite a2 4] else []
      .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.other nr ret)]
    | 56 =>
      match readLogicalCStringAux s.mem a1 4096 [] with
      | some path =>
        [.svcObs nr [a0, a1, a2, a3], .memRead a1 (path.length + 1),
         .syscall (.openat w0 (some path) w2 w3 ret)]
      | none => [.varTime, .syscall (.openat w0 none w2 w3 ret)]
    | 57 => [.svcObs nr [a0], .syscall (.close w0 ret)]
    | 62 => [.svcObs nr [a0, a1, a2], .syscall (.lseek w0 a1 w2 ret)]
    | 63 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a1 ret.toNat] else []
      .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.read w0 a2.toNat ret)]
    | 64 =>
      let data := readLogicalWriteBuf s.mem a1 a2
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memRead a1 ret.toNat] else []
      .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.write w0 data ret)]
    | 65 =>
      let iovs? := if w2.toNat > 1024 then none else readLogicalIovecsAux s.mem a1 w2.toNat
      match iovs? with
      | some iovs =>
        let total := iovs.foldl (fun acc (_, l) => acc + l.toNat) 0
        let iovFlat := iovs.flatMap fun (b, l) => [b, l]
        let tblEv := if w2.toNat > 0 then [.memRead a1 (16 * w2.toNat)] else []
        let bufEvs := iovTransferEvents true iovs (if !ret.slt 0#64 then ret.toNat else 0)
        .svcObs nr (a0 :: a1 :: a2 :: iovFlat) :: tblEv ++ bufEvs ++ [.syscall (.read w0 total ret)]
      | none => [.varTime, .syscall (.read w0 0 ret)]
    | 66 =>
      let iovs? := if w2.toNat > 1024 then none else readLogicalIovecsAux s.mem a1 w2.toNat
      match iovs? with
      | some iovs =>
        let data := readLogicalIovWriteBytes s.mem iovs
        let iovFlat := iovs.flatMap fun (b, l) => [b, l]
        let tblEv := if w2.toNat > 0 then [.memRead a1 (16 * w2.toNat)] else []
        let bufEvs := iovTransferEvents false iovs (if !ret.slt 0#64 then ret.toNat else 0)
        .svcObs nr (a0 :: a1 :: a2 :: iovFlat) :: tblEv ++ bufEvs ++ [.syscall (.write w0 data ret)]
      | none => [.varTime, .syscall (.write w0 none ret)]
    | 67 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a1 ret.toNat] else []
      .svcObs nr [a0, a1, a2, a3] :: memEv ++ [.syscall (.pread64 w0 a2.toNat a3 ret)]
    | 73 => [.varTime, .syscall (.other nr ret)]
    | 80 =>
      let memEv := if ret == 0#64 then [.memWrite a1 128] else []
      .svcObs nr [a0, a1] :: memEv ++ [.syscall (.fstat w0 ret)]
    | 96 => [.svcObs nr [a0, ret]]
    | 98 => [.varTime]
    | 113 =>
      let memEv := if ret == 0#64 then [.memWrite a1 16] else []
      .svcObs nr [a0, a1] :: memEv ++ [.syscall (.clockGettime w0 ret)]
    | 123 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a2 ret.toNat] else []
      .svcObs nr [a0, a1, a2, ret] :: memEv
    | 130 => [.svcObs nr [a0, a1, ret]]
    | 131 => [.svcObs nr [a0, a1, a2, ret]]
    | 132 =>
      let outEv := if a1 != 0#64 && ret == 0#64 then [.memWrite a1 24] else []
      if a0 == 0#64 then .svcObs nr [a0, a1, ret] :: outEv
      else if s.mem.canRead a0 24 then
        let ssSp := s.mem.read64 a0
        let ssFlags := s.mem.read64 (a0 + 8#64)
        let ssSize := s.mem.read64 (a0 + 16#64)
        .svcObs nr [a0, a1, ret, ssSp, ssFlags, ssSize] :: .memRead a0 24 :: outEv
      else [.varTime]
    | 134 =>
      let outEv := if a2 != 0#64 && ret == 0#64 then [.memWrite a2 32] else []
      if a1 == 0#64 then .svcObs nr [a0, a1, a2, a3, ret] :: outEv
      else if s.mem.canRead a1 32 then
        let h := s.mem.read64 a1
        let fl := s.mem.read64 (a1 + 8#64)
        let rest := s.mem.read64 (a1 + 16#64)
        let msk := s.mem.read64 (a1 + 24#64)
        .svcObs nr [a0, a1, a2, a3, ret, h, fl, rest, msk] :: .memRead a1 32 :: outEv
      else [.varTime]
    | 135 =>
      let outEv := if a2 != 0#64 && ret == 0#64 then [.memWrite a2 8] else []
      if a1 == 0#64 then .svcObs nr [a0, a1, a2, a3, ret] :: outEv
      else if s.mem.canRead a1 8 then
        .svcObs nr [a0, a1, a2, a3, ret, s.mem.read64 a1] :: .memRead a1 8 :: outEv
      else [.varTime]
    | 172 | 178 => [.svcObs nr [ret]]
    | 214 => [.svcObs nr [a0, ret]]
    | 215 => [.svcObs nr [a0, a1, ret]]
    | 216 => [.svcObs nr [a0, a1, a2, a3, a4, ret]]
    | 222 => [.svcObs nr [a0, a1, a2, a3, a4, a5, ret]]
    | 226 => [.svcObs nr [a0, a1, a2, ret]]
    | 233 => [.svcObs nr [a0, a1, a2, ret]]
    | 278 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a0 ret.toNat] else []
      .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.getrandom a1.toNat w2 ret)]
    | _ => [.varTime, .syscall (.other nr ret)]
  | .Halted | .Panicked | .OutOfMemory | .Exception _ => [.varTime]

/-- Per-element memory width of a GPR register-pair access (`LDP`/`LDPSW`/`STP`). -/
def pairMemWidth (w : RegWidth) (signed : Bool) : MemWidth :=
  if signed then .W32 else match w with | .W32 => .W32 | .W64 => .X64

/-- Element memory width for AdvSIMD single-structure `LD1`/`ST1`. -/
def simdSingleWidth (opcode : BitVec 3) (size : BitVec 2) : MemWidth :=
  let opcHi := opcode.extractLsb' 1 2
  if opcHi == 0#2 then .B8
  else if opcHi == 1#2 then .H16
  else if size.extractLsb' 0 1 == 0#1 then .W32
  else .X64

/-- True when a `SimdScalarInstr` performs a floating-point operation (modeled as `.varTime` in
    constant-time effect traces). -/
def simdScalarIsFp : SimdScalarInstr → Bool
  | .shiftImm _ _ _ opc _ _ => opc == 0b11100#5 || opc == 0b11111#5
  | .threeSame _ _ _ opc _ _ => opc.toNat >= 0b11010
  | .threeDiff .. => false
  | .twoRegMisc _ _ opc _ _ =>
    opc == 0b10110#5 || opc.toNat >= 0b11010 || (opc.toNat >= 0b01100 && opc.toNat <= 0b01110)
  | .pairwise .. => true

/-- True when a `simdImmShift` encoding is a floating-point instruction: vector `FMOV #imm8`
    (`immh = 0, cmode = 1111`, `fmov_advsimd.xml`) or fixed-point FP conversion (`SCVTF`/`UCVTF`/
    `FCVTZS`/`FCVTZU`, `immh ≠ 0, opc ∈ {11100, 11111}`). -/
def simdImmShiftIsFp (immh : BitVec 4) (opc : BitVec 5) : Bool :=
  (immh == 0#4 && opc.extractLsb' 1 4 == 0b1111#4) ||
  (immh != 0#4 && (opc == 0b11100#5 || opc == 0b11111#5))

/-- True when a modeled `simdTwoRegMisc` encoding is a floating-point instruction: vector
    `FABS`/`FNEG` (`opcode = 01111, size[1] = 1`, `fabs_advsimd.xml` / `fneg_advsimd.xml`). -/
def simdTwoRegMiscIsFp (size : BitVec 2) (opcode : BitVec 5) : Bool :=
  opcode == 0b01111#5 && size.getLsbD 1

/-- Base single-instruction memory, variable-latency, integer-division, and syscall effects for
    `inst` in transition `(s, s')` before non-DIT operand-leakage augmentation (no wildcard
    catchall, so extending `Arm64.Instr` requires updating this match). -/
def instEffectsBase (s s' : State) (inst : Instr) : List Effect :=
  match inst with
  -- Pure register-to-register integer ALU, branches, hints, barriers, CRC32 (on Arm FEAT_DIT
  -- list: `crc32.xml` `id="CRC32"`, `crc32c.xml` `id="CRC32C"`), integer SIMD & crypto ops
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
  | .nop | .hint .. | .barrier .. | .sysReg .. | .msrDitImm .. | .udf ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect .. | .dataProc1 ..
  | .dataProc3 .. | .crc32 ..
  | .simdInsDup .. | .simdThreeSame ..
  | .simdAcrossLanes .. | .simdPermute .. | .simdExt .. | .simdTbl ..
  | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar .. | .simdPmull ..
  | .simdThreeDiff .. | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg ..
  | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. | .cryptoSha3FourReg .. | .cryptoXar .. => []
  | .simdImmShift _ _ immh _ opc _ _ =>
    if simdImmShiftIsFp immh opc then [.varTime] else []
  | .simdTwoRegMisc _ _ size opc _ _ =>
    if simdTwoRegMiscIsFp size opc then [.varTime] else []
  | .simdElem op =>
    match op with
    | .fp .. => [.varTime]
    | .int .. | .dot .. => []
  | .simdScalar op =>
    if simdScalarIsFp op then [.varTime] else []

  -- Supervisor call (`SVC #0`)
  | .system isHalt imm =>
    if !isHalt && imm == 0#16 then linuxSvcEffects s s' else []

  -- Variable-latency integer division (`UDIV`/`SDIV`, tagged with width, signedness, and
  -- width-masked operands) and floating-point instructions (under-specified as `.varTime` so
  -- constant-time proofs fail closed; per `ISA_A64_xml_A_profile-2026-06`, `fmov_float_gen.xml`,
  -- `fmov_float.xml`, `fmov_float_imm.xml`, and `fmov_advsimd.xml` are NOT on Arm's `FEAT_DIT`
  -- list — NEON crypto under DIT uses `UMOV`/`SMOV`/`INS`/`DUP`, which are DIT-covered.
  -- `fcsel_float.xml` is the sole FP instruction in `FEAT_DIT` and is conservatively `.varTime`.)
  | .dataProc2 w op _rd rn rm =>
    match op with
    | .UDIV => [.divOp w false (s.readReg w rn) (s.readReg w rm)]
    | .SDIV => [.divOp w true (s.readReg w rn) (s.readReg w rm)]
    | .LSLV | .LSRV | .ASRV | .RORV => []
  | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare .. | .fpImm ..
  | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdFmulElem2s .. | .simdFaddpScalar .. => [.varTime]

  -- General-purpose loads & stores
  | .ldr _w sz _signed _rt addr =>
    if !checkAddrSPAligned s addr then []
    else let ea := (evalAddrMode s addr).1; if s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
  | .ldrLit w signed _rt offset =>
    let sz : MemWidth := if signed then .W32 else (w : MemWidth)
    let ea := s.pc + offset; if s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
  | .str sz _rt addr =>
    if !checkAddrSPAligned s addr then []
    else let ea := (evalAddrMode s addr).1; if s.mem.canWrite ea sz.bytes then [.memWrite ea sz.bytes] else []
  | .ldp w signed _rt1 _rt2 addr =>
    if !checkAddrSPAligned s addr then []
    else
      let ea := (evalAddrMode s addr).1; let sz := pairMemWidth w signed
      let step := BitVec.ofNat 64 sz.bytes
      if s.mem.canRead ea sz.bytes && s.mem.canRead (ea + step) sz.bytes then
        [.memRead ea sz.bytes, .memRead (ea + step) sz.bytes]
      else []
  | .stp w _rt1 _rt2 addr =>
    if !checkAddrSPAligned s addr then []
    else
      let ea := (evalAddrMode s addr).1; let sz := pairMemWidth w false
      let step := BitVec.ofNat 64 sz.bytes
      if s.mem.canWrite ea sz.bytes && s.mem.canWrite (ea + step) sz.bytes then
        [.memWrite ea sz.bytes, .memWrite (ea + step) sz.bytes]
      else []
  | .ldnp sz rn _rt _rt2 offset =>
    let addr := AddrMode.Offset rn offset
    if !checkAddrSPAligned s addr then []
    else
      let ea := (evalAddrMode s addr).1
      let msz := pairMemWidth (match sz with | .X64 => .W64 | _ => .W32) false
      let step := BitVec.ofNat 64 msz.bytes
      if s.mem.canRead ea msz.bytes && s.mem.canRead (ea + step) msz.bytes then
        [.memRead ea msz.bytes, .memRead (ea + step) msz.bytes]
      else []
  | .stnp sz rn _rt _rt2 offset =>
    let addr := AddrMode.Offset rn offset
    if !checkAddrSPAligned s addr then []
    else
      let ea := (evalAddrMode s addr).1
      let msz := pairMemWidth (match sz with | .X64 => .W64 | _ => .W32) false
      let step := BitVec.ofNat 64 msz.bytes
      if s.mem.canWrite ea msz.bytes && s.mem.canWrite (ea + step) msz.bytes then
        [.memWrite ea msz.bytes, .memWrite (ea + step) msz.bytes]
      else []
  | .dcZva rt =>
    let ea := s.readReg64 rt &&& ~~~63#64
    if s.mem.canWrite ea 64 then [.memWrite ea 64] else []

  -- Atomics, exclusives, ordered loads/stores, & prefetch
  | .ldarStlr sz isLoad rn _rt =>
    if !checkRegSPAligned s rn then []
    else
      let ea := s.readReg64 rn
      if !sz.isAligned ea then []
      else if isLoad then if s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
      else if s.mem.canWrite ea sz.bytes then [.memWrite ea sz.bytes] else []
  | .ldxr sz _acq rn _rt | .ldapr sz rn _rt =>
    if !checkRegSPAligned s rn then []
    else let ea := s.readReg64 rn; if sz.isAligned ea && s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
  | .stxr sz _rel _rs rn _rt =>
    if !checkRegSPAligned s rn then []
    else let ea := s.readReg64 rn; if sz.isAligned ea && s.mem.canWrite ea sz.bytes then [.memWrite ea sz.bytes] else []
  | .ldxp sz _acq rn _rt _rt2 =>
    if !checkRegSPAligned s rn then []
    else
      let ea := s.readReg64 rn; let step := BitVec.ofNat 64 sz.bytes
      if (ea &&& (step + step - 1#64)) == 0#64 && s.mem.canRead ea (2 * sz.bytes) then
        [.memRead ea sz.bytes, .memRead (ea + step) sz.bytes]
      else []
  | .stxp sz _rel _rs rn _rt _rt2 =>
    if !checkRegSPAligned s rn then []
    else
      let ea := s.readReg64 rn; let step := BitVec.ofNat 64 sz.bytes
      if (ea &&& (step + step - 1#64)) == 0#64 && s.mem.canWrite ea (2 * sz.bytes) then
        [.memWrite ea sz.bytes, .memWrite (ea + step) sz.bytes]
      else []
  | .cas sz _acq _rel rs rn _rt =>
    if !checkRegSPAligned s rn then []
    else
      let ea := s.readReg64 rn
      if sz.isAligned ea && s.mem.canRead ea sz.bytes && s.mem.canWrite ea sz.bytes then
        let expected := match sz with
          | .B8 => ((s.readReg64 rs).truncate 8).zeroExtend 64
          | .H16 => ((s.readReg64 rs).truncate 16).zeroExtend 64
          | .W32 => ((s.readReg64 rs).truncate 32).zeroExtend 64
          | .X64 => s.readReg64 rs
        if s.mem.readSized sz false ea == expected then [.memRead ea sz.bytes, .memWrite ea sz.bytes]
        else [.memRead ea sz.bytes]
      else []
  | .casp sz _acq _rel rs rs2 rn _rt _rt2 =>
    if !checkRegSPAligned s rn then []
    else
      let ea := s.readReg64 rn; let step := BitVec.ofNat 64 sz.bytes
      if (ea &&& (step + step - 1#64)) == 0#64 &&
         s.mem.canRead ea (2 * sz.bytes) && s.mem.canWrite ea (2 * sz.bytes) then
        let w : RegWidth := match sz with | .X64 => .W64 | _ => .W32
        let reads := [.memRead ea sz.bytes, .memRead (ea + step) sz.bytes]
        if s.mem.readSized sz false ea == s.readReg w rs &&
           s.mem.readSized sz false (ea + step) == s.readReg w rs2 then
          reads ++ [.memWrite ea sz.bytes, .memWrite (ea + step) sz.bytes]
        else reads
      else []
  | .atomicRmw _op sz _acq _rel _rs rn _rt =>
    if !checkRegSPAligned s rn then []
    else
      let ea := s.readReg64 rn
      if sz.isAligned ea && s.mem.canRead ea sz.bytes && s.mem.canWrite ea sz.bytes then
        [.memRead ea sz.bytes, .memWrite ea sz.bytes]
      else []
  | .ldapurStlur sz opc rn _rt offset =>
    if !checkRegSPAligned s rn then []
    else
      let ea := s.readReg64 rn + offset
      if !sz.isAligned ea then []
      else if opc == 0#2 then if s.mem.canWrite ea sz.bytes then [.memWrite ea sz.bytes] else []
      else if s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
  | .prfm _prfop addr => [.memRead (evalAddrMode s addr).1 0]
  | .prfmLit _prfop offset => [.memRead (s.pc + offset) 0]

  -- SIMD/FP loads & stores
  | .ldrSimd sz _vt addr =>
    if !checkAddrSPAligned s addr then []
    else let ea := (evalAddrMode s addr).1; if s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
  | .strSimd sz _vt addr =>
    if !checkAddrSPAligned s addr then []
    else let ea := (evalAddrMode s addr).1; if s.mem.canWrite ea sz.bytes then [.memWrite ea sz.bytes] else []
  | .ldrSimdLit sz _vt offset =>
    let ea := s.pc + offset; if s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
  | .ldpSimd sz _vt1 _vt2 addr =>
    if !checkAddrSPAligned s addr then []
    else
      let ea := (evalAddrMode s addr).1; let step := BitVec.ofNat 64 sz.bytes
      if s.mem.canRead ea sz.bytes && s.mem.canRead (ea + step) sz.bytes then
        [.memRead ea sz.bytes, .memRead (ea + step) sz.bytes]
      else []
  | .stpSimd sz _vt1 _vt2 addr =>
    if !checkAddrSPAligned s addr then []
    else
      let ea := (evalAddrMode s addr).1; let step := BitVec.ofNat 64 sz.bytes
      if s.mem.canWrite ea sz.bytes && s.mem.canWrite (ea + step) sz.bytes then
        [.memWrite ea sz.bytes, .memWrite (ea + step) sz.bytes]
      else []
  | .ldnpSimd sz _vt1 _vt2 rn offset =>
    if !checkRegSPAligned s rn then []
    else
      let ea := s.readReg64 rn + offset; let step := BitVec.ofNat 64 sz.bytes
      if s.mem.canRead ea sz.bytes && s.mem.canRead (ea + step) sz.bytes then
        [.memRead ea sz.bytes, .memRead (ea + step) sz.bytes]
      else []
  | .stnpSimd sz _vt1 _vt2 rn offset =>
    if !checkRegSPAligned s rn then []
    else
      let ea := s.readReg64 rn + offset; let step := BitVec.ofNat 64 sz.bytes
      if s.mem.canWrite ea sz.bytes && s.mem.canWrite (ea + step) sz.bytes then
        [.memWrite ea sz.bytes, .memWrite (ea + step) sz.bytes]
      else []
  | .st1SinglePost _q _rm opcode sBit size rn _vt =>
    if !validSimdLdSt1Single opcode sBit size || !checkRegSPAligned s rn then []
    else
      let msz := simdSingleWidth opcode size; let ea := s.readReg64 rn
      if s.mem.canWrite ea msz.bytes then [.memWrite ea msz.bytes] else []
  | .simdLdSt1Single isLoad _q _postIdx _rm opcode sBit size rn _vt =>
    if !validSimdLdSt1Single opcode sBit size || !checkRegSPAligned s rn then []
    else
      let msz := simdSingleWidth opcode size; let ea := s.readReg64 rn
      if isLoad then if s.mem.canRead ea msz.bytes then [.memRead ea msz.bytes] else []
      else if s.mem.canWrite ea msz.bytes then [.memWrite ea msz.bytes] else []
  | .simdLdStSingle isLoad _q _postIdx selem _rm scale sBit size rn _vt =>
    if !validSimdLdStSingle scale sBit size || !(selem == 2 || selem == 3 || selem == 4) ||
       !checkRegSPAligned s rn then []
    else
      let total := selem * (simdLdStSingleWidth scale size).bytes; let ea := s.readReg64 rn
      if isLoad then if s.mem.canRead ea total then [.memRead ea total] else []
      else if s.mem.canWrite ea total then [.memWrite ea total] else []
  | .simdLdSt1Multi isLoad q _size nregs rn _postIdx _rm _vt =>
    if !checkRegSPAligned s rn then []
    else
      let total := nregs * (SimdMemSize.ofQ q).bytes; let ea := s.readReg64 rn
      if isLoad then if s.mem.canRead ea total then [.memRead ea total] else []
      else if s.mem.canWrite ea total then [.memWrite ea total] else []
  | .simdLdStMulti isLoad q size selem rn _postIdx _rm _vt =>
    if (size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4) ||
       !checkRegSPAligned s rn then []
    else
      let total := selem * (SimdMemSize.ofQ q).bytes; let ea := s.readReg64 rn
      if isLoad then if s.mem.canRead ea total then [.memRead ea total] else []
      else if s.mem.canWrite ea total then [.memWrite ea total] else []
  | .simdLd1r _q size rn _postIdx _rm _vt =>
    if !checkRegSPAligned s rn then []
    else
      let msz := MemWidth.ofBits size; let ea := s.readReg64 rn
      if s.mem.canRead ea msz.bytes then [.memRead ea msz.bytes] else []
  | .simdLd2r _q size rn _postIdx _rm _vt =>
    if !checkRegSPAligned s rn then []
    else
      let total := 2 * (MemWidth.ofBits size).bytes; let ea := s.readReg64 rn
      if s.mem.canRead ea total then [.memRead ea total] else []
  | .simdLd3r _q size rn _postIdx _rm _vt =>
    if !checkRegSPAligned s rn then []
    else
      let total := 3 * (MemWidth.ofBits size).bytes; let ea := s.readReg64 rn
      if s.mem.canRead ea total then [.memRead ea total] else []
  | .simdLd4r _q size rn _postIdx _rm _vt =>
    if !checkRegSPAligned s rn then []
    else
      let total := 4 * (MemWidth.ofBits size).bytes; let ea := s.readReg64 rn
      if s.mem.canRead ea total then [.memRead ea total] else []

/-- Pack a byte slice into little-endian 64-bit words (up to 8 bytes per word). -/
def packBytesLE : List (BitVec 8) → List (BitVec 64)
  | [] => []
  | b :: bs =>
    let chunk := b :: bs.take 7
    let w : BitVec 64 := chunk.foldr (fun (byte : BitVec 8) (acc : BitVec 64) =>
      (acc <<< 8) ||| byte.zeroExtend 64) 0#64
    w :: packBytesLE (bs.drop 7)
termination_by bs => bs.length
decreasing_by
  simp [List.length_drop]
  omega

/-- Pack NZCV condition flags into a 4-bit mask in `BitVec 64`. -/
def pstateBits (ps : PState) : BitVec 64 :=
  (if ps.n then 8#64 else 0#64) ||| (if ps.z then 4#64 else 0#64) |||
  (if ps.c then 2#64 else 0#64) ||| (if ps.v then 1#64 else 0#64)

/-- Split a 128-bit SIMD/FP register `v` into `[lo64, hi64]`. -/
def vregWords (s : State) (v : VReg) : List (BitVec 64) :=
  let x := s.vregs.read v
  [x.truncate 64, (x >>> 64).truncate 64]

/-- Loaded (`s.mem`) and stored (`s'.mem`) data bytes for memory-transfer effects in `effs`,
    packed into little-endian 64-bit words. -/
def memDataWords (s s' : State) (effs : List Effect) : List (BitVec 64) :=
  effs.flatMap fun
    | .memRead ea n => if n > 0 then packBytesLE (s.mem.readBytes ea n) else []
    | .memWrite ea n => if n > 0 then packBytesLE (s'.mem.readBytes ea n) else []
    | _ => []

/-- True when `PSTATE.DIT = 1` guarantees data-independent timing for `inst` per the official
    ARM A-Profile A64 XML (`ISA_A64_xml_A_profile-2026-06`, `<operationalnotes>` citing
    `ARMARM_BEICCDDAB3` "About PSTATE.DIT"), or `inst` is a control-flow/immediate/system
    instruction whose architectural effects are already captured by `.pc` / `.svcObs` / `.divOp` /
    `.varTime` (no wildcard catchall, so extending `Arm64.Instr` requires auditing `FEAT_DIT`).

    Key Arm ARM classifications verified against `ISA_A64_xml_A_profile-2026-06`:
    - **DIT-covered (`true`)**: `CRC32{B,H,W,X}` (`crc32.xml`) and `CRC32C{B,H,W,X}`
      (`crc32c.xml`); all modeled GP integer ALU, shifts, multiplies, non-literal loads/stores,
      ordered/exclusive accesses, LSE `LD<op>`/`ST<op>` atomics (except `SWP`), crypto
      (`AES*`, `SHA*`, `PMULL`, `RAX1`, `EOR3`, `BCAX`, `XAR`), and non-saturating /
      non-rounding-halving AdvSIMD integer ops (plus `SQDMULH`, `SQRDMULH`, `SQRDMLAH`).
    - **Not DIT-covered (`false`, emits `.nonDit` even when `PSTATE.DIT = 1`)**:
      * `CAS*`, `CASP*`, `SWP*` (`cas.xml`, `casb.xml`, `cash.xml`, `casp.xml`, `swp*.xml`);
      * PC-relative literal loads `LDR`/`LDRSW` (literal, GP and SIMD&FP: `ldr_lit_gen.xml`,
        `ldrsw_lit.xml`, `ldr_lit_fpsimd.xml`);
      * `MRS`/`MSR` (register) and `DC ZVA` (`mrs.xml`, `msr_reg.xml`, `dc_sys.xml`);
      * AdvSIMD saturating, rounding-halving, and reciprocal-estimate integer ops:
        `SQADD`/`UQADD`, `SQSUB`/`UQSUB`, `SRHADD`/`URHADD`, `SQSHL`/`UQSHL`, `SQRSHL`/`UQRSHL`,
        `SQSHLU`, `SQSHRN`/`SQRSHRN`/`UQSHRN`/`UQRSHRN`, `SQSHRUN`/`SQRSHRUN`, `SUQADD`/`USQADD`,
        `SQABS`/`SQNEG`, `SQXTN`/`UQXTN`, `SQXTUN`, `SQRDMLSH`, `SQDMLAL`, `SQDMLSL`, `SQDMULL`,
        `URECPE`, `URSQRTE`.
    - **Already `.varTime` / `.divOp`**: scalar & vector FP (including `FMOV (general)` in
      `fmov_float_gen.xml`, which is NOT on Arm's `FEAT_DIT` list) and `UDIV`/`SDIV`. -/
def isDitCovered : Instr → Bool
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
  | .nop | .hint .. | .barrier .. | .msrDitImm .. | .udf .. | .system ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect .. | .dataProc1 ..
  | .dataProc2 .. | .dataProc3 .. | .crc32 ..
  | .ldr .. | .str .. | .ldp .. | .stp .. | .ldnp .. | .stnp ..
  | .ldarStlr .. | .ldxr .. | .stxr .. | .ldxp .. | .stxp .. | .ldapr .. | .ldapurStlur ..
  | .prfm .. | .prfmLit ..
  | .ldrSimd .. | .strSimd .. | .ldpSimd .. | .stpSimd .. | .ldnpSimd .. | .stnpSimd ..
  | .st1SinglePost .. | .simdLdSt1Single .. | .simdLdStSingle ..
  | .simdLdSt1Multi .. | .simdLdStMulti ..
  | .simdLd1r .. | .simdLd2r .. | .simdLd3r .. | .simdLd4r ..
  | .simdInsDup .. | .simdAcrossLanes .. | .simdPermute .. | .simdExt .. | .simdTbl ..
  | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar .. | .simdPmull ..
  | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg .. | .cryptoSha512Reg2 ..
  | .cryptoSha512Reg3 .. | .cryptoSha3FourReg .. | .cryptoXar .. => true
  | .sysReg .. | .dcZva .. | .ldrLit .. | .ldrSimdLit .. | .cas .. | .casp .. => false
  | .atomicRmw op .. => op != .SWP
  | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare .. | .fpImm ..
  | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdFmulElem2s .. | .simdFaddpScalar .. => false
  | .simdImmShift _ op immh _ opc _ _ =>
    if immh == 0#4 then !simdImmShiftIsFp immh opc
    else
      !(simdImmShiftIsFp immh opc ||
        (op && opc == 0b01100#5) ||
        opc == 0b01110#5 ||
        (op && (opc == 0b10000#5 || opc == 0b10001#5)) ||
        opc == 0b10010#5 || opc == 0b10011#5)
  | .simdThreeSame _ _ size _ opc _ _ =>
    !(opc == 0b00001#5 || (opc == 0b00010#5 && size != 0b11#2) ||
      opc == 0b00101#5 || opc == 0b01001#5 || opc == 0b01011#5)
  | .simdTwoRegMisc _ u size opc _ _ =>
    !(simdTwoRegMiscIsFp size opc ||
      opc == 0b00011#5 || opc == 0b00111#5 ||
      (u && opc == 0b10010#5 && size != 0b11#2) ||
      (opc == 0b10100#5 && size != 0b11#2) ||
      (opc == 0b11100#5 && size == 0b10#2))
  | .simdThreeDiff _ _ _ _ opc _ _ =>
    !(opc == 9#4 || opc == 11#4 || opc == 13#4)
  | .simdElem op =>
    match op with
    | .fp .. => false
    | .dot .. => true
    | .int _ _ iop _ _ _ _ _ =>
      !(iop == .sqrdmlsh || iop == .sqdmlal || iop == .sqdmlsl || iop == .sqdmull)
  | .simdScalar op =>
    if simdScalarIsFp op then false
    else
      match op with
      | .shiftImm u _ _ opc _ _ =>
        !((u && opc == 0b01100#5) || opc == 0b01110#5 ||
          (u && (opc == 0b10000#5 || opc == 0b10001#5)) ||
          opc == 0b10010#5 || opc == 0b10011#5)
      | .threeSame _ _ _ opc _ _ =>
        !(opc == 0b00001#5 || opc == 0b00101#5 || opc == 0b01001#5 || opc == 0b01011#5)
      | .threeDiff .. => false
      | .twoRegMisc u _ opc _ _ =>
        !(opc == 0b00011#5 || opc == 0b00111#5 || (u && opc == 0b10010#5) || opc == 0b10100#5)
      | .pairwise .. => false

/-- Data values (source register values, including destination registers the instruction also
    reads, NZCV flags, or loaded/stored memory words) observable when `inst` executes without
    `FEAT_DIT` coverage (`PSTATE.DIT = 0` or `isDitCovered inst = false`). Pure control/immediate
    ops (`B`, `BL`, `NOP`, `HINT`, `BARRIER`, `MSR DIT, #imm`, `ADR`, `MOVZ`/`MOVN`,
    `MOVI`/`MVNI`), `UDIV`/`SDIV` (already `.divOp`), and FP ops (already `.varTime`) return `[]`.
    Assumption: `SVC #0` returns `[]` because the Linux kernel runs with `PSTATE.DIT = 1` on
    entry (arm64 kernel DIT support). -/
def nonDitDataVals (s s' : State) (inst : Instr) (baseEffs : List Effect) : List (BitVec 64) :=
  match inst with
  | .b .. | .bl .. | .nop | .hint .. | .barrier .. | .msrDitImm .. | .udf ..
  | .adr .. | .system .. | .prfm .. | .prfmLit ..
  | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare .. | .fpImm ..
  | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdFmulElem2s .. | .simdFaddpScalar .. => []
  | .moveWide w op rd _ _ => if op == .MOVK then [s.readReg w rd] else []
  | .addSubImm w _ _ rn _ _ | .logicalImm w _ _ rn _ | .dataProc1 w _ _ rn => [s.readReg w rn]
  | .bitfield w op rd rn _ _ =>
    if op == .BFM then [s.readReg w rn, s.readReg w rd] else [s.readReg w rn]
  | .extr w _ rn rm _ | .logicalShift w _ _ rn rm _ _
  | .addSubShift w _ _ rn rm _ _ | .addSubExt w _ _ rn rm _ _ => [s.readReg w rn, s.readReg w rm]
  | .addSubCarry w _ _ rn rm | .condCompareReg w _ rn rm _ _ | .condSelect w _ _ rn rm _ =>
    [s.readReg w rn, s.readReg w rm, pstateBits s.pstate]
  | .condCompareImm w _ rn _ _ _ => [s.readReg w rn, pstateBits s.pstate]
  | .dataProc2 w op _ rn rm =>
    match op with
    | .UDIV | .SDIV => []
    | .LSLV | .LSRV | .ASRV | .RORV => [s.readReg w rn, s.readReg w rm]
  | .dataProc3 w op _ rn rm ra =>
    match op with
    | .SMADDL | .SMSUBL | .UMADDL | .UMSUBL =>
      [s.readReg .W32 rn, s.readReg .W32 rm, s.readReg64 ra]
    | .MADD | .MSUB | .SMULH | .UMULH =>
      [s.readReg w rn, s.readReg w rm, s.readReg w ra]
  | .crc32 _ sz _ rn rm =>
    [s.readReg .W32 rn, s.readReg (match sz with | .X64 => .W64 | _ => .W32) rm]
  | .bCond _ _ => [pstateBits s.pstate]
  | .cbz w _ rt _ | .tbz w _ rt _ _ => [s.readReg w rt]
  | .br rn | .blr rn | .ret rn | .dcZva rn => [s.readReg64 rn]
  | .sysReg isRead _ rt => [if isRead then s'.readReg64 rt else s.readReg64 rt]
  | .ldr .. | .ldrLit .. | .str .. | .ldp .. | .stp .. | .ldnp .. | .stnp ..
  | .ldarStlr .. | .ldxr .. | .stxr .. | .ldxp .. | .stxp .. | .ldapr .. | .ldapurStlur ..
  | .ldrSimd .. | .strSimd .. | .ldrSimdLit .. | .ldpSimd .. | .stpSimd ..
  | .ldnpSimd .. | .stnpSimd .. | .st1SinglePost ..
  | .simdLdSt1Multi .. | .simdLdStMulti ..
  | .simdLd1r .. | .simdLd2r .. | .simdLd3r .. | .simdLd4r .. => memDataWords s s' baseEffs
  | .simdLdSt1Single isLoad _ _ _ _ _ _ _ vt =>
    (if isLoad then vregWords s vt else []) ++ memDataWords s s' baseEffs
  | .simdLdStSingle isLoad _ _ selem _ _ _ _ _ vt =>
    (if isLoad then (List.range selem).flatMap fun i => vregWords s (vt + BitVec.ofNat 5 i) else []) ++
    memDataWords s s' baseEffs
  | .cas _ _ _ rs _ rt => s.readReg64 rs :: s.readReg64 rt :: memDataWords s s' baseEffs
  | .atomicRmw _ _ _ _ rs _ _ => s.readReg64 rs :: memDataWords s s' baseEffs
  | .casp _ _ _ rs rs2 _ rt rt2 =>
    s.readReg64 rs :: s.readReg64 rs2 :: s.readReg64 rt :: s.readReg64 rt2 ::
      memDataWords s s' baseEffs
  | .simdImmShift _ _ immh _ opc rn rd =>
    if simdImmShiftIsFp immh opc then []
    else if immh == 0#4 then
      let cmode := opc.extractLsb' 1 4
      if (cmode &&& 0b1001#4) == 0b0001#4 || (cmode &&& 0b1101#4) == 0b1001#4 then
        vregWords s rd
      else []
    else vregWords s rn ++ vregWords s rd
  | .simdInsDup _ op _ _ rn rd =>
    (if !op then [s.readReg64 (Reg.fromZRBits rn)] else []) ++ vregWords s rn ++ vregWords s rd
  | .simdTwoRegMisc _ _ size opc rn rd =>
    if simdTwoRegMiscIsFp size opc then []
    else vregWords s rn ++ vregWords s rd
  | .simdAcrossLanes _ _ _ _ rn _
  | .simdAddpScalar rn _ | .simdDupScalar _ rn _ | .simdShlScalar _ rn _ => vregWords s rn
  | .simdThreeSame _ _ _ rm _ rn rd | .simdThreeDiff _ _ _ rm _ rn rd =>
    vregWords s rn ++ vregWords s rm ++ vregWords s rd
  | .simdPermute _ _ rm _ rn _ | .simdExt _ rm _ rn _
  | .simdPmull _ _ rm rn _ | .cryptoXar rm _ rn _ => vregWords s rn ++ vregWords s rm
  | .simdTbl _ rm len isTbx rn rd =>
    vregWords s rm ++ (if isTbx then vregWords s rd else []) ++
    (List.range (len.toNat + 1)).flatMap fun i => vregWords s (rn + BitVec.ofNat 5 i)
  | .aes _ rd rn | .cryptoSha2Reg _ rn rd | .cryptoSha512Reg2 rn rd =>
    vregWords s rd ++ vregWords s rn
  | .cryptoSha3Reg _ rm rn rd | .cryptoSha512Reg3 _ rm rn rd =>
    vregWords s rd ++ vregWords s rn ++ vregWords s rm
  | .cryptoSha3FourReg _ rm ra rn _ =>
    vregWords s rn ++ vregWords s rm ++ vregWords s ra
  | .simdElem op =>
    match op with
    | .fp .. => []
    | .int _ _ _ _ _ rm rn rd | .dot _ _ _ rm rn rd =>
      vregWords s rn ++ vregWords s rm ++ vregWords s rd
  | .simdScalar op =>
    if simdScalarIsFp op then []
    else
      match op with
      | .threeSame _ _ rm _ rn rd | .threeDiff _ rm _ rn rd =>
        vregWords s rn ++ vregWords s rm ++ vregWords s rd
      | .shiftImm _ _ _ _ rn rd | .twoRegMisc _ _ _ rn rd | .pairwise _ _ rn rd =>
        vregWords s rn ++ vregWords s rd

/-- Single-instruction effects for `inst` in transition `(s, s')`: appends `.nonDit vals` when
    `PSTATE.DIT = 0` (`s.dit = false`) or `inst` is outside Arm's `FEAT_DIT` list
    (`isDitCovered inst = false`) and `inst` accesses register/flag/memory data values. -/
def instEffects (s s' : State) (inst : Instr) : List Effect :=
  let base := instEffectsBase s s' inst
  if s.dit && isDitCovered inst then base
  else
    match nonDitDataVals s s' inst base with
    | [] => base
    | vals => base ++ [.nonDit vals]

/-- Effects emitted by one transition `Step prog s s'`. -/
def stepEffects (prog : Program) (s s' : State) : List Effect :=
  match prog.fetchMem s.mem s.pc with
  | some inst => .pc s.pc :: instEffects s s' inst
  | none => [.pc s.pc]

/-! ## 4. Traced Multi-Step Relation (`StepsTrace`) -/

/-- Reflexive-transitive closure of `Arm64.Step` accumulating `stepEffects prog s1 s2`. -/
inductive StepsTrace (prog : Program) : State → State → List Effect → Prop where
  | refl (s : State) : StepsTrace prog s s []
  | step {s1 s2 s3 : State} {tr : List Effect}
      (h1 : Step prog s1 s2) (h2 : StepsTrace prog s2 s3 tr) :
      StepsTrace prog s1 s3 (stepEffects prog s1 s2 ++ tr)

/-- Inductive demonic reachability (`AF done` with step-totality along every branch) accumulating
    the emitted `Effect` trace prefix `tr` (`tr ++ stepEffects prog s s'` at each step). -/
inductive StepReachesTrace (prog : Program) (done : State → List Effect → Prop) :
    State → List Effect → Prop where
  | here {s : State} {tr : List Effect} (hdone : done s tr) :
      StepReachesTrace prog done s tr
  | step {s : State} {tr : List Effect}
      (hrun : s.status = .Running)
      (hprog : ∃ s', Step prog s s')
      (hnext : ∀ s', Step prog s s' → StepReachesTrace prog done s' (tr ++ stepEffects prog s s')) :
      StepReachesTrace prog done s tr

/-! ## 5. Projections: Constant-Time, External Syscalls, & Memory-Access Bounds -/

/-- Constant-time projection of a single `Effect`: returns `none` for `.varTime` execution,
    erases written output byte values in `.syscall (.write ...)`, and retains every `pc`,
    `memRead`, `memWrite`, `nonDit`, `divOp`, `svcObs`, and syscall metadata/length. -/
def ctEffect? : Effect → Option Effect
  | .varTime => none
  | .syscall (.write fd (some bs) ret) =>
      some (.syscall (.write fd (some (List.replicate bs.length 0#8)) ret))
  | e => some e

/-- Constant-time projection of an effect trace: `some tr'` iff every event has known timing
    leakage, and `none` if any event is `.varTime`. -/
def ctTrace? (tr : List Effect) : Option (List Effect) :=
  tr.mapM ctEffect?

/-- Constant-time equivalence of two single effects (a partial equivalence relation):
    `.varTime` never compares equivalent to any effect, including itself. -/
def ctEffectEquiv (e₁ e₂ : Effect) : Prop :=
  ∃ e, ctEffect? e₁ = some e ∧ ctEffect? e₂ = some e

/-- Constant-time equivalence of two effect traces (a partial equivalence relation):
    both traces have zero `.varTime` events (`ctTrace? = some _`) and identical projections.
    Any trace containing `.varTime` is unrelated to every trace, including itself. -/
def ctTraceEquiv (tr₁ tr₂ : List Effect) : Prop :=
  ∃ t, ctTrace? tr₁ = some t ∧ ctTrace? tr₂ = some t

/-- Logical external syscall trace projected from `tr`. -/
def syscallTrace (tr : List Effect) : List SyscallEvent :=
  tr.filterMap fun
    | .syscall ev => some ev
    | _ => none

/-- Total bytes read or written across `.memRead` and `.memWrite` events in `tr`. -/
def memAccessBytes (tr : List Effect) : Nat :=
  tr.foldl (fun acc e => match e with | .memRead _ n | .memWrite _ n => acc + n | _ => acc) 0

end Arm64

end


