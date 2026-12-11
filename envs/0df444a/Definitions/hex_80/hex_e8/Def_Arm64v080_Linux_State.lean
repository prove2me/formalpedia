-- Prove2me | Definitions.hex_80.hex_e8.Def_Arm64v080_Linux_State
-- name    : Arm64v080_Linux_State
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:06:35.861786+00:00
-- url     : https://prove2.me/theorems/80e83028-e455-5147-a9c0-85877136ba7b
-- title:
--   Arm64.Trusted.Linux.State (v0.80.0) — Linux AArch64 User-Space OS State & VM Metadata
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Linux/State.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Linux/State.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Linux/State.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Linux/State.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Linux/State.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_42.hex_17.Def_Arm64v080_ISA_Memory
public import Definitions.hex_65.hex_b7.Def_Arm64v080_ISA_State

/-!
# Linux AArch64 User-Space OS State & VM Metadata (`Arm64.Trusted.Linux.State`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: Linux-specific per-byte VM metadata (`LinuxVmMeta`: `lazyFree`, `anon`;
  `Memory := Mem LinuxVmMeta`; `isLazyFree`, `isAnon`, `allNoLazyFree`, `allAnon`), Linux kernel
  process/syscall state types (`OutputStream`, `TraceEvent`, `Timespec`,
  `Timespec`, `FsEntry`, `FdAccessMode`, `FdKind`, `FsPath`, `FdEntry`,
  `FsState`, `SigAction`, `SigAltStack`, `LinuxOsState`), and the Linux machine state abbreviation
  `State := CpuState LinuxOsState LinuxVmMeta` with field accessors and mutators.
-/

@[expose] public section

namespace Arm64

/-! ## Linux Per-Byte VM Metadata (`LinuxVmMeta`, `Memory`) -/

/-- Linux per-byte virtual-memory metadata layered on top of architectural 3-bit `Perm`:
    - `lazyFree`: whether the byte is marked `lazyfree` via `madvise(..., MADV_FREE)` (Linux `7.3`,
      asynchronously zeroable until dirtied by a store).
    - `anon`: whether the byte belongs to an anonymous mapping (`vma_is_anonymous` on Linux `7.3`,
      `false` on file-backed `PT_LOAD` pages). -/
structure LinuxVmMeta where
  lazyFree : Bool := false
  anon     : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Linux VM metadata policy for `Mem`: `MADV_FREE` (`lazyFree`) bytes fail closed on reads and
    are dirtied (`lazyFree := false`) on stores while preserving `anon`. -/
instance : VmMeta LinuxVmMeta where
  defaultMeta := {}
  readable v := !v.lazyFree
  onWrite v := { v with lazyFree := false }

/-- Linux AArch64 user-space virtual memory (`Mem LinuxVmMeta`). -/
abbrev Memory := Mem LinuxVmMeta

namespace Mem

/-- Whether the byte at `addr` is mapped and marked `lazyfree` via `MADV_FREE`
    (so its contents may be asynchronously reclaimed to zero by Linux `7.3` until overwritten). -/
def isLazyFree (m : Memory) (addr : BitVec 64) : Bool :=
  match m.cells addr with
  | some (some (_, v), _) => v.lazyFree
  | _ => false

/-- Whether the byte at `addr` is mapped as anonymous memory (`vma_is_anonymous` on Linux `7.3`;
    `false` on unmapped bytes and file-backed `PT_LOAD` pages). -/
def isAnon (m : Memory) (addr : BitVec 64) : Bool :=
  match m.cells addr with
  | some (some (_, v), _) => v.anon
  | _ => false

/-- Every byte of `[addr, addr + n)` (wrapping modulo `2^64`) has `isLazyFree = false`. -/
def allNoLazyFree (m : Memory) (addr : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => !m.isLazyFree addr && m.allNoLazyFree (addr + 1#64) n

/-- Every byte of `[addr, addr + n)` (wrapping modulo `2^64`) is mapped anonymous (`isAnon = true`). -/
def allAnon (m : Memory) (addr : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => m.isAnon addr && m.allAnon (addr + 1#64) n

end Mem

/-! ## Linux Process, Trace, File-System, & Signal State -/

/-- Output stream destination for byte-granular write events (`stdout` = fd 1, `stderr` = fd 2,
    or an arbitrary file descriptor `fd`). -/
inductive OutputStream where
  | stdout
  | stderr
  | fd (num : BitVec 64)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace OutputStream

/-- Map a Linux file descriptor (`1` = `stdout`, `2` = `stderr`) to its `OutputStream`. -/
def ofFd (fd : BitVec 64) : OutputStream :=
  if fd == 1#64 then .stdout
  else if fd == 2#64 then .stderr
  else .fd fd

end OutputStream

/-- Observable event in the execution trace. -/
inductive TraceEvent where
  /-- A byte written by the `write` system call (byte granularity). -/
  | writeByte (stream : OutputStream) (byte : BitVec 8)
  /-- `openat` changed the contents of regular file `path` without writing bytes: it created the
      missing file (`O_CREAT`) or truncated an existing one (`O_TRUNC`, also when it was already
      empty). Not output (`traceStreamBytes` drops it). With the `writeByte (.fd _)` events of
      `write`, it is an event of every system call that changes `FsState.files`, so a trace
      segment without either event tells that the system calls left the files alone. -/
  | fileChanged (path : String)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace TraceEvent

/-- Single-byte write event to `stdout` (`fd = 1`). -/
def stdout (byte : BitVec 8) : TraceEvent := .writeByte .stdout byte

/-- Single-byte write event to `stderr` (`fd = 2`). -/
def stderr (byte : BitVec 8) : TraceEvent := .writeByte .stderr byte

/-- Convert a sequence of bytes written to `stream` into byte-granular `TraceEvent`s. -/
def ofBytes (stream : OutputStream) (bytes : List (BitVec 8)) : List TraceEvent :=
  bytes.map (.writeByte stream)

end TraceEvent

/-- Per-call result of a Linux AArch64 `clock_gettime` syscall (`struct __kernel_timespec` in
    `include/uapi/linux/time_types.h`, written by `put_timespec64` in `kernel/time/time.c`).

    **Per-call invariants guaranteed by the Linux kernel across all modeled clock IDs `0..7`**
    (`CLOCK_REALTIME = 0`, `CLOCK_MONOTONIC = 1`, `CLOCK_PROCESS_CPUTIME_ID = 2`,
    `CLOCK_THREAD_CPUTIME_ID = 3`, `CLOCK_MONOTONIC_RAW = 4`, `CLOCK_REALTIME_COARSE = 5`,
    `CLOCK_MONOTONIC_COARSE = 6`, `CLOCK_BOOTTIME = 7` in `kernel/time/posix-timers.c` and
    `lib/vdso/gettimeofday.c`):
    - **Normalized nanoseconds (`0 ≤ tv_nsec < 1_000_000_000`, enforced by `Fin 1000000000`)**;
    - **Seconds (`sec : BitVec 64`, unconstrained)** (capturing `CONFIG_TIME_NS` negative
      normalization and backward `CLOCK_REALTIME` adjustments). -/
structure Timespec where
  sec  : BitVec 64 := 0#64
  nsec : Fin 1000000000 := ⟨0, Nat.zero_lt_succ _⟩
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Inode payload in the local file system (`file` byte sequence or `dir` directory entry). -/
inductive FsEntry where
  | file (bytes : List (BitVec 8))
  | dir
  deriving DecidableEq, Repr, Inhabited, BEq

/-- File-descriptor access mode (`O_RDONLY`, `O_WRONLY`, `O_RDWR`). -/
inductive FdAccessMode where
  | rdonly
  | wronly
  | rdwr
  deriving DecidableEq, Repr, Inhabited, BEq

namespace FdAccessMode

/-- True when the open file description permits reading (`O_RDONLY` or `O_RDWR`). -/
def canRead : FdAccessMode → Bool
  | .rdonly | .rdwr => true
  | .wronly => false

/-- True when the open file description permits writing (`O_WRONLY` or `O_RDWR`). -/
def canWrite : FdAccessMode → Bool
  | .wronly | .rdwr => true
  | .rdonly => false

end FdAccessMode

/-- Descriptor backend tag for entries in `FsState.fds`:
    - `localFile`: regular file backed by `FsState.files`.
    - `localDir`: read-only directory descriptor (`O_RDONLY`, `S_IFDIR | 0755`) backed by
      `FsState.files`.
    - `stdio`: standard stream (`stdin` / `stdout` / `stderr`), stored out of band from the
      working-directory file namespace (`FsState.entries`) in `FsState.stdin` / `State.trace`.
    - `custom (tag : Nat)`: extension slot for custom descriptor backends sharing `FsState.fds`. -/
inductive FdKind where
  | localFile
  | localDir
  | stdio
  | custom (tag : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Linux 64-bit `MAX_LFS_FILESIZE` (`include/linux/fs.h`, `LLONG_MAX = 2 ^ 63 - 1`): maximum
    file size and byte offset (`loff_t`) representable in a signed 64-bit file offset. -/
def MAX_LFS_FILESIZE : Nat := 2 ^ 63 - 1

/-- Canonical relative path in the working-directory file-system model (`[]` = `"."`). -/
abbrev FsPath := List String

/-- Split `s` on `'/'` into raw path segments using pure `List Char` recursion so path
    normalization reduces directly in the Lean kernel (`rfl` / `decide +kernel`) across `module`
    boundaries. -/
def splitSlash (s : String) : List String :=
  let rec go (cur : List Char) : List Char → List String
    | [] => [String.ofList cur.reverse]
    | '/' :: cs => String.ofList cur.reverse :: go [] cs
    | c :: cs => go (c :: cur) cs
  go [] s.toList

/-- True when `path` begins with `'/'`. -/
def hasLeadingSlash (path : String) : Bool :=
  path.toList.head? == some '/'

/-- True when `path` contains a `".."` path segment. -/
def hasDotDot (path : String) : Bool :=
  (splitSlash path).contains ".."

/-- Normalize a relative POSIX pathname into its canonical non-empty, non-`"."` path segments
    (`normalizePath "./coins" = ["coins"]`, `normalizePath ".//a/./b/" = ["a", "b"]`,
    `normalizePath "." = []`, `normalizePath "./" = []`). -/
def normalizePath (path : String) : FsPath :=
  (splitSlash path).filter fun seg => !seg.isEmpty && seg != "."

/-- Non-empty path prefixes of `segs` in top-down order
    (`FsPath.nonEmptyPrefixes ["a", "b", "c"] = [["a"], ["a", "b"], ["a", "b", "c"]]`). -/
def FsPath.nonEmptyPrefixes : FsPath → List FsPath
  | [] => []
  | s :: rest => [s] :: (nonEmptyPrefixes rest).map (s :: ·)

/-- Join `List (List Char)` segments with `'/'` using pure `List Char` recursion. -/
def joinSlashChars : List (List Char) → List Char
  | [] => []
  | [s] => s
  | s :: rest => s ++ ('/' :: joinSlashChars rest)

/-- Canonical `String` form of `p : FsPath` (`[] ↦ "."`, `["a", "b"] ↦ "a/b"`). -/
def FsPath.toPathString : FsPath → String
  | [] => "."
  | segs => String.ofList (joinSlashChars (segs.map String.toList))

/-- Open file description entry in the process file-descriptor table (regular files, read-only
    directories, and standard streams). -/
structure FdEntry where
  path    : String
  accMode : FdAccessMode
  append  : Bool := false
  cloexec : Bool := false
  offset  : Nat  := 0
  kind    : FdKind := .localFile
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Process working-directory file-system tree (`entries`, keyed by canonical `FsPath` relative to
    `AT_FDCWD`, with `[]` denoting `"."`), out-of-band standard input stream bytes (`stdin`), and
    open file-descriptor table (`fd ∈ [3, 1024)` plus standard streams `0, 1, 2`). -/
structure FsState where
  entries : FsPath → Option FsEntry := fun p => if p.isEmpty then some .dir else none
  stdin   : List (BitVec 8) := []
  fds     : BitVec 64 → Option FdEntry := fun _ => none
  deriving Inhabited

namespace FsState

/-- Maximum open file descriptor number + 1 (`RLIMIT_NOFILE = 1024`). -/
def maxOpenFds : Nat := 1024

/-- Look up canonical relative path `p` in `fs`, treating CWD (`[]`) as always `.dir`. -/
def getEntry (fs : FsState) (p : FsPath) : Option FsEntry :=
  if p.isEmpty then some .dir else fs.entries p

/-- Update canonical relative path `p` in `fs.entries`. -/
def setEntry (fs : FsState) (p : FsPath) (e : Option FsEntry) : FsState :=
  { fs with entries := fun q => if q == p then e else fs.entries q }

/-- Look up `path` in `fs` under its canonical `normalizePath` key. -/
def files (fs : FsState) (path : String) : Option FsEntry :=
  fs.getEntry (normalizePath path)

/-- Update `path` in `fs` under its canonical `normalizePath` key (`(fs.setFile "./f" v).files "f" = v` by `rfl`). -/
def setFile (fs : FsState) (path : String) (e : Option FsEntry) : FsState :=
  fs.setEntry (normalizePath path) e

/-- Byte sequence backing an open `.localFile` or `.stdio` descriptor (`fs.stdin` for `.stdio`,
    `fs.files desc.path` regular-file bytes for `.localFile`, `[]` otherwise). -/
def fdBytes (fs : FsState) (desc : FdEntry) : List (BitVec 8) :=
  match desc.kind with
  | .stdio => fs.stdin
  | .localFile => match fs.files desc.path with | some (.file bs) => bs | _ => []
  | .localDir | .custom _ => []

/-- Update descriptor `fd` in `fs.fds`. -/
def setFd (fs : FsState) (fd : BitVec 64) (e : Option FdEntry) : FsState :=
  { fs with fds := fun k => if k == fd then e else fs.fds k }

/-- Allocate the lowest unused file descriptor `fd ∈ [3, maxOpenFds)`. -/
def allocFd (fs : FsState) : Option (BitVec 64) :=
  ((List.range (maxOpenFds - 3)).find? fun i =>
    fs.fds (BitVec.ofNat 64 (i + 3)) == none).map fun i => BitVec.ofNat 64 (i + 3)

end FsState

/-- Per-signal 32-byte kernel disposition entry (`struct k_sigaction` on AArch64 Linux,
    `include/linux/signal_types.h` and `arch/arm64/include/uapi/asm/signal.h`):
    `handler` (`0` = `SIG_DFL`, `1` = `SIG_IGN`, or a recorded user-space handler address for
    synchronous fault signals `SIGSEGV` / `SIGBUS`), `flags`, `restorer`, and 64-bit `mask`. -/
structure SigAction where
  handler  : BitVec 64 := 0#64
  flags    : BitVec 64 := 0#64
  restorer : BitVec 64 := 0#64
  mask     : BitVec 64 := 0#64
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Per-thread alternate signal stack configuration (`current->sas_ss_sp`, `current->sas_ss_size`,
    `current->sas_ss_flags` in `include/linux/sched.h`, `include/linux/sched/signal.h:571-615`, and
    `kernel/signal.c:4458`): `sp` (`0` when disabled), `size` (`0` when disabled, reporting
    `SS_DISABLE = 2`), and the raw stored `ssFlags` word (`sas_ss_flags`). -/
@[ext]
structure SigAltStack where
  sp      : BitVec 64 := 0#64
  size    : BitVec 64 := 0#64
  ssFlags : BitVec 32 := 0#32
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Linux user-space process OS state carried in `CpuState.os` for Linux syscalls and process
    specifications (`brkStart`, `brk`, `fs`, `trace`, `sigActions`, `sigAltStack`, `sigMask`,
    `sigPending`, `physMemAvail`). -/
@[ext]
structure LinuxOsState where
  /-- Initial program break (`mm->start_brk`), fixed at load or snapshot time. -/
  brkStart     : BitVec 64 := 0#64
  /-- Current program break (`mm->brk`). -/
  brk          : BitVec 64 := 0#64
  /-- Cooperative local-disk file system and open file-descriptor table. -/
  fs           : FsState := {}
  /-- Byte-level observable execution trace. -/
  trace        : List TraceEvent := []
  /-- Per-signal recorded kernel `k_sigaction` table (`1..64`), initialized to `SIG_DFL`. -/
  sigActions   : BitVec 32 → SigAction := fun _ => {}
  /-- Per-thread alternate signal stack configuration. -/
  sigAltStack  : SigAltStack := {}
  /-- Per-thread blocked signal mask (`current->blocked`, bit `sig - 1` for `1 ≤ sig ≤ 64`). -/
  sigMask      : BitVec 64 := 0#64
  /-- Per-thread pending signal bitset (`bit sig - 1` for `1 ≤ sig ≤ 64`). -/
  sigPending   : BitVec 64 := 0#64
  /-- Remaining dynamic physical `Perm.rw` byte budget (`mm/mmap.c` `accountable_mapping`). -/
  physMemAvail : Nat := 0
  deriving Inhabited

/-- Complete Linux AArch64 user-space process state (`CpuState LinuxOsState LinuxVmMeta`). -/
abbrev State := CpuState LinuxOsState LinuxVmMeta

namespace CpuState

/-- Initial program break (`mm->start_brk`). -/
@[inline] def brkStart (s : State) : BitVec 64 := s.os.brkStart

/-- Current program break (`mm->brk`). -/
@[inline] def brk (s : State) : BitVec 64 := s.os.brk

/-- Cooperative local-disk file system and open file-descriptor table. -/
@[inline] def fs (s : State) : FsState := s.os.fs

/-- Observable execution trace. -/
@[inline] def trace (s : State) : List TraceEvent := s.os.trace

/-- Per-signal recorded kernel `k_sigaction` table. -/
@[inline] def sigActions (s : State) : BitVec 32 → SigAction := s.os.sigActions

/-- Per-thread alternate signal stack configuration. -/
@[inline] def sigAltStack (s : State) : SigAltStack := s.os.sigAltStack

/-- Per-thread blocked signal mask. -/
@[inline] def sigMask (s : State) : BitVec 64 := s.os.sigMask

/-- Per-thread pending signal bitset. -/
@[inline] def sigPending (s : State) : BitVec 64 := s.os.sigPending

/-- Remaining dynamic physical `Perm.rw` byte budget. -/
@[inline] def physMemAvail (s : State) : Nat := s.os.physMemAvail

/-- Update the program break (`brk`). -/
def setBrk (s : State) (newBrk : BitVec 64) : State :=
  { s with os := { s.os with brk := newBrk } }

/-- Update the remaining dynamic physical `Perm.rw` byte budget (`physMemAvail`). -/
def setPhysMemAvail (s : State) (n : Nat) : State :=
  { s with os := { s.os with physMemAvail := n } }

/-- Update the local file system and file-descriptor state (`fs`). -/
def setFs (s : State) (newFs : FsState) : State :=
  { s with os := { s.os with fs := newFs } }

/-- Read the recorded kernel signal disposition for signal `sig`. -/
def getSigAction (s : State) (sig : BitVec 32) : SigAction :=
  s.os.sigActions sig

/-- Update the recorded kernel signal disposition for signal `sig`. -/
def setSigAction (s : State) (sig : BitVec 32) (act : SigAction) : State :=
  { s with os := { s.os with sigActions := fun k => if k == sig then act else s.os.sigActions k } }

/-- Update the recorded alternate signal stack (`sigAltStack`). -/
def setSigAltStack (s : State) (sas : SigAltStack) : State :=
  { s with os := { s.os with sigAltStack := sas } }

/-- Update the blocked signal mask (`sigMask`). -/
def setSigMask (s : State) (mask : BitVec 64) : State :=
  { s with os := { s.os with sigMask := mask } }

/-- Update the pending signal bitset (`sigPending`). -/
def setSigPending (s : State) (pending : BitVec 64) : State :=
  { s with os := { s.os with sigPending := pending } }

/-- Append byte-level events to the observable execution trace (`s.trace ++ evs`). -/
def appendTrace (s : State) (evs : List TraceEvent) : State :=
  { s with os := { s.os with trace := s.os.trace ++ evs } }

/-- Extract all bytes written to `stdout` (`fd = 1`) from `s.trace`, in order. -/
def stdoutBytes (s : State) : List (BitVec 8) :=
  s.os.trace.filterMap fun
    | .writeByte .stdout b => some b
    | _ => none

/-- Extract all bytes written to `stderr` (`fd = 2`) from `s.trace`, in order. -/
def stderrBytes (s : State) : List (BitVec 8) :=
  s.os.trace.filterMap fun
    | .writeByte .stderr b => some b
    | _ => none

end CpuState

end Arm64


