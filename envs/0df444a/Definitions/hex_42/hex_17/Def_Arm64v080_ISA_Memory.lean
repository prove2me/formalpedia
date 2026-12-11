-- Prove2me | Definitions.hex_42.hex_17.Def_Arm64v080_ISA_Memory
-- name    : Arm64v080_ISA_Memory
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:04:39.978706+00:00
-- url     : https://prove2.me/theorems/4217f5d5-c007-51f1-8e9e-7fd7b90acf20
-- title:
--   Arm64.Trusted.ISA.Memory (v0.80.0) — ARM64 Byte-Addressable Little-Endian Virtual Memory
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/ISA/Memory.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/ISA/Memory.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/ISA/Memory.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/ISA/Memory.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/ISA/Memory.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
Also the constructor `Step.extern` renamed `Step.externHook` in comments (see below).
No other change.
-/

module

public import Definitions.hex_57.hex_fe.Def_Arm64v080_ISA_Syntax

/-!
# ARM64 Byte-Addressable Little-Endian Virtual Memory (`Arm64.Mem`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Pure architectural 3-bit memory permissions (`Perm`: `r`, `w`, `x`,
  with `Perm.protNone`, `Perm.ro`, `Perm.rw`, `Perm.rx`, `Perm.frozen`), per-byte OS virtual-memory
  metadata policy (`VmMeta`, defaulting to `Unit`), 64-bit byte-addressable virtual memory
  (`Mem V`, mapping addresses to optional `(Perm × V)` metadata and byte values), permission
  predicates (`canRead`, `canWrite`, `canExec`, `canMap`, `countPerm`, `countRw`), little-endian
  accessors (`read8`..`read128`, `write8`..`write128`, `readBytes`, `writeBytes`), and mapping
  helpers (`mapFresh`, `mapZero`).
- **When to read**: Use this header or `lean-sig outline Arm64/Trusted/ISA/Memory.lean` for API names;
  use the untrusted program logic in `ProofLib/Logic/` for reasoning about memory in proofs (and
  `Specs/Dsl/SepLogic.lean` for library specifications).

## Conservative Permissions, `Option Perm`, & W^X
`read*`/`write*` ignore permissions; `Arm64.execInstPure` checks `canRead`/`canWrite`/`canExec`
before every access and faults otherwise. Writes never alter architectural permissions.
A byte's permission in `Mem V` is `m.perm a : Option Perm`:
- `none` is **unmapped**. Permissions are *conservative* (at most the real machine's):
  **"unmapped" (`none`) means "not known to be accessible", not "guaranteed to fault"**, so proofs
  must avoid unmapped bytes without deriving facts from unmappedness.
- `some p` is **mapped** (`(m.perm a).mapped = (m.perm a).isSome = true`) with architectural
  protection bits `p : Perm` (`r`, `w`, `x`). In particular, `some Perm.protNone`
  (`some ⟨false, false, false⟩`) is a mapped inaccessible guard page: reserved in the virtual
  address space (`canMap = false`), inaccessible (`canRead = canWrite = canExec = false`), and not
  frozen (`frozen = false`).
- Executable memory is never writable (`canWrite` requires `w ∧ ¬x`, W^X), ensuring loaded
  instructions remain immutable across execution.
-/

@[expose] public section

namespace Arm64

/-- Architectural memory protection bits of a mapped byte of virtual memory: readable (`r`),
    writable (`w`), and executable (`x`). OS-specific per-byte VM state (such as lazy-reclaim or
    anonymous-mapping metadata) lives outside `Perm` in the `VmMeta` parameter of `Mem`. -/
structure Perm where
  r : Bool
  w : Bool
  x : Bool
  deriving DecidableEq, Repr, Inhabited

namespace Perm

/-- Mapped with no access (`---`): reserved in the virtual address space, inaccessible to
    loads, stores, and instruction fetches (`r = w = x = false`), and not frozen (`frozen = false`). -/
def protNone : Perm := ⟨false, false, false⟩
/-- Read-only (`r--`). -/
def ro : Perm := ⟨true, false, false⟩
/-- Read-write (`rw-`). -/
def rw : Perm := ⟨true, true, false⟩
/-- Read-execute (`r-x`), for code. -/
def rx : Perm := ⟨true, false, true⟩

/-- The mapped byte is read-only or executable and not writable. Its contents, permission, and
    VM metadata are *frozen*: nothing during execution may change them (see `Mem.KeepsFrozen`). -/
def frozen (p : Perm) : Bool := (p.r || p.x) && !p.w

end Perm

/-- An optional byte permission is mapped iff it is `some p` (`isSome`). -/
@[simp, reducible] def _root_.Option.mapped (p : Option Perm) : Bool := p.isSome

/-- An optional byte permission is readable iff it is `some q` with `q.r = true`. -/
@[simp, reducible] def _root_.Option.r (p : Option Perm) : Bool :=
  match p with
  | some q => q.r
  | none => false

/-- An optional byte permission is writable iff it is `some q` with `q.w = true`. -/
@[simp, reducible] def _root_.Option.w (p : Option Perm) : Bool :=
  match p with
  | some q => q.w
  | none => false

/-- An optional byte permission is executable iff it is `some q` with `q.x = true`. -/
@[simp, reducible] def _root_.Option.x (p : Option Perm) : Bool :=
  match p with
  | some q => q.x
  | none => false

/-- An optional byte permission is frozen iff it is `some q` with `q.frozen = true`. -/
@[simp, reducible] def _root_.Option.frozen (p : Option Perm) : Bool :=
  match p with
  | some q => q.frozen
  | none => false

/-- OS-specific per-byte virtual-memory metadata policy for `Mem V`:
    - `defaultMeta`: metadata assigned to freshly mapped bytes (`ofFn`, `mapFresh`, `mapZero`).
    - `readable v`: additional OS readability guard checked by `Mem.canRead` alongside `Perm.r`
      (for example, rejecting loads from unwritten `MADV_FREE` pages on Linux).
    - `onWrite v`: metadata transition performed when a store writes to the byte (for example,
      dirtying a PTE and clearing `lazyFree` on Linux).

    The default `Unit` instance models pure architectural `(r, w, x)` memory with no extra
    per-byte state. -/
class VmMeta (V : Type) where
  defaultMeta : V
  readable : V → Bool := fun _ => true
  onWrite : V → V := id

/-- Pure architectural memory has no extra per-byte OS metadata. -/
instance : VmMeta Unit where
  defaultMeta := ()

/-- Byte-addressable 64-bit virtual memory parameterized by per-byte OS VM metadata `V`:
    a partial map from addresses to an optional `(Perm × V)` entry and a byte (`BitVec 8`).
    `none` is an untouched address (unmapped, byte `0`).

    **Representation.** A total function into `Option` is the simplest faithful model of the full
    64-bit address space and makes pointwise lemmas (read-over-write, permission-over-write)
    one-line case splits.

    **Interface.** Clients use the derived accessors `read8` (the byte, `0` if absent), `perm`
    (`Option Perm`: `none` if unmapped, `some p` if mapped with protection `p`), `meta`
    (`Option V`), and `metaReadable` together with the lemmas in `ProofLib`, never `cells` directly.

    **Writes to unmapped addresses.** `write8` preserves unmappedness (`none`), reserving
    `some (Perm.protNone, _)` exclusively for mapped `PROT_NONE` pages. -/
@[ext]
structure Mem (V : Type := Unit) where
  cells : BitVec 64 → Option (Option (Perm × V) × BitVec 8)

namespace Mem

/-- All-zero, unmapped initial memory: no cells. -/
def empty {V : Type} : Mem V := ⟨fun _ => none⟩

/-- The default `Mem V` is `empty`. -/
instance {V : Type} : Inhabited (Mem V) := ⟨empty⟩

/-- The memory with byte `bytes a`, optional permission `perm a`, and default VM metadata at
    every address. -/
def ofFn {V : Type} [VmMeta V] (bytes : BitVec 64 → BitVec 8)
    (perm : BitVec 64 → Option Perm := fun _ => none) : Mem V :=
  ⟨fun a => some ((perm a).map (·, VmMeta.defaultMeta), bytes a)⟩

/-- Architectural 3-bit protection (`r`, `w`, `x`) of the byte at `addr` (`none` if unmapped,
    `some p` if mapped with `p`). Invariant under stores (`write8`). -/
def perm {V : Type} (m : Mem V) (addr : BitVec 64) : Option Perm :=
  match m.cells addr with
  | some (some (p, _), _) => some p
  | _ => none

/-- Per-byte OS VM metadata at `addr` (`none` if unmapped, `some v` if mapped with `v`). -/
def vmMeta {V : Type} (m : Mem V) (addr : BitVec 64) : Option V :=
  match m.cells addr with
  | some (some (_, v), _) => some v
  | _ => none

/-- Whether the OS VM metadata at `addr` permits deterministic reads (`true` when unmapped or
    when `VmMeta.readable v = true`). For `Mem Unit`, always `true`. -/
def metaReadable {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) : Bool :=
  match m.cells addr with
  | some (some (_, v), _) => VmMeta.readable v
  | _ => true

/-- Read a single byte (`8` bits) at `addr` (`0` if unmapped). -/
def read8 {V : Type} (m : Mem V) (addr : BitVec 64) : BitVec 8 :=
  match m.cells addr with
  | some (_, b) => b
  | none => 0#8

/-- Write a single byte (`8` bits) at `addr`. Architectural permissions (`m.perm`) are unchanged;
    per-byte OS metadata transitions via `VmMeta.onWrite`. -/
def write8 {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (val : BitVec 8) : Mem V :=
  ⟨fun a =>
    if a = addr then
      let pv' := match m.cells addr with
        | some (some (p, v), _) => some (p, VmMeta.onWrite v)
        | _ => none
      some (pv', val)
    else
      m.cells a⟩

/-- Read a 16-bit halfword in little-endian byte order at `addr`. -/
def read16 {V : Type} (m : Mem V) (addr : BitVec 64) : BitVec 16 :=
  let b0 := m.read8 (addr + 0#64)
  let b1 := m.read8 (addr + 1#64)
  b1 ++ b0

/-- Write a 16-bit halfword in little-endian byte order at `addr`. -/
def write16 {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (val : BitVec 16) : Mem V :=
  let m := m.write8 (addr + 0#64) (val.extractLsb' 0 8)
  let m := m.write8 (addr + 1#64) (val.extractLsb' 8 8)
  m

/-- Read a 32-bit word in little-endian byte order at `addr`. -/
def read32 {V : Type} (m : Mem V) (addr : BitVec 64) : BitVec 32 :=
  let b0 := m.read8 (addr + 0#64)
  let b1 := m.read8 (addr + 1#64)
  let b2 := m.read8 (addr + 2#64)
  let b3 := m.read8 (addr + 3#64)
  b3 ++ b2 ++ b1 ++ b0

/-- Write a 32-bit word in little-endian byte order at `addr`. -/
def write32 {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (val : BitVec 32) : Mem V :=
  let m := m.write8 (addr + 0#64) (val.extractLsb' 0 8)
  let m := m.write8 (addr + 1#64) (val.extractLsb' 8 8)
  let m := m.write8 (addr + 2#64) (val.extractLsb' 16 8)
  let m := m.write8 (addr + 3#64) (val.extractLsb' 24 8)
  m

/-- Read a 64-bit doubleword in little-endian byte order at `addr`. -/
def read64 {V : Type} (m : Mem V) (addr : BitVec 64) : BitVec 64 :=
  let b0 := m.read8 (addr + 0#64)
  let b1 := m.read8 (addr + 1#64)
  let b2 := m.read8 (addr + 2#64)
  let b3 := m.read8 (addr + 3#64)
  let b4 := m.read8 (addr + 4#64)
  let b5 := m.read8 (addr + 5#64)
  let b6 := m.read8 (addr + 6#64)
  let b7 := m.read8 (addr + 7#64)
  b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

/-- Write a 64-bit doubleword in little-endian byte order at `addr`. -/
def write64 {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (val : BitVec 64) : Mem V :=
  let m := m.write8 (addr + 0#64) (val.extractLsb' 0 8)
  let m := m.write8 (addr + 1#64) (val.extractLsb' 8 8)
  let m := m.write8 (addr + 2#64) (val.extractLsb' 16 8)
  let m := m.write8 (addr + 3#64) (val.extractLsb' 24 8)
  let m := m.write8 (addr + 4#64) (val.extractLsb' 32 8)
  let m := m.write8 (addr + 5#64) (val.extractLsb' 40 8)
  let m := m.write8 (addr + 6#64) (val.extractLsb' 48 8)
  let m := m.write8 (addr + 7#64) (val.extractLsb' 56 8)
  m

/-- Read memory of `size` bytes (`B8`, `H16`, `W32`, `X64`), zero-extended or sign-extended to 64 bits. -/
def readSized {V : Type} (m : Mem V) (size : MemWidth) (signed : Bool) (addr : BitVec 64) : BitVec 64 :=
  match size with
  | .B8  =>
    let b := m.read8 addr
    if signed then b.signExtend 64 else b.zeroExtend 64
  | .H16 =>
    let h := m.read16 addr
    if signed then h.signExtend 64 else h.zeroExtend 64
  | .W32 =>
    let w := m.read32 addr
    if signed then w.signExtend 64 else w.zeroExtend 64
  | .X64 =>
    m.read64 addr

/-- Write memory of `size` bytes (`B8`, `H16`, `W32`, `X64`) from a 64-bit value. -/
def writeSized {V : Type} [VmMeta V] (m : Mem V) (size : MemWidth) (addr : BitVec 64) (val : BitVec 64) : Mem V :=
  match size with
  | .B8  => m.write8 addr (val.truncate 8)
  | .H16 => m.write16 addr (val.truncate 16)
  | .W32 => m.write32 addr (val.truncate 32)
  | .X64 => m.write64 addr val

/-- Read a 128-bit quadword in little-endian byte order at `addr`. -/
def read128 {V : Type} (m : Mem V) (addr : BitVec 64) : BitVec 128 :=
  let lo := m.read64 addr
  let hi := m.read64 (addr + 8#64)
  hi ++ lo

/-- Write a 128-bit quadword in little-endian byte order at `addr`. -/
def write128 {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (val : BitVec 128) : Mem V :=
  let m := m.write64 addr (val.extractLsb' 0 64)
  let m := m.write64 (addr + 8#64) (val.extractLsb' 64 64)
  m

/-- Read memory of `SimdMemSize` (`B8`, `H16`, `S32`, `D64`, `Q128`), zero-extended to 128 bits. -/
def readSimdSized {V : Type} (m : Mem V) (size : SimdMemSize) (addr : BitVec 64) : BitVec 128 :=
  match size with
  | .B8   => (m.read8 addr).zeroExtend 128
  | .H16  => (m.read16 addr).zeroExtend 128
  | .S32  => (m.read32 addr).zeroExtend 128
  | .D64  => (m.read64 addr).zeroExtend 128
  | .Q128 => m.read128 addr

/-- Write memory of `SimdMemSize` (`B8`, `H16`, `S32`, `D64`, `Q128`) from a 128-bit SIMD register value. -/
def writeSimdSized {V : Type} [VmMeta V] (m : Mem V) (size : SimdMemSize) (addr : BitVec 64) (val : BitVec 128) : Mem V :=
  match size with
  | .B8   => m.write8 addr (val.truncate 8)
  | .H16  => m.write16 addr (val.truncate 16)
  | .S32  => m.write32 addr (val.truncate 32)
  | .D64  => m.write64 addr (val.truncate 64)
  | .Q128 => m.write128 addr val

/-- Read `count` contiguous bytes starting at `base`
    (`[m.read8 (base + 0), m.read8 (base + 1), ..., m.read8 (base + (count - 1))]`). -/
def readBytes {V : Type} (m : Mem V) (base : BitVec 64) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => m.read8 base :: m.readBytes (base + 1#64) n

/-- Write a contiguous list of bytes starting at `base`, so that byte `i` lands at `base + i`.
    Used to load statically initialized data into memory. -/
def writeBytes {V : Type} [VmMeta V] (m : Mem V) (base : BitVec 64) : List (BitVec 8) → Mem V
  | [] => m
  | b :: rest => (m.write8 base b).writeBytes (base + 1#64) rest

/-! ## Permissions -/

/-- Every byte of `[addr, addr + n)` (wrapping modulo `2^64`) has an optional permission satisfying `p`. -/
def allPerm {V : Type} (m : Mem V) (p : Option Perm → Bool) (addr : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => p (m.perm addr) && m.allPerm p (addr + 1#64) n

/-- Every byte of `[addr, addr + n)` (wrapping modulo `2^64`) satisfies `metaReadable`. -/
def allMetaReadable {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => m.metaReadable addr && m.allMetaReadable (addr + 1#64) n

/-- `[addr, addr + n)` is deterministically readable (`r = true` and `metaReadable = true`). -/
def canRead {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (n : Nat) : Bool :=
  m.allPerm (·.r) addr n && m.allMetaReadable addr n

/-- `[addr, addr + n)` is writable: `w` and **not** `x`. Stores to executable memory always
    fault, so the code of a loaded program never changes. -/
def canWrite {V : Type} (m : Mem V) (addr : BitVec 64) (n : Nat) : Bool :=
  m.allPerm (fun p => p.w && !p.x) addr n

/-- `[addr, addr + n)` is executable. -/
def canExec {V : Type} (m : Mem V) (addr : BitVec 64) (n : Nat) : Bool :=
  m.allPerm (·.x) addr n

/-- `[addr, addr + n)` is unmapped (`!(m.perm a).mapped` for every byte). -/
def canMap {V : Type} (m : Mem V) (addr : BitVec 64) (n : Nat) : Bool :=
  m.allPerm (fun p => !p.mapped) addr n

/-- Number of bytes in `[addr, addr + n)` (wrapping modulo `2^64`) whose optional permission
    satisfies `p`. -/
def countPerm {V : Type} (m : Mem V) (p : Option Perm → Bool) (addr : BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 => (if p (m.perm addr) then 1 else 0) + m.countPerm p (addr + 1#64) n

/-- Number of bytes in `[addr, addr + n)` mapped with `Perm.rw` (`m.perm a == some Perm.rw`). -/
def countRw {V : Type} (m : Mem V) (addr : BitVec 64) (n : Nat) : Nat :=
  m.countPerm (· == some Perm.rw) addr n

/-- Byte `a` is frozen in `m`: mapped read-only or executable and not writable (`Option.frozen`). -/
def Frozen {V : Type} (m : Mem V) (a : BitVec 64) : Prop := (m.perm a).frozen = true

/-- `m'` keeps every byte that is frozen in `m`: same contents, same permission, and same OS VM
    metadata (`vmMeta`). Every `Step` does this (instructions only store to `canWrite` bytes; extern
    hooks must, see `Step.externHook`), so code and read-only data stay loaded throughout execution. -/
def KeepsFrozen {V : Type} (m m' : Mem V) : Prop :=
  ∀ a, m.Frozen a →
    m'.read8 a = m.read8 a ∧ m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a

/-- Map the currently unmapped bytes of `[base, base + len)` with permission `p` and VM metadata
    `v` (defaulting to `VmMeta.defaultMeta`); mapped bytes are unchanged. Contents are unchanged
    (`read8`, `0` for an address without a cell). Never touches frozen bytes. -/
def mapFresh {V : Type} [VmMeta V] (m : Mem V) (base : BitVec 64) (len : Nat)
    (p : Perm) (v : V := VmMeta.defaultMeta) : Mem V :=
  ⟨fun a =>
    if (a - base).toNat < len && !(m.perm a).mapped then some (some (p, v), m.read8 a) else m.cells a⟩

/-- Map the currently unmapped bytes of `[base, base + len)` read-write and zero-filled with
    `VmMeta.defaultMeta`; mapped bytes are unchanged. Never touches frozen bytes. -/
def mapZero {V : Type} [VmMeta V] (m : Mem V) (base : BitVec 64) (len : Nat) : Mem V :=
  ⟨fun a =>
    if (a - base).toNat < len && !(m.perm a).mapped then
      some (some (Perm.rw, VmMeta.defaultMeta), 0#8)
    else m.cells a⟩

end Mem

/-- Number of bytes accessed by a SIMD load or store of size `sz`. -/
@[simp, reducible] def SimdMemSize.bytes : SimdMemSize → Nat
  | .B8 => 1 | .H16 => 2 | .S32 => 4 | .D64 => 8 | .Q128 => 16

end Arm64


