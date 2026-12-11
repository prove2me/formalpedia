-- Prove2me | Definitions.hex_f2.hex_3e.Def_Arm64v080_Pure_Bytes
-- name    : Arm64v080_Pure_Bytes
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:03:27.636618+00:00
-- url     : https://prove2.me/theorems/f23ee2f0-fe35-5269-980d-b4db8144c8bf
-- title:
--   Arm64.Trusted.Pure.Bytes (v0.80.0) — Trusted Pure Byte-Encoding and Lookup Definitions
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Pure/Bytes.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Pure/Bytes.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Pure/Bytes.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Pure/Bytes.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Pure/Bytes.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

/-!
# Trusted Pure Byte-Encoding and Lookup Definitions (`Arm64.Trusted.Pure.Bytes`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `Init`-only pure definitions,
  0 theorems). Safe for import by untrusted `Proofs/Pure/` modules (`D10.A`).
- **Purpose & Key Exports**: Little-endian byte/word conversions (`Obj.bytesLE`,
  `Obj.wordOfBytesLE`, `Obj.bytesOfWordLE`, `leBytes16`/`32`/`64`/`128`,
  `word16OfBytesLE`/`32`/`64`/`128`, `Process.listGetByte`, `Process.listReadU16LE`/`32`/`64`,
  `Process.bytesOfString`) and association-list / byte-subslice helpers (`Obj.lookup`,
  `Obj.lookupUnique`, `Obj.bytesAt`).
-/

@[expose] public section

namespace Arm64

/-- 2-byte little-endian encoding of a 16-bit halfword. -/
def leBytes16 (v : BitVec 16) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8]

/-- 4-byte little-endian encoding of a 32-bit word. -/
def leBytes32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

/-- 8-byte little-endian encoding of a 64-bit doubleword. -/
def leBytes64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

/-- 16-byte little-endian encoding of a 128-bit quadword. -/
def leBytes128 (v : BitVec 128) : List (BitVec 8) :=
  leBytes64 (v.extractLsb' 0 64) ++ leBytes64 (v.extractLsb' 64 64)

/-- Decode a 16-bit little-endian halfword from `xs` at byte offset `off` (0-padded). -/
def word16OfBytesLE (xs : List (BitVec 8)) (off : Nat) : BitVec 16 :=
  (xs.getD (off + 1) 0#8) ++ (xs.getD off 0#8)

/-- Decode a 32-bit little-endian word from `xs` at byte offset `off` (0-padded). -/
def word32OfBytesLE (xs : List (BitVec 8)) (off : Nat) : BitVec 32 :=
  (xs.getD (off + 3) 0#8) ++ (xs.getD (off + 2) 0#8) ++
  (xs.getD (off + 1) 0#8) ++ (xs.getD off 0#8)

/-- Decode a 64-bit little-endian doubleword from `xs` at byte offset `off` (0-padded). -/
def word64OfBytesLE (xs : List (BitVec 8)) (off : Nat) : BitVec 64 :=
  (word32OfBytesLE xs (off + 4)) ++ (word32OfBytesLE xs off)

/-- Decode a 128-bit little-endian quadword from `xs` at byte offset `off` (0-padded). -/
def word128OfBytesLE (xs : List (BitVec 8)) (off : Nat) : BitVec 128 :=
  (word64OfBytesLE xs (off + 8)) ++ (word64OfBytesLE xs off)

end Arm64

namespace Arm64.Obj

/-- Little-endian bytes of a 64-bit value. -/
def bytesLE (n : Nat) (v : BitVec 64) : List (BitVec 8) :=
  (List.range n).map fun i => v.extractLsb' (8 * i) 8

/-- Read a 32-bit little-endian word from `xs` at byte offset `off` (0-padded if out of bounds). -/
def wordOfBytesLE (xs : List (BitVec 8)) (off : Nat) : BitVec 32 :=
  let b0 := (xs.getD off 0#8).zeroExtend 32
  let b1 := (xs.getD (off + 1) 0#8).zeroExtend 32 <<< 8
  let b2 := (xs.getD (off + 2) 0#8).zeroExtend 32 <<< 16
  let b3 := (xs.getD (off + 3) 0#8).zeroExtend 32 <<< 24
  b0 ||| b1 ||| b2 ||| b3

/-- 4-byte little-endian encoding of a 32-bit word `w`. -/
def bytesOfWordLE (w : BitVec 32) : List (BitVec 8) :=
  bytesLE 4 (w.zeroExtend 64)

/-- Look up `name` in an association list (first occurrence). -/
def lookup {α} (name : String) (xs : List (String × α)) : Option α :=
  (xs.find? (·.1 == name)).map (·.2)

/-- Unique-occurrence lookup (`some v` iff `name` appears in `xs` exactly once). -/
def lookupUnique {α} (name : String) (xs : List (String × α)) : Option α :=
  match xs.filter (·.1 == name) with
  | [(_, v)] => some v
  | _ => none

/-- `bs` occurs in `xs` at offset `off`. -/
def bytesAt (xs : List (BitVec 8)) (off : Nat) (bs : List (BitVec 8)) : Bool :=
  off + bs.length ≤ xs.length && (xs.drop off).take bs.length == bs

end Arm64.Obj

namespace Arm64.Process

/-- Convert an ASCII `String` into `List (BitVec 8)` (kernel-reducible via `String.toList`). -/
def bytesOfString (s : String) : List (BitVec 8) :=
  s.toList.map fun c => BitVec.ofNat 8 c.toNat

/-- Read byte `off` of `bs : List (BitVec 8)` as a `Nat` (`0` if out of bounds). -/
def listGetByte (bs : List (BitVec 8)) (off : Nat) : Nat :=
  match (bs.drop off).head? with
  | some b => b.toNat
  | none   => 0

/-- Read a 16-bit little-endian unsigned integer from `bs : List (BitVec 8)` at byte offset `off`. -/
def listReadU16LE (bs : List (BitVec 8)) (off : Nat) : Nat :=
  match bs.drop off with
  | b0 :: b1 :: _ => b0.toNat ||| (b1.toNat <<< 8)
  | [b0]          => b0.toNat
  | []            => 0

/-- Read a 32-bit little-endian unsigned integer from `bs : List (BitVec 8)` at byte offset `off`. -/
def listReadU32LE (bs : List (BitVec 8)) (off : Nat) : Nat :=
  match bs.drop off with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24)
  | _ => listReadU16LE bs off ||| (listReadU16LE bs (off + 2) <<< 16)

/-- Read a 64-bit little-endian unsigned integer from `bs : List (BitVec 8)` at byte offset `off`. -/
def listReadU64LE (bs : List (BitVec 8)) (off : Nat) : Nat :=
  match bs.drop off with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24) |||
    (b4.toNat <<< 32) ||| (b5.toNat <<< 40) ||| (b6.toNat <<< 48) ||| (b7.toNat <<< 56)
  | _ => listReadU32LE bs off ||| (listReadU32LE bs (off + 4) <<< 32)

end Arm64.Process


