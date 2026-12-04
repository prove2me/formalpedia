-- Prove2me | Definitions.hex_a7.hex_65.Def_ChachaPolyBoringssl_NeonSteps
-- name    : ChachaPolyBoringssl_NeonSteps
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T15:19:18.504312+00:00
-- url     : https://prove2.me/theorems/a765cdb6-26c6-51da-856e-2c8e515340d2
-- title:
--   BoringSSL ChaCha20-Poly1305 (18d1ab4f) on AArch64 — vocabulary for steps of ChaCha20_ctr32_neon
-- statement:
--   Definitions for stating steps of the AArch64 functions `ChaCha20_ctr32_nohw`, `ChaCha20_ctr32_neon` and `ChaCha20_512_neon` (BoringSSL `crypto/chacha/asm/chacha-armv8.pl`, commit `18d1ab4f`) inside the library `ChachaPolyBoringssl.bsslAeadLib`. They serve the split of `ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_neon`, a statement of the mission "BoringSSL ChaCha20-Poly1305 EVP_AEAD API on AArch64". All live in the namespace `ChachaPolyBoringssl.NeonSteps`.
--
--   - `Reach cpu p s Q`: some state reachable from $s$ by zero or more steps of program $p$ on `cpu` (`Arm64.V2.Steps Arm64.V2.isa`) satisfies $Q$.
--   - `mkS s0 pc r sp ps m v`: the state $s_0$ with the program counter, the general registers $r$, the stack pointer, the flags, the memory and the vector registers $v$ replaced.
--   - `CpuHas bits cpu`: the CPU has every listed capability. `cbits` is floating point and Advanced SIMD.
--   - `Readable m a bs`: the bytes at $a, a+1, \dots$ in $m$ are $bs$, readable and not lazily freed.
--   - `nhCells a s`: twelve 64-bit cells at $a, a+8, \dots, a+88$ holding $s$'s `x29`, `x30`, `x19`, …, `x28` (the frame both functions push).
--   - `lo32`: the low 32 bits of a 64-bit word. `nhPk` is the registers `x22`–`x28`, `x30`. `nhInit r` is the sixteen 32-bit words held packed in them, low half first: the input state of the scalar block in `ChaCha20_ctr32_nohw` and in the NEON functions.
--   - `PkOk r P j`: the registers `x22`–`x28`, `x30` of $r$ are those of $P$, except `x28` (the counter word and the first nonce word) is $P$'s plus $j$.
--   - `lane x j` and `ofLanes a b c d`: lane $j$ (32 bits) of a 128-bit vector, and the vector with lanes $a, b, c, d$, lane 0 first.
--   - `neSt v a b c d`: the sixteen state words of a block held one row each in the vector registers $a, b, c, d$.
--   - `ctrRow nonce c`: the fourth state row of a block, the counter $c$ and the three nonce words (`ChachaPolyBoringssl.leWord`).
--   - `VKeep v V`: the low 64 bits of `v8`–`v15` agree in $v$ and $V$ (the callee-saved part of the vector registers).
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/asm/chacha-armv8.pl (ChaCha20_ctr32_nohw, ChaCha20_ctr32_neon, ChaCha20_512_neon), in the AArch64 ChaCha20-Poly1305 library: reachability, machine states and the register layouts of the ChaCha20 state used to state steps of these functions

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

/-! # Vocabulary for the step statements of `ChaCha20_ctr32_neon`

Reachability on the v2 AArch64 semantics, the machine state as register and vector files, readable
bytes, and the register layouts of the ChaCha20 state used inside BoringSSL's `ChaCha20_ctr32_nohw` and
`ChaCha20_ctr32_neon` (`crypto/chacha/asm/chacha-armv8.pl`) in the AArch64 ChaCha20-Poly1305 library. -/

set_option autoImplicit false

namespace ChachaPolyBoringssl.NeonSteps

open Arm64 Arm64.Obj

/-- The low 32 bits of a 64-bit word. -/
def lo32 (a : BitVec 64) : BitVec 32 := a.truncate 32

/-- The CPU has each of the listed hardware capabilities. -/
def CpuHas (bits : List V2.HwcapBit) (cpu : V2.Cpu) : Prop := ∀ b ∈ bits, cpu.has b = true

/-- The capabilities the NEON kernel uses: floating point and Advanced SIMD. -/
def cbits : List V2.HwcapBit := [V2.Hwcap.FP, V2.Hwcap.ASIMD]

/-- Some state reachable from `s` by steps of program `p` on `cpu` satisfies `Q`. -/
def Reach (cpu : V2.Cpu) (p : Program) (s : State) (Q : State → Prop) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu p s sf ∧ Q sf

/-- The state `s0` with the given pc, general registers, stack pointer, flags, memory and vector
registers. -/
def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

/-- The twelve saved registers at `a` (the frame pointer): `x29`, `x30`, then `x19`–`x28`. -/
def nhCells (a : BitVec 64) (s : BitVec 5 → BitVec 64) : SepProp :=
  (a ↦₆₄ s 29#5) ∗ ((a + 8#64) ↦₆₄ s 30#5) ∗ ((a + 16#64) ↦₆₄ s 19#5) ∗ ((a + 24#64) ↦₆₄ s 20#5) ∗
    ((a + 32#64) ↦₆₄ s 21#5) ∗ ((a + 40#64) ↦₆₄ s 22#5) ∗ ((a + 48#64) ↦₆₄ s 23#5) ∗
    ((a + 56#64) ↦₆₄ s 24#5) ∗ ((a + 64#64) ↦₆₄ s 25#5) ∗ ((a + 72#64) ↦₆₄ s 26#5) ∗
    ((a + 80#64) ↦₆₄ s 27#5) ∗ ((a + 88#64) ↦₆₄ s 28#5)

/-- The packed key and nonce registers at block `j`: those of `P`, with the counter word in `x28`
advanced by `j`. -/
def PkOk (r P : BitVec 5 → BitVec 64) (j : Nat) : Prop :=
  r 22#5 = P 22#5 ∧ r 23#5 = P 23#5 ∧ r 24#5 = P 24#5 ∧ r 25#5 = P 25#5 ∧ r 26#5 = P 26#5 ∧
    r 27#5 = P 27#5 ∧ r 28#5 = P 28#5 + BitVec.ofNat 64 j ∧ r 30#5 = P 30#5

/-- The registers holding the packed input state, two words each (low half first). -/
def nhPk : List Nat := [22, 23, 24, 25, 26, 27, 28, 30]

/-- The input state held packed in `x22`–`x28`, `x30`. -/
def nhInit (r : BitVec 5 → BitVec 64) : List (BitVec 32) :=
  nhPk.flatMap fun i => [lo32 (r (BitVec.ofNat 5 i)), lo32 (r (BitVec.ofNat 5 i) >>> 32)]

/-- Lane `j` (32 bits) of a 128-bit vector. -/
def lane (x : BitVec 128) (j : Nat) : BitVec 32 := x.extractLsb' (32 * j) 32

/-- The vector with lanes `a, b, c, d` (lane 0 first). -/
def ofLanes (a b c d : BitVec 32) : BitVec 128 := d ++ c ++ b ++ a

/-- The sixteen state words of a block held one row each in vector registers `a, b, c, d`. -/
def neSt (v : BitVec 5 → BitVec 128) (a b c d : Nat) : List (BitVec 32) :=
  [a, b, c, d].flatMap fun i =>
    [lane (v (BitVec.ofNat 5 i)) 0, lane (v (BitVec.ofNat 5 i)) 1, lane (v (BitVec.ofNat 5 i)) 2,
      lane (v (BitVec.ofNat 5 i)) 3]

/-- The counter row of a block: the counter `c` and the three nonce words. -/
def ctrRow (nonce : List (BitVec 8)) (c : BitVec 32) : BitVec 128 :=
  ofLanes c (leWord nonce 0) (leWord nonce 1) (leWord nonce 2)

/-- The low halves of `v8`–`v15` agree. -/
def VKeep (v V : BitVec 5 → BitVec 128) : Prop :=
  ∀ i, 8 ≤ i → i < 16 → (v (BitVec.ofNat 5 i)).truncate 64 = (V (BitVec.ofNat 5 i)).truncate 64

end ChachaPolyBoringssl.NeonSteps


