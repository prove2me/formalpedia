-- Prove2me | Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call
-- name    : ChachaPolyClear_Call
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T15:54:34.607708+00:00
-- url     : https://prove2.me/theorems/a3b75a45-ae7d-53aa-8e45-bc7cab19c96f
-- title:
--   Secret clearing for single calls of BoringSSL's ChaCha20-Poly1305 AEAD API on AArch64 (entry conditions, contexts, cleared states)
-- statement:
--   Definitions for statements saying that one call of BoringSSL's AEAD API clears its secrets. The executable is `ChachaPolyCt.scriptElf` (BoringSSL at commit 18d1ab4f with musl 1.2.5, statically linked for AArch64), on the semantics `Arm64.Program.linux`. Two runs enter the call in states that differ only in secret places. The call clears its secrets when they return in states that differ at most in the registers and flags a caller may not rely on, and in the call's own outputs.
--
--   - `CallEntry entry need s`: the call is entered as the executable's callers enter it. The pc is `entry`, the image is loaded with the shared environment, `PSTATE.DIT` is set, the stack pointer is 16-byte aligned with `need` bytes of read-write stack below it, and the return address is one of the executable's return sites for `entry`.
--   - `ObjOk q n need s`, `RdOk q n need s`: an `n`-byte object or buffer at `q`, read-write or readable, below $2^{48}$, off the image and off the `need` bytes of stack the call may use. `NoOverlap x n y m`: two buffers share no byte.
--   - `ChachaCtxAt q key s` and `XChachaCtxAt q key s`: the 576-byte `EVP_AEAD_CTX` at `q` holds a ChaCha20-Poly1305 or XChaCha20-Poly1305 context with key `key`, as `EVP_AEAD_CTX_init` leaves it. The method pointer is `chachaAead` or `xchachaAead`, the key is at bytes 8–39, and for XChaCha20 the tag length byte at offset `0x238` is 16. `CtxKey q` is the set of those 32 key bytes.
--   - `cleanupAddr`, `sealAddr`: the entries of `EVP_AEAD_CTX_cleanup` and `EVP_AEAD_CTX_seal` in the executable. `SealArgsOk need s`: the ten arguments of `EVP_AEAD_CTX_seal` at its entry are valid (buffer kinds, lengths within the code's limits, `nonce_len = 24`, aliasing).
--   - `Cleared s₁ s₂`: the two return states agree everywhere except at the caller-saved registers `x0`–`x18`, the SIMD/FP register parts a callee may change, and the flags (`Arm64Ct.LowEq` at `Secrets.afterCall`). `ClearedExcept M s₁ s₂`: the same, except also at the bytes of `M`.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), linked with musl 1.2.5 into the AArch64 executable ChachaPolyCt.scriptElf, crypto/fipsmodule/cipher/aead.cc.inc and crypto/cipher/e_chacha20poly1305.cc: entry conditions, contexts and cleared states for single API calls; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

/-!
# Secret clearing for single calls of BoringSSL's ChaCha20-Poly1305 AEAD API

The executable is the constant-time mission's script driver (`ChachaPolyCt.scriptElf`: BoringSSL
at commit 18d1ab4f and musl 1.2.5, statically linked for AArch64), on the semantics
`Arm64.Program.linux`. A call clears its secrets when two runs that enter it in states differing
only in secret places return in states differing at most in the registers and flags a caller may
not rely on (AAPCS64's caller-saved registers) and in the call's own outputs (for a seal, the output
buffer and the length cell): no other secret is left in memory, neither in the caller's objects, nor
in the stack below the stack pointer, nor anywhere else.
-/

namespace ChachaPolyClear

open Arm64 ChachaPolyCt

/-- The address of BoringSSL's static `EVP_AEAD` method table `aead_chacha20_poly1305`
(`crypto/cipher/e_chacha20poly1305.cc`), which `EVP_aead_chacha20_poly1305()` returns. -/
def chachaAead : BitVec 64 := 0x1000320#64

/-- The entry of `EVP_AEAD_CTX_cleanup` (`crypto/fipsmodule/cipher/aead.cc.inc`). -/
def cleanupAddr : BitVec 64 := 0x1005340#64

/-- The 576-byte `EVP_AEAD_CTX` at `q` holds a ChaCha20-Poly1305 context with key `key`, as
`EVP_AEAD_CTX_init` leaves it: its `aead` field (bytes 0-7) points to `chachaAead`, and the
first 32 bytes of its `state` (bytes 8-39: `aead_chacha20_poly1305_ctx.key`) hold the key. -/
def ChachaCtxAt (q : BitVec 64) (key : List (BitVec 8)) (s : State) : Prop :=
  key.length = 32 ∧ s.mem.read64 q = chachaAead ∧
  ∀ i, i < 32 → s.mem.read8 (q + 8#64 + BitVec.ofNat 64 i) = key.getD i 0#8

/-- The 32 key bytes of the `EVP_AEAD_CTX` at `q`. -/
def CtxKey (q : BitVec 64) (a : BitVec 64) : Prop :=
  InRange (q + 8#64) 32 a

/-- A call to `entry` entered as the executable's callers enter it: running at `entry` with the
image loaded and the shared environment (`ImageLoaded`, `EnvOk`), `PSTATE.DIT` set, a 16-byte
aligned stack pointer with `need` bytes of read-write stack below it (`StackOk`), and the return
address one of the executable's return sites for `entry`. -/
def CallEntry (entry : BitVec 64) (need : Nat) (s : State) : Prop :=
  s.status = .Running ∧ s.pc = entry ∧ ImageLoaded s ∧ EnvOk s ∧ s.dit = true ∧
  s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites entry ∧
  StackOk (s.sp - BitVec.ofNat 64 need) need s

/-- The `n`-byte object at `q` lies below `2^48`, is read-write, off the image, and off the `need`
bytes of stack below the stack pointer that the call may use. -/
def ObjOk (q : BitVec 64) (n need : Nat) (s : State) : Prop :=
  q.toNat + n ≤ 2 ^ 48 ∧
  ∀ a, InRange q n a →
    IsRw s.mem a ∧ ¬ InImage a ∧ ¬ stackBelow (s.sp - BitVec.ofNat 64 need) s.sp a

/-- Secrets cleared at a call's return: the two states agree everywhere (every memory byte
included) except at the caller-saved registers `x0`-`x18`, the SIMD/FP registers' parts a callee
may change (`Secrets.afterCall`), and the flags. -/
def Cleared (s₁ s₂ : State) : Prop :=
  Arm64Ct.LowEq (Secrets.afterCall Secrets.none (fun _ => False) (fun _ => False)) s₁ s₂

/-! ## XChaCha20-Poly1305 seal -/

/-- The address of BoringSSL's static `EVP_AEAD` method table `aead_xchacha20_poly1305`
(`crypto/cipher/e_chacha20poly1305.cc`), which `EVP_aead_xchacha20_poly1305()` returns. -/
def xchachaAead : BitVec 64 := 0x1000368#64

/-- The entry of `EVP_AEAD_CTX_seal` (`crypto/fipsmodule/cipher/aead.cc.inc`). -/
def sealAddr : BitVec 64 := 0x1005408#64

/-- The 576-byte `EVP_AEAD_CTX` at `q` holds an XChaCha20-Poly1305 context with key `key` and
the default 16-byte tag, as `EVP_AEAD_CTX_init` leaves it: its `aead` field (bytes 0-7) points to
`xchachaAead`, the first 32 bytes of its `state` (bytes 8-39) hold the key, and its `tag_len`
byte (offset `0x238`) is 16. -/
def XChachaCtxAt (q : BitVec 64) (key : List (BitVec 8)) (s : State) : Prop :=
  key.length = 32 ∧ s.mem.read64 q = xchachaAead ∧
  (∀ i, i < 32 → s.mem.read8 (q + 8#64 + BitVec.ofNat 64 i) = key.getD i 0#8) ∧
  s.mem.read8 (q + 0x238#64) = 16#8

/-- The `n`-byte buffer at `q` lies below `2^48`, is readable, off the image, and off the `need`
bytes of stack below the stack pointer that the call may use. -/
def RdOk (q : BitVec 64) (n need : Nat) (s : State) : Prop :=
  q.toNat + n ≤ 2 ^ 48 ∧
  ∀ a, InRange q n a →
    IsReadable s.mem a ∧ ¬ InImage a ∧ ¬ stackBelow (s.sp - BitVec.ofNat 64 need) s.sp a

/-- The two buffers do not overlap. -/
def NoOverlap (x : BitVec 64) (n : Nat) (y : BitVec 64) (m : Nat) : Prop :=
  ∀ a, InRange x n a → ¬ InRange y m a

/-- The arguments of `EVP_AEAD_CTX_seal(ctx, out, out_len, max_out_len, nonce, nonce_len, in,
in_len, ad, ad_len)` at its entry `s`, read from `x0`-`x7` and the two stack words at `sp`: the
context object, `out` (`max_out_len` bytes) and the `out_len` cell are read-write, the nonce,
`in` and `ad` readable, all as `ObjOk`/`RdOk` say, the two stack words readable; the nonce is 24
bytes long, `max_out_len` leaves room for the ciphertext and the tag, and the lengths are below
the limits the code checks (`2^38 - 64` bytes of plaintext, `2^63` of AD); `out` is `in` or
disjoint from it, and otherwise the buffers, the cell and the context are pairwise disjoint. -/
def SealArgsOk (need : Nat) (s : State) : Prop :=
  let q := s.regs.read 0
  let out := s.regs.read 1
  let cell := s.regs.read 2
  let maxOut := (s.regs.read 3).toNat
  let nonce := s.regs.read 4
  let inp := s.regs.read 6
  let inLen := (s.regs.read 7).toNat
  let ad := s.mem.read64 s.sp
  let adLen := (s.mem.read64 (s.sp + 8#64)).toNat
  s.regs.read 5 = 24#64 ∧ inLen + 16 ≤ maxOut ∧ inLen < 2 ^ 38 - 64 ∧ adLen < 2 ^ 63 ∧
  s.sp.toNat + 16 ≤ 2 ^ 48 ∧ (∀ a, InRange s.sp 16 a → IsReadable s.mem a) ∧
  ObjOk q 576 need s ∧ ObjOk out maxOut need s ∧ ObjOk cell 8 need s ∧
  RdOk nonce 24 need s ∧ RdOk inp inLen need s ∧ RdOk ad adLen need s ∧
  (inp = out ∨ NoOverlap out maxOut inp inLen) ∧
  NoOverlap out maxOut q 576 ∧ NoOverlap out maxOut cell 8 ∧ NoOverlap out maxOut nonce 24 ∧
  NoOverlap out maxOut ad adLen ∧ NoOverlap out maxOut s.sp 16 ∧
  NoOverlap cell 8 q 576 ∧ NoOverlap cell 8 nonce 24 ∧ NoOverlap cell 8 inp inLen ∧ NoOverlap cell 8 ad adLen ∧
  NoOverlap cell 8 s.sp 16

/-- Secrets cleared at a call's return except in the memory `M` the call outputs: the two states
agree everywhere except at the caller-saved registers, the SIMD/FP registers' parts a callee may
change, the flags, and the bytes of `M`. -/
def ClearedExcept (M : BitVec 64 → Prop) (s₁ s₂ : State) : Prop :=
  Arm64Ct.LowEq (Secrets.afterCall Secrets.none (fun _ => False) M) s₁ s₂

end ChachaPolyClear


