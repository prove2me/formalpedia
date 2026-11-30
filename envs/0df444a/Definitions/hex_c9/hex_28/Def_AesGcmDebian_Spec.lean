-- Prove2me | Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
-- name    : AesGcmDebian_Spec
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T15:40:32.167946+00:00
-- url     : https://prove2.me/theorems/c928cd49-0f2d-56d5-a482-cf9f4b413408
-- title:
--   Contracts of Debian OpenSSL's AArch64 AES-GCM
-- statement:
--   The hypotheses on a link, the two judgments, and the contracts of the functions of `opensslDebianAesGcmLib` (bundle `AesGcmDebian_PlacedObj`), stated against the reference functions of bundle `AesGcmDebian_Ref` (`Fips197.encrypt`, `expandedKey`, `Sp80038D.mul`, `gctr`, `hashKey`, `preCounter`, `tagBlock`, …).
--
--   **Bytes and buffers.** `leBytes n v` is the $n$ little-endian bytes of `v` and `uAt n bs off` the little-endian integer in $n$ bytes of `bs` from offset `off`. `bytesIn ro a bs` is the bytes `bs` at `a`, owned (`ro = false`) or read-only (`ro = true`): an input may be either. `ioPre io inp out x o` and `ioPost io inp out x y` describe an input `x` and an output buffer before and after a call, in one of three modes: in place (`io = none`: `inp = out`, the bytes owned there), or separate buffers with the input owned or read-only (`io = some ro`). Partial overlap is not covered.
--
--   **AES key schedules.** OpenSSL's `AES_KEY` is 244 bytes, `{ u32 rd_key[60]; int rounds; }`. `KeySchedOk key ks` says the 244 bytes `ks` hold the key schedule of an AES key `key` of 16, 24 or 32 bytes as the ARMv8 code uses it: the first $16(Nr + 1)$ bytes are `expandedKey key` in order, and bytes 240–243 hold $Nr$ little-endian; the bytes in between are unconstrained.
--
--   **GHASH tables and the PMULL arithmetic.** A 16-byte block in memory is in SP 800-38D's byte order (`blockOfBytes`). `twist X` is OpenSSL's "twisted" hash key, $(X \ll 1) \oplus (\mathrm{msb}(X) \,?\, \mathtt{0xc2000\ldots0001} : 0)$ with $X$ read as a 128-bit integer. `hpow H k` is $H^k$ for `mul` ($H^1 = H$, $H^{k+1} = H^k \bullet H$). `kara t` is the XOR of the two 64-bit halves of `t`. `htable H`, the 192 bytes `gcm_init_v8` writes, is, for $j = 0, 1, 2, 3$, with $a$ = `twist` $H^{2j+1}$ and $b$ = `twist` $H^{2j+2}$: the 16 little-endian bytes of $a$, the 8 of `kara a`, the 8 of `kara b`, and the 16 of $b$. `hNative H` is $H$ as `CRYPTO_gcm128_init` hands it to `gcm_init_v8`: two native 64-bit words, the high half first. `ghashFrom H xi m` is the 16 bytes of the GHASH accumulator continued from $Y_0$ = `xi` over the 16-byte blocks of `m`. `clmul a b` is the 256-bit carry-less product of `a` and `b` (bit $i$ the coefficient of $x^i$), and `montReduce P` OpenSSL's two-step fold of a 256-bit product by $c = \mathtt{0xc200000000000000}$ with the semantics' 64 × 64 carry-less multiplication `Arm64.polyMul` (the code's `PMULL`).
--
--   **Counters and key streams.** `incN n X` applies `inc32` $n$ times. `ctrBytes key iv off x` is the bytes $off, \dots, off + |x| - 1$ of the key stream $\mathrm{GCTR}_K(\mathrm{inc}_{32}(J_0), \cdot)$ XORed with `x`: encryption or decryption of the piece `x` of a message at offset `off`.
--
--   **The link.** `gotSites sym` lists the offsets of the code's GOT accesses to `sym`, and `gotDirect pl off` says the placement relaxes the access at `off` into a direct computation of the address (to `NOP` + `ADR` or `ADRP` + `ADD`).
--   - `GotLocalRelaxed pl`: every GOT access to a symbol of the code block is relaxed. The semantics gives a symbol of the block its address and has no GOT slot for it, so an unrelaxed access would load the code's own bytes; a static link relaxes these accesses for a symbol that cannot be preempted.
--   - `ArmcapUniform pl`: the GOT accesses to `OPENSSL_armcap_P` are all relaxed or none is, as a linker does for one symbol. `armcapRes pl cap` is the capability word with value `cap`, read-only, where the code reads it: its 4 little-endian bytes at the address the placement gives `OPENSSL_armcap_P` when the accesses are relaxed, otherwise a GOT slot there holding an address $a$ and the 4 bytes at $a$.
--   - `CapOk cap`: bits 2 (`ARMV8_AES`), 5 (`ARMV8_PMULL`) and 12 (`ARMV8_UNROLL8_EOR3`) of `cap` are set; the other bits are free. These are the capabilities that select the path verified here.
--
--   **Hooks.** `MemcpyOk`, `MemsetOk` and `MemcmpOk` say the hook table's functions for `memcpy`, `memset` and `CRYPTO_memcmp` meet DeepMind's published contracts `VerifiedLibraries.Musl.cryptoMemcpySpec` and `cryptoMemcpyROSpec` (both), `cryptoMemsetSpec`, and `cryptoBcmpSpec` (`0` in `w0` iff the two byte strings agree). Each may use 4096 bytes of stack below the stack pointer it is entered with. `HooksOk` is the three together.
--
--   **Judgments.** `EnvOk pl externs` is `Placeable`, `GotLocalRelaxed`, `ArmcapUniform`, `HooksOk` and `Link.PlacedLib.LinkOk opensslDebianAesGcmLib pl externs`: the library laid out as a real link lays it out (two external functions at one address have the same hook, no external function lies in the code or a data object, the data objects are disjoint from each other and from the code).
--   - `internalOk f spec`: `f` is a symbol of the code block, and for every placement and hook table with `EnvOk`, the placed program meets `withData pl (spec pl)` at the address of `f`. `withData` adds the library's data objects in their initial state (`PlacedLib.dataInit`) to the precondition and to the postcondition.
--   - `publicOk f spec`: also, `f` is an export.
--
--   "Meets" is `subroutine_ok`. Take every entry state at the function with the stack pointer 16-byte aligned and every frame $R$ held separately. Execution terminates and returns to the caller with the stack pointer and the callee-saved registers restored, $R$ untouched and the postcondition holding. It never panics, exits or runs out of memory.
--
--   **Contracts of the assembly.** In each, `stackFrame s0 n` is the $n$ bytes below the stack pointer that the caller lends; the AES and GHASH primitives use none. Inputs may be owned or read-only.
--   - `setKeySpec`, for `aes_v8_set_encrypt_key(userKey, bits, key)`, ghost $(ro, uk, ks)$: with $|uk| \in \{16, 24, 32\}$, `bits` (`w1`) $= 8|uk|$, both pointers nonzero, 244 owned bytes at `key` and a 16-byte frame, it returns `0` in `w0` and leaves at `key` 244 bytes with `KeySchedOk uk`. `setKeyBadBitsSpec`: with both pointers nonzero and `bits` none of 128, 192, 256, it returns $-2$ and touches nothing else. `setKeyNullSpec`: with either pointer zero, it returns $-1$.
--   - `encryptSpec`, for `aes_v8_encrypt(in, out, key)`, ghost $(io, roK, key, ks, p, o)$: with `KeySchedOk key ks` at `key` and the 16-byte block $p$ at `in`, it leaves `Fips197.encrypt key p` at `out`.
--   - `ctr32Spec frame`, for `aes_v8_ctr32_encrypt_blocks[_unroll12_eor3](in, out, blocks, key, ivec)`: with $1 \le$ `blocks`, the $16 \cdot$`blocks` bytes $x$ at `in` ($|x| \le 2^{36}$), an `AES_KEY` of `key` and the 16-byte counter block $ivb$ at `ivec`, it leaves $\mathrm{GCTR}_K(ivb, x)$ at `out` and $ivb$ unchanged. The frame is 16 bytes for the first routine and 192 for the second.
--   - `initV8Spec`, for `gcm_init_v8(Htable, H)`: from `hNative H` at `H`, it writes `htable H` to the 192 owned bytes at `Htable`. `gmultSpec`, for `gcm_gmult_v8(Xi, Htable)`: with `htable H` at `Htable`, it replaces the 16-byte block $xi$ at `Xi` by $xi \bullet H$. `ghashSpec`, for `gcm_ghash_v8(Xi, Htable, inp, len)`: with `len` a nonzero multiple of 16, it replaces $xi$ by `ghashFrom H xi m`, $m$ the `len` bytes at `inp`.
--   - `BulkGhost`, `bulkMem`, `bulkMemPost` and `BulkOk kl` describe a bulk call: input $x$ (whole blocks, at most $2^{36}$ bytes) and output, the accumulator $xi$ at `Xi`, `htable H` at `Xi + 32` (in `GCM128_CONTEXT` the hash key lies between them and is not touched), the counter block $ivb$ at `ivec` and an `AES_KEY` of a key of $kl$ bytes ($kl = 0$: any AES key). After the call the output holds $y = \mathrm{GCTR}_K(ivb, x)$, `Xi` holds `ghashFrom H xi c` with $c$ the ciphertext ($y$ when encrypting, $x$ when decrypting), and `ivec` holds $ivb$ advanced by `inc32` $|x|/16$ times.
--   - `kernelSpec kl enc`, for `unroll8_eor3_aes_gcm_{enc,dec}_{128,192,256}_kernel(in, bitlen, out, Xi, ivec, key)`: with `BulkOk kl`, `bitlen` $= 8|x|$ and an 80-byte frame, it returns $|x|$ in `x0` with `bulkMemPost`.
--   - `armv8GcmSpec enc pl`, for `armv8_aes_gcm_{en,de}crypt(in, out, len, key, ivec, Xi)` (C): with `BulkOk 0`, $|x| = 16\lfloor len/16 \rfloor$, the capability word readable with `CapOk` and a 112-byte frame, it returns $|x|$ with `bulkMemPost`.
--
--   **The `gcm128` streaming API.** `GCM128_CONTEXT` is 448 bytes. `GcmAbs` is where a computation stands: the key, the IV (`none` before `setiv`), the AAD so far, and the ciphertext so far (`none` until the first encryption or decryption call, while AAD may still follow); `GcmAbs.keyed key` holds only a key. A representation `Rep : GcmRep` is any relation `Rep pl ctx ks cb st` between the 448 context bytes `cb` at `ctx` (with the `AES_KEY` at `ks`) and a state; `gcmCtx Rep pl ctx ks st` is "some 448 bytes at `ctx` represent `st`".
--   - `GcmView pl ks cb key iv A C` is the context as the provider's bulk path reads it at a block boundary of the message: $|C|$ is a multiple of 16, `Yi` (bytes 0–15) is $J_0$ advanced by `inc32` $1 + |C|/16$ times, the two lengths (48, 56) are $|A|$ and $|C|$, `Xi` (64) is $\mathrm{GHASH}_H(\mathrm{pad}(A) \,\|\, C)$, `Htable` (96) begins with `htable H`, `funcs.ghash` (360) is `gcm_ghash_v8`, `mres` and `ares` (376, 380) are 0, and `key` (392) is `ks`. `gcmCtxV` is `gcmCtx` that also gives `GcmView` whenever $|C|$ is a multiple of 16.
--   - `MresOk Rep`: in every represented state with an IV, `mres` is congruent to $|C|$ modulo 16. `ViewStep Rep`: a represented context at a block boundary stays represented when only `Yi`, the message length and `Xi` change, to the `GcmView` of a longer message.
--   - The contracts, each with a frame read off the code (own frame plus 4096 bytes for a hook it reaches): `gcmInitSpec` for `CRYPTO_gcm128_init(ctx, key, block)` with `block = aes_v8_encrypt` and `CapOk` (to `keyed key`); `gcmSetivSpec` for `_setiv(ctx, iv, len)`, any `len` with $8\,len < 2^{64}$ (to IV `iv`, no AAD, no ciphertext); `gcmAadSpec` for `_aad`, only before any ciphertext and with $|A| + |a| \le 2^{61}$, returning 0 (to AAD $A \mathbin{+\!\!+} a$); `gcmCryptSpec enc ctr` for `_encrypt`, `_decrypt`, `_encrypt_ctr32` and `_decrypt_ctr32` (the last two with `stream` one of the two counter-mode routines), with $|C| + len \le 2^{36} - 32$, returning 0, writing `ctrBytes key iv |C| x` to `out` and appending the ciphertext to $C$; `gcmFinishSpec` for `_finish(ctx, tag, len)`, $len \le 16$, returning 0 in `w0` iff the $len$ bytes at `tag` are the first $len$ bytes of `tagBlock key iv A C`; `gcmTagSpec` for `_tag(ctx, tag, len)`, writing the first $\min(len, 16)$ bytes of `tagBlock`. After `_finish` and `_tag` the context represents `keyed key`.
--   - The refusals: `gcmAadLateSpec` (`_aad` on a context whose ciphertext is nonempty returns $-2$), `gcmAadLongSpec` (`_aad` with $|A| + len > 2^{61}$ returns $-1$), `gcmCryptLongSpec frame` (the four encryption and decryption calls with $|C| + len > 2^{36} - 32$ return $-1$), each leaving the 448 context bytes unchanged and owning no buffer, and `gcmFinishBadSpec` (`_finish` with a null `tag` or $len > 16$ returns $-1$, the context then representing `keyed key`).
--   - `GcmOk Rep` is `MresOk`, `ViewStep`, the nine contracts and the four refusals (on the six functions they concern), all as `publicOk`.
--
--   **The provider.** `PROV_AES_GCM_CTX` is 960 bytes; the contracts own the parameters (bytes 0–87: `taglen` at 24, the bit fields at 84 with `enc` in bit 0 and `key_set` in bit 2), `libctx` and `hw` (232–247) where `ossl_gcm_one_shot` calls through `hw`, and the engine (248–959: `gcm`, `ctr` at 696, the `AES_KEY` at 704). `encBit`, `taglenOf`, `setKeySet` and `setTaglen16` read and set those fields. `tableAddr pl` is the address of `armv8_aes_gcm`. A provider representation `PRep : ProvRep` relates the 712 engine bytes to a `GcmAbs`; `provRepOf Rep` is the one built from a `gcm128` representation (the `gcm` bytes represent the state with the key schedule at `ctx + 704`, and `ctr` is one of the two counter-mode routines).
--   - `hwGcmSpec pl`, for `ossl_prov_aes_hw_gcm`: it returns `tableAddr pl` when bits 2 and 5 of the capability word are set, and `tableAddr pl + 48` (the generic table `aes_gcm`) otherwise.
--   - `provInitkeySpec`, `provSetivSpec`, `provAadSpec`, `provUpdateSpec`, `provFinalSpec` and `provOneShotSpec` are the contracts of the six entries of `armv8_aes_gcm`, over `PRep`. Initkey returns 1, sets `key_set` and leaves the engine at `keyed key`; setiv returns 1 with IV `iv`; aad-update returns 1, only before any ciphertext; update returns 1, writes `ctrBytes key iv |C| x` and appends the ciphertext ($y$ when `enc` is set, $x$ otherwise); final, when encrypting, returns 1, writes the 16 bytes of `tagBlock key iv A C` to `tag` and sets `taglen` to 16, and when decrypting returns 1 if the `taglen` bytes at `tag` are the first `taglen` bytes of `tagBlock`, else 0; the one-shot does aad-update, update and final in one call with a 16-byte tag. `ProvOk PRep` is the six together.
--
--   **Where the source says it.** `include/openssl/modes.h`, lines 117–136, declare the `gcm128` API: “void CRYPTO_gcm128_init(GCM128_CONTEXT *ctx, void *key, block128_f block);”, “void CRYPTO_gcm128_setiv(GCM128_CONTEXT *ctx, const unsigned char *iv, size_t len);”, “int CRYPTO_gcm128_aad(GCM128_CONTEXT *ctx, const unsigned char *aad, size_t len);”, “int CRYPTO_gcm128_encrypt(GCM128_CONTEXT *ctx, const unsigned char *in, unsigned char *out, size_t len);”, “int CRYPTO_gcm128_finish(GCM128_CONTEXT *ctx, const unsigned char *tag, size_t len);”, “void CRYPTO_gcm128_tag(GCM128_CONTEXT *ctx, unsigned char *tag, size_t len);”. `ghashv8-armx.pl`, lines 96–103: “void gcm_init_v8(u128 Htable[16],const u64 H[2]);”, “input: 128-bit H - secret parameter E(K,0^128)”, “output: precomputed table filled with degrees of twisted H; H is twisted to handle reverse bitness of GHASH; only few of 16 slots of Htable[16] are used; data is opaque to outside world (which allows to optimize the code independently);”. `htable H` states the slots the code writes and the other functions read. `crypto/arm_arch.h`, lines 70, 73 and 80: “#define ARMV8_AES (1 << 2)”, “#define ARMV8_PMULL (1 << 5)”, “#define ARMV8_UNROLL8_EOR3 (1 << 12)”. The struct offsets are read off the compiled code and agree with the C layouts.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/gcm128.c (CRYPTO_gcm128_*), include/openssl/modes.h lines 114–137, crypto/modes/asm/ghashv8-armx.pl lines 96–103, include/crypto/aes_platform.h lines 116–158, providers/implementations/ciphers/cipher_aes_gcm_hw.c, cipher_aes_gcm_hw_armv8.inc and ciphercommon_gcm_hw.c, crypto/arm_arch.h

import Definitions.hex_ea.hex_e0.Def_AesGcmDebian_PlacedObj
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_32.hex_f0.Def_Link_LinkOk
import Definitions.hex_51.hex_35.Def_Musl_ExternHooks
import Definitions.hex_d4.hex_a2.Def_Arm64_Spec_Placed

/-!
# Contracts of Debian OpenSSL's AArch64 AES-GCM

The library is `opensslDebianAesGcmLib` (bundle `AesGcmDebian_PlacedObj`): seven objects of Debian's
OpenSSL 3.5.9-1~deb13u1 `libcrypto.a` (arm64), linked into one text block: the assembly of
`aesv8-armx`, `ghashv8-armx`, `aes-gcm-armv8_64` and `aes-gcm-armv8-unroll8_64`, and the C of
`gcm128.c`, the provider's `cipher_aes_gcm_hw.c` and `ciphercommon_gcm_hw.c`. The reference functions
(FIPS 197 AES, SP 800-38D GCM) are those of bundle `AesGcmDebian_Ref`.

Every judgment quantifies over the placements of the library (`Placeable`) that are laid out as a
real link lays them out (`Link.PlacedLib.LinkOk`), that relax every GOT access to a function of the
library itself (`GotLocalRelaxed`, as a static link does) and treat every GOT access to
`OPENSSL_armcap_P` alike (`ArmcapUniform`), and over the hooks that call, for `memcpy`, `memset` and
`CRYPTO_memcmp`, functions meeting the shared contracts of bundle `Musl_ExternHooks` (`HooksOk`).
-/

namespace AesGcmDebian

open Arm64 Arm64.Obj Fips197 Sp80038D

/-! ## Bytes -/

/-- The `n` little-endian bytes of `v`. -/
def leBytes {w : Nat} (n : Nat) (v : BitVec w) : List (BitVec 8) :=
  (List.range n).map fun i => v.extractLsb' (8 * i) 8

/-- The little-endian unsigned integer in the `n` bytes of `bs` from offset `off` (missing bytes
read as `0`). -/
def uAt (n : Nat) (bs : List (BitVec 8)) (off : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + (bs.getD (off + i) 0).toNat) 0

/-- The bytes `bs` at `a`, owned (`ro = false`) or read-only (`ro = true`). -/
def bytesIn (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if ro then a ↦ᵣ bs else a ↦ₛ bs

/-- Input bytes `x` at `inp` and output bytes `o` at `out` before a call, in one of three modes
`io`: `none` in place (`inp = out`, the bytes `x` owned there), `some ro` in separate buffers (the
input owned or read-only, by `ro`; the output owned). -/
def ioPre (io : Option Bool) (inp out : BitVec 64) (x o : List (BitVec 8)) : SepProp :=
  match io with
  | none => ⌜inp = out⌝ ∗ (inp ↦ₛ x)
  | some ro => bytesIn ro inp x ∗ (out ↦ₛ o)

/-- The same buffers after the call, the output holding `y` (in place: `y` at `inp`). -/
def ioPost (io : Option Bool) (inp out : BitVec 64) (x y : List (BitVec 8)) : SepProp :=
  match io with
  | none => inp ↦ₛ y
  | some ro => bytesIn ro inp x ∗ (out ↦ₛ y)

/-! ## AES key schedules

OpenSSL's `AES_KEY` is `{ u32 rd_key[60]; int rounds; }` (244 bytes). For the ARMv8 code the round
keys are stored as FIPS 197's expanded key bytes in order. -/

/-- The 244 bytes `ks` are an `AES_KEY` holding the key schedule of the AES key `key` (16, 24 or 32
bytes): the expanded key bytes first, the round count as a little-endian 32-bit integer at offset
240; the bytes in between are unconstrained. -/
def KeySchedOk (key ks : List (BitVec 8)) : Prop :=
  KeyLenOk key.length ∧ ks.length = 244 ∧
  ks.take (16 * (rounds key.length + 1)) = expandedKey key ∧
  ks.drop 240 = leBytes 4 (BitVec.ofNat 32 (rounds key.length))

/-! ## GHASH tables

A 16-byte GCM block is held in memory in SP 800-38D's byte order (`blockOfBytes`). The table that
`gcm_init_v8` builds holds powers of the hash subkey `H` in OpenSSL's bit-reflected, "twisted"
representation. -/

/-- The twisted value of the block `X`: `(X <<< 1) ⊕ (msb(X) ? 0xc2000…0001 : 0)`, `X` read as a
128-bit integer. -/
def twist (X : BitVec 128) : BitVec 128 :=
  (X <<< 1) ^^^ (if X.msb then 0xc2000000000000000000000000000001#128 else 0)

/-- `H^k` for the multiplication `•` of SP 800-38D (`H^1 = H`, `H^(k+1) = H^k • H`; `H^0 = 0`). -/
def hpow (H : BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | 1 => H
  | k + 2 => mul (hpow H (k + 1)) H

/-- The Karatsuba middle term of `t`: its high 64 bits XOR its low 64 bits. -/
def kara (t : BitVec 128) : BitVec 64 :=
  t.extractLsb' 64 64 ^^^ t.extractLsb' 0 64

/-- The 192-byte table of `gcm_init_v8` for the hash subkey `H`: for `j = 0, 1, 2, 3`, with
`a = twist (H^(2j+1))` and `b = twist (H^(2j+2))`, the 16 little-endian bytes of `a`, the 8 of
`kara a`, the 8 of `kara b`, and the 16 of `b`. -/
def htable (H : BitVec 128) : List (BitVec 8) :=
  (List.range 4).flatMap fun j =>
    let a := twist (hpow H (2 * j + 1))
    let b := twist (hpow H (2 * j + 2))
    leBytes 16 a ++ leBytes 8 (kara a) ++ leBytes 8 (kara b) ++ leBytes 16 b

/-- `H` as `CRYPTO_gcm128_init` hands it to `gcm_init_v8`: two native (little-endian) 64-bit words,
the high half of `H` first. -/
def hNative (H : BitVec 128) : List (BitVec 8) :=
  leBytes 8 (H.extractLsb' 64 64) ++ leBytes 8 (H.extractLsb' 0 64)

/-- The 16 bytes of the GHASH accumulator `Y_0 = xi`, after the blocks of `m` (a byte string whose
length is a multiple of 16): `Y_i = (Y_{i-1} ⊕ M_i) • H`. -/
def ghashFrom (H : BitVec 128) (xi m : List (BitVec 8)) : List (BitVec 8) :=
  bytesOfBlock (((chunks16 m).map blockOfBytes).foldl (fun Y c => mul (Y ^^^ c) H) (blockOfBytes xi))

/-! ### The PMULL bridge

The code holds a block `X` in a vector register as the 128-bit integer `blockOfBytes` of its bytes
(little-endian load, `rev64`, halves swapped), multiplies it carry-lessly with the twisted key and
folds the 256-bit product twice by `0xc200000000000000`. -/

/-- The carry-less product of `a` and `b` (polynomials over GF(2), bit `i` the coefficient of `x^i`). -/
def clmul (a b : BitVec 128) : BitVec 256 :=
  (List.range 128).foldl (fun acc i => if a.getLsbD i then acc ^^^ (b.zeroExtend 256 <<< i) else acc) 0

/-- OpenSSL's reduction of a 256-bit carry-less product `P` with 64-bit limbs `Z0` (lowest) … `Z3`, as
`gcm_gmult_v8` computes it: `T = (Z0 ‖ Z1) ⊕ Z0 ⊗ c`, then `(T.lo ⊗ c) ⊕ (T.lo ‖ T.hi) ⊕ (Z3 ‖ Z2)`, with
`c = 0xc200000000000000` and `⊗` the 64 × 64 carry-less product (`Arm64.polyMul`, the semantics' `PMULL`). -/
def montReduce (P : BitVec 256) : BitVec 128 :=
  let z (i : Nat) : BitVec 64 := P.extractLsb' (64 * i) 64
  let c : BitVec 64 := 0xc200000000000000#64
  let T : BitVec 128 := (z 0 ++ z 1) ^^^ Arm64.polyMul 64 (z 0) c
  Arm64.polyMul 64 (T.extractLsb' 0 64) c ^^^ (T.extractLsb' 0 64 ++ T.extractLsb' 64 64) ^^^ (z 3 ++ z 2)

/-! ## Counters and key streams -/

/-- `inc_32` applied `n` times. -/
def incN : Nat → BitVec 128 → BitVec 128
  | 0, X => X
  | n + 1, X => incN n (inc32 X)

/-- The bytes `x` at offset `off` of a GCM message under key `key` and IV `iv`, XORed with the key
stream there: bytes `off … off + |x| - 1` of `GCTR_K(inc_32(J_0), ·)` applied to `x` at that
position. Encryption and decryption of a piece of the message. -/
def ctrBytes (key iv : List (BitVec 8)) (off : Nat) (x : List (BitVec 8)) : List (BitVec 8) :=
  xorBytes x ((gctr key (inc32 (preCounter key iv)) (List.replicate (off + x.length) 0)).drop off)

/-! ## The link -/

/-- Byte offsets in the text block of the `ADRP` instructions that start a GOT access to `sym` (an
`adrGotPage` relocation; the `LDR` follows at the next word). -/
def gotSites (sym : String) : List Nat :=
  (opensslDebianAesGcmText.relocs.filter fun r => r.kind == .adrGotPage && r.sym == sym).map (·.off)

/-- Under `pl`, the GOT access at `off` is relaxed by the linker, to `NOP` + `ADR`
(`pl.relax off`) or to `ADRP` + `ADD` (`pl.relax (off + 4)`), so that it computes the symbol's
address instead of loading it from a GOT slot. -/
def gotDirect (pl : Placement) (off : Nat) : Bool :=
  pl.relax off || pl.relax (off + 4)

/-- `pl` relaxes every GOT access to a function defined in the text block (as a static link does
for a symbol that cannot be preempted). The semantics resolves a block symbol to its address and
has no GOT slot for it, so an unrelaxed access would load the code's own bytes. -/
def GotLocalRelaxed (pl : Placement) : Prop :=
  ∀ r ∈ opensslDebianAesGcmText.relocs, r.kind = .adrGotPage →
    r.sym ∈ opensslDebianAesGcmText.symbols.map Prod.fst → gotDirect pl r.off = true

/-- The GOT accesses to `OPENSSL_armcap_P`. -/
def armcapSites : List Nat := gotSites "OPENSSL_armcap_P"

/-- `pl` treats every GOT access to `OPENSSL_armcap_P` alike: all relaxed, or none. -/
def ArmcapUniform (pl : Placement) : Prop :=
  ∀ off ∈ armcapSites, gotDirect pl off = gotDirect pl (armcapSites.headD 0)

/-- OpenSSL's capability word `OPENSSL_armcap_P` with value `cap`, readable where the code reads it
under `pl`: the 4 little-endian bytes of `cap` at `pl.ρ "OPENSSL_armcap_P"` when the GOT accesses
are relaxed; otherwise a GOT slot there holding an address `a` and the 4 bytes of `cap` at `a`.
Read-only. -/
def armcapRes (pl : Placement) (cap : BitVec 32) : SepProp :=
  if gotDirect pl (armcapSites.headD 0) then pl.ρ "OPENSSL_armcap_P" ↦ᵣ leBytes 4 cap
  else ∃∗ a : BitVec 64, (pl.ρ "OPENSSL_armcap_P" ↦ᵣ bytesLE 8 a) ∗ (a ↦ᵣ leBytes 4 cap)

/-- The capabilities that select the path verified here: `ARMV8_AES` (bit 2), `ARMV8_PMULL`
(bit 5) and `ARMV8_UNROLL8_EOR3` (bit 12) are set; the other bits are free. -/
def CapOk (cap : BitVec 32) : Prop :=
  cap.getLsbD 2 = true ∧ cap.getLsbD 5 = true ∧ cap.getLsbD 12 = true

/-! ## Hooks -/

/-- The hooks `externs` call, for `memcpy`, a function meeting both
`VerifiedLibraries.Musl.cryptoMemcpySpec` and `VerifiedLibraries.Musl.cryptoMemcpyROSpec`. -/
def MemcpyOk (externs : String → Option (State → State)) : Prop :=
  HookSat externs "memcpy" VerifiedLibraries.Musl.cryptoMemcpySpec ∧
    HookSat externs "memcpy" VerifiedLibraries.Musl.cryptoMemcpyROSpec

/-- The hooks `externs` call, for `memset`, a function meeting
`VerifiedLibraries.Musl.cryptoMemsetSpec`. -/
def MemsetOk (externs : String → Option (State → State)) : Prop :=
  HookSat externs "memset" VerifiedLibraries.Musl.cryptoMemsetSpec

/-- The hooks `externs` call, for `CRYPTO_memcmp`, a function meeting
`VerifiedLibraries.Musl.cryptoBcmpSpec` (`0` in `w0` iff the two byte strings agree). -/
def MemcmpOk (externs : String → Option (State → State)) : Prop :=
  HookSat externs "CRYPTO_memcmp" VerifiedLibraries.Musl.cryptoBcmpSpec

/-- `MemcpyOk`, `MemsetOk` and `MemcmpOk`. -/
def HooksOk (externs : String → Option (State → State)) : Prop :=
  MemcpyOk externs ∧ MemsetOk externs ∧ MemcmpOk externs

/-! ## Judgments -/

/-- `spec` with the library's data objects, in their initial state under `pl`
(`PlacedLib.dataInit`), added to the precondition and to the postcondition. -/
def withData {α : Type} (pl : Placement) (spec : Spec α) : Spec α :=
  { spec with
    pre := fun x s0 => spec.pre x s0 ∗ opensslDebianAesGcmLib.dataInit pl
    post := fun x s0 sf => spec.post x s0 sf ∗ opensslDebianAesGcmLib.dataInit pl }

/-- The hypotheses on a placement `pl` and hooks `externs` under which every contract is stated:
`Placeable`, `GotLocalRelaxed`, `ArmcapUniform`, `HooksOk` and `Link.PlacedLib.LinkOk`. -/
def EnvOk (pl : Placement) (externs : String → Option (State → State)) : Prop :=
  opensslDebianAesGcmLib.Placeable pl ∧ GotLocalRelaxed pl ∧ ArmcapUniform pl ∧ HooksOk externs ∧
    Link.PlacedLib.LinkOk opensslDebianAesGcmLib pl externs

/-- Correctness of a function of `opensslDebianAesGcmLib` that need not be exported: `fnName` is a
symbol of the text block, and for every placement `pl` and hooks `externs` with `EnvOk pl externs`,
`subroutine_ok` holds for the placed program at the address of `fnName`, for `spec pl` with the
library's data objects lent to the call (`withData`). -/
def internalOk {α : Type} (fnName : String) (spec : Placement → Spec α) : Prop :=
  fnName ∈ opensslDebianAesGcmText.symbols.map Prod.fst ∧
  ∀ pl : Placement, ∀ externs : String → Option (State → State), EnvOk pl externs →
    subroutine_ok (opensslDebianAesGcmLib.program pl externs)
      (opensslDebianAesGcmLib.fnAddr pl fnName) (withData pl (spec pl))

/-- `internalOk` for an exported function: `fnName` is also one of the library's exports. -/
def publicOk {α : Type} (fnName : String) (spec : Placement → Spec α) : Prop :=
  fnName ∈ opensslDebianAesGcmLib.exports ∧ internalOk fnName spec

/-! ## AES (`aesv8-armx`) -/

/-- Contract of `aes_v8_set_encrypt_key(userKey, bits, key)` (`x0`, `w1`, `x2`) for a valid key,
ghost `(ro, uk, ks)`: entered with the key bytes `uk` at `userKey` (owned or read-only, by `ro`),
`bits = 8 |uk|` with `|uk|` 16, 24 or 32, both pointers nonzero, the 244 bytes `ks` owned at `key`
and a 16-byte stack frame, it returns `0` in `w0` with an `AES_KEY` holding the key schedule of
`uk` at `key`. -/
def setKeySpec : Spec (Bool × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (ro, uk, ks) =>
      ⌜KeyLenOk uk.length ∧ (s0.readReg32 .x1).toNat = 8 * uk.length ∧ ks.length = 244 ∧
          s0.readReg64 .x0 ≠ 0 ∧ s0.readReg64 .x2 ≠ 0⌝ ∗
        bytesIn ro (s0.readReg64 .x0) uk ∗ (s0.readReg64 .x2 ↦ₛ ks) ∗ stackFrame s0 16
  post g s0 sf :=
    match g with
    | (ro, uk, _) =>
      ⌜sf.readReg32 .x0 = 0#32⌝ ∗ bytesIn ro (s0.readReg64 .x0) uk ∗
        (∃∗ ks' : List (BitVec 8), ⌜KeySchedOk uk ks'⌝ ∗ (s0.readReg64 .x2 ↦ₛ ks')) ∗
        stackFrame s0 16

/-- Contract of `aes_v8_set_encrypt_key` for a bad bit count: with both pointers nonzero and
`bits` (`w1`) none of 128, 192, 256, it returns `-2` in `w0`, touching no memory but its 16-byte
stack frame. -/
def setKeyBadBitsSpec : Spec Unit where
  pre _ s0 :=
    ⌜s0.readReg64 .x0 ≠ 0 ∧ s0.readReg64 .x2 ≠ 0 ∧
        s0.readReg32 .x1 ≠ 128#32 ∧ s0.readReg32 .x1 ≠ 192#32 ∧ s0.readReg32 .x1 ≠ 256#32⌝ ∗
      stackFrame s0 16
  post _ s0 sf := ⌜sf.readReg32 .x0 = 0xfffffffe#32⌝ ∗ stackFrame s0 16

/-- Contract of `aes_v8_set_encrypt_key` for a null pointer: with `userKey` or `key` zero, it
returns `-1` in `w0`, touching no memory but its 16-byte stack frame. -/
def setKeyNullSpec : Spec Unit where
  pre _ s0 := ⌜s0.readReg64 .x0 = 0 ∨ s0.readReg64 .x2 = 0⌝ ∗ stackFrame s0 16
  post _ s0 sf := ⌜sf.readReg32 .x0 = 0xffffffff#32⌝ ∗ stackFrame s0 16

/-- Contract of `aes_v8_encrypt(in, out, key)` (`x0`, `x1`, `x2`), ghost `(io, roK, key, ks, p, o)`:
entered with the 16-byte block `p` at `in` and 16 bytes `o` at `out` (mode `io`, `ioPre`) and an
`AES_KEY` `ks` holding the key schedule of `key` at `key` (owned or read-only, by `roK`), it
returns with the AES encryption of `p` under `key` at `out`. It uses no stack. -/
def encryptSpec :
    Spec (Option Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (io, roK, key, ks, p, o) =>
      ⌜KeySchedOk key ks ∧ p.length = 16 ∧ o.length = 16⌝ ∗
        ioPre io (s0.readReg64 .x0) (s0.readReg64 .x1) p o ∗ bytesIn roK (s0.readReg64 .x2) ks
  post g s0 _ :=
    match g with
    | (io, roK, key, ks, p, _) =>
      ioPost io (s0.readReg64 .x0) (s0.readReg64 .x1) p (encrypt key p) ∗
        bytesIn roK (s0.readReg64 .x2) ks

/-- Contract of `aes_v8_ctr32_encrypt_blocks[_unroll12_eor3](in, out, blocks, key, ivec)`
(`x0`–`x4`) with a stack frame of `frame` bytes, ghost `(io, roK, roV, key, ks, x, o, ivb)`:
entered with at least one block, the `16 · blocks` bytes `x` at `in` and as many bytes `o` at `out`
(mode `io`), at most `2^36` bytes, an `AES_KEY` `ks` of `key` at `key` and the 16-byte counter block
`ivb` at `ivec` (each owned or read-only, by `roK`, `roV`), it returns with `GCTR_K(ivb, x)` at
`out`. -/
def ctr32Spec (frame : Nat) :
    Spec (Option Bool × Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (io, roK, roV, key, ks, x, o, ivb) =>
      ⌜KeySchedOk key ks ∧ 1 ≤ (s0.readReg64 .x2).toNat ∧ x.length = 16 * (s0.readReg64 .x2).toNat ∧
          x.length ≤ 2 ^ 36 ∧ o.length = x.length ∧ ivb.length = 16⌝ ∗
        ioPre io (s0.readReg64 .x0) (s0.readReg64 .x1) x o ∗ bytesIn roK (s0.readReg64 .x3) ks ∗
        bytesIn roV (s0.readReg64 .x4) ivb ∗ stackFrame s0 frame
  post g s0 _ :=
    match g with
    | (io, roK, roV, key, ks, x, _, ivb) =>
      ioPost io (s0.readReg64 .x0) (s0.readReg64 .x1) x (gctr key (blockOfBytes ivb) x) ∗
        bytesIn roK (s0.readReg64 .x3) ks ∗ bytesIn roV (s0.readReg64 .x4) ivb ∗ stackFrame s0 frame

/-! ## GHASH (`ghashv8-armx`) -/

/-- Contract of `gcm_init_v8(Htable, H)` (`x0`, `x1`), ghost `(ro, H, ht)`: entered owning the 192
bytes `ht` at `Htable` and with `hNative H` at `H` (owned or read-only, by `ro`), it returns with
`htable H` at `Htable`. It uses no stack. -/
def initV8Spec : Spec (Bool × BitVec 128 × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (ro, H, ht) =>
      ⌜ht.length = 192⌝ ∗ (s0.readReg64 .x0 ↦ₛ ht) ∗ bytesIn ro (s0.readReg64 .x1) (hNative H)
  post g s0 _ :=
    match g with
    | (ro, H, _) => (s0.readReg64 .x0 ↦ₛ htable H) ∗ bytesIn ro (s0.readReg64 .x1) (hNative H)

/-- Contract of `gcm_gmult_v8(Xi, Htable)` (`x0`, `x1`), ghost `(ro, H, xi)`: entered owning the
16-byte block `xi` at `Xi` and with `htable H` at `Htable` (owned or read-only, by `ro`), it returns
with the block `xi • H` (SP 800-38D §6.3) at `Xi`. It uses no stack. -/
def gmultSpec : Spec (Bool × BitVec 128 × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (ro, H, xi) =>
      ⌜xi.length = 16⌝ ∗ (s0.readReg64 .x0 ↦ₛ xi) ∗ bytesIn ro (s0.readReg64 .x1) (htable H)
  post g s0 _ :=
    match g with
    | (ro, H, xi) =>
      (s0.readReg64 .x0 ↦ₛ bytesOfBlock (mul (blockOfBytes xi) H)) ∗
        bytesIn ro (s0.readReg64 .x1) (htable H)

/-- Contract of `gcm_ghash_v8(Xi, Htable, inp, len)` (`x0`–`x3`), ghost `(roH, roI, H, xi, m)`:
entered owning the 16-byte block `xi` at `Xi`, with `htable H` at `Htable` and the `len` bytes `m`
at `inp` (each owned or read-only, by `roH`, `roI`), `len` a nonzero multiple of 16, it returns with
`ghashFrom H xi m` at `Xi`. It uses no stack. -/
def ghashSpec : Spec (Bool × Bool × BitVec 128 × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (roH, roI, H, xi, m) =>
      ⌜xi.length = 16 ∧ (s0.readReg64 .x3).toNat = m.length ∧ 16 ≤ m.length ∧ m.length % 16 = 0⌝ ∗
        (s0.readReg64 .x0 ↦ₛ xi) ∗ bytesIn roH (s0.readReg64 .x1) (htable H) ∗
        bytesIn roI (s0.readReg64 .x2) m
  post g s0 _ :=
    match g with
    | (roH, roI, H, xi, m) =>
      (s0.readReg64 .x0 ↦ₛ ghashFrom H xi m) ∗ bytesIn roH (s0.readReg64 .x1) (htable H) ∗
        bytesIn roI (s0.readReg64 .x2) m

/-! ## The fused kernels (`aes-gcm-armv8-unroll8_64`) and their C dispatch -/

/-- The ghost state of a bulk GCM call: `(io, roK, roH, key, ks, x, o, xi, H, ivb)`. -/
abbrev BulkGhost : Type :=
  Option Bool × Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
    List (BitVec 8) × BitVec 128 × List (BitVec 8)

/-- The memory of a bulk GCM call with input `inp`, output `out`, `Xi`, `ivec` and `key` pointers,
ghost `(io, roK, roH, key, ks, x, o, xi, H, ivb)`: the input `x` and output `o` (mode `io`), the
16-byte GHASH accumulator `xi` owned at `Xi`, `htable H` at `Xi + 32` (owned or read-only, by `roH`;
in `GCM128_CONTEXT` the hash key `H` lies between them and is not touched), the 16-byte counter
block `ivb` owned at `ivec`, and the `AES_KEY` `ks` at `key` (by `roK`). -/
def bulkMem (inp out xiP ivP keyP : BitVec 64) : BulkGhost → SepProp
  | (io, roK, roH, _, ks, x, o, xi, H, ivb) =>
    ioPre io inp out x o ∗ (xiP ↦ₛ xi) ∗ bytesIn roH (xiP + 32#64) (htable H) ∗ (ivP ↦ₛ ivb) ∗
      bytesIn roK keyP ks

/-- The same memory after the call: `y = GCTR_K(ivb, x)` at the output, `Xi` advanced by GHASH over
the ciphertext (`y` when encrypting, `x` when decrypting), the counter block advanced by `|x|/16`. -/
def bulkMemPost (enc : Bool) (inp out xiP ivP keyP : BitVec 64) : BulkGhost → SepProp
  | (io, roK, roH, key, ks, x, _, xi, H, ivb) =>
    let y := gctr key (blockOfBytes ivb) x
    ioPost io inp out x y ∗ (xiP ↦ₛ ghashFrom H xi (if enc then y else x)) ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ (ivP ↦ₛ bytesOfBlock (incN (x.length / 16) (blockOfBytes ivb))) ∗
      bytesIn roK keyP ks

/-- The pure conditions of a bulk call: `ks` is the key schedule of a key of `kl` bytes (any AES key
when `kl = 0`), `x` is whole blocks, at most `2^36` bytes, `o` as long, `xi` and `ivb` 16 bytes. -/
def BulkOk (kl : Nat) : BulkGhost → Prop
  | (_, _, _, key, ks, x, o, xi, _, ivb) =>
    KeySchedOk key ks ∧ (kl = 0 ∨ key.length = kl) ∧ x.length % 16 = 0 ∧ x.length ≤ 2 ^ 36 ∧
      o.length = x.length ∧ xi.length = 16 ∧ ivb.length = 16

/-- The input of a bulk call (component `x` of the ghost state). -/
def BulkGhost.input : BulkGhost → List (BitVec 8)
  | (_, _, _, _, _, x, _, _, _, _) => x

/-- Contract of `unroll8_eor3_aes_gcm_{enc,dec}_{128,192,256}_kernel(in, bitlen, out, Xi, ivec, key)`
(`x0`–`x5`) for a key of `kl` bytes, encrypting when `enc`: with `BulkOk kl`, `bitlen = 8 |x|` and an
80-byte stack frame, it returns `|x|` in `x0` with `bulkMemPost`. -/
def kernelSpec (kl : Nat) (enc : Bool) : Spec BulkGhost where
  pre g s0 :=
    ⌜BulkOk kl g ∧ (s0.readReg64 .x1).toNat = 8 * g.input.length⌝ ∗
      bulkMem (s0.readReg64 .x0) (s0.readReg64 .x2) (s0.readReg64 .x3) (s0.readReg64 .x4)
        (s0.readReg64 .x5) g ∗ stackFrame s0 80
  post g s0 sf :=
    ⌜(sf.readReg64 .x0).toNat = g.input.length⌝ ∗
      bulkMemPost enc (s0.readReg64 .x0) (s0.readReg64 .x2) (s0.readReg64 .x3) (s0.readReg64 .x4)
        (s0.readReg64 .x5) g ∗ stackFrame s0 80

/-- Contract of `armv8_aes_gcm_{en,de}crypt(in, out, len, key, ivec, Xi)` (`x0`–`x5`, C), ghost
`(g, cap)`: with `BulkOk 0 g`, `|x| = 16 ⌊len / 16⌋`, the capability word `cap` readable with
`CapOk cap`, and a 112-byte stack frame, it returns `|x|` in `x0` with `bulkMemPost`. -/
def armv8GcmSpec (enc : Bool) (pl : Placement) : Spec (BulkGhost × BitVec 32) where
  pre gc s0 :=
    ⌜BulkOk 0 gc.1 ∧ gc.1.input.length = 16 * ((s0.readReg64 .x2).toNat / 16) ∧ CapOk gc.2⌝ ∗
      bulkMem (s0.readReg64 .x0) (s0.readReg64 .x1) (s0.readReg64 .x5) (s0.readReg64 .x4)
        (s0.readReg64 .x3) gc.1 ∗ armcapRes pl gc.2 ∗ stackFrame s0 112
  post gc s0 sf :=
    ⌜(sf.readReg64 .x0).toNat = gc.1.input.length⌝ ∗
      bulkMemPost enc (s0.readReg64 .x0) (s0.readReg64 .x1) (s0.readReg64 .x5) (s0.readReg64 .x4)
        (s0.readReg64 .x3) gc.1 ∗ armcapRes pl gc.2 ∗ stackFrame s0 112

/-! ## `gcm128.c`: the streaming API

`GCM128_CONTEXT` is 448 bytes: `Yi` (offset 0), `EKi` (16), `EK0` (32), `len` (48: AAD bytes, 56:
message bytes), `Xi` (64), `H` (80), `Htable` (96, 256 bytes), `funcs` (352: `ginit`, 360: `ghash`,
368: `gmult`), `mres` (376), `ares` (380), `block` (384), `key` (392), `Xn` (400, 48 bytes). -/

/-- Where a GCM computation stands: the AES key, the IV (`none` before `setiv` and after `finish`),
the AAD absorbed so far, and the ciphertext absorbed so far (`none` before the first encryption or
decryption call of the message, while AAD may still follow). -/
structure GcmAbs where
  key : List (BitVec 8)
  iv : Option (List (BitVec 8))
  aad : List (BitVec 8)
  ct : Option (List (BitVec 8))

/-- The state of a context holding only a key. -/
def GcmAbs.keyed (key : List (BitVec 8)) : GcmAbs := ⟨key, none, [], none⟩

/-- A representation predicate for `GCM128_CONTEXT`: `Rep pl ctx ks cb st` says that the 448 bytes
`cb` at `ctx`, under placement `pl`, with the `AES_KEY` at `ks`, represent the state `st`. -/
abbrev GcmRep : Type :=
  Placement → BitVec 64 → BitVec 64 → List (BitVec 8) → GcmAbs → Prop

/-- The context bytes `cb` at a block boundary of the message (`|C|` a multiple of 16), as the
provider's bulk path reads them: with `H = hashKey key`, `Yi` holds `inc_32` applied `1 + |C|/16` times to `J_0`, `len` holds
`|A|` and `|C|`, `Xi` holds `GHASH_H(pad(A) ‖ C)`, `Htable` begins with `htable H`, `funcs.ghash` is
`gcm_ghash_v8`, `mres` and `ares` are `0`, and `key` holds the address `ks`. -/
def GcmView (pl : Placement) (ks : BitVec 64) (cb : List (BitVec 8))
    (key iv A C : List (BitVec 8)) : Prop :=
  let H := hashKey key
  C.length % 16 = 0 ∧
  cb.take 16 = bytesOfBlock (incN (1 + C.length / 16) (preCounter key iv)) ∧
    uAt 8 cb 48 = A.length ∧ uAt 8 cb 56 = C.length ∧
    (cb.drop 64).take 16 = bytesOfBlock (ghashBytes H (zeroPad16 A ++ C)) ∧
    (cb.drop 96).take 192 = htable H ∧
    uAt 8 cb 360 = (opensslDebianAesGcmLib.fnAddr pl "gcm_ghash_v8").toNat ∧
    uAt 4 cb 376 = 0 ∧ uAt 4 cb 380 = 0 ∧ uAt 8 cb 392 = ks.toNat

/-- The context at `ctx` represents `st` under `Rep`: 448 bytes `cb` there with `Rep pl ctx ks cb st`. -/
def gcmCtx (Rep : GcmRep) (pl : Placement) (ctx ks : BitVec 64) (st : GcmAbs) : SepProp :=
  ∃∗ cb : List (BitVec 8), ⌜cb.length = 448 ∧ Rep pl ctx ks cb st⌝ ∗ (ctx ↦ₛ cb)

/-- As `gcmCtx`, and at a block boundary of the message (`|C|` a multiple of 16) also `GcmView`. -/
def gcmCtxV (Rep : GcmRep) (pl : Placement) (ctx ks : BitVec 64) (key iv A C : List (BitVec 8)) :
    SepProp :=
  ∃∗ cb : List (BitVec 8),
    ⌜cb.length = 448 ∧ Rep pl ctx ks cb ⟨key, some iv, A, some C⟩ ∧
      (C.length % 16 = 0 → GcmView pl ks cb key iv A C)⌝ ∗ (ctx ↦ₛ cb)

/-- `mres` (offset 376) agrees with the message length modulo 16 in every represented state. -/
def MresOk (Rep : GcmRep) : Prop :=
  ∀ pl ctx ks cb key iv A ct, Rep pl ctx ks cb ⟨key, some iv, A, ct⟩ →
    uAt 4 cb 376 % 16 = (ct.getD []).length % 16

/-- A context at a block boundary (`GcmView`) stays represented when only `Yi`, the message length
and `Xi` (bytes 0–15 and 56–79) change, to a block boundary further on (`GcmView` for the longer
message). This is how the provider's bulk path uses the context. -/
def ViewStep (Rep : GcmRep) : Prop :=
  ∀ pl ctx ks cb cb' key iv A C C', cb.length = 448 → cb'.length = 448 →
    Rep pl ctx ks cb ⟨key, some iv, A, some C⟩ → GcmView pl ks cb key iv A C →
    GcmView pl ks cb' key iv A (C ++ C') →
    (∀ i, 16 ≤ i → (i < 56 ∨ 80 ≤ i) → cb'.getD i 0 = cb.getD i 0) →
    Rep pl ctx ks cb' ⟨key, some iv, A, some (C ++ C')⟩

/-- Contract of `CRYPTO_gcm128_init(ctx, key, block)` (`x0`–`x2`) under `pl`, ghost
`(roK, cb, key, ks, cap)`: entered owning 448 bytes `cb` at `ctx`, with an `AES_KEY` `ks` of `key` at
`key` (owned or read-only, by `roK`), `block = aes_v8_encrypt`, the capability word `cap` readable
with `CapOk cap`, and a 4144-byte stack frame, it returns with the context representing
`GcmAbs.keyed key`. -/
def gcmInitSpec (Rep : GcmRep) (pl : Placement) :
    Spec (Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × BitVec 32) where
  pre g s0 :=
    match g with
    | (roK, cb, key, ks, cap) =>
      ⌜cb.length = 448 ∧ KeySchedOk key ks ∧ CapOk cap ∧
          s0.readReg64 .x2 = opensslDebianAesGcmLib.fnAddr pl "aes_v8_encrypt"⌝ ∗
        (s0.readReg64 .x0 ↦ₛ cb) ∗ bytesIn roK (s0.readReg64 .x1) ks ∗ armcapRes pl cap ∗
        stackFrame s0 4144
  post g s0 _ :=
    match g with
    | (roK, _, key, ks, cap) =>
      gcmCtx Rep pl (s0.readReg64 .x0) (s0.readReg64 .x1) (GcmAbs.keyed key) ∗
        bytesIn roK (s0.readReg64 .x1) ks ∗ armcapRes pl cap ∗ stackFrame s0 4144

/-- Contract of `CRYPTO_gcm128_setiv(ctx, iv, len)` (`x0`–`x2`) under `pl`, ghost
`(roK, kp, ks, st, roI, iv)`: entered with the context representing `st` (with the `AES_KEY` at
`kp`), the `AES_KEY` `ks` of `st.key` at `kp` (by `roK`), the `len` bytes `iv` at `iv` (by `roI`),
`8 len < 2^64`, and an 80-byte stack frame, it returns with the context representing
`⟨st.key, some iv, [], none⟩`. -/
def gcmSetivSpec (Rep : GcmRep) (pl : Placement) :
    Spec (Bool × BitVec 64 × List (BitVec 8) × GcmAbs × Bool × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (roK, kp, ks, st, roI, iv) =>
      ⌜KeySchedOk st.key ks ∧ (s0.readReg64 .x2).toNat = iv.length ∧ 8 * iv.length < 2 ^ 64⌝ ∗
        gcmCtx Rep pl (s0.readReg64 .x0) kp st ∗ bytesIn roK kp ks ∗
        bytesIn roI (s0.readReg64 .x1) iv ∗ stackFrame s0 80
  post g s0 _ :=
    match g with
    | (roK, kp, ks, st, roI, iv) =>
      gcmCtx Rep pl (s0.readReg64 .x0) kp ⟨st.key, some iv, [], none⟩ ∗ bytesIn roK kp ks ∗
        bytesIn roI (s0.readReg64 .x1) iv ∗ stackFrame s0 80

/-- Contract of `CRYPTO_gcm128_aad(ctx, aad, len)` (`x0`–`x2`) under `pl`, ghost
`(kp, key, iv, A, ro, a)`: entered with the context representing `⟨key, some iv, A, none⟩` (no
encryption or decryption call yet), the `len` bytes `a` at `aad` (by `ro`), `|A| + |a| ≤ 2^61`, and
a 64-byte stack frame, it returns `0` in `w0` with the context representing
`⟨key, some iv, A ++ a, none⟩`. -/
def gcmAadSpec (Rep : GcmRep) (pl : Placement) :
    Spec (BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (kp, key, iv, A, ro, a) =>
      ⌜(s0.readReg64 .x2).toNat = a.length ∧ A.length + a.length ≤ 2 ^ 61⌝ ∗
        gcmCtx Rep pl (s0.readReg64 .x0) kp ⟨key, some iv, A, none⟩ ∗
        bytesIn ro (s0.readReg64 .x1) a ∗ stackFrame s0 64
  post g s0 sf :=
    match g with
    | (kp, key, iv, A, ro, a) =>
      ⌜sf.readReg32 .x0 = 0#32⌝ ∗ gcmCtx Rep pl (s0.readReg64 .x0) kp ⟨key, some iv, A ++ a, none⟩ ∗
        bytesIn ro (s0.readReg64 .x1) a ∗ stackFrame s0 64

/-- The ghost state of a `gcm128` encryption or decryption call:
`(roK, kp, ks, key, iv, A, ct, io, x, o)`. -/
abbrev CryptGhost : Type :=
  Bool × BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
    Option (List (BitVec 8)) × Option Bool × List (BitVec 8) × List (BitVec 8)

/-- Contract of `CRYPTO_gcm128_{en,de}crypt(ctx, in, out, len)` (`x0`–`x3`; encrypting when
`enc`) and, when `ctr`, of `CRYPTO_gcm128_{en,de}crypt_ctr32(ctx, in, out, len, stream)` (`stream`
in `x4` one of `aes_v8_ctr32_encrypt_blocks` and `aes_v8_ctr32_encrypt_blocks_unroll12_eor3`), under
`pl`, with a stack frame of `frame` bytes, ghost `(roK, kp, ks, key, iv, A, ct, io, x, o)`, `C` the
ciphertext so far (`ct.getD []`): entered with the context representing `⟨key, some iv, A, ct⟩`, the
`AES_KEY` `ks` of `key` at `kp` (by `roK`), the `len` bytes `x` at `in` and `o` at `out` (mode `io`),
and `|C| + len ≤ 2^36 − 32`, it returns `0` in `w0`, with `y = ctrBytes key iv |C| x` at `out` and
the context representing `⟨key, some iv, A, some (C ++ c)⟩`, `c` the ciphertext (`y` when
encrypting, `x` when decrypting), and in `GcmView` form when `|C ++ c|` is a multiple of 16. -/
def gcmCryptSpec (enc ctr : Bool) (frame : Nat) (Rep : GcmRep) (pl : Placement) : Spec CryptGhost where
  pre g s0 :=
    match g with
    | (roK, kp, ks, key, iv, A, ct, io, x, o) =>
      ⌜KeySchedOk key ks ∧ (s0.readReg64 .x3).toNat = x.length ∧ o.length = x.length ∧
          (ct.getD []).length + x.length ≤ 2 ^ 36 - 32 ∧
          (ctr = true →
            s0.readReg64 .x4 = opensslDebianAesGcmLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks" ∨
            s0.readReg64 .x4 =
              opensslDebianAesGcmLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3")⌝ ∗
        gcmCtx Rep pl (s0.readReg64 .x0) kp ⟨key, some iv, A, ct⟩ ∗ bytesIn roK kp ks ∗
        ioPre io (s0.readReg64 .x1) (s0.readReg64 .x2) x o ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (roK, kp, ks, key, iv, A, ct, io, x, _) =>
      let C := ct.getD []
      let y := ctrBytes key iv C.length x
      ⌜sf.readReg32 .x0 = 0#32⌝ ∗
        gcmCtxV Rep pl (s0.readReg64 .x0) kp key iv A (C ++ if enc then y else x) ∗
        bytesIn roK kp ks ∗ ioPost io (s0.readReg64 .x1) (s0.readReg64 .x2) x y ∗ stackFrame s0 frame

/-- Contract of `CRYPTO_gcm128_finish(ctx, tag, len)` (`x0`–`x2`) under `pl`, ghost
`(kp, key, iv, A, ct, t)`: entered with the context representing `⟨key, some iv, A, ct⟩`, the
`len ≤ 16` bytes `t` owned at a nonzero `tag`, and a 4176-byte stack frame, it returns in `w0` a
value that is `0` iff `t` is the first `len` bytes of the tag block `GCTR_K(J_0, S)` of `A` and the
ciphertext `ct.getD []`, with the context representing `GcmAbs.keyed key`. -/
def gcmFinishSpec (Rep : GcmRep) (pl : Placement) :
    Spec (BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Option (List (BitVec 8)) ×
      List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (kp, key, iv, A, ct, t) =>
      ⌜(s0.readReg64 .x2).toNat = t.length ∧ t.length ≤ 16 ∧ s0.readReg64 .x1 ≠ 0⌝ ∗
        gcmCtx Rep pl (s0.readReg64 .x0) kp ⟨key, some iv, A, ct⟩ ∗ (s0.readReg64 .x1 ↦ₛ t) ∗
        stackFrame s0 4176
  post g s0 sf :=
    match g with
    | (kp, key, iv, A, ct, t) =>
      ⌜sf.readReg32 .x0 = 0#32 ↔ t = (tagBlock key iv A (ct.getD [])).take t.length⌝ ∗
        gcmCtx Rep pl (s0.readReg64 .x0) kp (GcmAbs.keyed key) ∗ (s0.readReg64 .x1 ↦ₛ t) ∗
        stackFrame s0 4176

/-- Contract of `CRYPTO_gcm128_tag(ctx, tag, len)` (`x0`–`x2`) under `pl`, ghost
`(kp, key, iv, A, ct, t)`: entered with the context representing `⟨key, some iv, A, ct⟩`, the
`min len 16` bytes `t` owned at `tag`, and a 4224-byte stack frame, it returns with the first
`min len 16` bytes of the tag block `GCTR_K(J_0, S)` of `A` and the ciphertext `ct.getD []` at `tag`
and the context representing `GcmAbs.keyed key`. -/
def gcmTagSpec (Rep : GcmRep) (pl : Placement) :
    Spec (BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Option (List (BitVec 8)) ×
      List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (kp, key, iv, A, ct, t) =>
      ⌜t.length = min (s0.readReg64 .x2).toNat 16⌝ ∗
        gcmCtx Rep pl (s0.readReg64 .x0) kp ⟨key, some iv, A, ct⟩ ∗ (s0.readReg64 .x1 ↦ₛ t) ∗
        stackFrame s0 4224
  post g s0 _ :=
    match g with
    | (kp, key, iv, A, ct, t) =>
      gcmCtx Rep pl (s0.readReg64 .x0) kp (GcmAbs.keyed key) ∗
        (s0.readReg64 .x1 ↦ₛ (tagBlock key iv A (ct.getD [])).take t.length) ∗ stackFrame s0 4224

/-- Contract of `CRYPTO_gcm128_aad(ctx, aad, len)` (`x0`–`x2`) after message bytes, under `pl`, ghost
`(kp, cb, st)`: entered with 448 context bytes `cb` at `ctx` representing a state `st` whose ciphertext
is nonempty, and a 64-byte stack frame, it returns `-2` in `w0` with the context bytes unchanged. -/
def gcmAadLateSpec (Rep : GcmRep) (pl : Placement) : Spec (BitVec 64 × List (BitVec 8) × GcmAbs) where
  pre g s0 :=
    match g with
    | (kp, cb, st) =>
      ⌜cb.length = 448 ∧ Rep pl (s0.readReg64 .x0) kp cb st ∧ (st.ct.getD []) ≠ []⌝ ∗
        (s0.readReg64 .x0 ↦ₛ cb) ∗ stackFrame s0 64
  post g s0 sf :=
    match g with
    | (_, cb, _) => ⌜sf.readReg32 .x0 = 0xfffffffe#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ cb) ∗ stackFrame s0 64

/-- Contract of `CRYPTO_gcm128_aad(ctx, aad, len)` past the AAD limit, under `pl`, ghost
`(kp, cb, key, iv, A)`: entered with 448 context bytes `cb` at `ctx` representing
`⟨key, some iv, A, none⟩`, `|A| + len > 2^61`, and a 64-byte stack frame, it returns `-1` in `w0` with
the context bytes unchanged. -/
def gcmAadLongSpec (Rep : GcmRep) (pl : Placement) :
    Spec (BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (kp, cb, key, iv, A) =>
      ⌜cb.length = 448 ∧ Rep pl (s0.readReg64 .x0) kp cb ⟨key, some iv, A, none⟩ ∧
          2 ^ 61 < A.length + (s0.readReg64 .x2).toNat⌝ ∗
        (s0.readReg64 .x0 ↦ₛ cb) ∗ stackFrame s0 64
  post g s0 sf :=
    match g with
    | (_, cb, _, _, _) => ⌜sf.readReg32 .x0 = 0xffffffff#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ cb) ∗ stackFrame s0 64

/-- Contract of `CRYPTO_gcm128_{en,de}crypt[_ctr32]` past the message limit (the frame as for
`gcmCryptSpec`), under `pl`, ghost `(kp, cb, key, iv, A, ct)`: entered with 448 context bytes `cb` at
`ctx` representing `⟨key, some iv, A, ct⟩` and `|ct.getD []| + len > 2^36 − 32`, it returns `-1` in
`w0` with the context bytes unchanged, reading neither buffer. -/
def gcmCryptLongSpec (frame : Nat) (Rep : GcmRep) (pl : Placement) :
    Spec (BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Option (List (BitVec 8))) where
  pre g s0 :=
    match g with
    | (kp, cb, key, iv, A, ct) =>
      ⌜cb.length = 448 ∧ Rep pl (s0.readReg64 .x0) kp cb ⟨key, some iv, A, ct⟩ ∧
          2 ^ 36 - 32 < (ct.getD []).length + (s0.readReg64 .x3).toNat⌝ ∗
        (s0.readReg64 .x0 ↦ₛ cb) ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (_, cb, _, _, _, _) =>
      ⌜sf.readReg32 .x0 = 0xffffffff#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ cb) ∗ stackFrame s0 frame

/-- Contract of `CRYPTO_gcm128_finish(ctx, tag, len)` with a null `tag` or `len > 16`, under `pl`,
ghost `(kp, key, iv, A, ct)`: entered with the context representing `⟨key, some iv, A, ct⟩` and a
4176-byte stack frame, it returns `-1` in `w0`, reading no tag, with the context representing
`GcmAbs.keyed key`. -/
def gcmFinishBadSpec (Rep : GcmRep) (pl : Placement) :
    Spec (BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Option (List (BitVec 8))) where
  pre g s0 :=
    match g with
    | (kp, key, iv, A, ct) =>
      ⌜s0.readReg64 .x1 = 0 ∨ 16 < (s0.readReg64 .x2).toNat⌝ ∗
        gcmCtx Rep pl (s0.readReg64 .x0) kp ⟨key, some iv, A, ct⟩ ∗ stackFrame s0 4176
  post g s0 sf :=
    match g with
    | (kp, key, _, _, _) =>
      ⌜sf.readReg32 .x0 = 0xffffffff#32⌝ ∗ gcmCtx Rep pl (s0.readReg64 .x0) kp (GcmAbs.keyed key) ∗
        stackFrame s0 4176

/-- The `gcm128` streaming API over the representation `Rep`: `MresOk`, `ViewStep`, and the
contracts of `CRYPTO_gcm128_init`, `_setiv`, `_aad`, `_encrypt`, `_decrypt`, `_encrypt_ctr32`,
`_decrypt_ctr32`, `_finish` and `_tag`, and their refusals: `_aad` after message bytes (`-2`) or past
the AAD limit (`-1`), the four encryption and decryption calls past the message limit (`-1`), and
`_finish` with a null tag or more than 16 tag bytes (`-1`). -/
def GcmOk (Rep : GcmRep) : Prop :=
  MresOk Rep ∧ ViewStep Rep ∧
  publicOk "CRYPTO_gcm128_init" (gcmInitSpec Rep) ∧
  publicOk "CRYPTO_gcm128_setiv" (gcmSetivSpec Rep) ∧
  publicOk "CRYPTO_gcm128_aad" (gcmAadSpec Rep) ∧
  publicOk "CRYPTO_gcm128_encrypt" (gcmCryptSpec true false 176 Rep) ∧
  publicOk "CRYPTO_gcm128_decrypt" (gcmCryptSpec false false 144 Rep) ∧
  publicOk "CRYPTO_gcm128_encrypt_ctr32" (gcmCryptSpec true true 304 Rep) ∧
  publicOk "CRYPTO_gcm128_decrypt_ctr32" (gcmCryptSpec false true 304 Rep) ∧
  publicOk "CRYPTO_gcm128_finish" (gcmFinishSpec Rep) ∧
  publicOk "CRYPTO_gcm128_tag" (gcmTagSpec Rep) ∧
  publicOk "CRYPTO_gcm128_aad" (gcmAadLateSpec Rep) ∧
  publicOk "CRYPTO_gcm128_aad" (gcmAadLongSpec Rep) ∧
  publicOk "CRYPTO_gcm128_encrypt" (gcmCryptLongSpec 176 Rep) ∧
  publicOk "CRYPTO_gcm128_decrypt" (gcmCryptLongSpec 144 Rep) ∧
  publicOk "CRYPTO_gcm128_encrypt_ctr32" (gcmCryptLongSpec 304 Rep) ∧
  publicOk "CRYPTO_gcm128_decrypt_ctr32" (gcmCryptLongSpec 304 Rep) ∧
  publicOk "CRYPTO_gcm128_finish" (gcmFinishBadSpec Rep)

/-! ## The provider (`cipher_aes_gcm_hw.c`, `ciphercommon_gcm_hw.c`)

`PROV_AES_GCM_CTX` is 960 bytes. The contracts own three parts of it: the parameters (offsets 0–87:
`mode`, `keylen`, `ivlen`, `taglen` at 24, …, the bit fields at 84 with `enc` in bit 0 and `key_set`
in bit 2 of byte 84), `libctx` and `hw` (232–247), and the engine (248–959: `gcm` at 248, `ctr` at
696, the `AES_KEY` at 704). The IV buffer `iv` (88–215) and the tag buffer `buf` (216–231), which the
EVP layer passes back to these functions as arguments, are not part of them. -/

/-- The `enc` bit of the parameter bytes `pm`. -/
def encBit (pm : List (BitVec 8)) : Bool := (pm.getD 84 0).getLsbD 0

/-- The `taglen` field of the parameter bytes `pm`. -/
def taglenOf (pm : List (BitVec 8)) : Nat := uAt 8 pm 24

/-- `pm` with the `key_set` bit set. -/
def setKeySet (pm : List (BitVec 8)) : List (BitVec 8) := pm.set 84 (pm.getD 84 0 ||| 4#8)

/-- `pm` with `taglen = 16`. -/
def setTaglen16 (pm : List (BitVec 8)) : List (BitVec 8) :=
  pm.take 24 ++ leBytes 8 (16#64) ++ pm.drop 32

/-- The address of the provider table `armv8_aes_gcm` (the first of the two tables in the data object
`.data.rel.ro` of `cipher_aes_gcm_hw.o`). -/
def tableAddr (pl : Placement) : BitVec 64 := pl.ρ "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro"

/-- A representation predicate for the engine part of `PROV_AES_GCM_CTX`: `PRep pl ctx eb st` says
that the 712 bytes `eb` at `ctx + 248` represent the state `st`. -/
abbrev ProvRep : Type := Placement → BitVec 64 → List (BitVec 8) → GcmAbs → Prop

/-- The engine of the provider context at `ctx` represents `st` under `PRep`. -/
def provEng (PRep : ProvRep) (pl : Placement) (ctx : BitVec 64) (st : GcmAbs) : SepProp :=
  ∃∗ eb : List (BitVec 8), ⌜eb.length = 712 ∧ PRep pl ctx eb st⌝ ∗ ((ctx + 248#64) ↦ₛ eb)

/-- The provider representation built from a `gcm128` representation `Rep`: the `gcm` bytes
represent `st` with the `AES_KEY` at `ctx + 704`, which holds the key schedule of `st.key`, and `ctr`
is `aes_v8_ctr32_encrypt_blocks` or `aes_v8_ctr32_encrypt_blocks_unroll12_eor3`. -/
def provRepOf (Rep : GcmRep) : ProvRep := fun pl ctx eb st =>
  Rep pl (ctx + 248#64) (ctx + 704#64) (eb.take 448) st ∧ KeySchedOk st.key ((eb.drop 456).take 244) ∧
    (uAt 8 eb 448 = (opensslDebianAesGcmLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks").toNat ∨
     uAt 8 eb 448 = (opensslDebianAesGcmLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3").toNat)

/-- Contract of `ossl_prov_aes_hw_gcm(keybits)` under `pl`, ghost `cap`: with the capability word
`cap` readable, it returns in `x0` the address of the table `armv8_aes_gcm` when bits 2 (`ARMV8_AES`)
and 5 (`ARMV8_PMULL`) of `cap` are set, and otherwise that of the generic table `aes_gcm`, 48 bytes
further. It uses no stack. -/
def hwGcmSpec (pl : Placement) : Spec (BitVec 32) where
  pre cap _ := armcapRes pl cap
  post cap _ sf :=
    ⌜sf.readReg64 .x0 =
      (if cap.getLsbD 2 && cap.getLsbD 5 then tableAddr pl else tableAddr pl + 48#64)⌝ ∗ armcapRes pl cap

/-- Contract of `armv8_aes_gcm_initkey(ctx, key, keylen)` (`x0`–`x2`) under `pl`, ghost
`(pm, eb, ro, key, cap)`: entered owning the 88 parameter bytes `pm` and 712 engine bytes `eb` of the
context, with the `keylen` bytes `key` at `key` (by `ro`), `keylen` 16, 24 or 32, the capability word
`cap` readable with `CapOk cap`, and a 4176-byte stack frame, it returns `1` in `w0`, with `key_set`
set in the parameters and the engine representing `GcmAbs.keyed key`. -/
def provInitkeySpec (PRep : ProvRep) (pl : Placement) :
    Spec (List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) × BitVec 32) where
  pre g s0 :=
    match g with
    | (pm, eb, ro, key, cap) =>
      ⌜pm.length = 88 ∧ eb.length = 712 ∧ KeyLenOk key.length ∧
          (s0.readReg64 .x2).toNat = key.length ∧ CapOk cap⌝ ∗
        (s0.readReg64 .x0 ↦ₛ pm) ∗ ((s0.readReg64 .x0 + 248#64) ↦ₛ eb) ∗
        bytesIn ro (s0.readReg64 .x1) key ∗ armcapRes pl cap ∗ stackFrame s0 4176
  post g s0 sf :=
    match g with
    | (pm, _, ro, key, cap) =>
      ⌜sf.readReg32 .x0 = 1#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ setKeySet pm) ∗
        provEng PRep pl (s0.readReg64 .x0) (GcmAbs.keyed key) ∗ bytesIn ro (s0.readReg64 .x1) key ∗
        armcapRes pl cap ∗ stackFrame s0 4176

/-- Contract of `ossl_gcm_setiv(ctx, iv, ivlen)` (`x0`–`x2`) under `pl`, ghost `(st, ro, iv)`:
entered with the engine representing `st`, the `ivlen` bytes `iv` at `iv` (by `ro`), `8 ivlen < 2^64`,
and a 96-byte stack frame, it returns `1` in `w0` with the engine representing
`⟨st.key, some iv, [], none⟩`. -/
def provSetivSpec (PRep : ProvRep) (pl : Placement) : Spec (GcmAbs × Bool × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (st, ro, iv) =>
      ⌜(s0.readReg64 .x2).toNat = iv.length ∧ 8 * iv.length < 2 ^ 64⌝ ∗
        provEng PRep pl (s0.readReg64 .x0) st ∗ bytesIn ro (s0.readReg64 .x1) iv ∗ stackFrame s0 96
  post g s0 sf :=
    match g with
    | (st, ro, iv) =>
      ⌜sf.readReg32 .x0 = 1#32⌝ ∗ provEng PRep pl (s0.readReg64 .x0) ⟨st.key, some iv, [], none⟩ ∗
        bytesIn ro (s0.readReg64 .x1) iv ∗ stackFrame s0 96

/-- Contract of `ossl_gcm_aad_update(ctx, aad, aad_len)` (`x0`–`x2`) under `pl`, ghost
`(key, iv, A, ro, a)`: entered with the engine representing `⟨key, some iv, A, none⟩`, the `aad_len`
bytes `a` at `aad` (by `ro`), `|A| + |a| ≤ 2^61`, and an 80-byte stack frame, it returns `1` in `w0`
with the engine representing `⟨key, some iv, A ++ a, none⟩`. -/
def provAadSpec (PRep : ProvRep) (pl : Placement) :
    Spec (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (key, iv, A, ro, a) =>
      ⌜(s0.readReg64 .x2).toNat = a.length ∧ A.length + a.length ≤ 2 ^ 61⌝ ∗
        provEng PRep pl (s0.readReg64 .x0) ⟨key, some iv, A, none⟩ ∗
        bytesIn ro (s0.readReg64 .x1) a ∗ stackFrame s0 80
  post g s0 sf :=
    match g with
    | (key, iv, A, ro, a) =>
      ⌜sf.readReg32 .x0 = 1#32⌝ ∗ provEng PRep pl (s0.readReg64 .x0) ⟨key, some iv, A ++ a, none⟩ ∗
        bytesIn ro (s0.readReg64 .x1) a ∗ stackFrame s0 80

/-- Contract of `generic_aes_gcm_cipher_update(ctx, in, len, out)` (`x0`–`x3`) under `pl`, ghost
`(pm, key, iv, A, ct, io, x, o, cap)`, `C = ct.getD []`: entered owning the parameter bytes `pm`,
with the engine representing `⟨key, some iv, A, ct⟩`, the `len` bytes `x` at `in` and `o` at `out` (mode `io`),
`|C| + len ≤ 2^36 − 32`, the capability word `cap` readable with `CapOk cap`, and a 368-byte stack
frame, it returns `1` in `w0`, with `y = ctrBytes key iv |C| x` at `out`, `pm` unchanged and the
engine representing `⟨key, some iv, A, some (C ++ c)⟩`, `c` the ciphertext (`y` when the `enc` bit of `pm`
is set, else `x`). -/
def provUpdateSpec (PRep : ProvRep) (pl : Placement) :
    Spec (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Option (List (BitVec 8)) × Option Bool × List (BitVec 8) × List (BitVec 8) × BitVec 32) where
  pre g s0 :=
    match g with
    | (pm, key, iv, A, ct, io, x, o, cap) =>
      ⌜pm.length = 88 ∧ (s0.readReg64 .x2).toNat = x.length ∧ o.length = x.length ∧
          (ct.getD []).length + x.length ≤ 2 ^ 36 - 32 ∧ CapOk cap⌝ ∗
        (s0.readReg64 .x0 ↦ₛ pm) ∗ provEng PRep pl (s0.readReg64 .x0) ⟨key, some iv, A, ct⟩ ∗
        ioPre io (s0.readReg64 .x1) (s0.readReg64 .x3) x o ∗ armcapRes pl cap ∗ stackFrame s0 368
  post g s0 sf :=
    match g with
    | (pm, key, iv, A, ct, io, x, _, cap) =>
      let C := ct.getD []
      let y := ctrBytes key iv C.length x
      ⌜sf.readReg32 .x0 = 1#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ pm) ∗
        provEng PRep pl (s0.readReg64 .x0) ⟨key, some iv, A, some (C ++ if encBit pm then y else x)⟩ ∗
        ioPost io (s0.readReg64 .x1) (s0.readReg64 .x3) x y ∗ armcapRes pl cap ∗ stackFrame s0 368

/-- Contract of `ossl_gcm_cipher_final(ctx, tag)` (`x0`, `x1`) under `pl`, ghost
`(pm, key, iv, A, ct, t)`: entered owning the parameter bytes `pm`, with the engine representing
`⟨key, some iv, A, ct⟩`, the bytes `t` owned at a nonzero `tag` (16 of them when the `enc` bit of `pm`
is set, else `taglen ≤ 16` of them), and a 4256-byte stack frame, it returns with the engine
representing `GcmAbs.keyed key` and, with `T` the tag block `GCTR_K(J_0, S)` of `A` and the
ciphertext `ct.getD []`: when encrypting, `1`
in `w0`, the 16 bytes of `T` at `tag` and `taglen` set to 16; when decrypting, `1` in `w0` if `t` is
the first `taglen` bytes of `T` and `0` otherwise, `t` and `pm` unchanged. -/
def provFinalSpec (PRep : ProvRep) (pl : Placement) :
    Spec (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Option (List (BitVec 8)) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (pm, key, iv, A, ct, t) =>
      ⌜pm.length = 88 ∧ s0.readReg64 .x1 ≠ 0 ∧
          (if encBit pm then t.length = 16 else t.length = taglenOf pm ∧ taglenOf pm ≤ 16)⌝ ∗
        (s0.readReg64 .x0 ↦ₛ pm) ∗ provEng PRep pl (s0.readReg64 .x0) ⟨key, some iv, A, ct⟩ ∗
        (s0.readReg64 .x1 ↦ₛ t) ∗ stackFrame s0 4256
  post g s0 sf :=
    match g with
    | (pm, key, iv, A, ct, t) =>
      let T := tagBlock key iv A (ct.getD [])
      (if encBit pm then
        ⌜sf.readReg32 .x0 = 1#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ setTaglen16 pm) ∗
          (s0.readReg64 .x1 ↦ₛ T.take 16)
      else
        ⌜sf.readReg32 .x0 = (if t = T.take t.length then 1#32 else 0#32)⌝ ∗
          (s0.readReg64 .x0 ↦ₛ pm) ∗ (s0.readReg64 .x1 ↦ₛ t)) ∗
        provEng PRep pl (s0.readReg64 .x0) (GcmAbs.keyed key) ∗ stackFrame s0 4256

/-- Contract of `ossl_gcm_one_shot(ctx, aad, aad_len, in, in_len, out, tag, tag_len)` (`x0`–`x7`)
under `pl`, ghost `(pm, lc, key, iv, A, ro, a, io, x, o, t, cap)`: entered owning the parameter bytes
`pm` and the 16 bytes `lc ++ hw` with `hw` the table `armv8_aes_gcm`, with the engine representing
`⟨key, some iv, A, none⟩`, the `aad_len` bytes `a` at `aad` (by `ro`), `|A| + |a| ≤ 2^61`, the `in_len`
bytes `x` at `in` and `o` at `out` (mode `io`), `in_len ≤ 2^36 − 32`, the 16 bytes `t` owned at a
nonzero `tag`, the capability word `cap` readable with `CapOk cap`, and a 4320-byte stack frame, it
returns with `y = ctrBytes key iv 0 x` at `out`, `taglen` set to 16, `lc ++ hw` unchanged, the
engine representing `GcmAbs.keyed key` and, with `T` the tag block of `A ++ a` and the ciphertext:
when encrypting, `1` in `w0` and `T` at `tag`; when decrypting, `1` in `w0` if `t = T` and `0`
otherwise, `t` unchanged. -/
def provOneShotSpec (PRep : ProvRep) (pl : Placement) :
    Spec (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Bool × List (BitVec 8) × Option Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      BitVec 32) where
  pre g s0 :=
    match g with
    | (pm, lc, key, iv, A, ro, a, io, x, o, t, cap) =>
      ⌜pm.length = 88 ∧ lc.length = 8 ∧ (s0.readReg64 .x2).toNat = a.length ∧
          A.length + a.length ≤ 2 ^ 61 ∧ (s0.readReg64 .x4).toNat = x.length ∧ o.length = x.length ∧
          x.length ≤ 2 ^ 36 - 32 ∧ t.length = 16 ∧ s0.readReg64 .x6 ≠ 0 ∧ CapOk cap⌝ ∗
        (s0.readReg64 .x0 ↦ₛ pm) ∗ ((s0.readReg64 .x0 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗
        provEng PRep pl (s0.readReg64 .x0) ⟨key, some iv, A, none⟩ ∗ bytesIn ro (s0.readReg64 .x1) a ∗
        ioPre io (s0.readReg64 .x3) (s0.readReg64 .x5) x o ∗ (s0.readReg64 .x6 ↦ₛ t) ∗
        armcapRes pl cap ∗ stackFrame s0 4320
  post g s0 sf :=
    match g with
    | (pm, lc, key, iv, A, ro, a, io, x, _, t, cap) =>
      let y := ctrBytes key iv 0 x
      let T := (tagBlock key iv (A ++ a) (if encBit pm then y else x)).take 16
      (if encBit pm then ⌜sf.readReg32 .x0 = 1#32⌝ ∗ (s0.readReg64 .x6 ↦ₛ T)
       else ⌜sf.readReg32 .x0 = (if t = T then 1#32 else 0#32)⌝ ∗ (s0.readReg64 .x6 ↦ₛ t)) ∗
        (s0.readReg64 .x0 ↦ₛ setTaglen16 pm) ∗
        ((s0.readReg64 .x0 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗
        provEng PRep pl (s0.readReg64 .x0) (GcmAbs.keyed key) ∗ bytesIn ro (s0.readReg64 .x1) a ∗
        ioPost io (s0.readReg64 .x3) (s0.readReg64 .x5) x y ∗ armcapRes pl cap ∗ stackFrame s0 4320

/-- The provider table's functions over the representation `PRep`: `armv8_aes_gcm_initkey`,
`ossl_gcm_setiv`, `ossl_gcm_aad_update`, `generic_aes_gcm_cipher_update`, `ossl_gcm_cipher_final`
and `ossl_gcm_one_shot` meet their contracts. -/
def ProvOk (PRep : ProvRep) : Prop :=
  internalOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" (provInitkeySpec PRep) ∧
  publicOk "ossl_gcm_setiv" (provSetivSpec PRep) ∧
  publicOk "ossl_gcm_aad_update" (provAadSpec PRep) ∧
  internalOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" (provUpdateSpec PRep) ∧
  publicOk "ossl_gcm_cipher_final" (provFinalSpec PRep) ∧
  publicOk "ossl_gcm_one_shot" (provOneShotSpec PRep)

end AesGcmDebian


