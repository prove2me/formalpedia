-- Prove2me | Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
-- name    : AesGcmDebianCt_Spec
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-29T23:34:34.868425+00:00
-- url     : https://prove2.me/theorems/ffd540e2-1b92-5d66-8e07-095f3b63c86d
-- title:
--   Constant-time judgments for Debian OpenSSL's AArch64 AES-GCM
-- statement:
--   The hypotheses on a link, the two constant-time judgments (bundle `AesGcmDebianCt_Calls` states the mission's statements at a call, with these preconditions), and the precondition and public data of each function of `opensslDebianAesGcmCtLib` (bundle `AesGcmDebianCt_PlacedObj`). Constant time is `Leakage.ct_subroutine_ok` (bundle `Arm64_Leakage`). From the companion mission's bundle `AesGcmDebian_Spec` it takes only definitions that do not name a library: `leBytes n v` (the `n` little-endian bytes of `v`), `uAt n bs off` (the little-endian integer in the `n` bytes of `bs` from `off`), `bytesIn ro a bs` (the bytes `bs` at `a`, read-only if `ro` and owned otherwise), `ioPre io inp out x o` (input `x` and output `o` in place when `io = none`, else in separate buffers with the input read-only or owned by `ro` in `io = some ro`), `CapOk cap` (bits 2 `ARMV8_AES`, 5 `ARMV8_PMULL` and 12 `ARMV8_UNROLL8_EOR3` of the capability word set; `arm_arch.h`, lines 70, 73 and 80, sheet 24), and `MemcpyOk`, `MemsetOk` (the hooks for `memcpy` and `memset` meet DeepMind's contracts `VerifiedLibraries.Musl.cryptoMemcpySpec` and `cryptoMemcpyROSpec`, and `cryptoMemsetSpec`).
--
--   **Hooks and their arities.** `arity` gives the number of arguments a call of each external function reveals, its C arity: 3 for `memcpy(dst, src, n)` and for `memset(dst, c, n)`, 0 for every other name (`AES_set_encrypt_key`, `CRYPTO_malloc` and `CRYPTO_clear_free`, which the AES-GCM path never calls).
--
--   **The link.** `gotSites sym` lists the offsets of the code's GOT accesses to `sym`, and `gotDirect pl off` says the linker relaxed the access at `off` into a direct computation of the address. `GotLocalRelaxed pl`: every GOT access to a function of the block is relaxed, as a static link does; the semantics has no GOT slot for a block symbol. `ArmcapUniform pl`: the accesses to `OPENSSL_armcap_P` are all relaxed or none is. `armcapRes pl ca cap` is the capability word with value `cap`, read-only, where the code reads it: its 4 bytes at the address the placement gives `OPENSSL_armcap_P` when the accesses are relaxed, otherwise a GOT slot there holding the address `ca` and the 4 bytes at `ca`. The address `ca` is a parameter rather than hidden by an existential so that the public data can include it: the code loads from `ca`. `EnvOk pl externs` is `Placeable`, `GotLocalRelaxed`, `ArmcapUniform`, `MemcpyOk`, `MemsetOk` and `Link.PlacedLib.LinkOk` (two external functions at one address have the same hook, no external function lies in the code or a data object, and the data objects are disjoint from each other and from the code). Together with a capability word meeting `CapOk`, these hypotheses can all be met at once ([`AesGcmDebianCt.exists_placement_hooks`](https://prove2.me/theorems/58c0bfd1-7b8b-5946-b8fc-5afd11c5a0e8)).
--
--   **Judgments.** `preSpec pre` is the `Spec` with precondition `pre` and a trivial postcondition.
--   - `ctInternalOk f pre Pub`: `f` is a symbol of the code block, and for every `pl` and `externs` with `EnvOk pl externs`, the placed program is `ct_subroutine_ok` at `f`'s address with the arities `arity`, the precondition `pre pl` with the library's data objects in their initial state (`PlacedLib.dataInit`) added, and the public-data relation `Pub`.
--   - `ctPublicOk f pre Pub`: `f` is also one of the exports.
--
--   So two runs from entry states at `f` that follow the calling convention, have the code loaded and agree on every register, whose memories each satisfy the precondition for their own ghost value separately from an arbitrary frame of their own, with ghost values related by `Pub`, reveal the same observations up to their return and stop together. The observations are the address of every instruction executed, the address of every memory access, the operands of every division and the arguments of every hooked call. Registers are equal, so pointers and lengths passed in registers are public.
--
--   **Shared conditions.** `roundsOf ks` is the little-endian 32-bit word at offset 240 of the 244 bytes of an `AES_KEY` (`{ u32 rd_key[60]; int rounds; }`). `KsOk ks`: 244 bytes with round count 10, 12 or 14; the round keys are unconstrained. `NoSignedWrap a n`: the `n` bytes at `a` do not cross $2^{63}$ with `a` read as a signed 64-bit integer, $a_{\mathrm{signed}} + n \le 2^{63}$ (the condition the companion mission adopted for its bulk contracts).
--
--   **`GCM128_CONTEXT`** is 448 bytes: `Yi` (offset 0), `EKi` (16), `EK0` (32), `len` (48 for the AAD bytes, 56 for the message bytes), `Xi` (64), `H` (80), `Htable` (96, 256 bytes), `funcs` (352 `ginit`, 360 `ghash`, 368 `gmult`), `mres` (376), `ares` (380), `block` (384), `key` (392), `Xn` (400, 48 bytes). `CtxOk pl kp cb`: 448 bytes with `funcs.ghash` the address of `gcm_ghash_v8`, `funcs.gmult` that of `gcm_gmult_v8`, `block` that of `aes_v8_encrypt`, `key` equal to `kp`, `mres` below 48 and `ares` below 16. `ctxPubBytes cb` are the bytes 48–63 and 360–399 (`len`, then `funcs.ghash` through `key`). `gcmCtx pl ctx (kp, cb, roK, ks)` is the context bytes `cb` owned at `ctx` with `CtxOk pl kp cb` and the `AES_KEY` bytes `ks` with `KsOk ks` at `kp`, owned or read-only by `roK`; `ctxPub` relates two such ghosts when `kp`, the public context bytes, `roK` and the round count agree.
--
--   **`PROV_AES_GCM_CTX`** is 960 bytes; the preconditions use three parts of it. The parameters (0–87) hold `taglen` at 24 (`taglenOf pm`) and, in bit 0 of byte 84, `enc` (`encBit pm`); `libctx` and `hw` are at 232–247; the engine (248–959) holds `gcm` (a `GCM128_CONTEXT`) at 248, `ctr` at 696 and the `AES_KEY` at 704. `EngOk pl ctx eb`: the 712 engine bytes `eb` have `CtxOk` for their first 448 bytes with the `AES_KEY` at `ctx + 704`, `ctr` the address of `aes_v8_ctr32_encrypt_blocks` or `aes_v8_ctr32_encrypt_blocks_unroll12_eor3`, and `KsOk` for the `AES_KEY` bytes. `engPubBytes eb`: the public context bytes, `ctr` and the round count. `provEng pl ctx eb` is the engine bytes owned at `ctx + 248` with `EngOk`. `tableAddr pl` is the address of the table `armv8_aes_gcm`. The two fields' own comments (`ciphercommon_gcm.h`, sheet 23): `enc`, line 69, “`/* Set to 1 if we are encrypting or 0 otherwise */`”; `hw`, line 79, “`/* hardware specific methods */`”.
--
--   **Secret and public.** `gcm128.c`, lines 61–64 (sheet 2), says why the hash state must not leak: “Given that ciphertext is always available to attacker, it's possible for him to attempt to deduce secret parameter H and if successful, tamper with messages [which is nothing but trivial in CTR mode].” The judgments here keep $H$ secret and treat the ciphertext as secret too, which asks more than that sentence.
--
--   **Preconditions and public data.** Each precondition asks for the memory a run needs, with `stackFrame s0 n` the `n` bytes below the stack pointer (for a function that reaches `memcpy` or `memset` the frame includes the 4096 bytes their contracts let them use), and for the values of the fields that select the code the function runs. No functional invariant is assumed. In the ghost values, `ro`, `roK`, `roH`, `roA`, `roB` say whether a buffer is read-only, and `io` is the buffer mode of `ioPre`.
--   - `memcmpPre`, `CRYPTO_memcmp(a, b, len)`, ghost $(roA, roB, x, y)$: `len` bytes $x$ at `a` and $y$ at `b`. No stack. `memcmpPub`: $roA$, $roB$.
--   - `setKeyPre`, `aes_v8_set_encrypt_key(userKey, bits, key)`, ghost $(ro, uk, ks)$: a 16-byte frame and, when the arguments are valid (`SetKeyArgsOk`: both pointers nonzero, `bits` one of 128, 192, 256), the `bits/8` key bytes $uk$ at `userKey` and 244 owned bytes at `key`. `setKeyPub`: $ro$.
--   - `encryptPre`, `aes_v8_encrypt(in, out, key)`, ghost $(io, roK, ks, p, o)$: a 16-byte block $p$ and 16 output bytes $o$ (mode $io$), and $ks$ with `KsOk` at `key`. No stack. `encryptPub`: $io$, $roK$, the round count.
--   - `ctr32Pre frame`, `aes_v8_ctr32_encrypt_blocks[_unroll12_eor3](in, out, blocks, key, ivec)`, ghost $(io, roK, roV, ks, x, o, ivb)$: at least one block, $16 \cdot$`blocks` bytes $x$ at `in` and as many at `out` (mode $io$), at most $2^{36}$ bytes, $ks$ with `KsOk` at `key`, the 16-byte counter block at `ivec`, a frame of `frame` bytes. `ctr32Pub`: $io$, $roK$, $roV$, the round count.
--   - `initV8Pre`, `gcm_init_v8(Htable, H)`, ghost $(ro, ht, h)$: 192 owned bytes at `Htable`, 16 bytes at `H`. `gmultPre`, `gcm_gmult_v8(Xi, Htable)`, ghost $(ro, xi, ht)$: 16 owned bytes at `Xi`, 192 bytes at `Htable`. Neither uses the stack. `roPub`: $ro$.
--   - `ghashPre`, `gcm_ghash_v8(Xi, Htable, inp, len)`, ghost $(roH, roI, xi, ht, m)$: 16 owned bytes at `Xi`, 192 at `Htable`, `len` $= |m|$ bytes at `inp`, a nonzero multiple of 16. `ghashPub`: $roH$, $roI$.
--   - `kernelPre`, `unroll8_eor3_aes_gcm_{enc,dec}_{128,192,256}_kernel(in, bitlen, out, Xi, ivec, key)`, ghost $(io, roK, roH, ks, x, o, xi, ht, ivb)$: `bulkMem`, that is the input $x$ (whole blocks, at most $2^{36}$ bytes, `NoSignedWrap`) and output $o$ (mode $io$), 16 owned bytes at `Xi`, 192 bytes at `Xi + 32`, the owned counter block at `ivec` and 244 `AES_KEY` bytes at `key`; `bitlen` $= 8|x|$; an 80-byte frame. (The kernels' length convention, `aes_platform.h` lines 127–128, sheet 14: “`/* The [unroll8_eor3_]aes_gcm_(enc|dec)_(128|192|256)_kernel() functions take input length in BITS and return number of BYTES processed */`”.) `kernelPub`: $io$, $roK$, $roH$.
--   - `armv8GcmPre`, `armv8_aes_gcm_{en,de}crypt(in, out, len, key, ivec, Xi)`, ghost $(g, ca, cap)$: `bulkMem` with $|x| = 16\lfloor \text{len}/16 \rfloor$ and `KsOk` for the key bytes, `armcapRes pl ca cap` with `CapOk cap`, a 112-byte frame. `armv8GcmPub`: $io$, $roK$, $roH$, the round count, $ca$, $cap$.
--   - `gcmInitPre`, `CRYPTO_gcm128_init(ctx, key, block)`, ghost $(roK, cb, ks, ca, cap)$: 448 owned bytes at `ctx`, $ks$ with `KsOk` at `key`, `block` the address of `aes_v8_encrypt`, `armcapRes pl ca cap` with `CapOk cap`, a 4144-byte frame. `gcmInitPub`: $roK$, the round count, $ca$, $cap$.
--   - `gcmBytesPre frame`, `CRYPTO_gcm128_setiv(ctx, iv, len)` and `_aad(ctx, aad, len)`, ghost $(c, ro, a)$: `gcmCtx`, the `len` bytes $a$ at `x1`, a frame of `frame` bytes (80 and 64). `gcmFinishPre`, `CRYPTO_gcm128_finish(ctx, tag, len)`, ghost $(c, ro, t)$: `gcmCtx`, a 4176-byte frame and, when `tag` is nonzero and `len` $\le 16$, the `len` bytes $t$ at `tag`. `gcmBytesPub`: `ctxPub` and $ro$.
--   - `gcmCryptPre ctr frame`, `CRYPTO_gcm128_{en,de}crypt(ctx, in, out, len)` and, when `ctr`, `_{en,de}crypt_ctr32(ctx, in, out, len, stream)` with `stream` one of the two counter-mode routines, ghost $(c, io, x, o)$: `gcmCtx`, the `len` bytes $x$ at `in` and $o$ at `out` (mode $io$), a frame of `frame` bytes (176, 144, 304, 304). `gcmCryptPub`: `ctxPub` and $io$.
--   - `gcmTagPre`, `CRYPTO_gcm128_tag(ctx, tag, len)`, ghost $(c, t)$: `gcmCtx`, $\min(\text{len}, 16)$ owned bytes at `tag`, a 4224-byte frame. `gcmTagPub`: `ctxPub`.
--   - `provInitkeyPre`, `armv8_aes_gcm_initkey(ctx, key, keylen)`, ghost $(pm, eb, ro, key, ca, cap)$: 88 owned parameter bytes and 712 owned engine bytes (any contents), `keylen` (16, 24 or 32) key bytes at a nonzero `key`, `ctx + 704` nonzero, `armcapRes pl ca cap` with `CapOk cap`, a 4176-byte frame. `provInitkeyPub`: $ro$, $ca$, $cap$.
--   - `provBytesPre frame`, `ossl_gcm_setiv(ctx, iv, ivlen)` and `ossl_gcm_aad_update(ctx, aad, aad_len)`, ghost $(eb, ro, a)$: `provEng`, the $|a|$ bytes at `x1`, a frame (96 and 80). `provBytesPub`: `engPubBytes` and $ro$.
--   - `provUpdatePre`, `generic_aes_gcm_cipher_update(ctx, in, len, out)`, ghost $(pm, eb, io, x, o, ca, cap)$: 88 owned parameter bytes, `provEng`, the `len` bytes $x$ at `in` (at most $2^{36}$, GCM's per-message limit; `NoSignedWrap`) and $o$ at `out` (mode $io$), `armcapRes pl ca cap` with `CapOk cap`, a 368-byte frame. `provUpdatePub`: `encBit`, `engPubBytes`, $io$, $ca$, $cap$.
--   - `provFinalPre`, `ossl_gcm_cipher_final(ctx, tag)`, ghost $(pm, eb, ro, t)$: 88 owned parameter bytes, `provEng`, a 4256-byte frame and, when `enc` is set, 16 owned bytes at `tag`, otherwise, when `tag` is nonzero and `taglen` $\le 16$, the `taglen` bytes at `tag`. `provFinalPub`: `encBit`, `taglenOf`, `engPubBytes`, $ro$.
--   - `provOneShotPre`, `ossl_gcm_one_shot(ctx, aad, aad_len, in, in_len, out, tag, tag_len)`, ghost $(pm, lc, eb, ro, a, io, x, o, t, ca, cap)$: 88 owned parameter bytes, the 16 owned bytes `libctx` ($lc$) and `hw` with `hw` $=$ `tableAddr pl`, `provEng`, the AAD $a$ at `aad`, the `in_len` bytes $x$ at `in` (at most $2^{36}$; `NoSignedWrap`) and $o$ at `out` (mode $io$), 16 owned bytes at `tag`, `armcapRes pl ca cap` with `CapOk cap`, a 4320-byte frame. `provOneShotPub`: `encBit`, `engPubBytes`, $ro$, $io$, $ca$, $cap$.
--
--   Everything else is secret: keys and key schedules (apart from the round count), IVs, AAD, plaintext and ciphertext, tags, the bytes compared, the verdict, and every other byte of the contexts (`Yi`, `EKi`, `EK0`, `Xi`, `H`, `Htable`, `Xn`, `funcs.ginit`, the parameters other than `enc` and `taglen`, `libctx`), as well as the contents of the stack frames.
--
--   **Why these fields are in the preconditions.** The functions branch on, or jump through, exactly the fields fixed or made public above: `gcm128.c` calls `funcs.gmult` and `funcs.ghash` through its macros `GCM_MUL` and `GHASH` (sheet 22, lines 329–331), which `gcm_get_funcs` sets to `gcm_gmult_v8` and `gcm_ghash_v8` on a CPU with `PMULL` (sheet 3, lines 491–495), calls `block` with the `key` pointer (sheet 5, lines 778–779), compares `len` with its limits and indexes `Xi` with `ares` (sheet 5, lines 721–741 and 783–785); the provider tests `enc` and `ctr` and calls the kernels only when `AES_GCM_ASM(ctx)` (sheet 13, lines 64–83; sheet 14, line 126); `armv8_aes_gcm_encrypt` switches on the round count (sheet 11, line 21); `ossl_gcm_cipher_final` passes `taglen` to `CRYPTO_gcm128_finish` (sheet 9, line 44). A field left secret would let the two runs take different code. In particular `funcs.gmult` may not be the table-driven `gcm_gmult_4bit`, which the comment on sheet 2 doubts: “TABLE_BITS>1 are lookup-table-driven implementations referred to as "Shoup's" in GCM specification.” (lines 56–57) and “In "Shoup's" case it's not as trivial, but there is no reason to believe that it's resistant to cache-timing attack.” (lines 64–66); `gcm_gmult_4bit` is the 4-bit table-driven implementation, and the key and `ctx + 704` given to `initkey` must be nonzero: otherwise `aes_v8_set_encrypt_key` refuses and writes nothing, and the key schedule's round count is whatever the context held. The bounds `mres < 48` and `ares < 16` keep the indexed accesses inside the context; every value the API stores satisfies them. The kernels compare input pointers as signed numbers, hence `NoSignedWrap` for the input of the kernels, of `armv8_aes_gcm_*`, of the update and of the one-shot; Linux places user memory far below $2^{63}$.
--
--   **Where the source says it.** The claim is the mission's own; OpenSSL does not make it. OpenSSL's Security Policy, section Threat Model (sheet 1): “Certain threats are currently considered outside of the scope of the OpenSSL threat model. Accordingly, we do not consider OpenSSL secure against the following classes of attacks:”, the first class being “same physical system side channel”. The leakage model is that of constant-time programming (bundle `Arm64_Leakage`). The layouts are those of `include/openssl/modes.h` and `gcm128.c` as compiled by Debian, read off the disassembly and identical to the companion mission's (bundle `AesGcmDebian_Spec`); the frame sizes are those that mission's contracts use, which were executed on the semantics with only that much stack mapped.
-- source:
--   OpenSSL Security Policy, Threat Model (https://openssl-library.org/policies/general/security-policy/, fetched 2026-11-28), the class "same physical system side channel", with the contexts of OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9) include/openssl/modes.h lines 114-137, crypto/modes/gcm128.c (GCM128_CONTEXT, gcm_get_funcs, CRYPTO_gcm128_*), include/crypto/aes_platform.h lines 116-158, providers/implementations/ciphers/cipher_aes_gcm_hw.c, cipher_aes_gcm_hw_armv8.inc and ciphercommon_gcm_hw.c

import Definitions.hex_95.hex_a9.Def_AesGcmDebianCt_PlacedObj
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_14.hex_ce.Def_Arm64_Leakage

/-!
# Constant-time judgments for Debian OpenSSL's AArch64 AES-GCM

The library is `opensslDebianAesGcmCtLib` (bundle `AesGcmDebianCt_PlacedObj`): eight objects of
Debian's OpenSSL 3.5.9-1~deb13u1 `libcrypto.a` (arm64), linked into one text block: the seven of the
AES-GCM provider path (the assembly of `aesv8-armx`, `ghashv8-armx`, `aes-gcm-armv8_64` and
`aes-gcm-armv8-unroll8_64`, and the C of `gcm128.c`, `cipher_aes_gcm_hw.c` and
`ciphercommon_gcm_hw.c`), followed by `arm64cpuid`, which holds `CRYPTO_memcmp`.

Constant-time is `Leakage.ct_subroutine_ok` (bundle `Arm64_Leakage`): two runs from entry states
that differ only in memory, both meeting the precondition, with related public data, reveal the
same instruction addresses, memory addresses and hook arguments, and return at the same step.

Every judgment quantifies over the placements of the library (`Placeable`) that are laid out as a
real link lays them out (`Link.PlacedLib.LinkOk`), that relax every GOT access to a function of the
library itself (`GotLocalRelaxed`) and treat every GOT access to `OPENSSL_armcap_P` alike
(`ArmcapUniform`), and over the hooks that call, for `memcpy` and `memset`, functions meeting the
shared contracts of bundle `Musl_ExternHooks` (`AesGcmDebian.MemcpyOk`, `AesGcmDebian.MemsetOk`).

Each precondition states what a run needs to stay in owned memory: the bytes the function reads
and writes, their lengths, its stack frame, and the values of the fields that select the code it
runs (function pointers, the key schedule's round count, counters in range). Public data, besides
the registers: those fields, which inputs are read-only, the capability word and the address of
its GOT slot. Secret: keys, key schedules, IVs, AAD, data, tags and every other byte of the
contexts.
-/

namespace AesGcmDebianCt

open Arm64 Arm64.Obj Leakage
open AesGcmDebian (leBytes uAt bytesIn ioPre CapOk MemcpyOk MemsetOk)

/-! ## The library, its hooks and their arities -/

/-- The library. -/
abbrev lib : PlacedLib := opensslDebianAesGcmCtLib

/-- The number of arguments a call to each external function reveals: its C arity
(`memcpy(dst, src, n)`, `memset(dst, c, n)`); `0` for the externs the AES-GCM path never calls. -/
def arity (name : String) : Nat :=
  if name = "memcpy" then 3
  else if name = "memset" then 3
  else 0

/-! ## The link -/

/-- Byte offsets in the text block of the `ADRP` instructions that start a GOT access to `sym` (an
`adrGotPage` relocation; the `LDR` follows at the next word). -/
def gotSites (sym : String) : List Nat :=
  (opensslDebianAesGcmCtText.relocs.filter fun r => r.kind == .adrGotPage && r.sym == sym).map (·.off)

/-- Under `pl`, the GOT access at `off` is relaxed by the linker, to `NOP` + `ADR`
(`pl.relax off`) or to `ADRP` + `ADD` (`pl.relax (off + 4)`), so that it computes the symbol's
address instead of loading it from a GOT slot. -/
def gotDirect (pl : Placement) (off : Nat) : Bool :=
  pl.relax off || pl.relax (off + 4)

/-- `pl` relaxes every GOT access to a function defined in the text block (as a static link does
for a symbol that cannot be preempted). The semantics resolves a block symbol to its address and
has no GOT slot for it, so an unrelaxed access would load the code's own bytes. -/
def GotLocalRelaxed (pl : Placement) : Prop :=
  ∀ r ∈ opensslDebianAesGcmCtText.relocs, r.kind = .adrGotPage →
    r.sym ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst → gotDirect pl r.off = true

/-- The GOT accesses to `OPENSSL_armcap_P`. -/
def armcapSites : List Nat := gotSites "OPENSSL_armcap_P"

/-- `pl` treats every GOT access to `OPENSSL_armcap_P` alike: all relaxed, or none. -/
def ArmcapUniform (pl : Placement) : Prop :=
  ∀ off ∈ armcapSites, gotDirect pl off = gotDirect pl (armcapSites.headD 0)

/-- OpenSSL's capability word `OPENSSL_armcap_P` with value `cap`, readable where the code reads it
under `pl`: the 4 little-endian bytes of `cap` at `pl.ρ "OPENSSL_armcap_P"` when the GOT accesses
are relaxed; otherwise a GOT slot there holding the address `ca` and the 4 bytes of `cap` at `ca`.
Read-only. (`ca` is a parameter so that the judgments can make it public: the code loads from
`ca`.) -/
def armcapRes (pl : Placement) (ca : BitVec 64) (cap : BitVec 32) : SepProp :=
  if gotDirect pl (armcapSites.headD 0) then pl.ρ "OPENSSL_armcap_P" ↦ᵣ leBytes 4 cap
  else (pl.ρ "OPENSSL_armcap_P" ↦ᵣ bytesLE 8 ca) ∗ (ca ↦ᵣ leBytes 4 cap)

/-- The hypotheses on a placement `pl` and hooks `externs` under which every judgment is stated:
`Placeable`, `GotLocalRelaxed`, `ArmcapUniform`, `MemcpyOk`, `MemsetOk` and
`Link.PlacedLib.LinkOk`. -/
def EnvOk (pl : Placement) (externs : String → Option (State → State)) : Prop :=
  lib.Placeable pl ∧ GotLocalRelaxed pl ∧ ArmcapUniform pl ∧ MemcpyOk externs ∧ MemsetOk externs ∧
    Link.PlacedLib.LinkOk lib pl externs

/-! ## Judgments -/

/-- The precondition `pre` as an `Arm64.Spec` (its postcondition is not used). -/
def preSpec {α : Type} (pre : α → State → SepProp) : Spec α where
  pre := pre
  post := fun _ _ _ => ⌜True⌝

/-- A function of the library that need not be exported is constant-time: `fnName` is a symbol of
the text block, and for every placement `pl` and hooks `externs` with `EnvOk pl externs`, the
placed program at the address of `fnName` satisfies `ct_subroutine_ok` for `pre pl` with the library's
data objects in their initial state (`PlacedLib.dataInit`) added, the public-data relation `Pub`
and `arity`. -/
def ctInternalOk {α : Type} (fnName : String) (pre : Placement → α → State → SepProp)
    (Pub : α → α → Prop) : Prop :=
  fnName ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst ∧
  ∀ pl : Placement, ∀ externs : String → Option (State → State), EnvOk pl externs →
    ct_subroutine_ok (lib.program pl externs) arity (lib.fnAddr pl fnName)
      (preSpec fun x s0 => pre pl x s0 ∗ lib.dataInit pl) Pub

/-- `ctInternalOk` for an exported function: `fnName` is also one of the library's exports. -/
def ctPublicOk {α : Type} (fnName : String) (pre : Placement → α → State → SepProp)
    (Pub : α → α → Prop) : Prop :=
  fnName ∈ lib.exports ∧ ctInternalOk fnName pre Pub

/-! ## Shared conditions -/

/-- The round count of the 244 `AES_KEY` bytes `ks`: the little-endian 32-bit integer at offset
240. -/
def roundsOf (ks : List (BitVec 8)) : Nat := uAt 4 ks 240

/-- `ks` is 244 bytes whose round count is 10, 12 or 14 (an `AES_KEY` of a 128-, 192- or 256-bit
key; the round keys are unconstrained). -/
def KsOk (ks : List (BitVec 8)) : Prop :=
  ks.length = 244 ∧ (roundsOf ks = 10 ∨ roundsOf ks = 12 ∨ roundsOf ks = 14)

/-- The `n` bytes at `a` do not cross `2^63` when `a` is read as a signed integer:
`a.toInt + n ≤ 2^63`. -/
def NoSignedWrap (a : BitVec 64) (n : Nat) : Prop := a.toInt + (n : Int) ≤ 2 ^ 63

/-! ## `GCM128_CONTEXT`

448 bytes: `Yi` (offset 0), `EKi` (16), `EK0` (32), `len` (48: AAD bytes, 56: message bytes), `Xi`
(64), `H` (80), `Htable` (96, 256 bytes), `funcs` (352: `ginit`, 360: `ghash`, 368: `gmult`), `mres`
(376), `ares` (380), `block` (384), `key` (392), `Xn` (400, 48 bytes). -/

/-- The context bytes `cb` select the ARMv8 code, under `pl`, with the `AES_KEY` at `kp`:
`funcs.ghash` holds the address of `gcm_ghash_v8`, `funcs.gmult` that of `gcm_gmult_v8`, `block` that of
`aes_v8_encrypt`, `key` the address `kp`, `mres` is below 48 and `ares` below 16. -/
def CtxOk (pl : Placement) (kp : BitVec 64) (cb : List (BitVec 8)) : Prop :=
  cb.length = 448 ∧
  uAt 8 cb 360 = (lib.fnAddr pl "gcm_ghash_v8").toNat ∧
  uAt 8 cb 368 = (lib.fnAddr pl "gcm_gmult_v8").toNat ∧
  uAt 8 cb 384 = (lib.fnAddr pl "aes_v8_encrypt").toNat ∧
  uAt 8 cb 392 = kp.toNat ∧ uAt 4 cb 376 < 48 ∧ uAt 4 cb 380 < 16

/-- The public bytes of the context bytes `cb`: `len` (48–63) and `funcs.ghash` through `key`
(360–399). -/
def ctxPubBytes (cb : List (BitVec 8)) : List (BitVec 8) :=
  (cb.drop 48).take 16 ++ (cb.drop 360).take 40

/-! ## `PROV_AES_GCM_CTX`

960 bytes. The judgments use three parts: the parameters (0–87: `taglen` at 24, the bit fields at
84 with `enc` in bit 0), `libctx` and `hw` (232–247), and the engine (248–959: `gcm` at 248, `ctr`
at 696, the `AES_KEY` at 704). -/

/-- The `enc` bit of the parameter bytes `pm`. -/
def encBit (pm : List (BitVec 8)) : Bool := (pm.getD 84 0).getLsbD 0

/-- The `taglen` field of the parameter bytes `pm`. -/
def taglenOf (pm : List (BitVec 8)) : Nat := uAt 8 pm 24

/-- The address of the provider table `armv8_aes_gcm` (the first of the two tables in the data object
`.data.rel.ro` of `cipher_aes_gcm_hw.o`). -/
def tableAddr (pl : Placement) : BitVec 64 := pl.ρ "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro"

/-- The 712 engine bytes `eb` of a provider context at `ctx` select the ARMv8 code under `pl`: the
`gcm` bytes meet `CtxOk` with the `AES_KEY` at `ctx + 704`, `ctr` is
`aes_v8_ctr32_encrypt_blocks` or `aes_v8_ctr32_encrypt_blocks_unroll12_eor3`, and the `AES_KEY`
bytes meet `KsOk`. -/
def EngOk (pl : Placement) (ctx : BitVec 64) (eb : List (BitVec 8)) : Prop :=
  eb.length = 712 ∧ CtxOk pl (ctx + 704#64) (eb.take 448) ∧
  (uAt 8 eb 448 = (lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks").toNat ∨
   uAt 8 eb 448 = (lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3").toNat) ∧
  KsOk ((eb.drop 456).take 244)

/-- The public bytes of the engine bytes `eb`: those of its `gcm` bytes (`ctxPubBytes`), `ctr`
(448–455) and the round count of its `AES_KEY` (696–699). -/
def engPubBytes (eb : List (BitVec 8)) : List (BitVec 8) :=
  ctxPubBytes (eb.take 448) ++ (eb.drop 448).take 8 ++ (eb.drop 696).take 4

/-! ## `CRYPTO_memcmp` (`arm64cpuid`) -/

/-- `CRYPTO_memcmp(a, b, len)` (`x0`–`x2`), ghost `(roA, roB, x, y)`: the `len` bytes `x` at `a` and
`y` at `b` (each owned or read-only, by `roA`, `roB`). No stack. -/
def memcmpPre (_ : Placement) : Bool × Bool × List (BitVec 8) × List (BitVec 8) → State → SepProp
  | (roA, roB, x, y), s0 =>
    ⌜x.length = (s0.readReg64 .x2).toNat ∧ y.length = x.length⌝ ∗
      bytesIn roA (s0.readReg64 .x0) x ∗ bytesIn roB (s0.readReg64 .x1) y

/-- Public for `CRYPTO_memcmp`: `roA` and `roB`. Both byte strings are secret. -/
def memcmpPub : Bool × Bool × List (BitVec 8) × List (BitVec 8) →
    Bool × Bool × List (BitVec 8) × List (BitVec 8) → Prop
  | (roA, roB, _, _), (roA', roB', _, _) => roA = roA' ∧ roB = roB'

/-! ## AES (`aesv8-armx`) -/

/-- The arguments of `aes_v8_set_encrypt_key(userKey, bits, key)` are valid: both pointers nonzero
and `bits` (`w1`) one of 128, 192, 256. -/
abbrev SetKeyArgsOk (s0 : State) : Prop :=
  s0.readReg64 .x0 ≠ 0 ∧ s0.readReg64 .x2 ≠ 0 ∧
    (s0.readReg32 .x1 = 128#32 ∨ s0.readReg32 .x1 = 192#32 ∨ s0.readReg32 .x1 = 256#32)

/-- `aes_v8_set_encrypt_key(userKey, bits, key)` (`x0`, `w1`, `x2`), ghost `(ro, uk, ks)`: a
16-byte stack frame and, when the arguments are valid (`SetKeyArgsOk`), the `bits / 8` key bytes
`uk` at `userKey` (owned or read-only, by `ro`) and 244 bytes `ks` owned at `key`. -/
def setKeyPre (_ : Placement) : Bool × List (BitVec 8) × List (BitVec 8) → State → SepProp
  | (ro, uk, ks), s0 =>
    (if SetKeyArgsOk s0 then
      ⌜8 * uk.length = (s0.readReg32 .x1).toNat ∧ ks.length = 244⌝ ∗
        bytesIn ro (s0.readReg64 .x0) uk ∗ (s0.readReg64 .x2 ↦ₛ ks)
    else emp) ∗ stackFrame s0 16

/-- Public for `aes_v8_set_encrypt_key`: `ro`. The key and the old schedule bytes are secret. -/
def setKeyPub : Bool × List (BitVec 8) × List (BitVec 8) → Bool × List (BitVec 8) × List (BitVec 8) →
    Prop
  | (ro, _, _), (ro', _, _) => ro = ro'

/-- `aes_v8_encrypt(in, out, key)` (`x0`–`x2`), ghost `(io, roK, ks, p, o)`: the 16-byte block `p`
at `in` and 16 bytes `o` at `out` (mode `io`, `AesGcmDebian.ioPre`) and the `AES_KEY` bytes `ks` with
`KsOk ks` at `key` (by `roK`). No stack. -/
def encryptPre (_ : Placement) :
    Option Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) → State → SepProp
  | (io, roK, ks, p, o), s0 =>
    ⌜KsOk ks ∧ p.length = 16 ∧ o.length = 16⌝ ∗
      ioPre io (s0.readReg64 .x0) (s0.readReg64 .x1) p o ∗ bytesIn roK (s0.readReg64 .x2) ks

/-- Public for `aes_v8_encrypt`: `io`, `roK` and the round count. Block, output bytes and round keys
are secret. -/
def encryptPub :
    Option Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) →
    Option Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) → Prop
  | (io, roK, ks, _, _), (io', roK', ks', _, _) => io = io' ∧ roK = roK' ∧ roundsOf ks = roundsOf ks'

/-- The ghost state of a counter-mode call: `(io, roK, roV, ks, x, o, ivb)`. -/
abbrev Ctr32Ghost : Type :=
  Option Bool × Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8)

/-- `aes_v8_ctr32_encrypt_blocks[_unroll12_eor3](in, out, blocks, key, ivec)` (`x0`–`x4`) with a
stack frame of `frame` bytes, ghost `(io, roK, roV, ks, x, o, ivb)`: at least one block, the
`16 · blocks` bytes `x` at `in` and as many bytes `o` at `out` (mode `io`), at most `2^36` bytes, the
`AES_KEY` bytes `ks` with `KsOk ks` at `key` and the 16-byte counter block `ivb` at `ivec` (each owned
or read-only, by `roK`, `roV`). -/
def ctr32Pre (frame : Nat) (_ : Placement) : Ctr32Ghost → State → SepProp
  | (io, roK, roV, ks, x, o, ivb), s0 =>
    ⌜KsOk ks ∧ 1 ≤ (s0.readReg64 .x2).toNat ∧ x.length = 16 * (s0.readReg64 .x2).toNat ∧
        x.length ≤ 2 ^ 36 ∧ o.length = x.length ∧ ivb.length = 16⌝ ∗
      ioPre io (s0.readReg64 .x0) (s0.readReg64 .x1) x o ∗ bytesIn roK (s0.readReg64 .x3) ks ∗
      bytesIn roV (s0.readReg64 .x4) ivb ∗ stackFrame s0 frame

/-- Public for the counter-mode routines: `io`, `roK`, `roV` and the round count. -/
def ctr32Pub : Ctr32Ghost → Ctr32Ghost → Prop
  | (io, roK, roV, ks, _, _, _), (io', roK', roV', ks', _, _, _) =>
    io = io' ∧ roK = roK' ∧ roV = roV' ∧ roundsOf ks = roundsOf ks'

/-! ## GHASH (`ghashv8-armx`) -/

/-- `gcm_init_v8(Htable, H)` (`x0`, `x1`), ghost `(ro, ht, h)`: 192 bytes `ht` owned at `Htable` and
the 16 bytes `h` at `H` (owned or read-only, by `ro`). No stack. -/
def initV8Pre (_ : Placement) : Bool × List (BitVec 8) × List (BitVec 8) → State → SepProp
  | (ro, ht, h), s0 =>
    ⌜ht.length = 192 ∧ h.length = 16⌝ ∗ (s0.readReg64 .x0 ↦ₛ ht) ∗ bytesIn ro (s0.readReg64 .x1) h

/-- `gcm_gmult_v8(Xi, Htable)` (`x0`, `x1`), ghost `(ro, xi, ht)`: the 16 bytes `xi` owned at `Xi`
and 192 bytes `ht` at `Htable` (owned or read-only, by `ro`). No stack. -/
def gmultPre (_ : Placement) : Bool × List (BitVec 8) × List (BitVec 8) → State → SepProp
  | (ro, xi, ht), s0 =>
    ⌜xi.length = 16 ∧ ht.length = 192⌝ ∗ (s0.readReg64 .x0 ↦ₛ xi) ∗ bytesIn ro (s0.readReg64 .x1) ht

/-- Public for `gcm_init_v8` and `gcm_gmult_v8`: `ro`. -/
def roPub : Bool × List (BitVec 8) × List (BitVec 8) → Bool × List (BitVec 8) × List (BitVec 8) → Prop
  | (ro, _, _), (ro', _, _) => ro = ro'

/-- `gcm_ghash_v8(Xi, Htable, inp, len)` (`x0`–`x3`), ghost `(roH, roI, xi, ht, m)`: the 16 bytes
`xi` owned at `Xi`, 192 bytes `ht` at `Htable` and the `len` bytes `m` at `inp` (each owned or
read-only, by `roH`, `roI`), `len` a nonzero multiple of 16. No stack. -/
def ghashPre (_ : Placement) :
    Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) → State → SepProp
  | (roH, roI, xi, ht, m), s0 =>
    ⌜xi.length = 16 ∧ ht.length = 192 ∧ (s0.readReg64 .x3).toNat = m.length ∧ 16 ≤ m.length ∧
        m.length % 16 = 0⌝ ∗
      (s0.readReg64 .x0 ↦ₛ xi) ∗ bytesIn roH (s0.readReg64 .x1) ht ∗ bytesIn roI (s0.readReg64 .x2) m

/-- Public for `gcm_ghash_v8`: `roH` and `roI`. -/
def ghashPub : Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) →
    Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) → Prop
  | (roH, roI, _, _, _), (roH', roI', _, _, _) => roH = roH' ∧ roI = roI'

/-! ## The fused kernels (`aes-gcm-armv8-unroll8_64`) and their C dispatch -/

/-- The ghost state of a bulk GCM call: `(io, roK, roH, ks, x, o, xi, ht, ivb)`. -/
abbrev BulkGhost : Type :=
  Option Bool × Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
    List (BitVec 8) × List (BitVec 8)

/-- The memory of a bulk GCM call with input `inp`, output `out`, `Xi`, `ivec` and `key` pointers,
ghost `(io, roK, roH, ks, x, o, xi, ht, ivb)`: the input `x` and output `o` (mode `io`), the 16
bytes `xi` owned at `Xi`, 192 bytes `ht` at `Xi + 32` (owned or read-only, by `roH`; in
`GCM128_CONTEXT` the hash key `H` lies between them and is not part of this memory), the 16-byte
counter block `ivb` owned at `ivec`, and the 244 `AES_KEY` bytes `ks` at `key` (by `roK`). The
lengths: `x` whole blocks, at most `2^36` bytes, not crossing `2^63` read as signed (`NoSignedWrap`); `o` as long
as `x`. -/
def bulkMem (inp out xiP ivP keyP : BitVec 64) : BulkGhost → SepProp
  | (io, roK, roH, ks, x, o, xi, ht, ivb) =>
    ⌜ks.length = 244 ∧ x.length % 16 = 0 ∧ x.length ≤ 2 ^ 36 ∧ NoSignedWrap inp x.length ∧
        o.length = x.length ∧ xi.length = 16 ∧ ht.length = 192 ∧ ivb.length = 16⌝ ∗
      ioPre io inp out x o ∗ (xiP ↦ₛ xi) ∗ bytesIn roH (xiP + 32#64) ht ∗ (ivP ↦ₛ ivb) ∗
      bytesIn roK keyP ks

/-- The input of a bulk call (component `x` of the ghost state). -/
def BulkGhost.input : BulkGhost → List (BitVec 8)
  | (_, _, _, _, x, _, _, _, _) => x

/-- `unroll8_eor3_aes_gcm_{enc,dec}_{128,192,256}_kernel(in, bitlen, out, Xi, ivec, key)`
(`x0`–`x5`), ghost `g`: `bulkMem` with `bitlen = 8 |x|`, and an 80-byte stack frame. -/
def kernelPre (_ : Placement) : BulkGhost → State → SepProp
  | g, s0 =>
    ⌜(s0.readReg64 .x1).toNat = 8 * g.input.length⌝ ∗
      bulkMem (s0.readReg64 .x0) (s0.readReg64 .x2) (s0.readReg64 .x3) (s0.readReg64 .x4)
        (s0.readReg64 .x5) g ∗ stackFrame s0 80

/-- Public for the kernels: `io`, `roK` and `roH`. -/
def kernelPub : BulkGhost → BulkGhost → Prop
  | (io, roK, roH, _, _, _, _, _, _), (io', roK', roH', _, _, _, _, _, _) =>
    io = io' ∧ roK = roK' ∧ roH = roH'

/-- `armv8_aes_gcm_{en,de}crypt(in, out, len, key, ivec, Xi)` (`x0`–`x5`, C), ghost `(g, ca, cap)`:
`bulkMem` with `|x| = 16 ⌊len / 16⌋` and `KsOk` for the key bytes, the capability word `cap`
readable (`armcapRes pl ca cap`) with `CapOk cap`, and a 112-byte stack frame. -/
def armv8GcmPre (pl : Placement) : BulkGhost × BitVec 64 × BitVec 32 → State → SepProp
  | (g@(_, _, _, ks, x, _, _, _, _), ca, cap), s0 =>
    ⌜x.length = 16 * ((s0.readReg64 .x2).toNat / 16) ∧ KsOk ks ∧ CapOk cap⌝ ∗
      bulkMem (s0.readReg64 .x0) (s0.readReg64 .x1) (s0.readReg64 .x5) (s0.readReg64 .x4)
        (s0.readReg64 .x3) g ∗ armcapRes pl ca cap ∗ stackFrame s0 112

/-- Public for `armv8_aes_gcm_{en,de}crypt`: `io`, `roK`, `roH`, the round count, the capability
word and its GOT target `ca`. -/
def armv8GcmPub : BulkGhost × BitVec 64 × BitVec 32 → BulkGhost × BitVec 64 × BitVec 32 → Prop
  | ((io, roK, roH, ks, _, _, _, _, _), ca, cap), ((io', roK', roH', ks', _, _, _, _, _), ca', cap') =>
    io = io' ∧ roK = roK' ∧ roH = roH' ∧ roundsOf ks = roundsOf ks' ∧ ca = ca' ∧ cap = cap'

/-! ## `gcm128.c`: the streaming API -/

/-- `CRYPTO_gcm128_init(ctx, key, block)` (`x0`–`x2`) under `pl`, ghost `(roK, cb, ks, ca, cap)`:
448 bytes `cb` owned at `ctx`, the `AES_KEY` bytes `ks` with `KsOk ks` at `key` (by `roK`),
`block = aes_v8_encrypt`, the capability word `cap` readable with `CapOk cap`, and a 4144-byte stack
frame. -/
def gcmInitPre (pl : Placement) :
    Bool × List (BitVec 8) × List (BitVec 8) × BitVec 64 × BitVec 32 → State → SepProp
  | (roK, cb, ks, ca, cap), s0 =>
    ⌜cb.length = 448 ∧ KsOk ks ∧ CapOk cap ∧ s0.readReg64 .x2 = lib.fnAddr pl "aes_v8_encrypt"⌝ ∗
      (s0.readReg64 .x0 ↦ₛ cb) ∗ bytesIn roK (s0.readReg64 .x1) ks ∗ armcapRes pl ca cap ∗
      stackFrame s0 4144

/-- Public for `CRYPTO_gcm128_init`: `roK`, the round count, `ca` and `cap`. -/
def gcmInitPub : Bool × List (BitVec 8) × List (BitVec 8) × BitVec 64 × BitVec 32 →
    Bool × List (BitVec 8) × List (BitVec 8) × BitVec 64 × BitVec 32 → Prop
  | (roK, _, ks, ca, cap), (roK', _, ks', ca', cap') =>
    roK = roK' ∧ roundsOf ks = roundsOf ks' ∧ ca = ca' ∧ cap = cap'

/-- The context part of the ghost state of a `gcm128` call after `init`: `(kp, cb, roK, ks)`. -/
abbrev CtxGhost : Type := BitVec 64 × List (BitVec 8) × Bool × List (BitVec 8)

/-- The context of a `gcm128` call under `pl`, ghost `(kp, cb, roK, ks)`: the bytes `cb` with
`CtxOk pl kp cb` owned at `ctx`, and the `AES_KEY` bytes `ks` with `KsOk ks` at `kp` (owned or
read-only, by `roK`). -/
def gcmCtx (pl : Placement) (ctx : BitVec 64) : CtxGhost → SepProp
  | (kp, cb, roK, ks) => ⌜CtxOk pl kp cb ∧ KsOk ks⌝ ∗ (ctx ↦ₛ cb) ∗ bytesIn roK kp ks

/-- Public for a `gcm128` context: `kp`, the public context bytes (`ctxPubBytes`), `roK` and the round
count. -/
def ctxPub : CtxGhost → CtxGhost → Prop
  | (kp, cb, roK, ks), (kp', cb', roK', ks') =>
    kp = kp' ∧ ctxPubBytes cb = ctxPubBytes cb' ∧ roK = roK' ∧ roundsOf ks = roundsOf ks'

/-- `CRYPTO_gcm128_setiv(ctx, iv, len)` and `CRYPTO_gcm128_aad(ctx, aad, len)` (`x0`–`x2`) under
`pl`, with a stack frame of `frame` bytes, ghost `(c, ro, a)`: the context (`gcmCtx pl ctx c`) and
the `len` bytes `a` at `x1` (owned or read-only, by `ro`). -/
def gcmBytesPre (frame : Nat) (pl : Placement) : CtxGhost × Bool × List (BitVec 8) → State → SepProp
  | (c, ro, a), s0 =>
    ⌜(s0.readReg64 .x2).toNat = a.length⌝ ∗ gcmCtx pl (s0.readReg64 .x0) c ∗
      bytesIn ro (s0.readReg64 .x1) a ∗ stackFrame s0 frame

/-- Public for `CRYPTO_gcm128_setiv`, `_aad` and `_finish`: the context's public data and `ro`. -/
def gcmBytesPub : CtxGhost × Bool × List (BitVec 8) → CtxGhost × Bool × List (BitVec 8) → Prop
  | (c, ro, _), (c', ro', _) => ctxPub c c' ∧ ro = ro'

/-- The ghost state of a `gcm128` encryption or decryption call: `(c, io, x, o)`. -/
abbrev CryptGhost : Type := CtxGhost × Option Bool × List (BitVec 8) × List (BitVec 8)

/-- `CRYPTO_gcm128_{en,de}crypt(ctx, in, out, len)` (`x0`–`x3`) and, when `ctr`,
`CRYPTO_gcm128_{en,de}crypt_ctr32(ctx, in, out, len, stream)` (`stream` in `x4` one of
`aes_v8_ctr32_encrypt_blocks` and `aes_v8_ctr32_encrypt_blocks_unroll12_eor3`), under `pl`, with a
stack frame of `frame` bytes, ghost `(c, io, x, o)`: the context (`gcmCtx pl ctx c`) and the `len`
bytes `x` at `in` and `o` at `out` (mode `io`). -/
def gcmCryptPre (ctr : Bool) (frame : Nat) (pl : Placement) : CryptGhost → State → SepProp
  | (c, io, x, o), s0 =>
    ⌜(s0.readReg64 .x3).toNat = x.length ∧ o.length = x.length ∧
        (ctr = true →
          s0.readReg64 .x4 = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks" ∨
          s0.readReg64 .x4 = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3")⌝ ∗
      gcmCtx pl (s0.readReg64 .x0) c ∗ ioPre io (s0.readReg64 .x1) (s0.readReg64 .x2) x o ∗
      stackFrame s0 frame

/-- Public for the `gcm128` encryption and decryption calls: the context's public data and `io`. -/
def gcmCryptPub : CryptGhost → CryptGhost → Prop
  | (c, io, _, _), (c', io', _, _) => ctxPub c c' ∧ io = io'

/-- `CRYPTO_gcm128_finish(ctx, tag, len)` (`x0`–`x2`) under `pl`, ghost `(c, ro, t)`: the context
(`gcmCtx pl ctx c`), a 4176-byte stack frame and, when `tag` is nonzero and `len ≤ 16`, the `len`
bytes `t` at `tag` (owned or read-only, by `ro`). -/
def gcmFinishPre (pl : Placement) : CtxGhost × Bool × List (BitVec 8) → State → SepProp
  | (c, ro, t), s0 =>
    gcmCtx pl (s0.readReg64 .x0) c ∗
      (if s0.readReg64 .x1 ≠ 0 ∧ (s0.readReg64 .x2).toNat ≤ 16 then
        ⌜t.length = (s0.readReg64 .x2).toNat⌝ ∗ bytesIn ro (s0.readReg64 .x1) t
      else emp) ∗ stackFrame s0 4176

/-- `CRYPTO_gcm128_tag(ctx, tag, len)` (`x0`–`x2`) under `pl`, ghost `(c, t)`: the context
(`gcmCtx pl ctx c`), the `min len 16` bytes `t` owned at `tag`, and a 4224-byte stack frame. -/
def gcmTagPre (pl : Placement) : CtxGhost × List (BitVec 8) → State → SepProp
  | (c, t), s0 =>
    ⌜t.length = min (s0.readReg64 .x2).toNat 16⌝ ∗ gcmCtx pl (s0.readReg64 .x0) c ∗
      (s0.readReg64 .x1 ↦ₛ t) ∗ stackFrame s0 4224

/-- Public for `CRYPTO_gcm128_tag`: the context's public data. -/
def gcmTagPub : CtxGhost × List (BitVec 8) → CtxGhost × List (BitVec 8) → Prop
  | (c, _), (c', _) => ctxPub c c'

/-! ## The provider (`cipher_aes_gcm_hw.c`, `ciphercommon_gcm_hw.c`) -/

/-- The engine of a provider context at `ctx` under `pl`: the 712 bytes `eb` with `EngOk pl ctx eb`
owned at `ctx + 248`. -/
def provEng (pl : Placement) (ctx : BitVec 64) (eb : List (BitVec 8)) : SepProp :=
  ⌜EngOk pl ctx eb⌝ ∗ ((ctx + 248#64) ↦ₛ eb)

/-- `armv8_aes_gcm_initkey(ctx, key, keylen)` (`x0`–`x2`) under `pl`, ghost `(pm, eb, ro, key, ca,
cap)`: the 88 parameter bytes `pm` and 712 engine bytes `eb` of the context owned, the `keylen`
bytes `key` at a nonzero `key` (by `ro`), `keylen` 16, 24 or 32, `ctx + 704` nonzero, the
capability word `cap` readable with `CapOk cap`, and a 4176-byte stack frame. -/
def provInitkeyPre (pl : Placement) :
    List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) × BitVec 64 × BitVec 32 → State →
      SepProp
  | (pm, eb, ro, key, ca, cap), s0 =>
    ⌜pm.length = 88 ∧ eb.length = 712 ∧ AesGcmDebian.Fips197.KeyLenOk key.length ∧
        (s0.readReg64 .x2).toNat = key.length ∧ s0.readReg64 .x1 ≠ 0 ∧
        s0.readReg64 .x0 + 704#64 ≠ 0 ∧ CapOk cap⌝ ∗
      (s0.readReg64 .x0 ↦ₛ pm) ∗ ((s0.readReg64 .x0 + 248#64) ↦ₛ eb) ∗
      bytesIn ro (s0.readReg64 .x1) key ∗ armcapRes pl ca cap ∗ stackFrame s0 4176

/-- Public for `armv8_aes_gcm_initkey`: `ro`, `ca` and `cap`. The key and every context byte are
secret. -/
def provInitkeyPub :
    List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) × BitVec 64 × BitVec 32 →
    List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) × BitVec 64 × BitVec 32 → Prop
  | (_, _, ro, _, ca, cap), (_, _, ro', _, ca', cap') => ro = ro' ∧ ca = ca' ∧ cap = cap'

/-- `ossl_gcm_setiv(ctx, iv, ivlen)` and `ossl_gcm_aad_update(ctx, aad, aad_len)` (`x0`–`x2`) under
`pl`, with a stack frame of `frame` bytes, ghost `(eb, ro, a)`: the engine (`provEng`) and the `x2`
bytes `a` at `x1` (by `ro`). -/
def provBytesPre (frame : Nat) (pl : Placement) :
    List (BitVec 8) × Bool × List (BitVec 8) → State → SepProp
  | (eb, ro, a), s0 =>
    ⌜(s0.readReg64 .x2).toNat = a.length⌝ ∗ provEng pl (s0.readReg64 .x0) eb ∗
      bytesIn ro (s0.readReg64 .x1) a ∗ stackFrame s0 frame

/-- Public for `ossl_gcm_setiv` and `ossl_gcm_aad_update`: the public engine bytes and `ro`. -/
def provBytesPub : List (BitVec 8) × Bool × List (BitVec 8) → List (BitVec 8) × Bool × List (BitVec 8) →
    Prop
  | (eb, ro, _), (eb', ro', _) => engPubBytes eb = engPubBytes eb' ∧ ro = ro'

/-- The ghost state of `generic_aes_gcm_cipher_update`: `(pm, eb, io, x, o, ca, cap)`. -/
abbrev UpdateGhost : Type :=
  List (BitVec 8) × List (BitVec 8) × Option Bool × List (BitVec 8) × List (BitVec 8) × BitVec 64 ×
    BitVec 32

/-- `generic_aes_gcm_cipher_update(ctx, in, len, out)` (`x0`–`x3`) under `pl`, ghost
`(pm, eb, io, x, o, ca, cap)`: the 88 parameter bytes `pm` owned, the engine (`provEng`), the `len`
bytes `x` at `in` (at most `2^36`, GCM's message limit; `NoSignedWrap`) and `o` at `out` (mode `io`), the capability word `cap`
readable with `CapOk cap`, and a 368-byte stack frame. -/
def provUpdatePre (pl : Placement) : UpdateGhost → State → SepProp
  | (pm, eb, io, x, o, ca, cap), s0 =>
    ⌜pm.length = 88 ∧ (s0.readReg64 .x2).toNat = x.length ∧ o.length = x.length ∧ x.length ≤ 2 ^ 36 ∧
        NoSignedWrap (s0.readReg64 .x1) x.length ∧ CapOk cap⌝ ∗
      (s0.readReg64 .x0 ↦ₛ pm) ∗ provEng pl (s0.readReg64 .x0) eb ∗
      ioPre io (s0.readReg64 .x1) (s0.readReg64 .x3) x o ∗ armcapRes pl ca cap ∗ stackFrame s0 368

/-- Public for `generic_aes_gcm_cipher_update`: the `enc` bit, the public engine bytes, `io`, `ca`
and `cap`. -/
def provUpdatePub : UpdateGhost → UpdateGhost → Prop
  | (pm, eb, io, _, _, ca, cap), (pm', eb', io', _, _, ca', cap') =>
    encBit pm = encBit pm' ∧ engPubBytes eb = engPubBytes eb' ∧ io = io' ∧ ca = ca' ∧ cap = cap'

/-- `ossl_gcm_cipher_final(ctx, tag)` (`x0`, `x1`) under `pl`, ghost `(pm, eb, ro, t)`: the 88
parameter bytes `pm` owned, the engine (`provEng`), a 4256-byte stack frame and: when the `enc` bit
of `pm` is set, 16 bytes `t` owned at `tag`; otherwise, when `tag` is nonzero and `taglen ≤ 16`, the
`taglen` bytes `t` at `tag` (owned or read-only, by `ro`). -/
def provFinalPre (pl : Placement) :
    List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) → State → SepProp
  | (pm, eb, ro, t), s0 =>
    ⌜pm.length = 88⌝ ∗ (s0.readReg64 .x0 ↦ₛ pm) ∗ provEng pl (s0.readReg64 .x0) eb ∗
      (if encBit pm then ⌜t.length = 16⌝ ∗ (s0.readReg64 .x1 ↦ₛ t)
       else if s0.readReg64 .x1 ≠ 0 ∧ taglenOf pm ≤ 16 then
         ⌜t.length = taglenOf pm⌝ ∗ bytesIn ro (s0.readReg64 .x1) t
       else emp) ∗ stackFrame s0 4256

/-- Public for `ossl_gcm_cipher_final`: the `enc` bit, `taglen`, the public engine bytes and `ro`.
The tag and the verdict are secret. -/
def provFinalPub : List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) →
    List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) → Prop
  | (pm, eb, ro, _), (pm', eb', ro', _) =>
    encBit pm = encBit pm' ∧ taglenOf pm = taglenOf pm' ∧ engPubBytes eb = engPubBytes eb' ∧ ro = ro'

/-- The ghost state of `ossl_gcm_one_shot`: `(pm, lc, eb, ro, a, io, x, o, t, ca, cap)`. -/
abbrev OneShotGhost : Type :=
  List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) × Option Bool ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × BitVec 64 × BitVec 32

/-- `ossl_gcm_one_shot(ctx, aad, aad_len, in, in_len, out, tag, tag_len)` (`x0`–`x7`) under `pl`,
ghost `(pm, lc, eb, ro, a, io, x, o, t, ca, cap)`: the 88 parameter bytes `pm` owned, the 16 bytes
`lc ++ hw` owned at `ctx + 232` with `hw` the address of the table `armv8_aes_gcm`, the engine
(`provEng`), the `aad_len` bytes `a` at `aad` (by `ro`), the `in_len` bytes `x` at `in` (at most `2^36`;
`NoSignedWrap`) and `o` at `out` (mode `io`), 16 bytes `t` owned at `tag`, the capability word `cap`
readable with `CapOk cap`, and a 4320-byte stack frame. -/
def provOneShotPre (pl : Placement) : OneShotGhost → State → SepProp
  | (pm, lc, eb, ro, a, io, x, o, t, ca, cap), s0 =>
    ⌜pm.length = 88 ∧ lc.length = 8 ∧ (s0.readReg64 .x2).toNat = a.length ∧
        (s0.readReg64 .x4).toNat = x.length ∧ o.length = x.length ∧ x.length ≤ 2 ^ 36 ∧
        NoSignedWrap (s0.readReg64 .x3) x.length ∧ t.length = 16 ∧ CapOk cap⌝ ∗
      (s0.readReg64 .x0 ↦ₛ pm) ∗ ((s0.readReg64 .x0 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗
      provEng pl (s0.readReg64 .x0) eb ∗ bytesIn ro (s0.readReg64 .x1) a ∗
      ioPre io (s0.readReg64 .x3) (s0.readReg64 .x5) x o ∗ (s0.readReg64 .x6 ↦ₛ t) ∗
      armcapRes pl ca cap ∗ stackFrame s0 4320

/-- Public for `ossl_gcm_one_shot`: the `enc` bit, the public engine bytes, `ro`, `io`, `ca` and
`cap`. The AAD, data, tag, verdict and the other context bytes are secret. -/
def provOneShotPub : OneShotGhost → OneShotGhost → Prop
  | (pm, _, eb, ro, _, io, _, _, _, ca, cap), (pm', _, eb', ro', _, io', _, _, _, ca', cap') =>
    encBit pm = encBit pm' ∧ engPubBytes eb = engPubBytes eb' ∧ ro = ro' ∧ io = io' ∧ ca = ca' ∧
      cap = cap'

end AesGcmDebianCt


