-- Prove2me | Definitions.hex_c4.hex_7c.Def_AeadNoLeaksBoringssl_Leaves
-- name    : AeadNoLeaksBoringssl_Leaves
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T17:32:53.999128+00:00
-- url     : https://prove2.me/theorems/c47c2fa0-eaa3-5889-b4d8-f426e29f8238
-- title:
--   e_chacha20poly1305.cc — memory-only contracts of the ChaCha20-Poly1305 and XChaCha20-Poly1305 functions below the public API
-- statement:
--   Contracts, under the allocation judgment of bundle `AeadNoLeaksBoringssl_Spec`, of the functions between the public `EVP_AEAD_CTX_seal`/`_open` families and the hook-free kernels:
--
--   - `glueSealvSpec`: the static `chacha20_poly1305_sealv(key, iovecs, out_tag, out_tag_len, nonce, aadvecs, tag_len)`.
--   - `glueOpenvSpec`: the static `chacha20_poly1305_openv_detached(key, iovecs, nonce, in_tag, aadvecs, tag_len)`.
--   - `xSealvLeafSpec`, `xOpenvLeafSpec`: the XChaCha20-Poly1305 methods `aead_xchacha20_poly1305_sealv` and `_openv_detached`.
--   - `chacha20LentSpec`: `CRYPTO_chacha_20` with the 12-byte nonce inside the data buffers or inside two regions the caller lends.
--
--   The glue and method contracts state which bytes may be written, which are given back unchanged and which library blocks the call may create (`libAfter … .grow`), with the out-of-memory exit only when there is no room for the error state; they state nothing about ciphertext, tag or return value. The ghost values record the argument shapes: the iovecs and AAD chunks (`VecG`, from the ChaCha20-Poly1305 bundles), whether the second input overlaps the nonce (`in2Inside`), and for opening the flags `tb` (the tag owned directly after the output), `eb` (further bytes given back unchanged) and `tagIn`: the tag may lie inside the caller-owned run holding the output, as `EVP_AEAD_CTX_open_gather` allows for `in_tag`.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc: the memory-only contracts of the ChaCha20-Poly1305 glue functions and XChaCha20-Poly1305 methods, and of CRYPTO_chacha_20 with the nonce in lent memory; ours

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

/-!
# Leaf contracts under the allocation judgment

Contracts, in the judgment of `AeadNoLeaksBoringssl_Spec` (`EnvOk`, `internalOk`), of the functions below the
public `EVP_AEAD_CTX_seal` and `_open` families: the two ChaCha20-Poly1305 glue functions and the two
XChaCha20-Poly1305 methods. Like the public contracts they state the memory a call may write, the library
blocks it may create (`libAfter`) and nothing about ciphertext, tag or return value.
-/

namespace AeadNoLeaksBoringssl

open Arm64 Arm64.Obj Libc.AllocLog
open ChachaPolyBoringsslV2 (leN zeros bytesIn wordsAt lib Kind withData frame addr CtxOk IoBuf ArgAt argPre
  argPost ReadInside AadChunk iovecsPre aadPre aadPost arraysPre inputs VecG CtxG outRegions)

/-- The iovecs of `g` after a seal, each output holding some bytes of its length; with `in2Inside` the second
input is not given back (`iovecsPostAt`). -/
def iovecsAnyAt (g : VecG) : SepProp :=
  match g.vs with
  | [v0, v1] => if g.in2Inside then ioAny v0 ∗ memRegion v1.out v1.o.length else iovecsAny g.vs
  | _ => iovecsAny g.vs

/-- Contract of the static `chacha20_poly1305_sealv(key, iovecs, out_tag, out_tag_len, nonce, aadvecs,
tag_len)` with a frame of `fr` bytes, ghost `(key, roK, tl, g, o)`: entered with the 32-byte key, the iovecs,
the AAD chunks, `out_tag` owning `tagBuf`, `out_tag_len`, the nonce, the tag length `1 ≤ tl ≤ 16` and the
library state, it returns with every output and `out_tag` written, the 8 bytes at `out_tag_len` written,
everything else given back unchanged and the library's blocks grown; or, when there is no room for creating
what the error state lacks, the process ends for lack of memory. For one AAD chunk, the nonce and the AAD may
lie inside the first iovec's output, extended over `out_tag` when `out_tag` follows it (`VecG.sealRegions`). -/
def glueSealvSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (List (BitVec 8) × Bool × Nat × VecG × TlBlocks) :=
  Spec.allowOomWhen
  { pre := fun (key, roK, tl, g, o) s0 =>
      let rs := g.sealRegions (s0.readReg64 .x3, g.tagBuf.length)
      ⌜key.length = 32 ∧ 1 ≤ tl ∧ tl ≤ 16 ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.SealInsideShape ∧ g.Sized ∧
        (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.tagBuf.length ∧
        g.lenCell.length = 8 ∧ (s0.readReg64 .x7).toNat = g.nonce.length⌝ ∗
      bytesIn roK (s0.readReg64 .x0) key ∗
      (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      g.iovecsPreAt s0 ∗ aadPre s0 rs g.as ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun (key, roK, tl, g, o) s0 sf =>
      bytesIn roK (s0.readReg64 .x0) key ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x6) g.nonce ∗ frame s0 fr ∗
      iovecsAnyAt g ∗ memRegion (s0.readReg64 .x3) g.tagBuf.length ∗ memRegion (s0.readReg64 .x5) 8 ∗
      libAfter Rep env .grow o [] [] s0 sf }
  (fun (_, _, _, _, o) s0 _ => NoRoom env s0 o.missing)

/-- Contract of the static `chacha20_poly1305_openv_detached(key, iovecs, nonce, in_tag, aadvecs, tag_len)`
with a frame of `fr` bytes, ghost `((key, roK, tl, g, o), (tb, eb, tagIn))`: entered with the key, the
iovecs, the nonce, the tag, the AAD chunks, `1 ≤ tl ≤ 16` and the library state, it returns with every output
written, everything else given back unchanged and the library's blocks grown; or, when there is no room for
creating what the error state lacks, the process ends for lack of memory. With one iovec `v`, the nonce, the
AAD and (when `tagIn`) the tag may lie inside one run of caller-owned memory, `v`'s output, then the tag when
`tb` (owned, directly after the output), then the bytes `eb` the caller gets back unchanged. -/
def glueOpenvSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec ((List (BitVec 8) × Bool × Nat × VecG × TlBlocks) × Bool × List (BitVec 8) × Bool) :=
  Spec.allowOomWhen
  { pre := fun ((key, roK, tl, g, o), tb, eb, tagIn) s0 =>
      let t := if tb then g.tagBuf.length else 0
      let rs := match g.vs with
        | [v] => [(v.out, v.o.length + t + eb.length)]
        | _ => outRegions g.vs
      let ea := match g.vs with
        | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
        | _ => 0#64
      ⌜key.length = 32 ∧ 1 ≤ tl ∧ tl ≤ 16 ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.InsideShape ∧ g.Sized ∧
        (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.nonce.length ∧
        (s0.readReg64 .x6).toNat = g.tagBuf.length ∧
        (tb = true → tagIn = false ∧ g.roT = false ∧
          ∃ v, g.vs = [v] ∧ s0.readReg64 .x5 = v.out + BitVec.ofNat 64 v.o.length) ∧
        (tagIn = true → ∃ v, g.vs = [v])⌝ ∗
      bytesIn roK (s0.readReg64 .x0) key ∗
      (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗
      argPre (if tagIn then .inside else .own g.roT) s0 rs (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
      libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun ((key, roK, tl, g, o), tb, eb, tagIn) s0 sf =>
      let t := if tb then g.tagBuf.length else 0
      let ea := match g.vs with
        | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
        | _ => 0#64
      bytesIn roK (s0.readReg64 .x0) key ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗
      argPost (if tagIn then .inside else .own g.roT) (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
      frame s0 fr ∗ iovecsAny g.vs ∗ libAfter Rep env .grow o [] [] s0 sf }
  (fun ((_, _, _, _, o), _) s0 _ => NoRoom env s0 o.missing)

/-- Contract of the method `aead_xchacha20_poly1305_sealv(ctx, iovecs, out_tag, out_tag_len, nonce, aadvecs)`
with a frame of `fr` bytes, ghost `(c, key, tl, roC, g, o)`: as `glueSealvSpec` for the context `c`
(initialised for XChaCha20-Poly1305 with `key` and `tl`), the 24-byte nonce first checked. -/
def xSealvLeafSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (List (BitVec 8) × List (BitVec 8) × Nat × Bool × VecG × TlBlocks) :=
  Spec.allowOomWhen
  { pre := fun (c, key, tl, roC, g, o) s0 =>
      let rs := g.sealRegions (s0.readReg64 .x3, g.tagBuf.length)
      ⌜CtxOk env.pl .xchacha key tl c ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.SealInsideShape ∧ g.Sized ∧
        (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.tagBuf.length ∧
        g.lenCell.length = 8 ∧ (s0.readReg64 .x7).toNat = g.nonce.length⌝ ∗
      bytesIn roC (s0.readReg64 .x0) c ∗
      (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      g.iovecsPreAt s0 ∗ aadPre s0 rs g.as ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun (c, _, _, roC, g, o) s0 sf =>
      bytesIn roC (s0.readReg64 .x0) c ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x6) g.nonce ∗ frame s0 fr ∗
      iovecsAnyAt g ∗ memRegion (s0.readReg64 .x3) g.tagBuf.length ∗ memRegion (s0.readReg64 .x5) 8 ∗
      libAfter Rep env .grow o [] [] s0 sf }
  (fun (_, _, _, _, _, o) s0 _ => NoRoom env s0 o.missing)

/-- Contract of the method `aead_xchacha20_poly1305_openv_detached(ctx, iovecs, nonce, in_tag, aadvecs)`
with a frame of `fr` bytes, ghost `((c, key, tl, roC, g, o), (tb, eb, tagIn))`: as `glueOpenvSpec` for the
context `c`. -/
def xOpenvLeafSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec ((List (BitVec 8) × List (BitVec 8) × Nat × Bool × VecG × TlBlocks) × Bool × List (BitVec 8) × Bool) :=
  Spec.allowOomWhen
  { pre := fun ((c, key, tl, roC, g, o), tb, eb, tagIn) s0 =>
      let t := if tb then g.tagBuf.length else 0
      let rs := match g.vs with
        | [v] => [(v.out, v.o.length + t + eb.length)]
        | _ => outRegions g.vs
      let ea := match g.vs with
        | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
        | _ => 0#64
      ⌜CtxOk env.pl .xchacha key tl c ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.InsideShape ∧ g.Sized ∧
        (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.nonce.length ∧
        (s0.readReg64 .x6).toNat = g.tagBuf.length ∧
        (tb = true → tagIn = false ∧ g.roT = false ∧
          ∃ v, g.vs = [v] ∧ s0.readReg64 .x5 = v.out + BitVec.ofNat 64 v.o.length) ∧
        (tagIn = true → ∃ v, g.vs = [v])⌝ ∗
      bytesIn roC (s0.readReg64 .x0) c ∗
      (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗
      argPre (if tagIn then .inside else .own g.roT) s0 rs (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
      libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun ((c, _, _, roC, g, o), tb, eb, tagIn) s0 sf =>
      let t := if tb then g.tagBuf.length else 0
      let ea := match g.vs with
        | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
        | _ => 0#64
      bytesIn roC (s0.readReg64 .x0) c ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗
      argPost (if tagIn then .inside else .own g.roT) (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
      frame s0 fr ∗ iovecsAny g.vs ∗ libAfter Rep env .grow o [] [] s0 sf }
  (fun ((_, _, _, _, _, o), _) s0 _ => NoRoom env s0 o.missing)

/-- Contract of `CRYPTO_chacha_20(out, in, in_len, key, nonce, counter)` (`x0`-`x4`, `w5`) with a frame of `fr`
bytes and two regions its caller lends, ghost `(io, roK, key, ctr, nonce, a1, b1, a2, b2)`: as
`ChachaPolyBoringsslV2.chacha20Spec` with the key on its own, except that the 12-byte nonce lies inside the data
buffers or inside the lent regions `b1` at `a1` and `b2` at `a2` (owned, given back unchanged). -/
def chacha20LentSpec (fr : Nat) :
    Spec (IoBuf × Bool × List (BitVec 8) × BitVec 32 × List (BitVec 8) × BitVec 64 × List (BitVec 8) ×
      BitVec 64 × List (BitVec 8)) where
  pre G s0 :=
    let io := G.1
    let nonce := G.2.2.2.2.1
    let a1 := G.2.2.2.2.2.1
    let b1 := G.2.2.2.2.2.2.1
    let a2 := G.2.2.2.2.2.2.2.1
    let b2 := G.2.2.2.2.2.2.2.2
    ⌜io.NoAlias ∧ G.2.2.1.length = 32 ∧ nonce.length = 12 ∧ io.o.length = io.x.length ∧
        (s0.readReg64 .x2).toNat = io.x.length ∧ s0.readReg32 .x5 = G.2.2.2.1 ∧
        io.inp = s0.readReg64 .x1 ∧ io.out = s0.readReg64 .x0 ∧
        ReadInside s0 (s0.readReg64 .x4) nonce
          [(io.inp, io.x.length), (io.out, io.o.length), (a1, b1.length), (a2, b2.length)]⌝ ∗
      io.pre ∗ bytesIn G.2.1 (s0.readReg64 .x3) G.2.2.1 ∗ (a1 ↦ₛ b1) ∗ (a2 ↦ₛ b2) ∗ frame s0 fr
  post G s0 _ :=
    let io := G.1
    ioAny io ∗ bytesIn G.2.1 (s0.readReg64 .x3) G.2.2.1 ∗
      (G.2.2.2.2.2.1 ↦ₛ G.2.2.2.2.2.2.1) ∗ (G.2.2.2.2.2.2.2.1 ↦ₛ G.2.2.2.2.2.2.2.2) ∗ frame s0 fr

end AeadNoLeaksBoringssl


