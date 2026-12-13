-- Prove2me | Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
-- name    : ChachaPolyCt_Glue
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:26:32.136788+00:00
-- url     : https://prove2.me/theorems/f917437e-7933-58e1-aa97-7d4e47eb030e
-- title:
--   ChaCha20-Poly1305's sealv and openv_detached methods as constant-time calls (GlueSealOk, GlueOpenOk)
-- statement:
--   The four `EVP_AEAD` methods of `crypto/cipher/e_chacha20poly1305.cc` that every seal and open of the public API reaches: `aead_chacha20_poly1305_sealv`, `aead_xchacha20_poly1305_sealv`, `aead_chacha20_poly1305_openv_detached`, `aead_xchacha20_poly1305_openv_detached` (`glueSealAddr`, `glueOpenAddr`, by `Aead`).
--   - **Arguments.** The C++ `Span` arguments as the methods receive them (`glueSealShape`, `glueOpenShape`), the last on the stack; the open methods ignore `x7`, which may hold secrets. The common precondition and postcondition are bundle `ChachaPolyCt_Ctx`'s `ApiPre` and `ApiPost` (buffers, aliasing, secrets, allocator credits, stack, the representations kept), with `glueStackNeed` = 24 KiB.
--   - **`GluePre`.** The object at `q` is in a live block; its tag length byte (offset 568) is the public `tagLen ≤ 16`; the argument arrays hold the iovecs and AD chunks; each list of lengths sums to at most `SIZE_MAX`.
--   - **`GlueSealOk prog HInv EInv`.** The seal methods return 1 exactly when `glueSealOk` (the tag buffer holds `tagLen`, the nonce has the AEAD's length, the input is below the per-call limit), and then store `tagLen` in `*out_tag_len`.
--   - **`GlueOpenOk prog HInv EInv`.** When the verdict `glueOpenOk` of the bytes in memory (the script language's `detachedOk` on the context read by `ctxOfBytes`: AEAD, the key at offset 8, the tag length) is the public `ok`, the open methods return `ok`.
--
--   Both leave the context object unchanged (`ObjKept`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc

import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx

/-!
# The AEAD methods: ChaCha20-Poly1305's `sealv` and `openv_detached` (milestones M13, M14)

`EVP_AEAD_CTX_sealv`, `_openv_detached` and the calls built on them (`seal`, `open`,
`seal_scatter`, `open_gather`, `openv`) reach the cipher through the `EVP_AEAD` method table:
`aead_chacha20_poly1305_sealv`, `aead_xchacha20_poly1305_sealv`,
`aead_chacha20_poly1305_openv_detached` and `aead_xchacha20_poly1305_openv_detached`
(`crypto/cipher/e_chacha20poly1305.cc`). They read the key (32 bytes at offset 8 of the
`EVP_AEAD_CTX`) and the tag length (the byte at offset 568); the XChaCha20 ones derive the
HChaCha20 subkey and the 12-byte nonce; all then call the static `chacha20_poly1305_sealv` or
`chacha20_poly1305_openv_detached`, which check the nonce length, the tag length and the total
length, and either run the assembly kernel (at most two iovecs and one AD chunk for seal, one and
one for open; the second seal iovec is encrypted first with `CRYPTO_chacha_20`) or the C fallback
(`CRYPTO_chacha_20` and Poly1305 chunk by chunk). Open compares the tags with `CRYPTO_memcmp`.
Failures push an error onto the error queue (`ERR_put_error`).

`GlueOk prog HInv EInv` states the four methods' constant-time contracts (`CtCallOut`) over the
allocator and error-queue representations, with the precondition and postcondition of the public
API calls (`ApiPre`, `ApiPost`: the caller's buffers, aliasing, secrets, credits and stack; an
AAPCS64 return and the representations kept). Milestones M13 and M14 state it for every
representation meeting `HeapOk` and `ErrOk`:
`∀ k, KernelOk k → ∀ HInv EInv, HeapOk _ HInv → ErrOk _ HInv EInv → GlueSealOk _ HInv EInv`
(and `GlueOpenOk`), `_ = kernelProgram k`.

Functional content: the open methods return the verdict `detachedOk` of the script language on
the bytes in memory, which the precondition fixes as the public `ok` (as M16's `open_` does); the
seal methods' status and, on success, the tag length they store. The context object is not
changed. The internal statics and `calc_tag_post` are not milestones (provers may state them as
auxiliary results).

Executed before stating (`checks/calls/check_calls.py`): 1,000+ method calls on the 600 battery
scripts (verdicts = `driver/ref.py`, status, stored tag length, context unchanged, no write to an
input that is not also an output).
-/

namespace ChachaPolyCt

open Arm64

/-! ## Addresses (`nm` of `driver/script.elf`) -/

/-- `aead_chacha20_poly1305_sealv`, `aead_xchacha20_poly1305_sealv`. -/
def glueSealAddr : Aead → BitVec 64
  | .chacha => 0x1003b04#64
  | .xchacha => 0x1004878#64

/-- `aead_chacha20_poly1305_openv_detached`, `aead_xchacha20_poly1305_openv_detached`. -/
def glueOpenAddr : Aead → BitVec 64
  | .chacha => 0x1003b34#64
  | .xchacha => 0x1004950#64

/-- Offset of the key in an `EVP_AEAD_CTX` (the start of its `state`). -/
def ctxKeyOff : BitVec 64 := 8#64
/-- Offset of the tag length byte in an `EVP_AEAD_CTX`. -/
def ctxTagLenOff : BitVec 64 := 568#64

/-- The context the method reads from the object at `q` in `m`: the AEAD `ae` (which method was
called), the key, the tag length. -/
def ctxOfBytes (ae : Aead) (m : Memory) (q : BitVec 64) : Ctx :=
  ⟨ae, readBytes m (q + ctxKeyOff) 32, (m.read8 (q + ctxTagLenOff)).toNat, false⟩

/-! ## Shapes -/

/-- Stack bytes below `sp` a method may use, its calls included (ours; measured at most 1,776). It
is below `ctxStackNeed` because the public functions call the methods from inside their own frames,
and above the error queue's need (`ERR_put_error` is called from inside the methods). -/
def glueStackNeed : Nat := 24576

/-- `sealv(ctx, {iovec, num_iovec}, {out_tag, max_out_tag_len}, out_tag_len, {nonce, nonce_len} |
{aadvec, num_aadvec})`: C++ `Span`s by value, the last on the stack. -/
def glueSealShape (p : ApiArgs) : Shape :=
  { args := [p.q, p.iovAt, len64 p.iov.length, p.tag.1, len64 p.tag.2, p.cell, p.nonce.1,
      len64 p.nonce.2, p.advAt, len64 p.adv.length],
    ins := [p.nonce] ++ p.adv ++ p.iov.map Iovec.inBuf, outs := p.iov.map Iovec.outBuf ++ [p.tag],
    cells := [p.cell], arrays := vecArrays p, allocs := [], need := glueStackNeed,
    inplace := iovInplace p }

/-- `openv_detached(ctx, {iovec, num_iovec}, {nonce, nonce_len}, {in_tag, in_tag_len} |
{aadvec, num_aadvec})`: the AD `Span` does not fit in `x7` and goes on the stack whole; the
method ignores `x7`, which may hold anything, secrets included (`EVP_AEAD_CTX_openv` leaves bytes
of the tag there). -/
def glueOpenShape (p : ApiArgs) : Shape :=
  { args := [p.q, p.iovAt, len64 p.iov.length, p.nonce.1, len64 p.nonce.2, p.tag.1,
      len64 p.tag.2, 0#64, p.advAt, len64 p.adv.length],
    ins := [p.nonce] ++ p.adv ++ p.iov.map Iovec.inBuf ++ [p.tag], outs := p.iov.map Iovec.outBuf,
    cells := [], arrays := vecArrays p, allocs := [], free := [7], need := glueStackNeed,
    inplace := iovInplace p }

/-- What both methods ask beyond `ApiPre`: the object at `q` is in a live block; its tag length
byte is the public `tagLen`, at most 16; the argument arrays hold the iovecs and AD chunks; the
lengths of each list add up to at most `SIZE_MAX` (what the public API checks first). -/
def GluePre (p : ApiArgs) (s : State) : Prop :=
  ObjOk p ∧ (s.mem.read8 (p.q + ctxTagLenOff)).toNat = p.tagLen ∧ p.tagLen ≤ 16 ∧
  IovecsAt s.mem p.iovAt p.iov ∧ IvecsAt s.mem p.advAt p.adv ∧
  sizesValid (p.iov.map fun v => v.2.2) = true ∧ sizesValid (p.adv.map Prod.snd) = true

/-- The data the open method authenticates, read from `m`: the nonce, the AD chunks
concatenated, the inputs concatenated, the tag. -/
def glueOpenOk (p : ApiArgs) (m : Memory) : Bool :=
  detachedOk (ctxOfBytes p.ae m p.q) (bufBytes m p.nonce) (p.adv.map (bufBytes m)).flatten
    ((p.iov.map fun v => bufBytes m v.inBuf).flatten) (bufBytes m p.tag)

/-- The seal method succeeds: the tag buffer holds the tag, the nonce has the AEAD's length, and
the input is below BoringSSL's per-call limit. -/
def glueSealOk (p : ApiArgs) : Bool :=
  decide (p.tagLen ≤ p.tag.2) && decide (p.nonce.2 = nonceLen p.ae) &&
    decide ((p.iov.map fun v => v.2.2).sum < callLimit)

/-! ## The milestones -/

/-- M13: the seal methods of both AEADs. Returns 1 exactly when `glueSealOk`, and then stores the
tag length in `*out_tag_len`; the context object is unchanged. -/
def GlueSealOk (prog : Program)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) : Prop :=
  ∀ env (ae : Aead), CtCallOut prog (glueSealAddr ae)
    (fun p s => ApiPre HInv EInv env p (glueSealShape p) s ∧ p.ae = ae ∧ GluePre p s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (glueSealShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (glueSealShape p) [] w s₀ s ∧ ObjKept p.q s₀ s ∧
      retInt s = boolInt (glueSealOk p) ∧
      (glueSealOk p = true → readLe s.mem p.cell 8 = p.tagLen))

/-- M14: the open methods of both AEADs, whose verdict on the bytes in memory is the public `ok`:
they return `ok`; the context object is unchanged. -/
def GlueOpenOk (prog : Program)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) : Prop :=
  ∀ env (ae : Aead), CtCallOut prog (glueOpenAddr ae)
    (fun p s => ApiPre HInv EInv env p (glueOpenShape p) s ∧ p.ae = ae ∧ GluePre p s ∧
      glueOpenOk p s.mem = p.ok)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (glueOpenShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (glueOpenShape p) [] w s₀ s ∧ ObjKept p.q s₀ s ∧
      retInt s = boolInt p.ok)

end ChachaPolyCt


