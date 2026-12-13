-- Prove2me | Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
-- name    : ChachaPolyCt_Ctx
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:25:27.399051+00:00
-- url     : https://prove2.me/theorems/f13a25da-9d00-56d3-a3c7-f2e93efc373f
-- title:
--   BoringSSL's public EVP_AEAD API as a constant-time family of calls (CtxOk)
-- statement:
--   `CtxOk prog HInv EInv CInv` says that `CInv env q c s` represents the 576-byte `EVP_AEAD_CTX` at `q` as the script language's context `c` (AEAD, key, tag length, cleared by `EVP_AEAD_CTX_zero`), over any allocator and error-queue representations, and that every public AEAD function the driver calls meets a constant-time contract over them. The prover chooses how the bytes encode `c`; `CInv` must depend only on the object's bytes, permissions and VM metadata (`frame`).
--   - **Public parameter.** `ApiArgs`: the caller's secrets, the representation indices, the context's address and public parts (`ae`, `tagLen`, `zeroed`), the buffers, result cells, argument arrays (`CRYPTO_IOVEC`, `CRYPTO_IVEC`), scalars, the verdict `ok` of an authenticating call, and `stackLo`. The key is never in it: each run has its own context (`∃ c, CtxHolds …`).
--   - **`ApiPre`.** The representations and enough credits for the call's requests (`Shape.allocs`) and the error queue's first use; the weak hooks off; the arguments in registers and on the stack; every buffer below $2^{48}$, in caller memory (`CallerMem`), away from the stack, the stack arguments and the context object (caller memory lies off the image); outputs pairwise disjoint and disjoint from every input except their own in place, at the same start (`Shape.inplace`: `out` and `in`, or one `iovec`'s `out` and `in`, as `aead.h` allows; another `iovec`'s input or the tag is never an output's); secrets only in caller memory, never in cells, arrays, stack arguments, argument registers or `x30`; `ctxStackNeed` = 32 KiB of stack (`StackOk`) in `others`. The context object `CtxObj q` is the 576 bytes at `q`, none when `q` is null (`EVP_AEAD_CTX_new` takes none); `ObjOk` asks a non-null object in a live block.
--   - **`ApiPost`.** An AAPCS64 return; memory changed only in the allocator's memory, the queue's statics and blocks, the context object, the outputs and cells, the stack and `errno`; both representations kept with the credits spent; a shared public output `(N, Q')` (the queue's first blocks and its new contents). `apiSecOut`: the outputs, the stack, the context object and the caller-saved registers except `x0` may hold secrets afterwards.
--   - **Functions.** `EVP_aead_*`, the four length queries, `new`/`init`/`init_with_direction` (succeed exactly when `key_len = 32` and `tag_len ≤ 16`, then represent the key read from memory), `cleanup` (the object stays allocated; nothing is stated about the context afterwards), `free` (wipes and releases a block that is not the error queue's), `zero`, `aead`, `get_iv` (returns 0), `tag_len`, `seal`, `open`, `seal_scatter`, `open_gather`, `sealv`, `openv`, `openv_detached`. The authenticating calls return the public `ok`, which the precondition ties to the script language's verdict on the bytes in memory; seals bound their output lengths by the buffer sizes. The seal and open calls leave the object's bytes unchanged (`ObjKept`; `aead.h` takes a `const` context), and a successful `open` writes no byte of `out` at or beyond `in_len` (`OutWithin`).
--
--   Status, output lengths and pushed error codes are public places, so `LowEq` at the return makes them equal in the two runs without a functional statement. BoringSSL's ChaCha20-Poly1305 `cleanup` leaves the key in the object.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h, crypto/fipsmodule/cipher/aead.cc.inc

import Definitions.hex_6c.hex_4f.Def_ChachaPolyCt_Ossl
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_fd.hex_05.Def_ChachaPolyCt_Script

/-!
# The AEAD context family: BoringSSL's public `EVP_AEAD` API in the driver

`CtxOk prog HInv EInv CInv` says that `CInv` represents `EVP_AEAD_CTX` objects over the allocator
representation `HInv` and the error-queue representation `EInv` (any meeting `HeapOk` and
`ErrOk`), and that every function of the public AEAD API the driver calls meets a constant-time
contract (`CtCall`) over them. Milestone M16 states
`∀ k, KernelOk k → ∀ HInv EInv, HeapOk _ HInv → ErrOk _ HInv EInv → ∃ CInv, CtxOk _ HInv EInv CInv`
with `_ = kernelProgram k`.

`CInv env q c s` reads: in state `s`, the 576-byte `EVP_AEAD_CTX` at `q` represents the context
`c` of the script language (`Ctx`: AEAD, key, tag length, whether `EVP_AEAD_CTX_zero` cleared it).
Whoever proves M16 chooses how the object's bytes encode it.

Source: `crypto/fipsmodule/cipher/aead.cc.inc` and `crypto/cipher/e_chacha20poly1305.cc` of the
BoringSSL tree the driver links, and the declarations in `include/openssl/aead.h`
(`struct evp_aead_ctx_st`: the `EVP_AEAD` pointer, a 560-byte state, the tag length; 576 bytes;
`CRYPTO_IOVEC`: `out`, `in`, `len`; `CRYPTO_IVEC`: `in`, `len`).

The contracts are relational, as everywhere in this mission. A call's status, output lengths and
pushed error codes are public places, so the constant-time claim (`LowEq` at the return) already
makes them equal in the two runs; no functional statement of them is needed. Functional content is
stated only where the driver needs it:
- where the secrets decide a value that the mission's public view fixes: the verdict of each
  authenticating call (`openOk`, `gatherOk`, `openvOk`, `openvdOk` of the script language, on the
  bytes in memory), which the precondition fixes as the public `ok`;
- what the contexts hold: `new`/`init` succeed exactly when the key is 32 bytes and the tag length
  at most 16, and then represent the key read from memory; `zero` clears;
- bounds the driver relies on when it writes outputs (`*out_len ≤ max_out_len`).

The key is never part of the public parameter: each run has its own context `c` (`∃ c, CInv …`),
and only its public parts (AEAD, tag length, cleared) are fixed by the parameter.

Memory. The caller's buffers lie in caller memory (live blocks outside the queue's, or `others`,
both off the executable's image); outputs are disjoint from each other, from the
result cells, the argument arrays and the context, and from each input unless they start at the
same address (in-place operation, which BoringSSL allows). Inputs and outputs may hold secrets;
the argument registers, stack-passed arguments, result cells and argument arrays (`CRYPTO_IOVEC`
and `CRYPTO_IVEC` arrays: pointers and lengths) are public. After a call, its outputs, the stack
it used below `sp` and the context object may hold secrets.
-/

namespace ChachaPolyCt

open Arm64

/-! ## Addresses (`nm` of `driver/script.elf`) -/

/-- The static `EVP_AEAD` objects (in `.rodata`): `aead_chacha20_poly1305` and
`aead_xchacha20_poly1305`. -/
def aeadAddr : Aead → BitVec 64
  | .chacha => 0x1000320#64
  | .xchacha => 0x1000368#64

/-- `EVP_aead_chacha20_poly1305` and `EVP_aead_xchacha20_poly1305`. -/
def aeadFnAddr : Aead → BitVec 64
  | .chacha => 0x1003a7c#64
  | .xchacha => 0x1003a88#64

def ctxNewAddr : BitVec 64 := 0x1005174#64
def ctxInitAddr : BitVec 64 := 0x1005248#64
def ctxInitDirAddr : BitVec 64 := 0x1005370#64
def ctxCleanupAddr : BitVec 64 := 0x1005340#64
def ctxFreeAddr : BitVec 64 := 0x1005304#64
def ctxZeroAddr : BitVec 64 := 0x1005168#64
def ctxSealAddr : BitVec 64 := 0x1005408#64
def ctxOpenAddr : BitVec 64 := 0x100578c#64
def ctxSealScatterAddr : BitVec 64 := 0x1005688#64
def ctxOpenGatherAddr : BitVec 64 := 0x1005d54#64
def ctxSealvAddr : BitVec 64 := 0x10054d8#64
def ctxOpenvAddr : BitVec 64 := 0x1005a84#64
def ctxOpenvDetachedAddr : BitVec 64 := 0x10058dc#64
def ctxAeadAddr : BitVec 64 := 0x1005f88#64
def ctxGetIvAddr : BitVec 64 := 0x1005f90#64
def ctxTagLenAddr : BitVec 64 := 0x1005fd0#64

/-- `EVP_AEAD_key_length`, `_nonce_length`, `_max_overhead`, `_max_tag_len`. -/
def aeadQueryAddr : Fin 4 → BitVec 64
  | 0 => 0x1005148#64
  | 1 => 0x1005150#64
  | 2 => 0x1005158#64
  | 3 => 0x1005160#64

/-- `sizeof(EVP_AEAD_CTX)`. -/
def ctxSize : Nat := 576

/-! ## Buffers and arguments -/

/-- A buffer: address and length. -/
abbrev Buf := BitVec 64 × Nat

/-- `a` is a byte of the buffer `x`. -/
def InBuf (x : Buf) (a : BitVec 64) : Prop :=
  InRange x.1 x.2 a

/-- Two buffers share no byte. -/
def BufDisjoint (x y : Buf) : Prop :=
  ∀ a, InBuf x a → ¬ InBuf y a

/-- The `n` bytes of memory from `a`. -/
def readBytes (m : Memory) (a : BitVec 64) (n : Nat) : Bytes :=
  (List.range n).map fun j => m.read8 (a + BitVec.ofNat 64 j)

/-- A length as a 64-bit argument. -/
def len64 (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

/-- A `CRYPTO_IOVEC`: output pointer, input pointer, length. -/
abbrev Iovec := BitVec 64 × BitVec 64 × Nat

/-- The input buffer of an iovec. -/
def Iovec.inBuf (v : Iovec) : Buf := (v.2.1, v.2.2)
/-- The output buffer of an iovec. -/
def Iovec.outBuf (v : Iovec) : Buf := (v.1, v.2.2)

/-- The memory at `at` holds the `CRYPTO_IOVEC` array `vs` (24 bytes each: `out`, `in`, `len`). -/
def IovecsAt (m : Memory) (at_ : BitVec 64) (vs : List Iovec) : Prop :=
  ∀ (i : Nat) (h : i < vs.length),
    readLe m (at_ + BitVec.ofNat 64 (24 * i)) 8 = (vs[i]'h).1.toNat ∧
    readLe m (at_ + BitVec.ofNat 64 (24 * i + 8)) 8 = (vs[i]'h).2.1.toNat ∧
    readLe m (at_ + BitVec.ofNat 64 (24 * i + 16)) 8 = (vs[i]'h).2.2

/-- The memory at `at` holds the `CRYPTO_IVEC` array `vs` (16 bytes each: `in`, `len`). -/
def IvecsAt (m : Memory) (at_ : BitVec 64) (vs : List Buf) : Prop :=
  ∀ (i : Nat) (h : i < vs.length),
    readLe m (at_ + BitVec.ofNat 64 (16 * i)) 8 = (vs[i]'h).1.toNat ∧
    readLe m (at_ + BitVec.ofNat 64 (16 * i + 8)) 8 = (vs[i]'h).2

/-- The bytes of the 8-byte stack-passed arguments: `k` slots from `sp`. -/
def StackArgBytes (s : State) (k : Nat) (a : BitVec 64) : Prop :=
  InRange s.sp (8 * k) a

/-- The call's arguments are `args` (AAPCS64): the first eight in `x0`–`x7`, the rest in 8-byte
stack slots from `sp`. -/
def ArgsAt (s : State) (args : List (BitVec 64)) : Prop :=
  (∀ (i : Nat) (h : i < args.length), i < 8 →
    s.regs.read (BitVec.ofNat 5 i) = args[i]'h) ∧
  (∀ (j : Nat) (h : 8 + j < args.length),
    readLe s.mem (s.sp + BitVec.ofNat 64 (8 * j)) 8 = (args[8 + j]'h).toNat)

/-- `ArgsAt` except for the argument registers `free`, which the callee ignores (their entries
in `args` are placeholders). -/
def ArgsAtExcept (s : State) (args : List (BitVec 64)) (free : List Nat) : Prop :=
  (∀ (i : Nat) (h : i < args.length), i < 8 → i ∉ free →
    s.regs.read (BitVec.ofNat 5 i) = args[i]'h) ∧
  (∀ (j : Nat) (h : 8 + j < args.length),
    readLe s.mem (s.sp + BitVec.ofNat 64 (8 * j)) 8 = (args[8 + j]'h).toNat)

/-- The public parameter of an API call: the caller's secrets and the indices of the allocator and
queue representations, the context's address and public parts, the call's buffers and scalars, the
verdict an authenticating call returns, and the lowest stack address the call may use. Each
contract uses the fields its function takes. -/
structure ApiArgs where
  sec : Secrets
  L : Live
  R : Nat
  b : Nat
  n : Nat
  t : Nat
  O : Live
  Q : List (BitVec 32)
  /-- The context object (`0` for `EVP_AEAD_CTX_new`, which has none on entry). -/
  q : BitVec 64
  /-- The context's public parts: AEAD, tag length, cleared by `EVP_AEAD_CTX_zero`. -/
  ae : Aead
  tagLen : Nat
  zeroed : Bool
  key : Buf
  nonce : Buf
  ad : Buf
  inp : Buf
  out : Buf
  tag : Buf
  extra : Buf
  /-- The 8-byte result cell (`out_len`, `out_tag_len`, `out_total_bytes`) or the first of
  `EVP_AEAD_CTX_get_iv`'s two. -/
  cell : BitVec 64
  cell2 : BitVec 64
  iov : List Iovec
  adv : List Buf
  iovAt : BitVec 64
  advAt : BitVec 64
  /-- Scalars: the tag length of `new`/`init`, `init_with_direction`'s direction; `tag_len`'s
  `in_len` and `extra_in_len`. -/
  k1 : Nat
  k2 : Nat
  /-- The verdict of an authenticating call. -/
  ok : Bool
  /-- `EVP_AEAD_CTX_free`: the context's block's index in `L`. -/
  idx : Nat
  stackLo : BitVec 64

/-- Stack bytes below `sp` any API call may use, its allocator and queue calls included (ours). -/
def ctxStackNeed : Nat := 32768

/-- What a call reads and writes: its arguments, input and output buffers, result cells, argument
arrays, the requests it makes of the allocator (other than the error queue's first use), the
argument registers it ignores (`free`, none for every public function), the stack bytes below
`sp` it may use (`ctxStackNeed` for every public function), and the pairs `(j, k)` for which
output `j` may be its own input `k` in place (`include/openssl/aead.h`: an output may alias an
input only by being equal to it, and only its own: `out` and `in`, or one `iovec`'s `out` and
`in`). -/
structure Shape where
  args : List (BitVec 64)
  ins : List Buf
  outs : List Buf
  cells : List (BitVec 64)
  arrays : List Buf
  allocs : List Nat
  free : List Nat := []
  need : Nat := ctxStackNeed
  inplace : List (Nat × Nat) := []

/-- An 8-byte cell as a buffer. -/
def cellBuf (c : BitVec 64) : Buf := (c, 8)

/-- Every buffer, cell and array of a call. -/
def Shape.all (sh : Shape) : List Buf :=
  sh.ins ++ sh.outs ++ sh.cells.map cellBuf ++ sh.arrays

/-! ## The common precondition and postcondition -/

/-- Memory the caller owns: live blocks outside the queue's, and `others` (both off the
executable's image). -/
def CallerMem (env : HeapEnv) (L O : Live) (a : BitVec 64) : Prop :=
  (InLive L a ∧ ¬ InLive O a) ∨ env.others a

/-- The context object `[q, q + 576)`; none when `q` is null (`EVP_AEAD_CTX_new` takes no
object). -/
def CtxObj (q : BitVec 64) (a : BitVec 64) : Prop :=
  q ≠ 0#64 ∧ InRange q ctxSize a

/-- The context object is not null and lies in a live block outside the queue's. -/
def ObjOk (p : ApiArgs) : Prop :=
  p.q ≠ 0#64 ∧ ∃ e ∈ p.L, e ∉ p.O ∧ ∀ a, CtxObj p.q a → InRange e.1 e.2 a


/-- Credits a call may spend: the queue's first use (if it has not happened) and the call's own
requests. -/
def apiFirst (p : ApiArgs) : Nat := if p.O = [] then 1 else 0
def apiPhys (p : ApiArgs) (sh : Shape) : Nat :=
  apiFirst p * errFirstPhys + (sh.allocs.map mallocPhysCost).sum
def apiCount (p : ApiArgs) (sh : Shape) : Nat :=
  apiFirst p * errFirstCount + (sh.allocs.map mapCountCost).sum
def apiBytes (p : ApiArgs) (sh : Shape) : Nat :=
  apiFirst p * errFirstBytes + (sh.allocs.map mapByteCost).sum

/-- Credits still spent after the call, given the blocks `N` of the queue's first use (if the call
allocated them) and the blocks `K` left to the caller: physical, mapping and byte credits of the
first use and of `K` (the call's other requests are released before it returns, refunding theirs). -/
def apiNFirst (N : Live) : Nat := if N = [] then 0 else 1
def apiKeptPhys (N K : Live) : Nat :=
  apiNFirst N * errFirstPhys + (K.map fun e => mallocPhysCost e.2).sum
def apiKeptCount (N K : Live) : Nat :=
  apiNFirst N * errFirstCount + (K.map fun e => mapCountCost e.2).sum
def apiKeptBytes (N K : Live) : Nat :=
  apiNFirst N * errFirstBytes + (K.map fun e => mapByteCost e.2).sum

/-- The precondition common to every API call with shape `sh` at the entry state `s`. -/
def ApiPre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv)
    (p : ApiArgs) (sh : Shape) (s : State) : Prop :=
  -- the representations and the credits
  HInv env p.L p.R p.b p.n p.t s ∧ EInv env p.O p.Q s ∧ (∀ e ∈ p.O, e ∈ p.L) ∧
  apiPhys p sh ≤ p.b ∧ apiCount p sh ≤ p.n ∧ apiBytes p sh ≤ p.t ∧ 400 ≤ p.R ∧
  (∀ r ∈ sh.allocs, r ≤ p.R) ∧
  OsslHooksOff s ∧
  -- arguments
  ArgsAtExcept s sh.args sh.free ∧
  -- every buffer lies in Linux user space, below `2^48` (the AEAD kernels test the AD length with
  -- signed compares: an AD of `2^63` bytes or more would give a wrong tag)
  (∀ x ∈ sh.all, x.1.toNat + x.2 ≤ 2 ^ 48) ∧
  -- memory: inputs and arrays readable, outputs and cells writable, all in caller memory, away
  -- from the stack below `sp`, the stack-passed arguments and the context object
  (∀ x ∈ sh.ins ++ sh.arrays, ∀ a, InBuf x a → IsReadable s.mem a) ∧
  (∀ x ∈ sh.outs ++ sh.cells.map cellBuf, ∀ a, InBuf x a → IsRw s.mem a) ∧
  (∀ x ∈ sh.all, ∀ a, InBuf x a →
    CallerMem env p.L p.O a ∧ ¬ stackBelow p.stackLo s.sp a ∧
    ¬ StackArgBytes s (sh.args.length - 8) a ∧ ¬ CtxObj p.q a) ∧
  -- aliasing: outputs disjoint from each other, from cells and arrays, and from every input
  -- except their own in place (same start); cells disjoint from each other and from inputs and
  -- arrays
  sh.outs.Pairwise BufDisjoint ∧
  (∀ (j : Nat) (hj : j < sh.outs.length) (k : Nat) (hk : k < sh.ins.length),
    BufDisjoint (sh.outs[j]'hj) (sh.ins[k]'hk) ∨
      ((j, k) ∈ sh.inplace ∧ (sh.outs[j]'hj).1 = (sh.ins[k]'hk).1)) ∧
  (∀ o ∈ sh.outs ++ sh.ins, ∀ x ∈ sh.cells.map cellBuf ++ sh.arrays, BufDisjoint o x) ∧
  (sh.cells.map cellBuf).Pairwise BufDisjoint ∧
  (∀ c ∈ sh.cells, ∀ x ∈ sh.arrays, BufDisjoint (cellBuf c) x) ∧
  -- secrets: in caller memory, never in cells, arrays, stack-passed arguments, the argument
  -- registers or `x30` (other registers may hold secrets)
  (∀ a, p.sec.mem a → CallerMem env p.L p.O a) ∧
  (∀ x ∈ sh.cells.map cellBuf ++ sh.arrays, ∀ a, InBuf x a → ¬ p.sec.mem a) ∧
  (∀ a, StackArgBytes s (sh.args.length - 8) a → ¬ p.sec.mem a ∧ IsReadable s.mem a) ∧
  (∀ i : BitVec 5, i.toNat < min 8 sh.args.length → i.toNat ∉ sh.free → ¬ p.sec.regs i) ∧
  ¬ p.sec.regs 30 ∧
  -- the stack (`StackOk`: off the image), in `others`
  StackOk p.stackLo sh.need s ∧ ∀ a, stackBelow p.stackLo s.sp a → env.others a

/-- The postcondition common to every API call with shape `sh`, leaving the blocks `K` allocated
for the caller, with the public output `w = (N, Q')` both runs share: the blocks `N` of the queue's
first use (none if the queue already owned blocks, or the call did not use it) and the queue's new
contents `Q'`. An AAPCS64 return; memory unchanged outside the allocator's memory, the queue's
statics and blocks, the context object, the outputs and cells, the stack below `sp` and `errno`;
permissions and VM metadata unchanged in `others` and in every live block;
and both representations hold with the credits `apiKeptPhys`, `apiKeptCount`, `apiKeptBytes`
spent. -/
def ApiPost (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv)
    (p : ApiArgs) (sh : Shape) (K : Live) (w : Live × List (BitVec 32)) (s₀ s : State) : Prop :=
  HeapCallPost env p.L p.stackLo (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
    ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) (fun _ => False) s₀ s ∧
  (p.O ≠ [] → w.1 = []) ∧
  (∀ e ∈ w.1 ++ K, FreshBlock env.others p.L s.mem e.1 e.2) ∧
  HInv env (p.L ++ w.1 ++ K) p.R (p.b - apiKeptPhys w.1 K) (p.n - apiKeptCount w.1 K)
    (p.t - apiKeptBytes w.1 K) s ∧
  EInv env (p.O ++ w.1) w.2 s

/-- The secrets after an API call: the caller's, the caller-saved registers except `x0`, the
outputs, the stack below `sp`, the context object, and `extra`. -/
def apiSecOut (p : ApiArgs) (sh : Shape) (extra : BitVec 64 → Prop) (s₀ : State) : Secrets :=
  Secrets.afterCall p.sec (fun i => i = 0#5)
    (fun a => (∃ x ∈ sh.outs, InBuf x a) ∨ stackBelow p.stackLo s₀.sp a ∨ CtxObj p.q a ∨ extra a)

/-- The object at `q` is unchanged (`aead.h`: the sealing and opening calls take a `const`
context). -/
def ObjKept (q : BitVec 64) (s₀ s : State) : Prop :=
  ∀ a, CtxObj q a → s.mem.read8 a = s₀.mem.read8 a

/-- On success, no byte of the output `out` at or beyond `n` bytes changed (`aead.h`: open
"decrypts at most `in_len` bytes into `out`"). -/
def OutWithin (out : Buf) (n : Nat) (s₀ s : State) : Prop :=
  ∀ a, InBuf out a → ¬ InBuf (out.1, n) a → s.mem.read8 a = s₀.mem.read8 a

/-- The context at `q` represents some `c` with the parameter's public parts. -/
def CtxHolds (CInv : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (c : Ctx) (s : State) : Prop :=
  CInv env p.q c s ∧ c.aead = p.ae ∧ c.tagLen = p.tagLen ∧ c.zeroed = p.zeroed

/-- A call that leaves the context unchanged: whatever context `q` represented at entry, it still
does. -/
def CtxKept (CInv : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s₀ s : State) : Prop :=
  ∀ c, CInv env p.q c s₀ → CInv env p.q c s

/-- The tag length `new`/`init` store: 16 for a requested 0. -/
def effTagLen (tl : Nat) : Nat := if tl = 0 then 16 else tl

/-- `int` results are the low 32 bits of `x0`. -/
def retInt (s : State) : BitVec 32 := (s.regs.read 0).setWidth 32

/-- `1` or `0`. -/
def boolInt (b : Bool) : BitVec 32 := if b then 1#32 else 0#32

/-! ## Shapes of the calls -/

def newShape (p : ApiArgs) : Shape :=
  { args := [aeadAddr p.ae, p.key.1, len64 p.key.2, len64 p.k1], ins := [p.key], outs := [],
    cells := [], arrays := [], allocs := [ctxSize + 8] }
def initShape (p : ApiArgs) : Shape :=
  { args := [p.q, aeadAddr p.ae, p.key.1, len64 p.key.2, len64 p.k1, 0#64], ins := [p.key],
    outs := [], cells := [], arrays := [], allocs := [] }
def initDirShape (p : ApiArgs) : Shape :=
  { args := [p.q, aeadAddr p.ae, p.key.1, len64 p.key.2, len64 p.k1, len64 p.k2],
    ins := [p.key], outs := [], cells := [], arrays := [], allocs := [] }
def ctxOnlyShape (p : ApiArgs) : Shape :=
  { args := [p.q], ins := [], outs := [], cells := [], arrays := [], allocs := [] }
def getIvShape (p : ApiArgs) : Shape :=
  { args := [p.q, p.cell, p.cell2], ins := [], outs := [], cells := [p.cell, p.cell2],
    arrays := [], allocs := [] }
def tagLenShape (p : ApiArgs) : Shape :=
  { args := [p.q, p.cell, len64 p.k1, len64 p.k2], ins := [], outs := [], cells := [p.cell],
    arrays := [], allocs := [] }
/-- `EVP_AEAD_CTX_seal` and `_open` (`ctx, out, out_len, max_out_len, nonce, nonce_len, in,
in_len | ad, ad_len`). -/
def sealOpenShape (p : ApiArgs) : Shape :=
  { args := [p.q, p.out.1, p.cell, len64 p.out.2, p.nonce.1, len64 p.nonce.2, p.inp.1,
      len64 p.inp.2, p.ad.1, len64 p.ad.2],
    ins := [p.nonce, p.inp, p.ad], outs := [p.out], cells := [p.cell], arrays := [], allocs := [],
    inplace := [(0, 1)] }
/-- `EVP_AEAD_CTX_seal_scatter` (`ctx, out, out_tag, out_tag_len, max_out_tag_len, nonce,
nonce_len, in | in_len, extra_in, extra_in_len, ad, ad_len`); `out` has `in_len` bytes. -/
def scatterShape (p : ApiArgs) : Shape :=
  { args := [p.q, p.out.1, p.tag.1, p.cell, len64 p.tag.2, p.nonce.1, len64 p.nonce.2, p.inp.1,
      len64 p.inp.2, p.extra.1, len64 p.extra.2, p.ad.1, len64 p.ad.2],
    ins := [p.nonce, p.inp, p.extra, p.ad], outs := [(p.out.1, p.inp.2), p.tag],
    cells := [p.cell], arrays := [], allocs := [], inplace := [(0, 1)] }
/-- `EVP_AEAD_CTX_open_gather` (`ctx, out, nonce, nonce_len, in, in_len, in_tag, in_tag_len |
ad, ad_len`); `out` has `in_len` bytes. -/
def gatherShape (p : ApiArgs) : Shape :=
  { args := [p.q, p.out.1, p.nonce.1, len64 p.nonce.2, p.inp.1, len64 p.inp.2, p.tag.1,
      len64 p.tag.2, p.ad.1, len64 p.ad.2],
    ins := [p.nonce, p.inp, p.tag, p.ad], outs := [(p.out.1, p.inp.2)], cells := [],
    arrays := [], allocs := [], inplace := [(0, 1)] }
/-- The in-place pairs of the vectored calls: `iovec` `j`'s output (output `j`) may be its own
input (input `1 + adv.length + j`, after the nonce and the AD chunks). -/
def iovInplace (p : ApiArgs) : List (Nat × Nat) :=
  (List.range p.iov.length).map fun j => (j, 1 + p.adv.length + j)
/-- The argument arrays of the vectored calls. -/
def vecArrays (p : ApiArgs) : List Buf :=
  [(p.iovAt, 24 * p.iov.length), (p.advAt, 16 * p.adv.length)]
/-- `EVP_AEAD_CTX_sealv` (`ctx, iovec, num_iovec, out_tag, out_tag_len, max_out_tag_len, nonce,
nonce_len | aadvec, num_aadvec`). -/
def sealvShape (p : ApiArgs) : Shape :=
  { args := [p.q, p.iovAt, len64 p.iov.length, p.tag.1, p.cell, len64 p.tag.2, p.nonce.1,
      len64 p.nonce.2, p.advAt, len64 p.adv.length],
    ins := [p.nonce] ++ p.adv ++ p.iov.map Iovec.inBuf, outs := p.iov.map Iovec.outBuf ++ [p.tag],
    cells := [p.cell], arrays := vecArrays p, allocs := [], inplace := iovInplace p }
/-- `EVP_AEAD_CTX_openv` (`ctx, iovec, num_iovec, out_total_bytes, nonce, nonce_len, aadvec,
num_aadvec`); more than 16 iovecs are copied to an `OPENSSL_malloc` array. -/
def openvShape (p : ApiArgs) : Shape :=
  { args := [p.q, p.iovAt, len64 p.iov.length, p.cell, p.nonce.1, len64 p.nonce.2, p.advAt,
      len64 p.adv.length],
    ins := [p.nonce] ++ p.adv ++ p.iov.map Iovec.inBuf, outs := p.iov.map Iovec.outBuf,
    cells := [p.cell], arrays := vecArrays p,
    allocs := if 16 < p.iov.length then [24 * p.iov.length + 8] else [],
    inplace := iovInplace p }
/-- `EVP_AEAD_CTX_openv_detached` (`ctx, iovec, num_iovec, nonce, nonce_len, in_tag, in_tag_len,
aadvec | num_aadvec`). -/
def openvdShape (p : ApiArgs) : Shape :=
  { args := [p.q, p.iovAt, len64 p.iov.length, p.nonce.1, len64 p.nonce.2, p.tag.1,
      len64 p.tag.2, p.advAt, len64 p.adv.length],
    ins := [p.nonce] ++ p.adv ++ p.iov.map Iovec.inBuf ++ [p.tag],
    outs := p.iov.map Iovec.outBuf, cells := [], arrays := vecArrays p, allocs := [],
    inplace := iovInplace p }

/-- The bytes of a buffer in `m`. -/
def bufBytes (m : Memory) (x : Buf) : Bytes := readBytes m x.1 x.2

/-! ## Leaf functions -/

/-- The precondition of a leaf function of one argument: `x0 = arg`, and `x0` and `x30`
public. -/
def LeafPre (p : ApiArgs) (arg : BitVec 64) (s : State) : Prop :=
  s.regs.read 0 = arg ∧ ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30

/-- The postcondition of a leaf function: an AAPCS64 return with memory and the operating-system
state unchanged. -/
def LeafPost (s₀ s : State) : Prop :=
  AbiReturn s₀ s ∧ MemFrame (fun _ => False) s₀ s ∧ s.os = s₀.os ∧ s.tpidrEl0 = s₀.tpidrEl0

/-- The secrets after a leaf function: the caller's and the caller-saved registers except `x0`. -/
def leafSecOut (p : ApiArgs) : Secrets :=
  Secrets.afterCall p.sec (fun i => i = 0#5) (fun _ => False)

/-! ## The family -/

/-- The AEAD context family over the program `prog` and the representations `HInv`, `EInv`. -/
structure CtxOk (prog : Program)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (CInv : HeapEnv → BitVec 64 → Ctx → State → Prop) : Prop where
  /-- A context depends only on its object: unchanged bytes, permissions and VM metadata keep it. -/
  frame : ∀ env q c s s', CInv env q c s →
    (∀ a, CtxObj q a → s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a ∧
      s'.mem.read8 a = s.mem.read8 a) →
    CInv env q c s'
  /-- `EVP_aead_chacha20_poly1305()`, `EVP_aead_xchacha20_poly1305()`: the static object. -/
  aeadFn : ∀ a : Aead, CtCall prog (aeadFnAddr a)
    (fun p _ => ¬ p.sec.regs 30)
    (fun (p : ApiArgs) => p.sec) (fun p _ _ => leafSecOut p)
    (fun _ s₀ s => LeafPost s₀ s ∧ s.regs.read 0 = aeadAddr a)
  /-- `EVP_AEAD_key_length`, `_nonce_length`, `_max_overhead`, `_max_tag_len` of a static
  object. -/
  query : ∀ (a : Aead) (w : Fin 4), CtCall prog (aeadQueryAddr w)
    (fun p s => LeafPre p (aeadAddr a) s)
    (fun (p : ApiArgs) => p.sec) (fun p _ _ => leafSecOut p)
    (fun _ s₀ s => LeafPost s₀ s)
  /-- `EVP_AEAD_CTX_new(aead, key, key_len, tag_len)`: succeeds exactly when `key_len = 32` and
  `tag_len ≤ 16`, returning a fresh `OPENSSL_malloc` block that represents the key read from
  memory; otherwise returns `NULL`. -/
  new : ∀ env, CtCallOut prog ctxNewAddr
    (fun p s => ApiPre HInv EInv env p (newShape p) s ∧ p.q = 0#64 ∧ p.k1 < 2 ^ 64)
    (fun p => p.sec)
    (fun p _ s₀ s => apiSecOut p (newShape p)
      (fun a => s.regs.read 0 ≠ 0#64 ∧ CtxObj (s.regs.read 0) a) s₀)
    (fun p w s₀ s =>
      let q := s.regs.read 0
      let ok := decide (p.key.2 = 32 ∧ p.k1 ≤ 16)
      (q ≠ 0#64 ↔ ok = true) ∧
      ApiPost HInv EInv env p (newShape p) (if q = 0#64 then [] else [(q - 8#64, ctxSize + 8)])
        w s₀ s ∧
      (q ≠ 0#64 → readLe s.mem (q - 8#64) 8 = ctxSize ∧
        CInv env q ⟨p.ae, bufBytes s₀.mem p.key, effTagLen p.k1, false⟩ s))
  /-- `EVP_AEAD_CTX_init(ctx, aead, key, key_len, tag_len, NULL)` on caller storage: returns 1
  exactly when `key_len = 32` and `tag_len ≤ 16`, and then represents the key. -/
  init : ∀ env, CtCallOut prog ctxInitAddr
    (fun p s => ApiPre HInv EInv env p (initShape p) s ∧ ObjOk p ∧ p.k1 < 2 ^ 64)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (initShape p) (fun _ => False) s₀)
    (fun p w s₀ s =>
      let ok := decide (p.key.2 = 32 ∧ p.k1 ≤ 16)
      ApiPost HInv EInv env p (initShape p) [] w s₀ s ∧ retInt s = boolInt ok ∧
      (ok = true → CInv env p.q ⟨p.ae, bufBytes s₀.mem p.key, effTagLen p.k1, false⟩ s))
  /-- `EVP_AEAD_CTX_init_with_direction(ctx, aead, key, key_len, tag_len, dir)`, `dir` open (0)
  or seal (1): as `init`. -/
  initDir : ∀ env, CtCallOut prog ctxInitDirAddr
    (fun p s => ApiPre HInv EInv env p (initDirShape p) s ∧ ObjOk p ∧ p.k1 < 2 ^ 64 ∧ p.k2 ≤ 1)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (initDirShape p) (fun _ => False) s₀)
    (fun p w s₀ s =>
      let ok := decide (p.key.2 = 32 ∧ p.k1 ≤ 16)
      ApiPost HInv EInv env p (initDirShape p) [] w s₀ s ∧ retInt s = boolInt ok ∧
      (ok = true → CInv env p.q ⟨p.ae, bufBytes s₀.mem p.key, effTagLen p.k1, false⟩ s))
  /-- `EVP_AEAD_CTX_cleanup(ctx)` of a context (cleared or not): the object stays allocated; the
  contract states nothing about the context afterwards (BoringSSL's ChaCha20-Poly1305 cleanup leaves
  the key in it). -/
  cleanup : ∀ env, CtCallOut prog ctxCleanupAddr
    (fun p s => ApiPre HInv EInv env p (ctxOnlyShape p) s ∧ ObjOk p ∧
      ∃ c, CtxHolds CInv env p c s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (ctxOnlyShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (ctxOnlyShape p) [] w s₀ s)
  /-- `EVP_AEAD_CTX_free(ctx)` of a context `EVP_AEAD_CTX_new` returned (the `OPENSSL_malloc`
  block at index `idx`, prefix public): wipes and releases it. -/
  free : ∀ env, CtCall prog ctxFreeAddr
    (fun p s => ApiPre HInv EInv env p (ctxOnlyShape p) s ∧
      OsslBlock p.L p.idx s p.q ctxSize ∧ (p.q - 8#64, ctxSize + 8) ∉ p.O ∧
      (∀ a, OsslPrefix p.q a → ¬ p.sec.mem a) ∧
      ∃ c, CtxHolds CInv env p c s)
    (fun p => p.sec)
    (fun p s₀ _ => (apiSecOut p (ctxOnlyShape p) (fun _ => False) s₀).minusMem
      (InRange (p.q - 8#64) (ctxSize + 8)))
    (fun p s₀ s =>
      HeapCallPost env p.L p.stackLo (InRange (p.q - 8#64) (ctxSize + 8)) (InRange (p.q - 8#64) (ctxSize + 8)) s₀ s ∧
      HInv env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund (ctxSize + 8))
        (p.n + mapCountCost (ctxSize + 8)) (p.t + mapByteCost (ctxSize + 8)) s ∧
      EInv env p.O p.Q s)
  /-- `EVP_AEAD_CTX_zero(ctx)`: clears the object; it represents the cleared context. -/
  zero : ∀ env, CtCallOut prog ctxZeroAddr
    (fun p s => ApiPre HInv EInv env p (ctxOnlyShape p) s ∧ ObjOk p ∧
      ∃ c, CtxHolds CInv env p c s)
    (fun p => p.sec)
    (fun p _ s₀ _ => (apiSecOut p (ctxOnlyShape p) (fun _ => False) s₀).minusMem (CtxObj p.q))
    (fun p w s₀ s => ApiPost HInv EInv env p (ctxOnlyShape p) [] w s₀ s ∧
      ∀ c, CInv env p.q c s₀ → CInv env p.q { c with zeroed := true } s)
  /-- `EVP_AEAD_CTX_aead(ctx)` of a context (cleared or not). -/
  aead : ∀ env, CtCallOut prog ctxAeadAddr
    (fun p s => ApiPre HInv EInv env p (ctxOnlyShape p) s ∧ ObjOk p ∧
      ∃ c, CtxHolds CInv env p c s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (ctxOnlyShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (ctxOnlyShape p) [] w s₀ s ∧ CtxKept CInv env p s₀ s)
  /-- `EVP_AEAD_CTX_get_iv(ctx, &iv, &len)` of a live context: ChaCha20-Poly1305 has no
  `get_iv`, so it returns 0. -/
  getIv : ∀ env, CtCallOut prog ctxGetIvAddr
    (fun p s => ApiPre HInv EInv env p (getIvShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      ∃ c, CtxHolds CInv env p c s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (getIvShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (getIvShape p) [] w s₀ s ∧ CtxKept CInv env p s₀ s ∧
      retInt s = 0#32)
  /-- `EVP_AEAD_CTX_tag_len(ctx, &out_tag_len, in_len, extra_in_len)` of a live context. -/
  tagLen : ∀ env, CtCallOut prog ctxTagLenAddr
    (fun p s => ApiPre HInv EInv env p (tagLenShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      p.k1 < 2 ^ 64 ∧ p.k2 < 2 ^ 64 ∧ ∃ c, CtxHolds CInv env p c s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (tagLenShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (tagLenShape p) [] w s₀ s ∧ CtxKept CInv env p s₀ s)
  /-- `EVP_AEAD_CTX_seal` of a live context: the object is unchanged; on success
  `*out_len ≤ max_out_len`. -/
  seal_ : ∀ env, CtCallOut prog ctxSealAddr
    (fun p s => ApiPre HInv EInv env p (sealOpenShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      ∃ c, CtxHolds CInv env p c s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (sealOpenShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (sealOpenShape p) [] w s₀ s ∧ CtxKept CInv env p s₀ s ∧
      ObjKept p.q s₀ s ∧
      (retInt s ≠ 0#32 → readLe s.mem p.cell 8 ≤ p.out.2))
  /-- `EVP_AEAD_CTX_open` of a live context whose verdict on the bytes in memory is `ok`: returns
  `ok`; the object is unchanged; on success `*out_len ≤ max_out_len` and no byte of `out` at or
  beyond `in_len` changed. -/
  open_ : ∀ env, CtCallOut prog ctxOpenAddr
    (fun p s => ApiPre HInv EInv env p (sealOpenShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      ∃ c, CtxHolds CInv env p c s ∧
        openOk c (bufBytes s.mem p.nonce) (bufBytes s.mem p.ad) (bufBytes s.mem p.inp) p.out.2 =
          p.ok)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (sealOpenShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (sealOpenShape p) [] w s₀ s ∧ CtxKept CInv env p s₀ s ∧
      ObjKept p.q s₀ s ∧ retInt s = boolInt p.ok ∧
      (p.ok = true → readLe s.mem p.cell 8 ≤ p.out.2 ∧ OutWithin p.out p.inp.2 s₀ s))
  /-- `EVP_AEAD_CTX_seal_scatter` of a live context: the object is unchanged; on success
  `*out_tag_len ≤ max_out_tag_len`. -/
  sealScatter : ∀ env, CtCallOut prog ctxSealScatterAddr
    (fun p s => ApiPre HInv EInv env p (scatterShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      ∃ c, CtxHolds CInv env p c s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (scatterShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (scatterShape p) [] w s₀ s ∧ CtxKept CInv env p s₀ s ∧
      ObjKept p.q s₀ s ∧
      (retInt s ≠ 0#32 → readLe s.mem p.cell 8 ≤ p.tag.2))
  /-- `EVP_AEAD_CTX_open_gather` of a live context whose verdict is `ok`: returns `ok`; the object
  is unchanged. -/
  openGather : ∀ env, CtCallOut prog ctxOpenGatherAddr
    (fun p s => ApiPre HInv EInv env p (gatherShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      ∃ c, CtxHolds CInv env p c s ∧
        gatherOk c (bufBytes s.mem p.nonce) (bufBytes s.mem p.ad) (bufBytes s.mem p.inp)
          (bufBytes s.mem p.tag) = p.ok)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (gatherShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (gatherShape p) [] w s₀ s ∧ CtxKept CInv env p s₀ s ∧
      ObjKept p.q s₀ s ∧
      retInt s = boolInt p.ok)
  /-- `EVP_AEAD_CTX_sealv` of a live context: the object is unchanged; on success
  `*out_tag_len ≤ max_out_tag_len`. -/
  sealv : ∀ env, CtCallOut prog ctxSealvAddr
    (fun p s => ApiPre HInv EInv env p (sealvShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      IovecsAt s.mem p.iovAt p.iov ∧ IvecsAt s.mem p.advAt p.adv ∧
      ∃ c, CtxHolds CInv env p c s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (sealvShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (sealvShape p) [] w s₀ s ∧ CtxKept CInv env p s₀ s ∧
      ObjKept p.q s₀ s ∧
      (retInt s ≠ 0#32 → readLe s.mem p.cell 8 ≤ p.tag.2))
  /-- `EVP_AEAD_CTX_openv` of a live context whose verdict is `ok` (the tag is the last
  `tagLen` bytes of the iovecs): returns `ok`; the object is unchanged. -/
  openv : ∀ env, CtCallOut prog ctxOpenvAddr
    (fun p s => ApiPre HInv EInv env p (openvShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      IovecsAt s.mem p.iovAt p.iov ∧ IvecsAt s.mem p.advAt p.adv ∧
      ∃ c, CtxHolds CInv env p c s ∧
        openvOk c (bufBytes s.mem p.nonce) (p.adv.map (bufBytes s.mem))
          (p.iov.map fun v => bufBytes s.mem v.inBuf) = p.ok)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (openvShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (openvShape p) [] w s₀ s ∧ CtxKept CInv env p s₀ s ∧
      ObjKept p.q s₀ s ∧
      retInt s = boolInt p.ok)
  /-- `EVP_AEAD_CTX_openv_detached` of a live context whose verdict is `ok`: returns `ok`; the
  object is unchanged. -/
  openvDetached : ∀ env, CtCallOut prog ctxOpenvDetachedAddr
    (fun p s => ApiPre HInv EInv env p (openvdShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      IovecsAt s.mem p.iovAt p.iov ∧ IvecsAt s.mem p.advAt p.adv ∧
      ∃ c, CtxHolds CInv env p c s ∧
        openvdOk c (bufBytes s.mem p.nonce) (p.adv.map (bufBytes s.mem))
          (p.iov.map fun v => bufBytes s.mem v.inBuf) (bufBytes s.mem p.tag) = p.ok)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (openvdShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (openvdShape p) [] w s₀ s ∧ CtxKept CInv env p s₀ s ∧
      ObjKept p.q s₀ s ∧
      retInt s = boolInt p.ok)

end ChachaPolyCt


