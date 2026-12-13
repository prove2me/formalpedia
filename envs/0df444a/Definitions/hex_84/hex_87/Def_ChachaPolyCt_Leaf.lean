-- Prove2me | Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
-- name    : ChachaPolyCt_Leaf
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:25:58.423524+00:00
-- url     : https://prove2.me/theorems/848774e2-e813-5cb5-84ee-3a98fe46f4a0
-- title:
--   Leaf functions as constant-time calls (PlainCall; MemOk, MemcmpOk, ChachaOk, PolyOk, the AEAD kernels)
-- statement:
--   Contracts for the functions of the executable that call nothing outside themselves and make no system call.
--   - **The shape.** `PlainShape`: the argument registers' values, how many are public, input and output buffers, stack bytes needed. `PlainPre`: the arguments in place, those registers and `x30` public, inputs readable, outputs writable, every buffer ending below $2^{64}$ and away from the stack the call may use (`stackLo` up to `sp`), which is read-write and off the image (`StackOk`); no output on a `FrozenStatic` byte (GOT, `libc`, the thread descriptor except `errno`, `tsd` and `tsd_used`; the pthread contracts name the thread's `tsd` word as an output). `PlainPost`: an AAPCS64 return, memory unchanged outside the outputs and that stack, the operating system, `TPIDR_EL0` and `PSTATE.DIT` unchanged (not the store-exclusive schedule: musl's locks and `pthread_once` consume it). `plainSecOut`: afterwards the outputs, that stack, the caller-saved registers outside the public results and the flags may hold secrets. `PlainCall` is `CtCall` with these.
--   - **`MemOk`** (musl's `memcpy`, `memmove`, `memset`, `strcmp`, `strncmp`): the copies return `dst` and copy the source as on entry (`memcpy` on disjoint buffers, `memmove` on any, of at most $2^{63}$ bytes: its overlap test computes modulo $2^{64}$), each destination byte secret exactly when its source byte was (`copySecOut`); `memset` fills with `c` and leaves the bytes public; `strcmp`/`strncmp` on public C strings (`CStrAt`) return zero exactly when the strings (their first `n` bytes with the terminator) are equal, the result public.
--   - **`MemcmpOk`** (`CRYPTO_memcmp`): the bytes may be secret; returns zero exactly when they are equal; the result is secret.
--   - **`HChachaOk`, `ChachaOk`**: `CRYPTO_hchacha20` writes `hchacha20` of the key and the 16-byte nonce; `CRYPTO_chacha_20` (in place or disjoint) writes RFC 8439's `chacha20_encrypt` when the output overlaps neither key nor nonce, and `ChaCha20_ctr32_nohw` (`n > 0`) and `ChaCha20_ctr32_neon` (`n ≥ 192`) do the same from a counter block, the counter not wrapping. These functions are bundle `ChachaPolyBoringssl_Rfc8439`'s and `ChachaPolyBoringssl_XChacha`'s.
--   - **`PolyOk prog PRep`** (`CRYPTO_poly1305_init`, `_update`, `_finish`) over a representation `PRep q st key m` of the 512-byte state that the prover chooses: init represents the key and the empty message, update appends the input, finish writes `Poly1305Boringssl.poly1305Mac m key`. The length of the message absorbed so far is a public argument (`mlen`), since the code branches on how many bytes it holds buffered.
--   - **`KernelSealOk`, `KernelOpenOk`** (`chacha20_poly1305_seal`/`_open`): the data block (64 or 48 bytes: key, zero counter, nonce, and for seal the extra ciphertext's address and length) disjoint from the other buffers, in place or disjoint, less than $2^{38} - 64$ bytes of ciphertext and $2^{63}$ of AD (`KPre`). Seal is relational only; open writes RFC 8439's `aeadTag` into the first 16 bytes of the data block.
--
--   The functional clauses are those a public value depends on: the open verdicts, the driver's parse, the callers' buffers.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), the AEAD assembly kernels, ChaCha20, HChaCha20, Poly1305, CRYPTO_memcmp and musl's string functions

import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx

/-!
# Leaf functions: musl's string functions, `CRYPTO_memcmp`, and the ChaCha20 and Poly1305 cores

Constant-time contracts (`CtCall`) for the functions of the driver ELF that call nothing outside
themselves and make no system call (milestones M2, M7–M12):

- M2: musl 1.2.5's `memcpy`, `memmove`, `memset` (AArch64 assembly) and `strcmp`, `strncmp` (C);
- M7: BoringSSL's `CRYPTO_memcmp` (`crypto/mem.cc`);
- M8, M9: the ChaCha20-Poly1305 assembly kernels `chacha20_poly1305_seal` and
  `chacha20_poly1305_open` (`chacha20_poly1305_armv8.pl`);
- M10: `CRYPTO_hchacha20` (`crypto/chacha/chacha.cc`);
- M11: `CRYPTO_chacha_20` and the assembly it calls, `ChaCha20_ctr32_nohw` and
  `ChaCha20_ctr32_neon` (`chacha-armv8.pl`; the latter branches to `ChaCha20_512_neon` for long
  inputs);
- M12: `CRYPTO_poly1305_init`, `_update`, `_finish` (`crypto/poly1305/poly1305.cc`), over a
  representation of the 512-byte `poly1305_state` that whoever proves M12 chooses.

Every contract has the same shape (`PlainPre`, `PlainPost`): the argument registers and the return
address are public; the inputs are readable and the outputs writable, away from the stack the
call may use below `sp`; the call returns under AAPCS64 with memory unchanged outside its outputs
and that stack, and the operating-system state unchanged. Secrets may be anywhere else, in
memory and in the other registers. After the call its outputs and the stack it used may hold
secrets, as may the caller-saved registers and the flags (`Secrets.afterCall`); `memcpy` and
`memmove` carry each byte's secrecy to its copy, and `memset` makes its bytes public.

Functional content is stated where a public value of the mission depends on it: the open verdicts
(`detachedOk` of the script language) depend on `CRYPTO_memcmp`, the open kernel's tag, HChaCha20
(for XChaCha20-Poly1305), ChaCha20 (the Poly1305 key of the C fallback) and Poly1305; the driver's
parse depends on `strcmp` and `strncmp`; and the callers' buffers depend on the copies and fills.
The seal kernel's contract is relational only: no public value depends on a ciphertext.

Executed before stating (`checks/calls/check_calls.py`, the pilot's `callprobe`): every clause on
the 600 battery scripts, against `driver/ref.py` (RFC 8439 and XChaCha20).
-/

namespace ChachaPolyCt

open Arm64 ChachaPolyBoringssl

/-! ## Addresses (`nm` of `driver/script.elf`) -/

def memcpyAddr : BitVec 64 := 0x100d670#64
def memmoveAddr : BitVec 64 := 0x100d904#64
def memsetAddr : BitVec 64 := 0x100d800#64
def strcmpAddr : BitVec 64 := 0x100da2c#64
def strncmpAddr : BitVec 64 := 0x100da54#64
def cryptoMemcmpAddr : BitVec 64 := 0x10061ec#64
def hchachaAddr : BitVec 64 := 0x1004a18#64
def chacha20Addr : BitVec 64 := 0x1004c0c#64
def ctr32NohwAddr : BitVec 64 := 0x1008fe0#64
def ctr32NeonAddr : BitVec 64 := 0x1009360#64
def polyInitAddr : BitVec 64 := 0x100621c#64
def polyUpdateAddr : BitVec 64 := 0x100629c#64
def polyFinishAddr : BitVec 64 := 0x100658c#64
def kernelSealAddr : BitVec 64 := 0x1006a40#64
def kernelOpenAddr : BitVec 64 := 0x1007bc0#64

/-! ## The common shape -/

/-- What a leaf call reads and writes: its first argument registers (exact values), how many
argument registers are public (at least as many), its input and output buffers, and the stack bytes
below `sp` it may use. -/
structure PlainShape where
  args : List (BitVec 64)
  nregs : Nat
  ins : List Buf
  outs : List Buf
  need : Nat

/-- The public parameter of a leaf call: the caller's secret places and the lowest stack address
the call may use. The per-function contracts add their own public arguments. -/
structure PlainArgs (α : Type) where
  sec : Secrets
  stackLo : BitVec 64
  arg : α

/-- The precondition every leaf call shares: the argument registers hold `args`; the first `nregs`
argument registers and `x30` are public; every buffer is shorter than `2^64` bytes (its length
fits the register that passes it) and ends below `2^64`, inputs are readable,
outputs writable, and no buffer lies in the stack the call may use; no output overlaps a static
no call writes (`FrozenStatic`: the GOT, `libc`, the thread descriptor except `errno`, `tsd` and
`tsd_used`; the pthread contracts name the thread's `tsd` word as an output); and `need` stack
bytes below `sp` (`StackOk`: read-write, off the image). -/
def PlainPre (sec : Secrets) (stackLo : BitVec 64) (sh : PlainShape) (s : State) : Prop :=
  ArgsAt s sh.args ∧ sh.args.length ≤ 8 ∧ sh.args.length ≤ sh.nregs ∧ sh.nregs ≤ 8 ∧
  (∀ i : BitVec 5, i.toNat < sh.nregs → ¬ sec.regs i) ∧ ¬ sec.regs 30 ∧
  (∀ x ∈ sh.ins ++ sh.outs, x.2 < 2 ^ 64 ∧ x.1.toNat + x.2 ≤ 2 ^ 64) ∧
  (∀ x ∈ sh.ins, ∀ a, InBuf x a → IsReadable s.mem a) ∧
  (∀ x ∈ sh.outs, ∀ a, InBuf x a → IsRw s.mem a) ∧
  (∀ x ∈ sh.ins ++ sh.outs, ∀ a, InBuf x a → ¬ stackBelow stackLo s.sp a) ∧
  (∀ x ∈ sh.outs, ∀ a, InBuf x a → ¬ FrozenStatic a) ∧
  StackOk stackLo sh.need s

/-- A byte of an output of `sh`. -/
def PlainOut (sh : PlainShape) (a : BitVec 64) : Prop :=
  ∃ x ∈ sh.outs, InBuf x a

/-- The postcondition every leaf call shares: an AAPCS64 return, memory unchanged outside the
outputs and the stack below the entry `sp`, every permission and VM metadata unchanged, and the
operating-system state, `TPIDR_EL0` and
`PSTATE.DIT` unchanged. (The store-exclusive schedule `exclFails` is not kept: musl's locks and
`pthread_once` consume it; it stays public, as `LowEq` asks.) -/
def PlainPost (stackLo : BitVec 64) (sh : PlainShape) (s₀ s : State) : Prop :=
  AbiReturn s₀ s ∧ MemFrame (fun a => PlainOut sh a ∨ stackBelow stackLo s₀.sp a) s₀ s ∧
  PermKept (fun _ => True) s₀ s ∧
  s.os = s₀.os ∧ s.tpidrEl0 = s₀.tpidrEl0 ∧ s.dit = s₀.dit

/-- The secrets after a leaf call: the caller's, the caller-saved registers except those in
`pubRet`, the flags, the stack below the entry `sp`, and the outputs. -/
def plainSecOut (sec : Secrets) (stackLo : BitVec 64) (sh : PlainShape) (pubRet : BitVec 5 → Prop)
    (s₀ : State) : Secrets :=
  Secrets.afterCall sec pubRet (fun a => PlainOut sh a ∨ stackBelow stackLo s₀.sp a)

/-- The leaf contract: `CtCall` at `entry` with `PlainPre` and `PlainPost` for the shape `sh p`,
the function's own precondition `pre` and postcondition `post`, and secrets after the call
`secOut` (by default `plainSecOut`). -/
def PlainCall {α : Type} (prog : Program) (entry : BitVec 64) (sh : PlainArgs α → PlainShape)
    (pre : PlainArgs α → State → Prop) (secOut : PlainArgs α → State → Secrets)
    (post : PlainArgs α → State → State → Prop) : Prop :=
  CtCall prog entry
    (fun p s => PlainPre p.sec p.stackLo (sh p) s ∧ pre p s)
    (fun p => p.sec)
    (fun p s₀ _ => secOut p s₀)
    (fun p s₀ s => PlainPost p.stackLo (sh p) s₀ s ∧ post p s₀ s)

/-- No byte of `x` is secret. -/
def BufPublic (sec : Secrets) (x : Buf) : Prop :=
  ∀ a, InBuf x a → ¬ sec.mem a

/-- Two buffers are the same (in place) or share no byte. -/
def SameOrDisjoint (x y : Buf) : Prop :=
  x.1 = y.1 ∨ BufDisjoint x y

/-! ## M2: musl's memory and string functions -/

/-- `memcpy(dst, src, n)`, `memmove(dst, src, n)`: the public arguments. -/
structure CopyArgs where
  dst : BitVec 64
  src : BitVec 64
  n : Nat

def copyShape (p : PlainArgs CopyArgs) : PlainShape :=
  { args := [p.arg.dst, p.arg.src, len64 p.arg.n], nregs := 3, ins := [(p.arg.src, p.arg.n)],
    outs := [(p.arg.dst, p.arg.n)], need := 256 }

/-- After a copy, a byte of the destination is secret exactly when its source byte was; other
secret bytes outside the destination stay secret. -/
def copySecOut (p : PlainArgs CopyArgs) (s₀ : State) : Secrets :=
  Secrets.afterCall (p.sec.minusMem (InBuf (p.arg.dst, p.arg.n))) (fun i => i = 0#5)
    (fun a => stackBelow p.stackLo s₀.sp a ∨
      (InBuf (p.arg.dst, p.arg.n) a ∧ p.sec.mem (p.arg.src + (a - p.arg.dst))))

/-- `memset(dst, c, n)`: the public arguments (`c` is the fill byte, passed in `w1`). -/
structure SetArgs where
  dst : BitVec 64
  c : BitVec 8
  n : Nat

def setShape (p : PlainArgs SetArgs) : PlainShape :=
  { args := [p.arg.dst], nregs := 3, ins := [], outs := [(p.arg.dst, p.arg.n)], need := 256 }

/-- `bs` is the C string at `a` in `m`: its bytes, none of them zero, then a zero byte, all
readable and below `2^64`. -/
def CStrAt (m : Memory) (a : BitVec 64) (bs : Bytes) : Prop :=
  a.toNat + bs.length + 1 ≤ 2 ^ 64 ∧ (∀ b ∈ bs, b ≠ 0#8) ∧
  readBytes m a (bs.length + 1) = bs ++ [0#8] ∧
  ∀ j ≤ bs.length, IsReadable m (a + BitVec.ofNat 64 j)

/-- `strcmp(a, b)`, `strncmp(a, b, n)`: the public arguments (`n` unused by `strcmp`). -/
structure StrArgs where
  a : BitVec 64
  b : BitVec 64
  n : Nat

def strShape (nregs : Nat) (p : PlainArgs StrArgs) : PlainShape :=
  { args := [p.arg.a, p.arg.b] ++ (if nregs = 3 then [len64 p.arg.n] else []), nregs,
    ins := [], outs := [], need := 256 }

/-- Both strings are C strings whose bytes (with the terminator) are public. -/
def StrPre (p : PlainArgs StrArgs) (s : State) : Prop :=
  (∃ u, CStrAt s.mem p.arg.a u ∧ BufPublic p.sec (p.arg.a, u.length + 1)) ∧
  (∃ v, CStrAt s.mem p.arg.b v ∧ BufPublic p.sec (p.arg.b, v.length + 1))

/-- The secrets after `strcmp`/`strncmp`: as `plainSecOut`, with the result `x0` public. -/
def strSecOut (nregs : Nat) (p : PlainArgs StrArgs) (s₀ : State) : Secrets :=
  plainSecOut p.sec p.stackLo (strShape nregs p) (fun i => i = 0#5) s₀

/-- musl's memory and string functions over `prog`. -/
structure MemOk (prog : Program) : Prop where
  /-- `memcpy(dst, src, n)`, the buffers disjoint: copies, returns `dst`. -/
  memcpy : PlainCall prog memcpyAddr copyShape
    (fun p _ => BufDisjoint (p.arg.dst, p.arg.n) (p.arg.src, p.arg.n))
    copySecOut
    (fun p s₀ s => s.regs.read 0 = p.arg.dst ∧
      readBytes s.mem p.arg.dst p.arg.n = readBytes s₀.mem p.arg.src p.arg.n)
  /-- `memmove(dst, src, n)`, the buffers overlapping in any way, `n ≤ 2^63`: copies the entry
  bytes of the source, returns `dst`. (Its overlap test computes `src - dst - n` against `-2n`
  modulo 2^64, so a larger `n` can send overlapping buffers to the forward `memcpy`.) -/
  memmove : PlainCall prog memmoveAddr copyShape (fun p _ => p.arg.n ≤ 2 ^ 63) copySecOut
    (fun p s₀ s => s.regs.read 0 = p.arg.dst ∧
      readBytes s.mem p.arg.dst p.arg.n = readBytes s₀.mem p.arg.src p.arg.n)
  /-- `memset(dst, c, n)` (`w1` holding `c` in its low byte, `x2 = n`): fills with `c`, returns `dst`;
  the bytes are public afterwards. -/
  memset : PlainCall prog memsetAddr setShape
    (fun p s => (s.regs.read 1).setWidth 8 = p.arg.c ∧ s.regs.read 2 = len64 p.arg.n)
    (fun p s₀ => Secrets.afterCall (p.sec.minusMem (InBuf (p.arg.dst, p.arg.n))) (fun i => i = 0#5)
      (stackBelow p.stackLo s₀.sp))
    (fun p _ s => s.regs.read 0 = p.arg.dst ∧
      readBytes s.mem p.arg.dst p.arg.n = List.replicate p.arg.n p.arg.c)
  /-- `strcmp(a, b)` on public C strings: returns zero exactly when they are equal. -/
  strcmp : PlainCall prog strcmpAddr (strShape 2) StrPre (strSecOut 2)
    (fun p s₀ s => ∀ u v, CStrAt s₀.mem p.arg.a u → CStrAt s₀.mem p.arg.b v →
      (retInt s = 0#32 ↔ u = v))
  /-- `strncmp(a, b, n)` on public C strings: returns zero exactly when their first `n` bytes,
  counting the terminator, are equal. -/
  strncmp : PlainCall prog strncmpAddr (strShape 3) (fun p s => StrPre p s ∧ p.arg.n < 2 ^ 64) (strSecOut 3)
    (fun p s₀ s => ∀ u v, CStrAt s₀.mem p.arg.a u → CStrAt s₀.mem p.arg.b v →
      (retInt s = 0#32 ↔ (u ++ [0#8]).take p.arg.n = (v ++ [0#8]).take p.arg.n))

/-! ## M7: `CRYPTO_memcmp` -/

/-- `CRYPTO_memcmp(a, b, n)`: the public arguments. -/
structure CmpArgs where
  a : BitVec 64
  b : BitVec 64
  n : Nat

def cmpShape (p : PlainArgs CmpArgs) : PlainShape :=
  { args := [p.arg.a, p.arg.b, len64 p.arg.n], nregs := 3,
    ins := [(p.arg.a, p.arg.n), (p.arg.b, p.arg.n)], outs := [], need := 256 }

/-- `CRYPTO_memcmp(a, b, n)` over `prog`: the bytes may be secret; returns zero exactly when they
are equal; the result is secret. -/
def MemcmpOk (prog : Program) : Prop :=
  PlainCall prog cryptoMemcmpAddr cmpShape (fun _ _ => True)
    (fun p s₀ => plainSecOut p.sec p.stackLo (cmpShape p) (fun _ => False) s₀)
    (fun p s₀ s => retInt s = 0#32 ↔ readBytes s₀.mem p.arg.a p.arg.n = readBytes s₀.mem p.arg.b p.arg.n)

/-! ## M10, M11: HChaCha20 and ChaCha20 -/

/-- `CRYPTO_hchacha20(out, key, nonce)`: the public arguments. -/
structure HArgs where
  out : BitVec 64
  key : BitVec 64
  nonce : BitVec 64

def hShape (p : PlainArgs HArgs) : PlainShape :=
  { args := [p.arg.out, p.arg.key, p.arg.nonce], nregs := 3,
    ins := [(p.arg.key, 32), (p.arg.nonce, 16)], outs := [(p.arg.out, 32)], need := 256 }

/-- `CRYPTO_hchacha20(out, key, nonce)` over `prog`, the output disjoint from the key and the
nonce: writes HChaCha20 of the 32-byte key and the 16-byte nonce. -/
def HChachaOk (prog : Program) : Prop :=
  PlainCall prog hchachaAddr hShape
    (fun p _ => BufDisjoint (p.arg.out, 32) (p.arg.key, 32) ∧ BufDisjoint (p.arg.out, 32) (p.arg.nonce, 16))
    (fun p s₀ => plainSecOut p.sec p.stackLo (hShape p) (fun _ => False) s₀)
    (fun p s₀ s => readBytes s.mem p.arg.out 32 =
      hchacha20 (readBytes s₀.mem p.arg.key 32) (readBytes s₀.mem p.arg.nonce 16))

/-- `CRYPTO_chacha_20(out, in, n, key, nonce, ctr)` and the assembly
`ChaCha20_ctr32_*(out, in, n, key, block)`: the public arguments. For the assembly, `nonce` is the
16-byte counter block (the counter, then the nonce). -/
structure ChArgs where
  out : BitVec 64
  inp : BitVec 64
  n : Nat
  key : BitVec 64
  nonce : BitVec 64
  ctr : BitVec 32

def chShape (p : PlainArgs ChArgs) : PlainShape :=
  { args := [p.arg.out, p.arg.inp, len64 p.arg.n, p.arg.key, p.arg.nonce], nregs := 6,
    ins := [(p.arg.inp, p.arg.n), (p.arg.key, 32), (p.arg.nonce, 12)],
    outs := [(p.arg.out, p.arg.n)], need := 2048 }

def ctrShape (p : PlainArgs ChArgs) : PlainShape :=
  { args := [p.arg.out, p.arg.inp, len64 p.arg.n, p.arg.key, p.arg.nonce], nregs := 5,
    ins := [(p.arg.inp, p.arg.n), (p.arg.key, 32), (p.arg.nonce, 16)],
    outs := [(p.arg.out, p.arg.n)], need := 1024 }

/-- The ChaCha20 output of a call entered at `s₀`: RFC 8439's `chacha20_encrypt` of the input
under the key, the counter and the 12-byte nonce at `nonceAt`, all read at entry. -/
def chOut (p : ChArgs) (nonceAt : BitVec 64) (s₀ : State) : Bytes :=
  chacha20Encrypt (readBytes s₀.mem p.key 32) p.ctr (readBytes s₀.mem nonceAt 12)
    (readBytes s₀.mem p.inp p.n)

/-- ChaCha20 over `prog`. -/
structure ChachaOk (prog : Program) : Prop where
  /-- `CRYPTO_chacha_20(out, in, n, key, nonce, ctr)`, in place or on separate buffers, the key
  and the nonce anywhere readable (`ctr` in `w5`): the output is secret; when neither the key nor
  the nonce overlaps the output, it is `chacha20_encrypt(key, ctr, nonce, in)` (the 32-bit block
  counter wraps). -/
  chacha20 : PlainCall prog chacha20Addr chShape
    (fun p s => (s.regs.read 5).setWidth 32 = p.arg.ctr ∧
      SameOrDisjoint (p.arg.out, p.arg.n) (p.arg.inp, p.arg.n))
    (fun p s₀ => plainSecOut p.sec p.stackLo (chShape p) (fun _ => False) s₀)
    (fun p s₀ s => BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
      BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 12) →
      readBytes s.mem p.arg.out p.arg.n = chOut p.arg p.arg.nonce s₀)
  /-- `ChaCha20_ctr32_nohw(out, in, n, key, block)`, `0 < n`, the counter not wrapping
  (`ctr + ⌈n / 64⌉ ≤ 2^32`), the 16-byte block holding the counter then the nonce: as
  `chacha20`. -/
  ctr32Nohw : PlainCall prog ctr32NohwAddr ctrShape
    (fun p s => 0 < p.arg.n ∧ p.arg.ctr.toNat + (p.arg.n + 63) / 64 ≤ 2 ^ 32 ∧
      readLe s.mem p.arg.nonce 4 = p.arg.ctr.toNat ∧
      SameOrDisjoint (p.arg.out, p.arg.n) (p.arg.inp, p.arg.n))
    (fun p s₀ => plainSecOut p.sec p.stackLo (ctrShape p) (fun _ => False) s₀)
    (fun p s₀ s => BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
      BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 16) →
      readBytes s.mem p.arg.out p.arg.n = chOut p.arg (p.arg.nonce + 4#64) s₀)
  /-- `ChaCha20_ctr32_neon(out, in, n, key, block)`, as `ctr32Nohw`, for `n ≥ 192` (what
  `CRYPTO_chacha_20` gives it). -/
  ctr32Neon : PlainCall prog ctr32NeonAddr ctrShape
    (fun p s => 192 ≤ p.arg.n ∧ p.arg.ctr.toNat + (p.arg.n + 63) / 64 ≤ 2 ^ 32 ∧
      readLe s.mem p.arg.nonce 4 = p.arg.ctr.toNat ∧
      SameOrDisjoint (p.arg.out, p.arg.n) (p.arg.inp, p.arg.n))
    (fun p s₀ => plainSecOut p.sec p.stackLo (ctrShape p) (fun _ => False) s₀)
    (fun p s₀ s => BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
      BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 16) →
      readBytes s.mem p.arg.out p.arg.n = chOut p.arg (p.arg.nonce + 4#64) s₀)

/-! ## M12: Poly1305 -/

/-- A representation of the Poly1305 state: `PRep q st key m` reads "the 512 bytes `st` of the
`poly1305_state` at `q` hold the computation for the 32-byte key `key` after the message `m`". -/
abbrev PolyRep : Type := BitVec 64 → Bytes → Bytes → Bytes → Prop

/-- `CRYPTO_poly1305_*(state, x, n)`: the public arguments (`x` the key, input or tag buffer), and
the length `mlen` of the message the state has absorbed (the code branches on how many bytes it
holds buffered). -/
structure PArgs where
  q : BitVec 64
  x : BitVec 64
  n : Nat
  mlen : Nat

/-- The 512 bytes of the state at `q`. -/
def stBuf (q : BitVec 64) : Buf := (q, 512)

def pInitShape (p : PlainArgs PArgs) : PlainShape :=
  { args := [p.arg.q, p.arg.x], nregs := 2, ins := [(p.arg.x, 32)], outs := [stBuf p.arg.q],
    need := 1024 }
def pUpdateShape (p : PlainArgs PArgs) : PlainShape :=
  { args := [p.arg.q, p.arg.x, len64 p.arg.n], nregs := 3, ins := [(p.arg.x, p.arg.n)],
    outs := [stBuf p.arg.q], need := 1024 }
def pFinishShape (p : PlainArgs PArgs) : PlainShape :=
  { args := [p.arg.q, p.arg.x], nregs := 2, ins := [], outs := [stBuf p.arg.q, (p.arg.x, 16)],
    need := 1024 }

/-- The state at `q` in `s` represents some key and a message of length `mlen`. -/
def PolyHolds (PRep : PolyRep) (q : BitVec 64) (mlen : Nat) (s : State) : Prop :=
  ∃ key m, m.length = mlen ∧ PRep q (readBytes s.mem q 512) key m

/-- Poly1305 over `prog` and the representation `PRep`. The state, the key and the message may
be secret; each run has its own key and message (`∃`/`∀` in the clauses), so only the addresses
and lengths (the message's included) are public. -/
structure PolyOk (prog : Program) (PRep : PolyRep) : Prop where
  /-- `CRYPTO_poly1305_init(state, key)`, the key disjoint from the state: the state represents
  the key and the empty message. -/
  init : PlainCall prog polyInitAddr pInitShape
    (fun p _ => BufDisjoint (stBuf p.arg.q) (p.arg.x, 32))
    (fun p s₀ => plainSecOut p.sec p.stackLo (pInitShape p) (fun _ => False) s₀)
    (fun p s₀ s => PRep p.arg.q (readBytes s.mem p.arg.q 512) (readBytes s₀.mem p.arg.x 32) [])
  /-- `CRYPTO_poly1305_update(state, in, n)`, the input disjoint from the state: whatever key and
  message the state represented, it represents the message followed by the input. -/
  update : PlainCall prog polyUpdateAddr pUpdateShape
    (fun p s => PolyHolds PRep p.arg.q p.arg.mlen s ∧ BufDisjoint (stBuf p.arg.q) (p.arg.x, p.arg.n))
    (fun p s₀ => plainSecOut p.sec p.stackLo (pUpdateShape p) (fun _ => False) s₀)
    (fun p s₀ s => ∀ key m, PRep p.arg.q (readBytes s₀.mem p.arg.q 512) key m →
      PRep p.arg.q (readBytes s.mem p.arg.q 512) key (m ++ readBytes s₀.mem p.arg.x p.arg.n))
  /-- `CRYPTO_poly1305_finish(state, mac)`, the 16-byte tag buffer disjoint from the state: writes
  RFC 8439's `poly1305_mac` of the message under the key the state represented. -/
  finish : PlainCall prog polyFinishAddr pFinishShape
    (fun p s => PolyHolds PRep p.arg.q p.arg.mlen s ∧ BufDisjoint (stBuf p.arg.q) (p.arg.x, 16))
    (fun p s₀ => plainSecOut p.sec p.stackLo (pFinishShape p) (fun _ => False) s₀)
    (fun p s₀ s => ∀ key m, PRep p.arg.q (readBytes s₀.mem p.arg.q 512) key m →
      readBytes s.mem p.arg.x 16 = Poly1305Boringssl.poly1305Mac m key)

/-! ## M8, M9: the AEAD kernels

`chacha20_poly1305_seal(out, in, n, ad, ad_len, data)` and
`chacha20_poly1305_open(out, in, n, ad, ad_len, data)`. `data` (in the caller's frame) holds the
32-byte key, a 32-bit counter (0 from every caller), the 12-byte nonce, and for seal the address
and length of an extra ciphertext (8 bytes each), which the seal kernel only absorbs into the tag.
Both write the tag to the first 16 bytes of `data`. -/

/-- The kernels' public arguments. -/
structure KArgs where
  out : BitVec 64
  inp : BitVec 64
  n : Nat
  ad : BitVec 64
  adLen : Nat
  data : BitVec 64
  /-- The extra ciphertext (seal only). -/
  ex : BitVec 64
  exLen : Nat

/-- The data block: 64 bytes for seal, 48 for open. -/
def kShape (dataLen : Nat) (p : PlainArgs KArgs) : PlainShape :=
  { args := [p.arg.out, p.arg.inp, len64 p.arg.n, p.arg.ad, len64 p.arg.adLen, p.arg.data],
    nregs := 6,
    ins := [(p.arg.inp, p.arg.n), (p.arg.ad, p.arg.adLen)] ++
      (if dataLen = 64 then [(p.arg.ex, p.arg.exLen)] else []),
    outs := [(p.arg.out, p.arg.n), (p.arg.data, dataLen)], need := 1024 }

/-- The precondition both kernels share: in place or separate buffers; the data block disjoint
from every other buffer, its counter zero; less than `2^38 - 64` bytes of ciphertext in all (what
every caller checks); and less than `2^63` bytes of AD (`.Lpoly_hash_ad_internal` compares the
AD length with signed conditions, `cmp x4, #0x10; b.lt`, so a longer AD gives a wrong tag). -/
def KPre (dataLen : Nat) (p : PlainArgs KArgs) (s : State) : Prop :=
  SameOrDisjoint (p.arg.out, p.arg.n) (p.arg.inp, p.arg.n) ∧
  (∀ x ∈ (kShape dataLen p).ins ++ [(p.arg.out, p.arg.n)], BufDisjoint (p.arg.data, dataLen) x) ∧
  readLe s.mem (p.arg.data + 32#64) 4 = 0 ∧
  p.arg.n + p.arg.exLen < 2 ^ 38 - 64 ∧ p.arg.adLen < 2 ^ 63

/-- M8: `chacha20_poly1305_seal` over `prog`. The data block's extra-ciphertext words (public)
name the extra ciphertext; key, nonce, plaintext, AD and extra ciphertext may be secret.
Relational only. -/
def KernelSealOk (prog : Program) : Prop :=
  PlainCall prog kernelSealAddr (kShape 64)
    (fun p s => KPre 64 p s ∧ readLe s.mem (p.arg.data + 48#64) 8 = p.arg.ex.toNat ∧
      readLe s.mem (p.arg.data + 56#64) 8 = p.arg.exLen ∧
      BufPublic p.sec (p.arg.data + 48#64, 16))
    (fun p s₀ => plainSecOut p.sec p.stackLo (kShape 64 p) (fun _ => False) s₀)
    (fun _ _ _ => True)

/-- M9: `chacha20_poly1305_open` over `prog`: writes, in the first 16 bytes of `data`, RFC 8439's
tag over the AD and the ciphertext (both as on entry) under the key and nonce in `data`. -/
def KernelOpenOk (prog : Program) : Prop :=
  PlainCall prog kernelOpenAddr (kShape 48) (KPre 48)
    (fun p s₀ => plainSecOut p.sec p.stackLo (kShape 48 p) (fun _ => False) s₀)
    (fun p s₀ s => readBytes s.mem p.arg.data 16 =
      aeadTag (readBytes s₀.mem p.arg.data 32) (readBytes s₀.mem (p.arg.data + 36#64) 12)
        (readBytes s₀.mem p.arg.ad p.arg.adLen) (readBytes s₀.mem p.arg.inp p.arg.n))

end ChachaPolyCt


