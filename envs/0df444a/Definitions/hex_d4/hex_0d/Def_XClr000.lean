-- Prove2me | Definitions.hex_d4.hex_0d.Def_XClr000
-- name    : XClr000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T16:44:21.36048+00:00
-- url     : https://prove2.me/theorems/d40dc02f-7367-58ec-bd1d-dfc6b2ea3f32
-- title:
--   Definitions bundle XClr000 of the split of Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved
-- statement:
--   A definitions bundle of the split of the formal proof of `ChachaPolyClear.xchacha_seal_clears_key_false`, carved for this platform from the Lean development *Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of two runs of the AArch64 code of BoringSSL's EVP_AEAD_CTX_seal on the arm64-semantics v0.80.0 model). The declarations and their proofs are that development's. It formalizes the statement ChachaPolyClear.xchacha_seal_clears_key_false on prove2.me. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 106 declarations of that development: 72 definitions, 28 inductive types or structures and 6 theorems. The definitions and types are `XClr.B.Bufy`, `XClr.B.KeyR`, `XClr.B.Mmem`, `XClr.B.Mst`, `XClr.B.RL`, `XClr.B.Rg`, `XClr.B.SufIn`, `XClr.B.SufOut`, `XClr.B.WS`, `XClr.B.Written`, `XClr.B.disjB`, `XClr.B.effEq`, `XClr.B.effs`, `XClr.B.goodR`, `XClr.B.isTerm`, `XClr.B.listEqB`, `XClr.B.nstopB`, `XClr.B.pB`, `XClr.B.run`, `XClr.B.simpleB`, `XClr.B.wsApply`, `XClr.CKern.KernelOk'`, `XClr.CKern.PlacementView'`, `XClr.CKern.R`, `XClr.CKern.kern`, `XClr.CKern.kmmap`, `XClr.CKern.kmremap`, `XClr.Claim`, `XClr.Conc.bufs`, `XClr.Conc.byteAt`, `XClr.Conc.cellAt`, `XClr.Conc.ctxQ`, `XClr.Conc.fixByte`, `XClr.Conc.k1`, `XClr.Conc.k2`, `XClr.Conc.keyL`, `XClr.Conc.mem0`, `XClr.Conc.permAt`, `XClr.Conc.regs0`, `XClr.Conc.segRO` and 60 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `B0`, `B1`, `B2`, `B4`, `B5`, `Base`, `Blueprint`, `CKern`, `Conc`, `XQ789.Compose`, `XQ789.Fw.Common`, `XQ789.Fw.Exec`, `XQ789.Fw.Mem`, `XQ789.SealErrBase`, `XQ789.SealErrPre`, `XQ791.GSealAsm1Call`, `XQ791.GSealAsm1Kern`, `XQ791.GSealAsm1Key`, `XQ791.GSealAsm1Mid`, `XQ791.GSealAsm1Tail`, `XQ791.GSealBase`, `XQ791.GSealErrPre`, `XQ791.SealAsm1Base`, `XQ791.SealAsm1Branch`, `XQ791.SealAsm1Call`, `XQ791.SealAsm1Kern`, `XQ791.SealAsm1Key`, `XQ791.XSealArgs`, `XQ791.XSealBP`, `XQ791.XSealErrN`, `XQ791.XSealHC`, `XQ791.XSealJoin`, `XQ791.XSealPro`, `XQ791.XSealSet`.
--
--   **Imports.** It imports the published bundles `Def_ChachaPolyClear_Call`, `Def_ChachaPolyCt_ErrQ`, `Def_ChachaPolyCt_Glue` and `Def_ChachaPolyCt_Leaf`.
--
--   **Imported by** (directly, in this split): the statements `XClr.B.effs_clean_xclr`, `XClr.B.effs_eq_xclr`, `XClr.B.goodM_xclr`, `XClr.B.regsR_xclr`, `XClr.B.run1_xclr`, `XClr.B.run2_xclr` and `XQ791.GSeal.Asm1.gkeySeg_xclr`; the proofs of `ChachaPolyClear.xchacha_seal_clears_key_false`, `XClr.B.effs_clean_xclr`, `XClr.B.effs_eq_xclr`, `XClr.B.goodM_xclr`, `XClr.B.regsR_xclr`, `XClr.B.run1_xclr`, `XClr.B.run2_xclr` and `XQ791.GSeal.Asm1.gkeySeg_xclr`.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of two runs of the AArch64 code of BoringSSL's EVP_AEAD_CTX_seal on the arm64-semantics v0.80.0 model), Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved; after the statement ChachaPolyClear.xchacha_seal_clears_key_false on prove2.me; definitions carved from that development

import Lean
import Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.XClr.Conc
/-!
# The two concrete `EVP_AEAD_CTX_seal` calls of the disproof

`EVP_AEAD_CTX_seal(ctx, out, &out_len, 16, nonce, 24, in = out, 0, ad = NULL, 0)` on an XChaCha20-
Poly1305 context, entered with the return address 0x1002d50 (the executable's one call site,
0x1002d4c). The two states differ only in the 32 key bytes at `ctx + 8`.

Layout: the image as loaded (as in `cleanup_clears_key`); the context object, 576 bytes at
`0x600000000000` (method table `xchachaAead`, key, tag length 16 at `+0x238`); one page of buffers at
`0x600000001000` (`out = in`, `out_len` at `+0x100`, the 24-byte nonce at `+0x200`, all zero); 64 KiB
of stack below `0x7ffffff00000`, entered at `sp = 0x7ffffff00000 - 0x100` with the two stack
arguments (`ad`, `ad_len`) zero.
-/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct

namespace XClr.Conc

noncomputable def segRO : Perm := { r := true, w := false, x := false }
noncomputable def segRX : Perm := { r := true, w := false, x := true }

noncomputable def ctxQ : BitVec 64 := 0x600000000000#64
noncomputable def bufs : BitVec 64 := 0x600000001000#64
noncomputable def spTop : BitVec 64 := 0x7ffffff00000#64

noncomputable def permAt (n : Nat) : Option Perm :=
  if 0x1000000 ≤ n ∧ n < 0x1001000 then some segRO
  else if 0x1001000 ≤ n ∧ n < 0x100f000 then some segRX
  else if 0x100f000 ≤ n ∧ n < 0x1012000 then some Perm.rw
  else if 0x600000000000 ≤ n ∧ n < 0x600000000240 then some Perm.rw
  else if 0x600000001000 ≤ n ∧ n < 0x600000002000 then some Perm.rw
  else if 0x7fffffef0000 ≤ n ∧ n < 0x7ffffff00000 then some Perm.rw
  else none

/-- Every byte but the key: the image's bytes, the context's method pointer and tag length, zero
elsewhere. -/
noncomputable def fixByte (n : Nat) : BitVec 8 :=
  if 0x1000000 ≤ n ∧ n < 0x1001000 then scriptElfAt (n - 0x1000000)
  else if 0x1001000 ≤ n ∧ n < 0x100f000 then scriptElfAt (n - 0x1001000)
  else if 0x100f000 ≤ n ∧ n < 0x100fe78 then scriptElfAt (n - 0x1002000)
  else if 0x1010000 ≤ n ∧ n < 0x1010f78 then scriptElfAt (n - 0x1003000)
  else if 0x600000000000 ≤ n ∧ n < 0x600000000008 then
    BitVec.ofNat 8 (0x1000368 >>> (8 * (n - 0x600000000000)))
  else if n = 0x600000000238 then 16#8
  else 0#8

noncomputable def byteAt (key : Nat → BitVec 8) (n : Nat) : BitVec 8 :=
  if 0x600000000008 ≤ n ∧ n < 0x600000000028 then key (n - 0x600000000008) else fixByte n

noncomputable def cellAt (key : Nat → BitVec 8) (n : Nat) : Option (Option (Perm × LinuxVmMeta) × BitVec 8) :=
  (permAt n).map fun p => (some (p, {}), byteAt key n)

noncomputable def mem0 (key : Nat → BitVec 8) : Memory := ⟨fun a => cellAt key a.toNat⟩

noncomputable def regs0 : RegFile :=
  let r := RegFile.empty.write 0 ctxQ
  let r := r.write 1 bufs                -- out
  let r := r.write 2 (bufs + 0x100#64)   -- out_len
  let r := r.write 3 16#64               -- max_out_len
  let r := r.write 4 (bufs + 0x200#64)   -- nonce
  let r := r.write 5 24#64               -- nonce_len
  let r := r.write 6 bufs                -- in
  let r := r.write 7 0#64                -- in_len
  r.write 30 0x1002d50#64

noncomputable def st (key : Nat → BitVec 8) : State :=
  { regs := regs0, sp := spTop - 0x100#64, pc := sealAddr, mem := mem0 key, dit := true,
    tpidrEl0 := tpAddr, os := default }

noncomputable def k1 : Nat → BitVec 8 := fun i => BitVec.ofNat 8 (i + 1)
noncomputable def k2 : Nat → BitVec 8 := fun i => BitVec.ofNat 8 (i + 101)
noncomputable def keyL (k : Nat → BitVec 8) : List (BitVec 8) := (List.range 32).map k

/-- The HChaCha20 subkey's address: the method's entry `sp` (seal entry `sp` minus the seal and
sealv frames, `0x70 + 0x50`) minus `0x80`. -/
noncomputable def subkeyAt : BitVec 64 := spTop - 0x100#64 - 0x140#64

end XClr.Conc
end

section
-- module Solutions.XClr.Base
/-!
# The parts of `HeapOk` / `ErrOk` the XChaCha20 seal success path uses

`ChachaPolyCt.HeapOk` is unsatisfiable for every invariant
(`chacha20-poly1305-boringssl-ct/proofs/exists_heapOk/HeapFalse.lean`), so the q789/q791 slices that
assume it say nothing. Their success-path proofs use only `live` and `frame` of `HeapOk` and `frame`
of `ErrOk`; this fork (`XQ789`, `XQ791`) assumes just those fields.
-/

open Arm64 ChachaPolyCt

namespace XClr

structure HeapLF (prog : Program)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) : Prop where
  frame : ∀ env L R b n t s s', Inv env L R b n t s → HeapFrame env L s s' →
    Inv env L R b n t s'
  live : ∀ env L R b n t s, Inv env L R b n t s →
    L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a) ∧
    ∀ e ∈ L, e.1.toNat + e.2 ≤ 2 ^ 48 ∧
      ∀ a, InRange e.1 e.2 a → IsRw s.mem a ∧ ¬ env.others a ∧ ¬ InImage a

structure ErrF (prog : Program)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) : Prop where
  frame : ∀ env O Q s s', EInv env O Q s → ErrFrame O s s' → EInv env O Q s'

end XClr
end

section
-- module Solutions.XClr.XQ789.Compose
/-!
# M13, M14 (and M16's method calls): `ApiPost` from the callees' posts, session-13 bundles (q789)

Port of q780's `Solutions/Q780/Compose.lean` to the shared environment. The glue's run, entered at
`s₀` with `ApiPre`, is its own instructions and leaf calls (bytes change only in its write set `GW`:
the stack below the entry `sp`, the outputs and the cells; no mapping, no OS state, no thread
pointer: `Quiet`), with at most one `ERR_put_error` (`ErrCallPost` and the `EnvKept` of its
`CtCallOut`). q780 needed three repair hypotheses (C: the put keeps its own blocks' mappings,
D: `errno` in `others`, E: `others` off `libc`). Here none: the session-13 bundles give them.
Results: `apiPost_quiet`, `apiPost_put` (with `ObjKept`), `errCallPre_of`, and `envKept` of both
paths.
-/

open Arm64 ChachaPolyCt

namespace XQ789

/-! ## Layout facts -/

/-! ## Quiet segments -/

/-- The glue's write set: the stack below the entry `sp`, its outputs and its cells. -/
noncomputable def GW (p : ApiArgs) (sh : Shape) (s₀ : State) (a : BitVec 64) : Prop :=
  stackBelow p.stackLo s₀.sp a ∨ ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a

/-- Own steps and leaf calls: bytes change only in `W`; mappings, OS state, thread pointer kept. -/
noncomputable def Quiet (W : BitVec 64 → Prop) (s₀ s : State) : Prop :=
  MemFrame W s₀ s ∧ PermKept (fun _ => True) s₀ s ∧ s.os = s₀.os ∧ s.tpidrEl0 = s₀.tpidrEl0

end XQ789
end

section
-- module Solutions.XClr.XQ789.Fw.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ789

/-! ## Instruction fetch from `ImageLoaded` -/

/-- The code segment as `m` holds it. -/
noncomputable def Code (m : Memory) : Prop :=
  ∀ i, i < 0xe000 → m.perm (0x1001000#64 + BitVec.ofNat 64 i) = some ⟨true, false, true⟩ ∧
    m.read8 (0x1001000#64 + BitVec.ofNat 64 i) = scriptElfAt i

/-- The instruction word at file offset `o` of the code segment. -/
noncomputable def word (o : Nat) : BitVec 32 :=
  scriptElfAt (o + 3) ++ scriptElfAt (o + 2) ++ scriptElfAt (o + 1) ++ scriptElfAt o

end XQ789
end

section
-- module Solutions.XClr.XQ789.Fw.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace XQ789

/-- `n` writable bytes at `a`. -/
noncomputable def RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

/-- `x` is not among the `n` bytes at `a`. -/
noncomputable def Off (x a : BitVec 64) (n : Nat) : Prop := n ≤ (x - a).toNat


/-- The `k` bytes at `x` are apart from the `n` bytes at `a`. -/
noncomputable def Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < k → Off (x + BitVec.ofNat 64 i) a n

end XQ789

/-! ## The environment (`EnvOk`) along a frame -/
end

section
-- module Solutions.XClr.XQ789.Fw.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace XQ789

noncomputable def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

noncomputable def Good (S : Bool → State) : Prop :=
  ∀ b, Code (S b).mem ∧ (S b).status = .Running ∧ (S b).dit = true

/-- The stop of `StaysNested`: the call's return, `sp` above the entry `sp`, or `pc` in `main`. -/
noncomputable def NStop (t u : State) : Prop := CallStop t u ∨ t.sp.toNat < u.sp.toNat ∨ InMain u.pc

/-- q782: the runs stop at `NStop` (so `StaysNested` follows), given that the current states have
`sp` at or below the entry `sp`, and end at the call's return. -/
noncomputable def Reach (k : State → State) (s₀ S : Bool → State) (Q : (Bool → State) → Prop) : Prop :=
  (∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat) →
  ∃ (tr : Bool → List Effect) (S' : Bool → State), (∀ b, RunTo (kernelProgram k) (NStop (s₀ b)) (S b) (S' b) (tr b)) ∧
    (∀ b, CallStop (s₀ b) (S' b)) ∧ ctTraceEquiv (tr false) (tr true) ∧ Q S'

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

/-- The value a load of width `w` writes to its register. -/
noncomputable def ldVal (w : Width) (x : BitVec 64) : BitVec 64 :=
  match w with
  | .W32 => (x.truncate 32).zeroExtend 64
  | .W64 => x

end XQ789
end

section
-- module Solutions.XClr.XQ789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ789.SealErr

/-- All bytes of `[a, a + n)` are in `A`. -/
noncomputable def InSet (A : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → A (a + BitVec.ofNat 64 i)

/-- `m'` is `m` with some writable bytes of `A` overwritten. -/
structure Wrote (A : BitVec 64 → Prop) (m m' : Memory) : Prop where
  perm : ∀ x, m'.perm x = m.perm x
  vm : ∀ x, m'.vmMeta x = m.vmMeta x
  rd : ∀ x, ¬ A x → m'.read8 x = m.read8 x

/-! ## Readable loads -/

/-! ## Instructions -/

/-! ## Frame slots -/

end XQ789.SealErr
end

section
-- module Solutions.XClr.XQ789.SealErrPre
/-!
# q789 seal error path: from the wrapper's entry to the static's `cmp x4, x25`

Both runs execute the wrapper `aead_chacha20_poly1305_sealv` (frame, the tag length byte, the
two stack arguments, the call) and the static `chacha20_poly1305_sealv`'s prologue (frame, the
callee-saved registers, `sp` aligned to 64, `tag_len` reloaded into `x25`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ789.SealErr

/-- The static's `sp` after `and sp, x9, #~0x3f`, with `b2` its frame base. -/
noncomputable def sp3 (b2 : BitVec 64) : BitVec 64 := (b2 - 864#64) &&& 0xffffffffffffffc0#64

end XQ789.SealErr
end

section
-- module Solutions.XClr.XQ791.SealAsm1Base
/-!
# q791 `seal_asm1_chacha`: instruction and memory lemmas

Execution lemmas for the instructions of the assembly-kernel success path of
`chacha20_poly1305_sealv` that the error paths (q789) did not use (`mov xd, xm`, `cbz`/`cbnz`
taken, `ldp`/`stp` of `q` registers, loads from readable memory), and byte-level memory facts.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr

/-! ## Execution -/

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Memory -/

/-- `n` zero bytes at `a`. -/
noncomputable def Zero (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → m.read8 (a + BitVec.ofNat 64 i) = 0#8

/-! ## Conditions -/

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.SealAsm1Call
/-!
# q791 `seal_asm1_chacha`: the invariant between the static's prologue and epilogue, leaf calls

`Gen p s b2 X`: the facts every state of the path keeps from the method's entry states `s` (frame
slots, `x25 = tag_len`, `x29`, `sp`, memory written only in the method's write set `GW`, the
mappings, the OS state and the thread pointer kept, the low halves of `v8`–`v15` kept), with the
two runs agreeing on `FPSR`, the exclusive-failure schedule and `x31`. `reach_leaf` runs a leaf
call (`PlainCall`) in lockstep from a `Gen` state and gives a `Gen` state at its return.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr

/-- The secrets at a leaf call: everything except the argument registers `pr` (with `x30`) and the
memory `pm`; `x31` as the caller's. -/
noncomputable def callSec (p : ApiArgs) (pr : BitVec 5 → Prop) (pm : BitVec 64 → Prop) : Secrets where
  regs i := (i = 31#5 ∧ p.sec.regs 31) ∨ (i ≠ 31#5 ∧ ¬ pr i)
  vlo _ := True
  vhi _ := True
  flags := True
  mem a := ¬ pm a

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.SealAsm1Branch
/-!
# q791 `seal_asm1_chacha`: from the checks to the key load (0x1003c7c)

Both checks pass (`max_out_tag_len ≥ tag_len`, `nonce_len = 12`); `ldp x19, x20, [x29, #96]`
loads the AD array and its length. With no iovec, `cbz x2` goes to 0x1003c48 (`x23`, `x22`,
`stp x5, x3, [sp, #96]`, `b.cc` on one AD chunk at most); with one, the length sum loop runs, the
sum is below `2^38 - 64` (`b.cc` to 0x1003c60), and neither `b.hi` (more than two iovecs, more
than one AD chunk) is taken. Both reach 0x1003c7c (`AtKey`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr

/-- At 0x1003c7c, described from the state `V` at `cmp x4, x25`. -/
structure AtKey (p : ApiArgs) (b2 : BitVec 64) (V W : Bool → State) : Prop where
  pc : ∀ b, (W b).pc = 0x1003c7c#64
  regs : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 19#5 → i ≠ 20#5 →
    i ≠ 22#5 → i ≠ 23#5 → (W b).regs.read i = (V b).regs.read i
  x19 : ∀ b, (W b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (W b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length
  mem : ∀ b, (W b).mem = ((V b).mem.write64 (sp3 b2 + BitVec.ofNat 64 96) p.cell).write64
    (sp3 b2 + BitVec.ofNat 64 96 + 8#64) p.tag.1
  vregs : ∀ b, (W b).vregs = (V b).vregs
  sp : ∀ b, (W b).sp = (V b).sp
  st : ∀ b, (W b).status = (V b).status
  dit : ∀ b, (W b).dit = (V b).dit
  tp : ∀ b, (W b).tpidrEl0 = (V b).tpidrEl0
  fpsr : ∀ b, (W b).fpsr = (V b).fpsr
  excl : ∀ b, (W b).exclFails = (V b).exclFails
  os : ∀ b, (W b).os = (V b).os

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.SealAsm1Key
/-!
# q791 `seal_asm1_chacha`: the key copy and the nonce `memmove` (0x1003c7c → 0x1003ca4)

`ldp q0, q1, [x0]` loads the key from the context, `str wzr, [sp, #0x290]` zeroes the counter,
`stp q0, q1, [sp, #0x270]` stores the key in the data block, and `memmove(sp + 0x294, nonce, 12)`
copies the nonce.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr

section
variable {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64}

/-- Frame facts kept to the end: the saved `out_tag_len` cell and tag pointer. -/
structure Loc (p : ApiArgs) (b2 : BitVec 64) (m : Memory) : Prop where
  o96 : m.read64 (sp3 b2 + BitVec.ofNat 64 96) = p.cell
  o104 : m.read64 (sp3 b2 + BitVec.ofNat 64 104) = p.tag.1

end

/-- The public argument registers of a leaf call (and `x30`). -/
noncomputable def pr3 (i : BitVec 5) : Prop := i.toNat ≤ 2 ∨ i = 30#5

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.SealAsm1Kern
/-!
# q791 `seal_asm1_chacha`: the kernel call (0x10040e4 → 0x10041d4)

`add x5, sp, #0x270; bl chacha20_poly1305_seal` with the iovec's buffers (or zeros) in `x0`–`x2`
and the AD chunk (or zeros) in `x3`, `x4`; then `b 0x10041d4`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr

/-- The kernel's public argument registers (and `x30`). -/
noncomputable def pk (i : BitVec 5) : Prop := i.toNat ≤ 5 ∨ i = 30#5

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.GSealBase
/-!
# q791 generic seal framework: the static `chacha20_poly1305_sealv` from its own entry

Both seal methods (`aead_chacha20_poly1305_sealv` at 0x1003b04 and
`aead_xchacha20_poly1305_sealv` at 0x1004878) call the same static `chacha20_poly1305_sealv`
(0x1003b64). The ChaCha20 slices are written from the ChaCha20 method's entry; here the static's
paths are stated ONCE from the static's entry `T`, generic in the caller's frame:

* `s` — the method's entry pair (kept for `ApiPre`, `GW`, the secrets and the final `apiSecOut`);
* `T` — the static's entry pair (pc 0x1003b64), `b2` its frame base (`(T b).sp = b2 + 96`),
  `fs` the distance from `b2` to the method's entry `sp` (144 for ChaCha20, 272 for XChaCha20);
* `K` (`x0`), `N` (`x6`), `nl` (`x7`): the key pointer, the nonce pointer and the nonce length
  the static is given; `R` (`x30`): its return address.

`StaticPre` is what holds at `T`; `StaticOut … ok w V` is what holds at the static's return `R`
(continuation-passing: a static path proves `Reach k s T Q` from
`∀ w V, StaticOut … ok w V → Reach k s V Q`). `StaticOut` carries the method's final obligations
in a form independent of the wrapper's epilogue: `post` gives `ApiPost`/`ObjKept`/`EnvKept` for any
state that agrees with `V` in memory, OS state and thread pointer and returns from the method
(`AbiReturn`), `low` the low equivalence at the method's output secrets with `x1`–`x30` secret
(the wrapper restores `x19`–`x30` from its frame), `top` the wrapper's frame `[T.sp, s.sp)`
untouched.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.GSeal

open XQ789 XQ789.SealErr XQ791.SealAsm1

/-- The secrets at the static's entry: the caller's, the scratch registers `x8`–`x18`, the SIMD
registers except the low halves of `v8`–`v15`, the flags, and the stack below the method's entry
`sp` (`top`). -/
noncomputable def staticSec (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i ∨ (8 ≤ i.toNat ∧ i.toNat ≤ 18)
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ stackBelow p.stackLo top a

/-- The secrets at the static's return: those of `apiSecOut` with every register but `x0` (and
`x31`) secret. -/
noncomputable def outSec (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i ∨ (1 ≤ i.toNat ∧ i.toNat ≤ 30)
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ (∃ x ∈ (glueSealShape p).outs, InBuf x a) ∨ stackBelow p.stackLo top a ∨
    CtxObj p.q a

/-- What holds at the static's entry `T` (pc 0x1003b64), for a seal method entered at `s`. -/
structure StaticPre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s T : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N R : BitVec 64) (nl : Nat) : Prop where
  -- the method's entry
  envOk : ∀ b, EnvOk (s b)
  dit0 : ∀ b, (s b).dit = true
  api : ∀ b, ApiPre HInv EInv env p (glueSealShape p) (s b)
  glue : ∀ b, GluePre p (s b)
  ra : ∀ b, (s b).regs.read 30 = 0x1005660#64
  low0 : LowEq p.sec (s false) (s true)
  sp0 : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 fs
  fs1 : 120 ≤ fs
  fs2 : fs ≤ 272
  al : b2.toNat % 16 = 0
  lo : p.stackLo.toNat + 24304 ≤ b2.toNat
  -- the static's entry
  good : Good T
  il : ∀ b, ImageLoaded (T b)
  pc : ∀ b, (T b).pc = 0x1003b64#64
  sp : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96
  mem : ∀ b, Wrote (stackBelow p.stackLo (s b).sp) (s b).mem (T b).mem
  os : ∀ b, (T b).os = (s b).os
  tp : ∀ b, (T b).tpidrEl0 = (s b).tpidrEl0
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((T b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  x0 : ∀ b, (T b).regs.read 0#5 = K
  x1 : ∀ b, (T b).regs.read 1#5 = p.iovAt
  x2 : ∀ b, (T b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length
  x3 : ∀ b, (T b).regs.read 3#5 = p.tag.1
  x4 : ∀ b, (T b).regs.read 4#5 = BitVec.ofNat 64 p.tag.2
  x5 : ∀ b, (T b).regs.read 5#5 = p.cell
  x6 : ∀ b, (T b).regs.read 6#5 = N
  x7 : ∀ b, (T b).regs.read 7#5 = BitVec.ofNat 64 nl
  x30 : ∀ b, (T b).regs.read 30#5 = R
  a0 : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 96) = p.advAt
  a8 : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 104) = BitVec.ofNat 64 p.adv.length
  a16 : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 112) = BitVec.ofNat 64 p.tagLen
  low : LowEq (staticSec p (s false).sp) (T false) (T true)
  -- the key and the nonce the static is given (for the success paths)
  nlb : nl ≤ 2 ^ 48
  key : ∀ b (i : Nat), i < 32 → IsReadable (T b).mem (K + BitVec.ofNat 64 i)
  keyIn : ∀ b (i : Nat), i < 32 → ¬ GW p (glueSealShape p) (s b) (K + BitVec.ofNat 64 i) ∨
    InRange (b2 + BitVec.ofNat 64 96) (fs - 96) (K + BitVec.ofNat 64 i)
  nonce : ∀ b (i : Nat), i < nl → IsReadable (T b).mem (N + BitVec.ofNat 64 i)
  nonceIn : ∀ b (i : Nat), i < nl → ¬ GW p (glueSealShape p) (s b) (N + BitVec.ofNat 64 i) ∨
    InRange (b2 + BitVec.ofNat 64 96) (fs - 96) (N + BitVec.ofNat 64 i)

/-- What holds at the static's return (pc `R = (T b).x30`), with verdict `ok` and the error
queue's public outcome `w`. -/
structure StaticOut (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s T : Bool → State) (ok : Bool) (w : Live × List (BitVec 32)) (V : Bool → State) : Prop where
  good : Good V
  il : ∀ b, ImageLoaded (V b)
  pc : ∀ b, (V b).pc = (T b).regs.read 30#5
  sp : ∀ b, (V b).sp = (T b).sp
  hi : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 → (V b).regs.read i = (T b).regs.read i
  x0 : ∀ b, (V b).regs.read 0#5 = if ok then 1#64 else 0#64
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((V b).vregs.read i).extractLsb' 0 64 = ((T b).vregs.read i).extractLsb' 0 64
  low : LowEq (outSec p (s false).sp) (V false) (V true)
  top : ∀ b (a : BitVec 64), (T b).sp.toNat ≤ a.toNat → a.toNat < (s b).sp.toNat →
    (V b).mem.read8 a = (T b).mem.read8 a ∧ (V b).mem.perm a = (T b).mem.perm a ∧
      (V b).mem.vmMeta a = (T b).mem.vmMeta a
  post : ∀ b (X : State), X.mem = (V b).mem → X.os = (V b).os → X.tpidrEl0 = (V b).tpidrEl0 →
    AbiReturn (s b) X →
    ApiPost HInv EInv env p (glueSealShape p) [] w (s b) X ∧ ObjKept p.q (s b) X ∧
      EnvKept (s b) X
  cell : ok = true → ∀ b, readLe (V b).mem p.cell 8 = p.tagLen

end XQ791.GSeal
end

section
-- module Solutions.XClr.XQ791.GSealErrPre
/-!
# q791 generic seal: the static's prologue and its first two checks, from the static's entry

```
0x1003b64  stp  x29, x30, [sp, #-96]!
0x1003b68  sub  x9, sp, #0x360
0x1003b6c  stp  x28, x27, [sp, #16]
0x1003b70  mov  x29, sp
0x1003b74  stp  x26, x25 / x24, x23 / x22, x21 / x20, x19 at sp + 32 .. 80
0x1003b84  and  sp, x9, #~0x3f
0x1003b88  ldr  x25, [x29, #112]          (the tag length, the third stack argument)
0x1003b8c  cmp  x4, x25; b.cs 0x1003bb0    (max_out_tag_len < tag_len: put(103, 124))
0x1003bb0  cmp  x7, #12; b.ne 0x1003c08    (nonce_len ≠ 12: put(121, 128))
```

A copy of `XQ789.SealErr.prologue`'s second half and of `XQ789.SealErr.branches`, relative to the
static's entry pair `T` (the frame slots hold `T`'s registers).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.GSeal

open XQ789 XQ789.SealErr XQ791.SealAsm1

/-- The static's frame slots at `b2 + o`, holding the registers of its entry state `T`. -/
structure GSlots (T : State) (b2 : BitVec 64) (m : Memory) : Prop where
  o0 : m.read64 (b2 + BitVec.ofNat 64 0) = T.regs.read 29#5
  o8 : m.read64 (b2 + BitVec.ofNat 64 8) = T.regs.read 30#5
  o16 : m.read64 (b2 + BitVec.ofNat 64 16) = T.regs.read 28#5
  o24 : m.read64 (b2 + BitVec.ofNat 64 24) = T.regs.read 27#5
  o32 : m.read64 (b2 + BitVec.ofNat 64 32) = T.regs.read 26#5
  o40 : m.read64 (b2 + BitVec.ofNat 64 40) = T.regs.read 25#5
  o48 : m.read64 (b2 + BitVec.ofNat 64 48) = T.regs.read 24#5
  o56 : m.read64 (b2 + BitVec.ofNat 64 56) = T.regs.read 23#5
  o64 : m.read64 (b2 + BitVec.ofNat 64 64) = T.regs.read 22#5
  o72 : m.read64 (b2 + BitVec.ofNat 64 72) = T.regs.read 21#5
  o80 : m.read64 (b2 + BitVec.ofNat 64 80) = T.regs.read 20#5
  o88 : m.read64 (b2 + BitVec.ofNat 64 88) = T.regs.read 19#5

/-- What holds between the static's prologue and the call to `ERR_put_error`, relative to the
static's entry `T` (`x19`, `x20` not kept: the "too large" path loads them). -/
structure GFr (T : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (V : Bool → State) : Prop where
  good : Good V
  il : ∀ b, ImageLoaded (V b)
  sp : ∀ b, (V b).sp = sp3 b2
  st : ∀ b, (V b).status = (T b).status
  dit : ∀ b, (V b).dit = (T b).dit
  tp : ∀ b, (V b).tpidrEl0 = (T b).tpidrEl0
  fpsr : ∀ b, (V b).fpsr = (T b).fpsr
  excl : ∀ b, (V b).exclFails = (T b).exclFails
  os : ∀ b, (V b).os = (T b).os
  vregs : ∀ b, (V b).vregs = (T b).vregs
  keep : ∀ b (i : BitVec 5), 21 ≤ i.toNat → i.toNat ≤ 28 → i ≠ 25#5 →
    (V b).regs.read i = (T b).regs.read i
  x25 : ∀ b, (V b).regs.read 25#5 = BitVec.ofNat 64 tl
  x29 : ∀ b, (V b).regs.read 29#5 = b2 + BitVec.ofNat 64 0
  mem : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 96)) (T b).mem (V b).mem
  slot : ∀ b, GSlots (T b) b2 (V b).mem
  x31 : ∀ b, (V b).regs.read 31#5 = (T b).regs.read 31#5

/-- At `cmp x4, x25` (0x1003b8c): the argument registers and `x19`, `x20` are still `T`'s. -/
structure GMid0 (T : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (V : Bool → State) : Prop where
  fr : GFr T lo b2 tl V
  pc : ∀ b, (V b).pc = 0x1003b8c#64
  lo8 : ∀ b (i : BitVec 5), i.toNat ≤ 7 → (V b).regs.read i = (T b).regs.read i
  x19 : ∀ b, (V b).regs.read 19#5 = (T b).regs.read 19#5
  x20 : ∀ b, (V b).regs.read 20#5 = (T b).regs.read 20#5

end XQ791.GSeal
end

section
-- module Solutions.XClr.XQ791.GSealAsm1Call
/-!
# q791 generic seal, assembly-kernel path (`gseal_asm1`): the invariant and leaf calls

Generic copy of `SealAsm1Call` (and of the frame lemmas of `SealAsm1Key`), relative to the
method's entry pair `s` (for `GW`, the mappings, the OS state, the thread pointer, `v8`–`v15`)
and to the static's entry pair `Te` (frame slots `GSlots`, the caller's frame
`[b2 + 96, b2 + fs)` kept), with `fs` the distance from the static's frame base `b2` to the
method's entry `sp` (`144` in `SealAsm1`).

`GGen p s Te b2 fs X`: what every state of the path keeps. Own writes and leaf calls avoid the
whole `[b2, b2 + fs)` (`GGA`), which keeps both the static's saved registers and the caller's
frame (stack arguments, and for XChaCha20 the subkey and the derived nonce).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ791.SealAsm1 XQ791.GSeal

/-- Facts about the method's entry states, generic in the caller's frame size `fs`. -/
structure GHyp (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (fs : Nat) : Prop where
  sp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 fs
  ra : ∀ b, (s b).regs.read 30 = 0x1005660#64
  al : b2.toNat % 16 = 0
  lo : p.stackLo.toNat + 24304 ≤ b2.toNat
  h48 : b2.toNat + fs ≤ 2 ^ 48
  fs1 : 120 ≤ fs
  fs2 : fs ≤ 272
  env : ∀ b, EnvOk (s b)
  stk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a → IsRw (s b).mem a ∧ ¬ InImage a
  gwI : ∀ b a, GW p (glueSealShape p) (s b) a → ¬ InImage a
  low : LowEq p.sec (s false) (s true)

/-- What every state of the path keeps. -/
structure GGen (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (X : Bool → State) :
    Prop where
  good : Good X
  il : ∀ b, ImageLoaded (X b)
  sp : ∀ b, (X b).sp = sp3 b2
  mem : ∀ b, Wrote (GW p (glueSealShape p) (s b)) (s b).mem (X b).mem
  os : ∀ b, (X b).os = (s b).os
  tp : ∀ b, (X b).tpidrEl0 = (s b).tpidrEl0
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((X b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  fpsr : (X false).fpsr = (X true).fpsr
  excl : (X false).exclFails = (X true).exclFails
  x31 : ¬ p.sec.regs 31 → (X false).regs.read 31 = (X true).regs.read 31
  slot : ∀ b, GSlots (Te b) b2 (X b).mem
  top : ∀ b a, InRange b2 fs a → ¬ InRange b2 96 a → (X b).mem.read8 a = (Te b).mem.read8 a
  x29 : ∀ b, (X b).regs.read 29#5 = b2 + BitVec.ofNat 64 0
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

/-- The write set of our own frame stores: written bytes, away from `[b2, b2 + fs)`. -/
noncomputable abbrev GGA (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (fs : Nat) (b : Bool) (a : BitVec 64) :
    Prop :=
  GW p (glueSealShape p) (s b) a ∧ ¬ InRange b2 fs a

end XQ791.GSeal.Asm1
end

section
-- module Solutions.XClr.XQ791.GSealAsm1Key
/-!
# q791 generic seal, assembly-kernel path: the key copy and the nonce `memmove`
(0x1003c7c → 0x1003ca4)

Generic copy of `SealAsm1.keySeg`: `ldp q0, q1, [x0]` loads the key from `K` (only readability
is needed: the static reads the key bytes once, here, and never writes them), the nonce is copied
from `N` (12 bytes; off the stack below `sp3`, below `2^64` without wrapping).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ791.SealAsm1 XQ791.GSeal

/-- After the nonce copy (0x1003ca4). -/
structure GAtA (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (T : Bool → State) :
    Prop where
  gen : GGen p s Te b2 fs T
  pc : ∀ b, (T b).pc = 0x1003ca4#64
  loc : ∀ b, Loc p b2 (T b).mem
  z656 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 656) 4
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (T b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (T b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length

end XQ791.GSeal.Asm1
end

section
-- module Solutions.XClr.XQ791.GSealAsm1Kern
/-!
# q791 generic seal, assembly-kernel path: the kernel call (0x10040e4 → 0x10041d4)

Generic copy of `SealAsm1.kcall`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ791.SealAsm1 XQ791.GSeal

/-- After the kernel (0x10041d4). -/
structure GAtB (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (T : Bool → State) :
    Prop where
  gen : GGen p s Te b2 fs T
  pc : ∀ b, (T b).pc = 0x10041d4#64
  loc : ∀ b, Loc p b2 (T b).mem

end XQ791.GSeal.Asm1
end

section
-- module Solutions.XClr.XQ791.GSealAsm1Mid
/-!
# q791 generic seal, assembly-kernel path: from the nonce copy to the kernel call
(0x1003ca4 → 0x10040e4)

Generic copy of `SealAsm1Mid` (`adSeg`, `midSeg`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ791.SealAsm1 XQ791.GSeal

/-- A caller buffer: below `2^48`, off the stack below the method's entry `sp`. -/
noncomputable def GCBuf (p : ApiArgs) (b2 : BitVec 64) (fs : Nat) (x : Buf) : Prop :=
  x.1.toNat + x.2 ≤ 2 ^ 48 ∧ ∀ a, InBuf x a → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a

/-- What the kernel call needs of the iovec `v`. -/
structure GIovOk (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (fs : Nat) (v : Iovec) : Prop where
  ci : GCBuf p b2 fs (v.2.1, v.2.2)
  co : GCBuf p b2 fs (v.1, v.2.2)
  rd : ∀ b a, InBuf (v.2.1, v.2.2) a → IsReadable (s b).mem a
  rw : ∀ b a, InBuf (v.1, v.2.2) a → IsRw (s b).mem a
  gw : ∀ b a, InBuf (v.1, v.2.2) a → GW p (glueSealShape p) (s b) a
  sd : SameOrDisjoint (v.1, v.2.2) (v.2.1, v.2.2)
  n : v.2.2 < 2 ^ 38 - 64

/-- What the kernel call needs of the AD chunk `a`. -/
structure GAdOk (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (fs : Nat) (a : Buf) : Prop where
  c : GCBuf p b2 fs a
  rd : ∀ b x, InBuf a x → IsReadable (s b).mem x
  n : a.2 < 2 ^ 63

end XQ791.GSeal.Asm1
end

section
-- module Solutions.XClr.XQ791.GSealAsm1Tail
/-!
# q791 generic seal, assembly-kernel path: the tag copy, `*out_tag_len`, the static's epilogue
(0x10041d4 → `ret` 0x1003c44)

Generic copy of `SealAsm1Tail` (`fin0`, `tailSeg`), and `gepilogue1`: `GSeal.gepilogue` from
0x1003c28 (no `mov w0, wzr`), keeping `x0`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ791.SealAsm1 XQ791.GSeal

/-- The static's return state's description, from the put's return state `P`. -/
structure GFin1 (T P V : Bool → State) : Prop where
  mem : ∀ b, (V b).mem = (P b).mem
  st : ∀ b, (V b).status = (P b).status
  vregs : ∀ b, (V b).vregs = (P b).vregs
  tp : ∀ b, (V b).tpidrEl0 = (P b).tpidrEl0
  fpsr : ∀ b, (V b).fpsr = (P b).fpsr
  dit : ∀ b, (V b).dit = (P b).dit
  excl : ∀ b, (V b).exclFails = (P b).exclFails
  os : ∀ b, (V b).os = (P b).os
  sp : ∀ b, (V b).sp = (T b).sp
  pc : ∀ b, (V b).pc = (T b).regs.read 30#5
  x31 : ∀ b, (V b).regs.read 31#5 = (P b).regs.read 31#5
  x0 : ∀ b, (V b).regs.read 0#5 = (P b).regs.read 0#5
  hi : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 → (V b).regs.read i = (T b).regs.read i

/-- At the static's epilogue (0x1003c28), returning 1. -/
structure GEndSt (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (E : Bool → State) :
    Prop where
  gen : GGen p s Te b2 fs E
  pc : ∀ b, (E b).pc = 0x1003c28#64
  x0 : ∀ b, (E b).regs.read 0#5 = 1#64
  cell : ∀ b, ∃ M, Wrote (GW p (glueSealShape p) (s b)) (s b).mem M ∧
    (E b).mem = M.write64 p.cell (BitVec.ofNat 64 p.tagLen)

end XQ791.GSeal.Asm1
end

section
-- module Solutions.XClr.XQ791.XSealBP
/-!
# q791 Blueprint: M13 (`GlueSealOk`), XChaCha20 method

`aead_xchacha20_poly1305_sealv` (0x1004878) opens a 176-byte frame (`sub sp, sp, #0xb0`; `x29`,
`x30`, `x19`–`x27` saved), checks `nonce_len (x7) = 24` (`cmp x7, #0x18` at 0x100487c, `b.ne` at
0x100489c). On failure it calls `ERR_put_error(30, 0, 121, file, 244)` at 0x1004928 (return
0x100492c) and returns 0. Otherwise it derives the subkey with `CRYPTO_hchacha20(sp + 0x30,
ctx + 8, nonce)` (0x10048cc, return 0x10048d0), builds the 12-byte nonce `0^4 ‖ nonce[16..24)` at
`sp + 0x24`, copies the stack arguments (AD array, AD count, the context's tag length) to
`sp + 0/8/16`, and calls the static `chacha20_poly1305_sealv` (0x1004908, return 0x100490c) with
`x0 = sp + 0x30`, `x6 = sp + 0x24`, `x7 = 12`. Both paths meet at 0x1004930 and return through the
epilogue.

With `b2 = (s b).sp - 272` (the static's frame base, so the wrapper's `sp` is `b2 + 96`), the
static is entered in `XQ791.GSeal.StaticPre … s T b2 272 (b2 + 144) (b2 + 132) 0x100490c 12`; the
XChaCha20 method is assembled from any static path by `XQ791.XSeal.xseal_of_static`.

This file states the XChaCha20 precondition, the three error paths of this wave (proved in
`XSealErr.lean`) and, for the next wave, the static's three success paths as generic slices.
-/

open Arm64 ChachaPolyCt

namespace XQ791

/-- The precondition of M13's `CtCallOut`, for the XChaCha20 method, at `s` (`XQ789.SealPre` with
`.xchacha`). -/
noncomputable def XSealPre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : State) : Prop :=
  EnvOk s ∧ s.dit = true ∧ s.sp.toNat % 16 = 0 ∧
    s.regs.read 30 ∈ returnSites (glueSealAddr .xchacha) ∧
    (ApiPre HInv EInv env p (glueSealShape p) s ∧ p.ae = .xchacha ∧ GluePre p s)

end XQ791

/-! ## Next wave: the static's success paths, generic in the caller's frame

Each is a copy of the ChaCha20 slice (`SealAsm1*`, `SealAsm2*`, `SealC*`) cut at the static's entry
(0x1003b64) and its `ret` (0x1003c44), with `T` for the static's entry pair: `(s b)` → `(T b)` in
the saved-register slots and `keep`, `144` → `fs`, the key `q + 8` → `K`, the nonce `nonce.1` →
`N` (12 bytes, `nl = 12`). Each must provide, at the static's return `R`, a
`StaticOut … true w V` with `w = (p.L, p.Q)` as the ChaCha20 success paths' (`apiPost_quiet`):
`x0 = 1`; `x19`–`x30`, `sp`, the low halves of `v8`–`v15` as at `T`; the wrapper's frame
`[T.sp, s.sp)` untouched; `low` at `GSeal.outSec`; `post` for every state agreeing with `V` in
memory, OS state and thread pointer that returns from the method; `cell` (`*out_tag_len =
tag_len`). The key and nonce bytes come from `StaticPre.key`/`keyIn`/`nonce`/`nonceIn` (readable;
outside the method's write set or inside the wrapper's frame `[b2 + 96, b2 + fs)`, which the static
does not write). -/
end

section
-- module Solutions.XClr.XQ791.XSealPro
/-!
# q791 XChaCha20 seal: the wrapper's prologue and the nonce-length branch

```
0x1004878  sub  sp, sp, #0xb0
0x100487c  cmp  x7, #0x18
0x1004880  stp  x29, x30, [sp, #0x50]
0x1004884  add  x29, sp, #0x50
0x1004888  str  x27, [sp, #0x60]
0x100488c  stp  x26, x25, [sp, #0x70]
0x1004890  stp  x24, x23, [sp, #0x80]
0x1004894  stp  x22, x21, [sp, #0x90]
0x1004898  stp  x20, x19, [sp, #0xa0]
0x100489c  b.ne 0x1004910
0x1004910  nop; adr x3, 0x10002c6; mov w0, #30; mov w1, wzr; mov w2, #121; mov w4, #244
0x1004928  bl   ERR_put_error
```

`b2` is the static's frame base: the method's entry `sp` is `b2 + 272`, the wrapper's `sp` after
`sub sp, sp, #0xb0` is `b2 + 96`, its saved registers lie at `b2 + 176` … `b2 + 272`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr

/-- The wrapper's saved registers. -/
structure XWSlots (s : State) (b2 : BitVec 64) (m : Memory) : Prop where
  o176 : m.read64 (b2 + BitVec.ofNat 64 176) = s.regs.read 29#5
  o184 : m.read64 (b2 + BitVec.ofNat 64 184) = s.regs.read 30#5
  o192 : m.read64 (b2 + BitVec.ofNat 64 192) = s.regs.read 27#5
  o208 : m.read64 (b2 + BitVec.ofNat 64 208) = s.regs.read 26#5
  o216 : m.read64 (b2 + BitVec.ofNat 64 216) = s.regs.read 25#5
  o224 : m.read64 (b2 + BitVec.ofNat 64 224) = s.regs.read 24#5
  o232 : m.read64 (b2 + BitVec.ofNat 64 232) = s.regs.read 23#5
  o240 : m.read64 (b2 + BitVec.ofNat 64 240) = s.regs.read 22#5
  o248 : m.read64 (b2 + BitVec.ofNat 64 248) = s.regs.read 21#5
  o256 : m.read64 (b2 + BitVec.ofNat 64 256) = s.regs.read 20#5
  o264 : m.read64 (b2 + BitVec.ofNat 64 264) = s.regs.read 19#5

/-- After the prologue (at `pcv`, 0x100489c or 0x10048a0): the flags of `cmp x7, #0x18`. -/
structure XPro (s : Bool → State) (lo b2 : BitVec 64) (nl : Nat) (pcv : BitVec 64)
    (U : Bool → State) : Prop where
  good : Good U
  il : ∀ b, ImageLoaded (U b)
  pc : ∀ b, (U b).pc = pcv
  sp : ∀ b, (U b).sp = b2 + BitVec.ofNat 64 96
  st : ∀ b, (U b).status = (s b).status
  dit : ∀ b, (U b).dit = (s b).dit
  tp : ∀ b, (U b).tpidrEl0 = (s b).tpidrEl0
  fpsr : ∀ b, (U b).fpsr = (s b).fpsr
  excl : ∀ b, (U b).exclFails = (s b).exclFails
  os : ∀ b, (U b).os = (s b).os
  vregs : ∀ b, (U b).vregs = (s b).vregs
  regs : ∀ b (i : BitVec 5), i ≠ 29#5 → (U b).regs.read i = (s b).regs.read i
  x29 : ∀ b, (U b).regs.read 29#5 = b2 + BitVec.ofNat 64 176
  flags : ∀ b, (U b).pstate =
    (AddWithCarry64 (BitVec.ofNat 64 nl) (~~~((0x018#12).zeroExtend 64)) true).snd
  mem : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 272)) (s b).mem (U b).mem
  slot : ∀ b, XWSlots (s b) b2 (U b).mem

end XQ791.XSeal
end

section
-- module Solutions.XClr.XQ791.XSealJoin
/-!
# q791 XChaCha20 seal: from the join 0x1004930 to the method's return, and the stop obligations

```
0x1004930  ldp  x20, x19, [sp, #0xa0]
0x1004934  ldr  x27, [sp, #0x60]
0x1004938  ldp  x22, x21, [sp, #0x90]
0x100493c  ldp  x24, x23, [sp, #0x80]
0x1004940  ldp  x26, x25, [sp, #0x70]
0x1004944  ldp  x29, x30, [sp, #0x50]
0x1004948  add  sp, sp, #0xb0
0x100494c  ret
```

Both paths of the method reach 0x1004930 with `w0` set: the static's return (`b 0x1004930` at
0x100490c) and the nonce-length error (`mov w0, wzr` at 0x100492c). `WOut` is what they bring;
`xjoin` runs the epilogue and discharges `XQ789.SealErrQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ791.GSeal XQ791.SealAsm1

/-- The stop state, from the join state `V`. -/
structure XFin (s V S' : Bool → State) : Prop where
  mem : ∀ b, (S' b).mem = (V b).mem
  st : ∀ b, (S' b).status = (V b).status
  vregs : ∀ b, (S' b).vregs = (V b).vregs
  tp : ∀ b, (S' b).tpidrEl0 = (V b).tpidrEl0
  fpsr : ∀ b, (S' b).fpsr = (V b).fpsr
  dit : ∀ b, (S' b).dit = (V b).dit
  excl : ∀ b, (S' b).exclFails = (V b).exclFails
  os : ∀ b, (S' b).os = (V b).os
  sp : ∀ b, (S' b).sp = (s b).sp
  pc : ∀ b, (S' b).pc = (s b).regs.read 30#5
  x31 : ∀ b, (S' b).regs.read 31#5 = (V b).regs.read 31#5
  x0 : ∀ b, (S' b).regs.read 0#5 = (V b).regs.read 0#5
  hi : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 → (S' b).regs.read i = (s b).regs.read i

end XQ791.XSeal
end

section
-- module Solutions.XClr.XQ791.XSealErrN
/-!
# q791 XChaCha20 seal, nonce-length error path (`xseal_err_nonce`)

From the prologue (`xprologue`) the two runs take `b.ne 0x1004910` on the public `nonce_len ≠ 24`,
set up `ERR_put_error(30, 0, 121, file, 244)`, call it at 0x1004928 (`reach_call` with
`XClr.ErrF.put`), set `w0 = 0` at 0x100492c and reach the join 0x1004930 (`WOut`), from which `xjoin`
returns. The verdict `glueSealOk` is false for a nonce that is not 24 bytes long. A copy of
`XQ791.XOpenErr.xopen_err_nonce` with the seal frame (176 bytes, `x27` saved) and the join.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ791.GSeal XQ791.SealAsm1

/-- What the XChaCha20 proofs use of the method's precondition, with `b2 = sp - 272`. -/
structure XHyp (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (b2 : BitVec 64) : Prop where
  envOk : ∀ b, EnvOk (s b)
  dit : ∀ b, (s b).dit = true
  ra : ∀ b, (s b).regs.read 30 = 0x1005660#64
  api : ∀ b, ApiPre HInv EInv env p (glueSealShape p) (s b)
  ae : p.ae = .xchacha
  glue : ∀ b, GluePre p (s b)
  sp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 272
  al : b2.toNat % 16 = 0
  lo : p.stackLo.toNat + 24304 ≤ b2.toNat
  h48 : b2.toNat + 272 ≤ 2 ^ 48
  stk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a →
    IsRw (s b).mem a ∧ ¬ InImage a ∧ env.others a

end XQ791.XSeal
end

section
-- module Solutions.XClr.XQ791.XSealSet
/-!
# q791 XChaCha20 seal: from the fall-through 0x10048a0 to `bl CRYPTO_hchacha20`

```
0x10048a0  mov  x19, x0
0x10048a4  ldp  x26, x25, [x29, #0x60]     ; the stack arguments (AD array, AD count)
0x10048a8  sub  x0, x29, #0x20             ; the subkey buffer sp + 0x30
0x10048ac  mov  x20, x1
0x10048b0  add  x1, x19, #0x8              ; the context's key
0x10048b4  mov  x21, x2
0x10048b8  mov  x2, x6                     ; the 24-byte nonce
0x10048bc  mov  x22, x5
0x10048c0  mov  x23, x4
0x10048c4  mov  x24, x3
0x10048c8  mov  x27, x6
0x10048cc  bl   CRYPTO_hchacha20
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ791.GSeal XQ791.SealAsm1

/-- At the entry of `CRYPTO_hchacha20` (return 0x10048d0). -/
structure XH (s : Bool → State) (lo b2 q : BitVec 64) (U : Bool → State) : Prop where
  good : Good U
  il : ∀ b, ImageLoaded (U b)
  pc : ∀ b, (U b).pc = 0x1004a18#64
  sp : ∀ b, (U b).sp = b2 + BitVec.ofNat 64 96
  st : ∀ b, (U b).status = (s b).status
  dit : ∀ b, (U b).dit = (s b).dit
  tp : ∀ b, (U b).tpidrEl0 = (s b).tpidrEl0
  fpsr : ∀ b, (U b).fpsr = (s b).fpsr
  excl : ∀ b, (U b).exclFails = (s b).exclFails
  os : ∀ b, (U b).os = (s b).os
  vregs : ∀ b, (U b).vregs = (s b).vregs
  mem : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 272)) (s b).mem (U b).mem
  slot : ∀ b, XWSlots (s b) b2 (U b).mem
  x0 : ∀ b, (U b).regs.read 0#5 = b2 + BitVec.ofNat 64 144
  x1 : ∀ b, (U b).regs.read 1#5 = q + 8#64
  x2 : ∀ b, (U b).regs.read 2#5 = (s b).regs.read 6#5
  x19 : ∀ b, (U b).regs.read 19#5 = q
  x20 : ∀ b, (U b).regs.read 20#5 = (s b).regs.read 1#5
  x21 : ∀ b, (U b).regs.read 21#5 = (s b).regs.read 2#5
  x22 : ∀ b, (U b).regs.read 22#5 = (s b).regs.read 5#5
  x23 : ∀ b, (U b).regs.read 23#5 = (s b).regs.read 4#5
  x24 : ∀ b, (U b).regs.read 24#5 = (s b).regs.read 3#5
  x25 : ∀ b, (U b).regs.read 25#5 = (s b).mem.read64 (b2 + BitVec.ofNat 64 280)
  x26 : ∀ b, (U b).regs.read 26#5 = (s b).mem.read64 (b2 + BitVec.ofNat 64 272)
  x27 : ∀ b, (U b).regs.read 27#5 = (s b).regs.read 6#5
  x28 : ∀ b, (U b).regs.read 28#5 = (s b).regs.read 28#5
  x29 : ∀ b, (U b).regs.read 29#5 = b2 + BitVec.ofNat 64 176
  x30 : ∀ b, (U b).regs.read 30#5 = 0x10048d0#64
  x31 : ∀ b, (U b).regs.read 31#5 = (s b).regs.read 31#5

end XQ791.XSeal
end

section
-- module Solutions.XClr.XQ791.XSealHC
/-!
# q791 XChaCha20 seal: the call `CRYPTO_hchacha20(sp + 0x30, ctx + 8, nonce)` in lockstep

`ChachaPolyCt.hchachaOk` (M10, a `PlainCall`) taken with every memory byte, every register but
`x0`–`x2` and `x30`, the flags and the SIMD registers secret (`SealAsm1.callSec`). Its
preconditions: the subkey buffer `[b2 + 144, b2 + 176)` lies in the stack below the method's entry
`sp` (writable, off the image), the key (the context's bytes 8–40) and the nonce's first 16 bytes
are readable and outside that stack (`not_gw_ctx`, `buf_ns`), so the three buffers are disjoint.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ791.GSeal XQ791.SealAsm1

/-- The public registers of the call: `x0`–`x2`, `x30`. -/
noncomputable def prH (i : BitVec 5) : Prop := i.toNat < 3 ∨ i = 30#5

/-- The call's public parameter. -/
noncomputable def hArgs (p : ApiArgs) (b2 : BitVec 64) : PlainArgs HArgs :=
  ⟨callSec p prH (fun _ => False), p.stackLo, ⟨b2 + BitVec.ofNat 64 144, p.q + 8#64, p.nonce.1⟩⟩

/-- After the call (at 0x10048d0). -/
structure XR (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (Y : Bool → State) : Prop where
  good : Good Y
  il : ∀ b, ImageLoaded (Y b)
  pc : ∀ b, (Y b).pc = 0x10048d0#64
  sp : ∀ b, (Y b).sp = b2 + BitVec.ofNat 64 96
  tp : ∀ b, (Y b).tpidrEl0 = (s b).tpidrEl0
  os : ∀ b, (Y b).os = (s b).os
  fpsr : (Y false).fpsr = (Y true).fpsr
  excl : (Y false).exclFails = (Y true).exclFails
  x31 : ¬ p.sec.regs 31 → (Y false).regs.read 31#5 = (Y true).regs.read 31#5
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((Y b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  mem : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 272)) (s b).mem (Y b).mem
  slot : ∀ b, XWSlots (s b) b2 (Y b).mem
  x19 : ∀ b, (Y b).regs.read 19#5 = p.q
  x20 : ∀ b, (Y b).regs.read 20#5 = (s b).regs.read 1#5
  x21 : ∀ b, (Y b).regs.read 21#5 = (s b).regs.read 2#5
  x22 : ∀ b, (Y b).regs.read 22#5 = (s b).regs.read 5#5
  x23 : ∀ b, (Y b).regs.read 23#5 = (s b).regs.read 4#5
  x24 : ∀ b, (Y b).regs.read 24#5 = (s b).regs.read 3#5
  x25 : ∀ b, (Y b).regs.read 25#5 = (s b).mem.read64 (b2 + BitVec.ofNat 64 280)
  x26 : ∀ b, (Y b).regs.read 26#5 = (s b).mem.read64 (b2 + BitVec.ofNat 64 272)
  x27 : ∀ b, (Y b).regs.read 27#5 = (s b).regs.read 6#5
  x28 : ∀ b, (Y b).regs.read 28#5 = (s b).regs.read 28#5
  x29 : ∀ b, (Y b).regs.read 29#5 = b2 + BitVec.ofNat 64 176

end XQ791.XSeal
end

section
-- module Solutions.XClr.XQ791.XSealArgs
/-!
# q791 XChaCha20 seal: from `CRYPTO_hchacha20`'s return to the static's entry

```
0x10048d0  ldr  x8, [x27, #0x10]          ; nonce[16..24)
0x10048d4  ldrb w9, [x19, #0x238]         ; the context's tag length
0x10048d8  sub  x0, x29, #0x20            ; the subkey (sp + 0x30 = b2 + 144)
0x10048dc  add  x6, sp, #0x24             ; the 12-byte nonce (b2 + 132)
0x10048e0  mov  x1, x20;  mov x2, x21;  mov x3, x24;  mov x4, x23;  mov x5, x22
0x10048f4  mov  w7, #0xc
0x10048f8  str  wzr, [sp, #0x24]
0x10048fc  stur x8, [sp, #0x28]
0x1004900  stp  x25, x9, [sp, #0x8]
0x1004904  str  x26, [sp]
0x1004908  bl   chacha20_poly1305_sealv   ; return 0x100490c
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ791.GSeal XQ791.SealAsm1

/-- At the static's entry 0x1003b64. -/
structure XA (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (tl : Nat) (T : Bool → State) :
    Prop where
  good : Good T
  il : ∀ b, ImageLoaded (T b)
  pc : ∀ b, (T b).pc = 0x1003b64#64
  sp : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96
  tp : ∀ b, (T b).tpidrEl0 = (s b).tpidrEl0
  os : ∀ b, (T b).os = (s b).os
  fpsr : (T false).fpsr = (T true).fpsr
  excl : (T false).exclFails = (T true).exclFails
  x31 : ¬ p.sec.regs 31 → (T false).regs.read 31#5 = (T true).regs.read 31#5
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((T b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  mem : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 272)) (s b).mem (T b).mem
  slot : ∀ b, XWSlots (s b) b2 (T b).mem
  x0 : ∀ b, (T b).regs.read 0#5 = b2 + BitVec.ofNat 64 144
  x1 : ∀ b, (T b).regs.read 1#5 = (s b).regs.read 1#5
  x2 : ∀ b, (T b).regs.read 2#5 = (s b).regs.read 2#5
  x3 : ∀ b, (T b).regs.read 3#5 = (s b).regs.read 3#5
  x4 : ∀ b, (T b).regs.read 4#5 = (s b).regs.read 4#5
  x5 : ∀ b, (T b).regs.read 5#5 = (s b).regs.read 5#5
  x6 : ∀ b, (T b).regs.read 6#5 = b2 + BitVec.ofNat 64 132
  x7 : ∀ b, (T b).regs.read 7#5 = BitVec.ofNat 64 12
  x30 : ∀ b, (T b).regs.read 30#5 = 0x100490c#64
  x19 : ∀ b, (T b).regs.read 19#5 = p.q
  x20 : ∀ b, (T b).regs.read 20#5 = (s b).regs.read 1#5
  x21 : ∀ b, (T b).regs.read 21#5 = (s b).regs.read 2#5
  x22 : ∀ b, (T b).regs.read 22#5 = (s b).regs.read 5#5
  x23 : ∀ b, (T b).regs.read 23#5 = (s b).regs.read 4#5
  x24 : ∀ b, (T b).regs.read 24#5 = (s b).regs.read 3#5
  x25 : ∀ b, (T b).regs.read 25#5 = (s b).mem.read64 (b2 + BitVec.ofNat 64 280)
  x26 : ∀ b, (T b).regs.read 26#5 = (s b).mem.read64 (b2 + BitVec.ofNat 64 272)
  x27 : ∀ b, (T b).regs.read 27#5 = (s b).regs.read 6#5
  x28 : ∀ b, (T b).regs.read 28#5 = (s b).regs.read 28#5
  x29 : ∀ b, (T b).regs.read 29#5 = b2 + BitVec.ofNat 64 176
  a0 : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 96) = (s b).mem.read64 (b2 + BitVec.ofNat 64 272)
  a8 : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 104) = (s b).mem.read64 (b2 + BitVec.ofNat 64 280)
  a16 : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 112) = BitVec.ofNat 64 tl

/-- Before the stores (at 0x10048f8). -/
structure XZ (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (tl : Nat) (Z : Bool → State) :
    Prop where
  good : Good Z
  il : ∀ b, ImageLoaded (Z b)
  pc : ∀ b, (Z b).pc = 0x10048f8#64
  sp : ∀ b, (Z b).sp = b2 + BitVec.ofNat 64 96
  tp : ∀ b, (Z b).tpidrEl0 = (s b).tpidrEl0
  os : ∀ b, (Z b).os = (s b).os
  fpsr : (Z false).fpsr = (Z true).fpsr
  excl : (Z false).exclFails = (Z true).exclFails
  x31 : ¬ p.sec.regs 31 → (Z false).regs.read 31#5 = (Z true).regs.read 31#5
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((Z b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  mem : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 272)) (s b).mem (Z b).mem
  slot : ∀ b, XWSlots (s b) b2 (Z b).mem
  x0 : ∀ b, (Z b).regs.read 0#5 = b2 + BitVec.ofNat 64 144
  x1 : ∀ b, (Z b).regs.read 1#5 = (s b).regs.read 1#5
  x2 : ∀ b, (Z b).regs.read 2#5 = (s b).regs.read 2#5
  x3 : ∀ b, (Z b).regs.read 3#5 = (s b).regs.read 3#5
  x4 : ∀ b, (Z b).regs.read 4#5 = (s b).regs.read 4#5
  x5 : ∀ b, (Z b).regs.read 5#5 = (s b).regs.read 5#5
  x6 : ∀ b, (Z b).regs.read 6#5 = b2 + BitVec.ofNat 64 132
  x7 : ∀ b, (Z b).regs.read 7#5 = BitVec.ofNat 64 12
  x9 : ∀ b, (Z b).regs.read 9#5 = BitVec.ofNat 64 tl
  x19 : ∀ b, (Z b).regs.read 19#5 = p.q
  x20 : ∀ b, (Z b).regs.read 20#5 = (s b).regs.read 1#5
  x21 : ∀ b, (Z b).regs.read 21#5 = (s b).regs.read 2#5
  x22 : ∀ b, (Z b).regs.read 22#5 = (s b).regs.read 5#5
  x23 : ∀ b, (Z b).regs.read 23#5 = (s b).regs.read 4#5
  x24 : ∀ b, (Z b).regs.read 24#5 = (s b).regs.read 3#5
  x25 : ∀ b, (Z b).regs.read 25#5 = (s b).mem.read64 (b2 + BitVec.ofNat 64 280)
  x26 : ∀ b, (Z b).regs.read 26#5 = (s b).mem.read64 (b2 + BitVec.ofNat 64 272)
  x27 : ∀ b, (Z b).regs.read 27#5 = (s b).regs.read 6#5
  x28 : ∀ b, (Z b).regs.read 28#5 = (s b).regs.read 28#5
  x29 : ∀ b, (Z b).regs.read 29#5 = b2 + BitVec.ofNat 64 176

end XQ791.XSeal
end

section
-- module Solutions.XClr.Blueprint
/-!
# Blueprint: disproof of `ChachaPolyClear.xchacha_seal_clears_key`

Pieces (each `sorry` here is one prover's job; `disproof` at the end is assembled from them):

* **Inst** (`heapLF0`): the satisfiable heap instance the forked slices run on.
* **A** (`method_reach`): the XChaCha20 seal method `aead_xchacha20_poly1305_sealv` (0x1004878),
  `nonce_len = 24`, the static's assembly success path (`gseal_asm1N`), ends in `MethOut`, which
  keeps the HChaCha20 subkey at the method's entry `sp - 0x80`.
* **B** (`reach_nest`, `outer_reach`): `EVP_AEAD_CTX_seal` → `EVP_AEAD_CTX_sealv` → the method, on
  the two concrete states of `Conc`, ending with the subkeys at `Conc.subkeyAt`.
* **C** (`linux_of_runTo`, `exists_kernelOk`, the entry facts): from `Reach` on `kernelProgram k` to
  runs of `Program.linux`, and the statement's hypotheses at the concrete states.
-/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace XClr

open XQ789 XQ791

/-! ## Inst: the heap instance -/

/-- Caller memory outside the heap blocks: everything but the image and the context object (the
stack, the buffers and the outer calls' frames). -/
noncomputable def env0 : HeapEnv := ⟨fun a => ¬ InImage a ∧ ¬ InRange Conc.ctxQ 576 a, fun _ h => h.1⟩

/-- The live blocks are disjoint, below `2^48`, read-write, off the image (`HeapLF.live`'s clause
as the invariant). -/
noncomputable def HInv0 (env : HeapEnv) (L : Live) (_ _ _ _ : Nat) (s : State) : Prop :=
  L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a) ∧
    ∀ e ∈ L, e.1.toNat + e.2 ≤ 2 ^ 48 ∧
      ∀ a, InRange e.1 e.2 a → IsRw s.mem a ∧ ¬ env.others a ∧ ¬ InImage a

noncomputable def EInv0 (_ : HeapEnv) (_ : Live) (_ : List (BitVec 32)) (_ : State) : Prop := True

/-! ## A: the method -/

/-- What the method leaves at its return `t` (entered at `s`): success, the callee-saved registers,
memory outside the method's write set (`GW`: the stack below `sp`, the outputs, the cell) and every
mapping unchanged, and the HChaCha20 subkey of the context's key and the nonce's first 16 bytes at
the entry `sp - 0x80`. -/
structure MethOut (p : ApiArgs) (s t : State) : Prop where
  run : t.status = .Running
  il : ImageLoaded t
  x0 : t.regs.read 0 = 1#64
  hi : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → t.regs.read i = s.regs.read i
  os : t.os = s.os
  tp : t.tpidrEl0 = s.tpidrEl0
  dit : t.dit = s.dit
  perm : ∀ a, t.mem.perm a = s.mem.perm a ∧ t.mem.vmMeta a = s.mem.vmMeta a
  mem : ∀ a, ¬ GW p (glueSealShape p) s a → t.mem.read8 a = s.mem.read8 a
  subkey : readBytes t.mem (s.sp - 0x80#64) 32 =
    hchacha20 (readBytes s.mem (p.q + 8#64) 32) (readBytes s.mem p.nonce.1 16)

/-! ## B: the outer calls -/

/-- The two keys: run `false` has `k1`, run `true` has `k2`. -/
noncomputable def kk (b : Bool) : Nat → BitVec 8 := bif b then Conc.k2 else Conc.k1

/-! ## C: to `Program.linux`, and the statement's hypotheses -/

/-! ## The disproof -/

/-- The statement, verbatim. -/
noncomputable def Claim : Prop :=
  ∀ (s₁ s₂ : State) (k₁ k₂ : List (BitVec 8)),
    CallEntry sealAddr 32768 s₁ → CallEntry sealAddr 32768 s₂ →
    SealArgsOk 32768 s₁ → SealArgsOk 32768 s₂ →
    XChachaCtxAt (s₁.regs.read 0) k₁ s₁ → XChachaCtxAt (s₂.regs.read 0) k₂ s₂ →
    Arm64Ct.LowEq (Secrets.memOnly (CtxKey (s₁.regs.read 0))) s₁ s₂ →
    ∀ s₁' s₂' tr₁ tr₂,
      Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₁) s₁ s₁' tr₁ →
      Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₂) s₂ s₂' tr₂ →
      ClearedExcept (fun a => InRange (s₁.regs.read 1) (s₁.regs.read 3).toNat a ∨
        InRange (s₁.regs.read 2) 8 a) s₁' s₂'

end XClr
end

section
-- module Solutions.XClr.B0
/-!
# B0: concrete steps, then `Reach`

`run n s` executes `n` instructions of `s` (fetched as every program fetches them); `goodR s₀ n s`
checks that none of them is a supervisor call and that no state before the last is an `NStop s₀`
(and the last has `sp` at or below `s₀`'s); `effs n s` are the effects of the `n` steps. Then a
lockstep `Reach` from the states after the steps gives one from the states before
(`reach_run`), when both runs emit the same, clean, effects.

The 78-step run equations (`B1K4`, `B1K5`) are closed by `rfl` (about 20 s each); the effect
checks by `decide +kernel`.
-/

open Arm64 ChachaPolyCt Arm64Ct

namespace XClr.B

noncomputable def run : Nat → State → State
  | 0, s => s
  | n + 1, s => match Program.linux.fetchMem s.mem s.pc with
    | some i => run n (execInstPure i s)
    | none => s

noncomputable def effs : Nat → State → List Effect
  | 0, _ => []
  | n + 1, s => match Program.linux.fetchMem s.mem s.pc with
    | some i => (.pc s.pc :: instEffects s (execInstPure i s) i) ++ effs n (execInstPure i s)
    | none => []

noncomputable def isTerm (s : State) : Bool :=
  match s.status with
  | .Exited _ => true
  | .Signaled _ => true
  | _ => false

noncomputable def nstopB (s₀ s : State) : Bool :=
  (decide (s.status = .Running) && decide (s.pc = s₀.regs.read 30) && decide (s.sp = s₀.sp))
    || isTerm s || decide (s₀.sp.toNat < s.sp.toNat)
    || (decide (0x1001704 ≤ s.pc.toNat) && decide (s.pc.toNat < 0x100297c))

noncomputable def goodR (s₀ : State) : Nat → State → Bool
  | 0, s => decide (s.sp.toNat ≤ s₀.sp.toNat)
  | n + 1, s => !nstopB s₀ s && decide (s.status = .Running) &&
      match Program.linux.fetchMem s.mem s.pc with
      | some i => decide (i ≠ .system false 0#16) && goodR s₀ n (execInstPure i s)
      | none => false

noncomputable def simpleB : Effect → Bool
  | .pc _ => true
  | .memRead _ _ => true
  | .memWrite _ _ => true
  | _ => false

noncomputable def effEq : Effect → Effect → Bool
  | .pc a, .pc b => a == b
  | .memRead a n, .memRead b m => a == b && n == m
  | .memWrite a n, .memWrite b m => a == b && n == m
  | _, _ => false

noncomputable def listEqB : List Effect → List Effect → Bool
  | [], [] => true
  | e :: l, f :: m => effEq e f && listEqB l m
  | _, _ => false

end XClr.B
end

section
-- module Solutions.XClr.B1
/-!
# B1: the 78 concrete steps from `EVP_AEAD_CTX_seal`'s entry to the method's entry

The runs `false`/`true` (keys `k1`/`k2`) are evaluated by the kernel, each key separately: with the
key a free variable the kernel's evaluation is not cached and blows up (measured: 10 steps took
minutes), while a closed 78-step run takes about 12 s.

At the method's entry both runs are at `Mst key`: the entry state with the registers and flags
of the run (they do not depend on the key), `sp = 0x7fffffeffe40`, `pc = 0x1004878`, and the
memory `mem0 key` with the 23 doubleword stores of the two prologues (`WS`).
-/

open Arm64 ChachaPolyCt Arm64Ct

set_option maxRecDepth 100000

namespace XClr.B

open Conc

/-! ## The entry state's memory (as in `cleanup_clears_key`) -/

/-! ## Stores -/

/-- Doubleword stores, in order. -/
noncomputable def wsApply (m : Memory) : List (BitVec 64 × BitVec 64) → Memory
  | [] => m
  | (a, v) :: ws => wsApply (m.write64 a v) ws

/-- The bytes the stores `ws` write. -/
noncomputable def Written (ws : List (BitVec 64 × BitVec 64)) (z : BitVec 64) : Prop :=
  ∃ e ∈ ws, ∃ i, i < 8 ∧ z = e.1 + BitVec.ofNat 64 i

/-! ## The two prologues' stores and the method's entry state -/

/-- The seal frame is `[0x7fffffeffe90, 0x7fffffefff00)`, sealv's `[0x7fffffeffe40,
0x7fffffeffe90)`. -/
noncomputable def WS : List (BitVec 64 × BitVec 64) :=
  [(0x7fffffeffee0#64, 0#64), (0x7fffffeffee8#64, 0#64),
   (0x7fffffeffef0#64, 0#64), (0x7fffffeffef8#64, 0#64),
   (0x7fffffeffed0#64, 0#64), (0x7fffffeffed8#64, 0x1002d50#64),
   (0x7fffffeffeb8#64, 0x600000001000#64), (0x7fffffeffec0#64, 0x600000001000#64),
   (0x7fffffeffea8#64, 0#64), (0x7fffffeffeb0#64, 0#64),
   (0x7fffffeffec8#64, 0#64),
   (0x7fffffeffe90#64, 0x7fffffeffea8#64), (0x7fffffeffe98#64, 1#64),
   (0x7fffffeffe60#64, 0#64), (0x7fffffeffe68#64, 0#64),
   (0x7fffffeffe70#64, 0#64), (0x7fffffeffe78#64, 0x600000001000#64),
   (0x7fffffeffe80#64, 16#64), (0x7fffffeffe88#64, 0x600000001100#64),
   (0x7fffffeffe50#64, 0x7fffffeffed0#64), (0x7fffffeffe58#64, 0x1005490#64),
   (0x7fffffeffe40#64, 0x7fffffeffea8#64), (0x7fffffeffe48#64, 1#64)]

noncomputable def Mmem (key : Nat → BitVec 8) : Memory := wsApply (mem0 key) WS

/-- The run's registers at the method's entry (`rg`: the same for both keys). -/
noncomputable def Rg (key : Nat → BitVec 8) : RegFile := (run 78 (st key)).regs

noncomputable def Mst (key : Nat → BitVec 8) : State :=
  { st key with
    regs := Rg key
    sp := 0x7fffffeffe40#64
    pc := 0x1004878#64
    pstate := ⟨false, true, true, false⟩
    mem := Mmem key }

/-- The registers at the method's entry. -/
noncomputable def RL : List (BitVec 64) :=
    [0x600000000000#64, 0x7fffffeffeb8#64, 1#64, 0x600000001000#64, 16#64, 0x600000001100#64,
     0x600000001200#64, 24#64, 0x7fffffeffea8#64, 1#64, 0x1004878#64, 0#64, 0x600000001000#64,
     0x600000001000#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0x600000001100#64, 16#64,
     0x600000001000#64, 1#64, 0x7fffffeffeb8#64, 24#64, 0#64, 0#64, 0#64, 0#64,
     0x7fffffeffe50#64, 0x1005660#64, 0#64]


end XClr.B
end

section
-- module Solutions.XClr.B2
/-!
# B2: the memory at the method's entry

`Mmem key` is `mem0 key` with the prologues' stores, all in `[0x7fffffeffe40, 0x7fffffefff00)`.
Permissions are `permAt`, every byte is readable as VM metadata goes, and away from the key the
cells do not depend on the key (`cellsM_k1`), so concrete facts are evaluated for `k1`.
-/

open Arm64 ChachaPolyCt Arm64Ct

set_option maxRecDepth 100000

namespace XClr.B

open Conc

/-- The key's bytes `[0x600000000008, 0x600000000028)`. -/
noncomputable def KeyR (a : BitVec 64) : Prop := 0x600000000008 ≤ a.toNat ∧ a.toNat < 0x600000000028

end XClr.B
end

section
-- module Solutions.XClr.B4
/-!
# B4: the method's precondition `XSealPre HInv0 EInv0 env0 pB (Mst key)`
-/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace XClr.B

open Conc

noncomputable def pB : ApiArgs where
  sec := Secrets.memOnly (CtxKey ctxQ)
  L := [(0x600000000000#64, 576)]
  R := 400
  b := 2 ^ 80
  n := 2 ^ 80
  t := 2 ^ 80
  O := []
  Q := []
  q := 0x600000000000#64
  ae := .xchacha
  tagLen := 16
  zeroed := false
  key := (0#64, 0)
  nonce := (0x600000001200#64, 24)
  ad := (0#64, 0)
  inp := (0#64, 0)
  out := (0#64, 0)
  tag := (0x600000001000#64, 16)
  extra := (0#64, 0)
  cell := 0x600000001100#64
  cell2 := 0#64
  iov := [(0x600000001000#64, 0x600000001000#64, 0)]
  adv := [(0#64, 0)]
  iovAt := 0x7fffffeffeb8#64
  advAt := 0x7fffffeffea8#64
  k1 := 0
  k2 := 0
  ok := true
  idx := 0
  stackLo := 0x7fffffef0000#64

/-- The buffers' bytes: page `[0x600000001000, 0x600000002000)` or the seal frame. -/
noncomputable def Bufy (a : BitVec 64) : Prop :=
  (0x600000001000 ≤ a.toNat ∧ a.toNat < 0x600000002000) ∨
    (0x7fffffeffea8 ≤ a.toNat ∧ a.toNat < 0x7fffffeffed0)

noncomputable def disjB (x y : Buf) : Bool :=
  decide (x.1.toNat + x.2 ≤ y.1.toNat) || decide (y.1.toNat + y.2 ≤ x.1.toNat) || x.2 == 0 ||
    y.2 == 0

end XClr.B
end

section
-- module Solutions.XClr.B5
/-!
# B5: from the method's return (0x1005660) to `EVP_AEAD_CTX_seal`'s return

```
EVP_AEAD_CTX_sealv:
0x1005660  cbz  w0, 0x10055d4          (w0 = 1: not taken)
0x1005664  mov  w0, #1
0x1005668  b    0x1005620
0x1005620  ldp  x20, x19, [sp, #0x40]
0x1005624  ldp  x22, x21, [sp, #0x30]
0x1005628  ldp  x24, x23, [sp, #0x20]
0x100562c  ldp  x29, x30, [sp, #0x10]
0x1005630  add  sp, sp, #0x50
0x1005634  ret                         (to 0x1005490)
EVP_AEAD_CTX_seal:
0x1005490  cbz  w0, 0x10054a8          (not taken)
0x1005494  ldr  x8, [x19]              (x19 = out_len)
0x1005498  mov  w0, #1
0x100549c  add  x8, x8, x22
0x10054a0  str  x8, [x19]
0x10054a4  b    0x10054c4
0x10054c4  ldp  x20, x19, [sp, #0x60]
0x10054c8  ldp  x22, x21, [sp, #0x50]
0x10054cc  ldp  x29, x30, [sp, #0x40]
0x10054d0  add  sp, sp, #0x70
0x10054d4  ret                         (to 0x1002d50)
```

The only store is to `*out_len`; the stop state's memory is the method's return memory with one
doubleword written at `out_len` (`SufOut`).
-/

open Arm64 ChachaPolyCt Arm64Ct

set_option maxRecDepth 1000000

namespace XClr.B

open XQ789 XQ789.SealErr XQ791.SealAsm1

/-- What the suffix needs at the method's return. -/
structure SufIn (T : Bool → State) : Prop where
  good : Good T
  pc : ∀ b, (T b).pc = 0x1005660#64
  sp : ∀ b, (T b).sp = 0x7fffffeffe40#64
  x0 : ∀ b, (T b).regs.read 0#5 = 1#64
  rw : ∀ b (a : BitVec 64), 0x7fffffeffe40 ≤ a.toNat → a.toNat < 0x7fffffefff00 →
    IsRw (T b).mem a
  rwc : ∀ b, RwN (T b).mem 0x600000001100#64 8
  m50 : ∀ b, (T b).mem.read64 0x7fffffeffe50#64 = 0x7fffffeffed0#64
  m58 : ∀ b, (T b).mem.read64 0x7fffffeffe58#64 = 0x1005490#64
  m60 : ∀ b, (T b).mem.read64 0x7fffffeffe60#64 = 0#64
  m68 : ∀ b, (T b).mem.read64 0x7fffffeffe68#64 = 0#64
  m70 : ∀ b, (T b).mem.read64 0x7fffffeffe70#64 = 0#64
  m78 : ∀ b, (T b).mem.read64 0x7fffffeffe78#64 = 0x600000001000#64
  m80 : ∀ b, (T b).mem.read64 0x7fffffeffe80#64 = 16#64
  m88 : ∀ b, (T b).mem.read64 0x7fffffeffe88#64 = 0x600000001100#64
  md0 : ∀ b, (T b).mem.read64 0x7fffffeffed0#64 = 0#64
  md8 : ∀ b, (T b).mem.read64 0x7fffffeffed8#64 = 0x1002d50#64
  me0 : ∀ b, (T b).mem.read64 0x7fffffeffee0#64 = 0#64
  me8 : ∀ b, (T b).mem.read64 0x7fffffeffee8#64 = 0#64
  mf0 : ∀ b, (T b).mem.read64 0x7fffffeffef0#64 = 0#64
  mf8 : ∀ b, (T b).mem.read64 0x7fffffeffef8#64 = 0#64

/-- The stop state: the method's return memory with `*out_len` written. -/
noncomputable def SufOut (T S' : Bool → State) : Prop :=
  ∀ b, (S' b).status = .Running ∧ (S' b).pc = 0x1002d50#64 ∧ (S' b).sp = 0x7fffffefff00#64 ∧
    ∃ v, (S' b).mem = (T b).mem.write64 0x600000001100#64 v

end XClr.B
end

section
-- module Solutions.XClr.CKern
/-! # Piece C, the kernel: a deterministic kernel `KernelOk k` exists (copied from the
constant-time mission's `Q758.exists_kernelOk'`), and runs of `kernelProgram k` are runs of
`Program.linux`. -/

open Arm64 Arm64.Process ChachaPolyCt Arm64Ct

namespace XClr.CKern

/-! The proposed repair: `PlacementView` also compares the status. -/

noncomputable def PlacementView' (s₁ s₂ : State) : Prop :=
  PlacementView s₁ s₂ ∧ s₁.status = s₂.status

noncomputable def KernelOk' (k : State → State) : Prop :=
  (∀ s, Syscall.standard s (k s)) ∧
  (∀ s₁ s₂, AtPlacementCall s₁ → PlacementView' s₁ s₂ →
    (k s₁).regs.read 0 = (k s₂).regs.read 0 ∧ (k s₁).status = (k s₂).status)

/-! ## Every modeled syscall has a successor -/

theorem total_sched (s : State) : ∃ s', execSchedGetaffinityRel s s' := by
  unfold execSchedGetaffinityRel
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · by_cases h : (s.readReg32 Reg.x1 * 8#32).toNat < 1
    · refine ⟨(s.writeReg64 Reg.x0 (-EINVAL)).advancePC, 1, Nat.le_refl 1, by omega, ?_⟩
      rw [if_pos h]
    · refine ⟨(s.writeReg64 Reg.x0 (-ENOMEM)).advancePC, 1, Nat.le_refl 1, by omega, ?_⟩
      rw [if_neg h]
      exact Or.inl rfl

theorem total_clock (s : State) : ∃ s', execClockGettimeRel s s' := by
  unfold execClockGettimeRel
  dsimp only
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, ⟨0, 0⟩, rfl⟩

theorem total_getrandom (s : State) : ∃ s', execGetrandomRel s s' := by
  unfold execGetrandomRel
  dsimp only
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, List.replicate (s.readReg64 Reg.x1).toNat 0#8, List.length_replicate, rfl⟩

/-! ## The two placing calls, made deterministic -/

open Classical in
noncomputable def kmmap (s : State) : State :=
  let len := (s.readReg64 Reg.x1).toNat
  let prot := s.readReg64 Reg.x2
  let flags := s.readReg64 Reg.x3
  if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
      (flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        flags != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      s.readReg64 Reg.x5 != 0#64 then
    s.setStatus (.Exception "unmodeled mmap (only anonymous private mappings, PROT_NONE or PROT_READ|PROT_WRITE)")
  else if len == 0 then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if flags == MMAP_FLAGS_PRIVATE_ANON_FIXED then
    let addr := s.readReg64 Reg.x0
    let size := Arm64.pageAlignUp len
    if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
        !decide (addr.toNat + size ≤ 2 ^ 48) then
      s.setStatus (.Exception "unmodeled MAP_FIXED address")
    else if !s.mem.allPerm (fun p => !p.frozen) addr size then
      s.setStatus (.Exception "MAP_FIXED on frozen memory")
    else
      let reclaimed := s.mem.countRw addr size
      execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size) reclaimed
  else
    let size := Arm64.pageAlignUp len
    if _h : ∃ base, ValidMmapAddr s.mem base size then
      execMmapAt s (@Classical.epsilon (BitVec 64) ⟨0⟩ fun base => ValidMmapAddr s.mem base size)
        size prot
    else s.setStatus .OutOfMemory

theorem kmmap_rel (s : State) : execMmapRel s (kmmap s) := by
  unfold execMmapRel kmmap
  dsimp only
  by_cases c1 : ((s.readReg64 Reg.x2 != MMAP_PROT_RW && s.readReg64 Reg.x2 != MMAP_PROT_NONE) ||
      (s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON &&
        s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      s.readReg64 Reg.x5 != 0#64) = true
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1, if_neg c1]
  by_cases c2 : ((s.readReg64 Reg.x1).toNat == 0) = true
  · rw [if_pos c2, if_pos c2]
  rw [if_neg c2, if_neg c2]
  by_cases c3 : (s.readReg64 Reg.x3 == MMAP_FLAGS_PRIVATE_ANON_FIXED) = true
  · rw [if_pos c3, if_pos c3]
    by_cases c4 : ((s.readReg64 Reg.x0).toNat % PAGE_SIZE != 0 ||
        decide ((s.readReg64 Reg.x0).toNat < MMAP_MIN_ADDR) ||
        !decide ((s.readReg64 Reg.x0).toNat + Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat ≤ 2 ^ 48)) = true
    · rw [if_pos c4, if_pos c4]
    rw [if_neg c4, if_neg c4]
    by_cases c5 : (!s.mem.allPerm (fun p => !p.frozen) (s.readReg64 Reg.x0)
        (Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat)) = true
    · rw [if_pos c5, if_pos c5]
    rw [if_neg c5, if_neg c5]
  · rw [if_neg c3, if_neg c3]
    by_cases h : ∃ base, ValidMmapAddr s.mem base (Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat)
    · rw [dif_pos h]
      exact Or.inl ⟨_, Classical.epsilon_spec h, rfl⟩
    · rw [dif_neg h]
      exact Or.inr ⟨h, rfl⟩

noncomputable def kmremap (s : State) : State :=
  let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
  let oldLen  := (s.readReg64 Reg.x1).toNat
  let newLen  := (s.readReg64 Reg.x2).toNat
  let flags   := s.readReg64 Reg.x3
  if flags != 0#64 && flags != MREMAP_MAYMOVE then
    s.setStatus (.Exception "unmodeled mremap flags")
  else if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ USER_VA_LIMIT) then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE) then
    s.setStatus (.Exception "unmodeled mremap (old_size == 0)")
  else
    (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC

theorem kmremap_rel (s : State) : execMremapRel s (kmremap s) := by
  unfold execMremapRel kmremap
  dsimp only
  by_cases c1 : (s.readReg64 Reg.x3 != 0#64 && s.readReg64 Reg.x3 != MREMAP_MAYMOVE) = true
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1, if_neg c1]
  by_cases c2 : ((untaggedAddr (s.readReg64 Reg.x0)).toNat % PAGE_SIZE != 0 ||
      (s.readReg64 Reg.x2).toNat == 0 || !decide ((s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)) = true
  · rw [if_pos c2, if_pos c2]
  rw [if_neg c2, if_neg c2]
  by_cases c3 : ((s.readReg64 Reg.x1).toNat == 0 ||
      !decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = true
  · rw [if_pos c3, if_pos c3]
  rw [if_neg c3, if_neg c3]
  exact Or.inl rfl

theorem total_std (s : State) : ∃ s', Syscall.standard s s' := by
  have key : ∀ p ∈ Syscall.standardTable, ∀ t : State, ∃ t', p.2 t t' := by
    intro p hp
    unfold Syscall.standardTable Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable
      Syscall.allocTable Syscall.signalsTable Syscall.timeTable Syscall.randomTable
      Syscall.miscTable at hp
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    repeat' rcases hp with rfl | hp
    all_goals try subst hp
    all_goals intro t
    all_goals first
      | exact ⟨_, rfl⟩
      | exact total_sched t
      | exact total_clock t
      | exact total_getrandom t
      | exact ⟨_, kmmap_rel t⟩
      | exact ⟨_, kmremap_rel t⟩
  unfold Syscall.standard Syscall.dispatch
  split
  · rename_i _ h heq
    exact key _ (List.mem_of_find?_eq_some heq) s
  · exact ⟨_, rfl⟩

noncomputable def kern (s : State) : State :=
  if s.readReg64 Reg.x8 = 222#64 then kmmap s
  else if s.readReg64 Reg.x8 = 216#64 then kmremap s
  else Classical.choose (total_std s)

noncomputable def R (u v : State) : Prop := u.regs.read 0 = v.regs.read 0 ∧ u.status = v.status

end XClr.CKern
end


