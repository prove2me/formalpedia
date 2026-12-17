-- Prove2me | Definitions.hex_c0.hex_8d.Def_Q853X000
-- name    : Q853X000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T17:12:19.133203+00:00
-- url     : https://prove2.me/theorems/c08da6f0-cb34-5e03-8752-d352073207fa
-- title:
--   Definitions bundle Q853X000
-- statement:
--   A definitions bundle of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The declarations and their proofs are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 209 declarations of that development: 141 definitions, 58 inductive types or structures and 10 theorems. The definitions and types are `Q789.Apart`, `Q789.Clean`, `Q789.Code`, `Q789.GW`, `Q789.Good`, `Q789.NStop`, `Q789.Off`, `Q789.Quiet`, `Q789.Reach`, `Q789.RwN`, `Q789.SealErr.InSet`, `Q789.SealErr.Wrote`, `Q789.ldVal`, `Q789.putArgs`, `Q789.word`, `Q791.Ctx.CInv`, `Q791.Ctx.GWO`, `Q791.Ctx.LeafFin`, `Q791.Ctx.RegFin`, `Q791.Ctx.aeadWord`, `Q791.Ctx.pair`, `Q791.Ctx.secG`, `Q791.Ctx.zeroSec`, `Q791.Ctx.zeroSetArgs`, `Q798.Init.AtEpi`, `Q798.Init.AtFree`, `Q798.Init.AtMalloc`, `Q798.Init.AtMeth`, `Q798.Init.AtMset`, `Q798.Init.BrOut`, `Q798.Init.DirMethodIn`, `Q798.Init.DirPost`, `Q798.Init.DirPre`, `Q798.Init.DirQ`, `Q798.Init.FinI`, `Q798.Init.FreePre`, `Q798.Init.FreeQ`, `Q798.Init.InitPost`, `Q798.Init.InitPre`, `Q798.Init.InitQ` and 159 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Q789.Compose`, `Q789.Fw.Common`, `Q789.Fw.Exec`, `Q789.Fw.Mem`, `Q789.SealErrBase`, `Q791.CtxApi`, `Q791.CtxFin`, `Q791.CtxGetIv`, `Q791.CtxInv`, `Q791.CtxLeaf`, `Q791.CtxObjW`, `Q791.CtxZero`, `Q798.DirPre`, `Q798.FreeBase`, `Q798.InitKey`, `Q798.InitPre`, `Q798.InitPut`, `Q798.MethBase`, `Q798.NewA`, `Q798.NewB1`, `Q798.NewBase`, `Q798.NewBr`, `Q798.NewEpi`, `Q798.NewFree`, `Q798.NewPro1`, `Q798.NewPro2`, `Q798.OpenWBase`, `Q798.OpenWPre`, `Q798.OpenvSpec`, `Q798.OpenvXAcc`, `Q798.OpenvXAlias`, `Q798.OpenvXBase`, `Q798.OpenvXCpyLoop`, `Q798.OpenvXCpyPro`, `Q798.OpenvXDefs`, `Q798.OpenvXFree`, `Q798.OpenvXG10`, `Q798.OpenvXG12`, `Q798.OpenvXG13`, `Q798.OpenvXG2`, `Q798.OpenvXG4`, `Q798.OpenvXG5`, `Q798.OpenvXG7`, `Q798.OpenvXG9`, `Q798.OpenvXH1`, `Q798.OpenvXH2`, `Q798.OpenvXH6`, `Q798.OpenvXHp1`, `Q798.OpenvXHp2`, `Q798.OpenvXJ`, `Q798.OpenvXMem2`, `Q798.OpenvXMmv`, `Q798.OpenvXModel`, `Q798.OpenvXN`, `Q798.OpenvXOssl`, `Q798.OpenvXPro`, `Q798.OpenvXPut`, `Q798.OpenvXSet`, `Q798.OpenvXSum1`, `Q798.OpenvXSum2`, `Q798.OpenvdAlias`, `Q798.OpenvdBase`, `Q798.OpenvdGBase`, `Q798.OpenvdGPre`, `Q798.OpenvdMem`, `Q798.OpenvdPre`, `Q798.OpenvdSum1`, `Q798.OpenvdSum2`, `Q798.OpenvdWBase`, `Q798.OpenvdWStep`, `Q798.SealWBase`, `Q798.SealWCAt`, `Q798.SealWCBase`, `Q798.SealWPre`, `Q798.SealWSAt`, `Q798.SealWSBase`, `Q798.SealWStep`, `Q798.SealvAcc`, `Q798.SealvAlias`, `Q798.SealvBase`, `Q798.SealvPre`, `Q798.SealvSet`, `Q798.SealvSum1`, `Q798.SealvSum2`.
--
--   **Imports.** It imports the published bundles `Def_Arm64v080Ct_Lib`, `Def_ChachaPolyCt_Calls`, `Def_ChachaPolyCt_Ctx`, `Def_ChachaPolyCt_ErrQ`, `Def_ChachaPolyCt_Glue`, `Def_ChachaPolyCt_Heap`, `Def_ChachaPolyCt_Heap_v2` and `Def_ChachaPolyCt_Leaf`.
--
--   **Imported by** (directly, in this split): the statements `Q789.SealErr.Wrote.refl_q853x`, `Q789.SealErr.Wrote.rwN_q853x`, `Q789.SealErr.Wrote.then64_q853x`, `Q789.SealErr.code_wrote_q853x`, `Q789.code_of_loaded_q853x`, `Q789.stepA_q853x`, `Q789.stepStpPre_q853x`, `Q789.stepStp_q853x`, `Q789.stepStr_q853x`, `Q791.Ctx.ctx_cleanup_q853x`, `Q791.Ctx.ctx_getIv_q853x`, `Q791.Ctx.ctx_tagLen_q853x`, `Q798.Init.ctx_free_q853x`, `Q798.Init.ctx_initDir_q853x`, `Q798.Init.ctx_init_q853x`, `Q798.Init.ctx_new_q853x`, `Q798.Init.dir_pathC_q853x`, `Q798.Init.init_pathA_q853x`, `Q798.Init.init_prefix_q853x`, `Q798.Init.init_tail_q853x`, `Q798.Init.new_pro_q853x`, `Q798.OpenvX.ctx_openv_q853x`, `Q798.OpenvX.from_setup_q853x`, `Q798.OpenvdW.ctx_openGather_q853x`, `Q798.SealW.atCallS_q853x`, `Q798.SealW.callS_q853x`, `Q798.SealW.ctx_sealScatter_q853x` and `Q798.SealW.ctx_seal__q853x`; the proofs of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2`, `Q789.SealErr.Wrote.refl_q853x`, `Q789.SealErr.Wrote.rwN_q853x`, `Q789.SealErr.Wrote.then64_q853x`, `Q789.SealErr.code_wrote_q853x`, `Q789.code_of_loaded_q853x`, `Q789.stepA_q853x`, `Q789.stepStpPre_q853x`, `Q789.stepStp_q853x`, `Q789.stepStr_q853x`, `Q791.Ctx.ctx_cleanup_q853x`, `Q791.Ctx.ctx_getIv_q853x`, `Q791.Ctx.ctx_tagLen_q853x`, `Q798.Init.ctx_free_q853x`, `Q798.Init.ctx_initDir_q853x`, `Q798.Init.ctx_init_q853x`, `Q798.Init.ctx_new_q853x`, `Q798.Init.dir_pathC_q853x`, `Q798.Init.init_pathA_q853x`, `Q798.Init.init_prefix_q853x`, `Q798.Init.init_tail_q853x`, `Q798.Init.new_pro_q853x`, `Q798.OpenvX.ctx_openv_q853x`, `Q798.OpenvX.from_setup_q853x`, `Q798.OpenvdW.ctx_openGather_q853x`, `Q798.SealW.atCallS_q853x`, `Q798.SealW.callS_q853x`, `Q798.SealW.ctx_sealScatter_q853x` and `Q798.SealW.ctx_seal__q853x`.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64; definitions carved from that development

import Mathlib.Data.List.Basic
import Mathlib.Order.Basic
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q853X.Q789.Compose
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

namespace Q789

/-! ## Layout facts -/

/-! ## Quiet segments -/

/-- The glue's write set: the stack below the entry `sp`, its outputs and its cells. -/
noncomputable def GW (p : ApiArgs) (sh : Shape) (s₀ : State) (a : BitVec 64) : Prop :=
  stackBelow p.stackLo s₀.sp a ∨ ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a

/-- Own steps and leaf calls: bytes change only in `W`; mappings, OS state, thread pointer kept. -/
noncomputable def Quiet (W : BitVec 64 → Prop) (s₀ s : State) : Prop :=
  MemFrame W s₀ s ∧ PermKept (fun _ => True) s₀ s ∧ s.os = s₀.os ∧ s.tpidrEl0 = s₀.tpidrEl0

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State}

/-- The put's arguments: the glue's public parameter with its own secrets `sec'`. -/
noncomputable def putArgs (p : ApiArgs) (sec' : Secrets) (lib reason : Nat) : ErrArgs :=
  { sec := sec', L := p.L, R := p.R, b := p.b, n := p.n, t := p.t, O := p.O, Q := p.Q,
    lib := lib, reason := reason, stackLo := p.stackLo }

end
end Q789
end

section
-- module Solutions.Q853X.Q789.Fw.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789

/-! ## Instruction fetch from `ImageLoaded` -/

/-- The code segment as `m` holds it. -/
noncomputable abbrev Code (m : Memory) : Prop := Arm64Ct.CodeAt m 0x1001000#64 scriptElfAt 0xe000

/-- The instruction word at file offset `o` of the code segment. -/
noncomputable abbrev word (o : Nat) : BitVec 32 := Arm64Ct.codeWord scriptElfAt o

end Q789
end

section
-- module Solutions.Q853X.Q789.Fw.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q789

/-- `n` writable bytes at `a`. -/
noncomputable abbrev RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop := Arm64Ct.RwN m a n

/-- `x` is not among the `n` bytes at `a`. -/
noncomputable abbrev Off (x a : BitVec 64) (n : Nat) : Prop := Arm64Ct.Off x a n


/-- The `k` bytes at `x` are apart from the `n` bytes at `a`. -/
noncomputable abbrev Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  Arm64Ct.Apart x k a n

end Q789

/-! ## The environment (`EnvOk`) along a frame -/
end

section
-- module Solutions.Q853X.Q789.Fw.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q789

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

end Q789
end

section
-- module Solutions.Q853X.Q789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

/-- All bytes of `[a, a + n)` are in `A`. -/
noncomputable def InSet (A : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → A (a + BitVec.ofNat 64 i)

/-- `m'` is `m` with some writable bytes of `A` overwritten. -/
noncomputable abbrev Wrote (A : BitVec 64 → Prop) (m m' : Memory) : Prop := Arm64Ct.Wrote A m m'

/-! ## Readable loads -/

/-! ## Instructions -/

/-! ## Frame slots -/

end Q789.SealErr
end

section
-- module Solutions.Q853X.Q791.CtxInv
/-!
# M16: the context representation `CInv`

`CInv env q c s`: the 576-byte `EVP_AEAD_CTX` at `q` represents `c` in `s`.

* Always: `q ≠ 0` and the object ends below `2^48` (`q.toNat + 576 ≤ 2^48`), so that every byte
  `q + i` (`i < 576`) is a byte of `CtxObj q` and the representation depends only on the object
  (`frame`). Every caller can supply the bound: `ObjOk` puts the object in a live block and
  `HeapOk_v2.live` keeps live blocks below `2^48`; `new` gets it from `FreshBlock`.
* A cleared context (`c.zeroed = true`, after `EVP_AEAD_CTX_zero`'s `memset(ctx, 0, 576)`): the
  `aead` pointer (the first 8 bytes) is `NULL`. Nothing else is recorded: `zero` must map *every*
  represented `c` (any key, AEAD, tag length) to `{c with zeroed := true}` on the same all-zero
  object, so the cleared form cannot mention the key, the AEAD or the tag length. `NULL` is what
  `cleanup` (`ctx->aead == NULL`: return), `free` (`ctx->aead == NULL`: just `OPENSSL_free`) and
  `aead` (returns `NULL` in both runs) need.
* A live context (`c.zeroed = false`): the `aead` pointer is the static `EVP_AEAD` of `c.aead`
  (`aeadAddr`), the 32 key bytes at `q + 8` are `c.key`, the tag-length byte at `q + 568` is
  `c.tagLen`, and `c.tagLen ≤ 16`. These are exactly the bytes the code reads:
  - the API functions load `ctx->aead` and call through its method table (`init` at +8,
    `cleanup` at +24, `sealv` at +40, `openv_detached` at +48, `get_iv` at +56, `tag_len` at +64,
    all from `.rodata`, `ImageLoaded`); since `aeadAddr c.aead` is determined by the public
    `p.ae`, the loaded pointer and every branch on it agree in the two runs although the object's
    bytes may be secret;
  - `EVP_AEAD_CTX_tag_len` loads the tag-length byte and stores `tag_len + extra_in_len` to the
    public result cell: equal in both runs because the byte is the public `p.tagLen`;
  - the methods (M13/M14 `GluePre`) need the byte to be the public `tagLen ≤ 16`, and the open
    verdict reads `ctxOfBytes p.ae m q = ⟨p.ae, key, tagLen, false⟩ = c`.
  `new`/`init`/`init_with_direction` establish it: `aead_chacha20_poly1305_init` (0x1003a94)
  stores the tag-length byte (`effTagLen`) at +568 and the key at +8..+40 (two `q` stores), the
  API stores `ctx->aead` at +0; nothing else of the object is read later.
  `cleanup` writes `NULL` to `ctx->aead` (the ChaCha20 `cleanup` method is a bare `ret`) and
  its contract asks nothing afterwards.
-/

open Arm64 ChachaPolyCt

namespace Q791.Ctx

/-- The representation of contexts (see the module docstring). -/
noncomputable def CInv (_env : HeapEnv) (q : BitVec 64) (c : Ctx) (s : State) : Prop :=
  q ≠ 0#64 ∧ q.toNat + ctxSize ≤ 2 ^ 48 ∧
  (c.zeroed = true → s.mem.read64 q = 0#64) ∧
  (c.zeroed = false →
    s.mem.read64 q = aeadAddr c.aead ∧
    readBytes s.mem (q + ctxKeyOff) 32 = c.key ∧
    (s.mem.read8 (q + ctxTagLenOff)).toNat = c.tagLen ∧ c.tagLen ≤ 16 ∧ 1 ≤ c.tagLen)

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q791.CtxLeaf
/-!
# M16: helpers for the leaf-shaped API functions

`LeafFin s S' v`: the final states `S'` of a run from `s` that only wrote `x0 := v b` (and maybe
scratch registers it does not care about are untouched), and returned to `x30` with the entry
`sp`. From it: `LowEq` with any `Secrets.afterCall sec (x0 public) M`, `LeafPost`, `EnvKept`,
`ImageLoaded`. Also a load from readable (not writable) memory, `stepLdrR`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789

/-- The pair of entry states (as `Q791.Assemble.pair`). -/
noncomputable abbrev pair (s₁ s₂ : State) : Bool → State := fun b => cond b s₂ s₁

/-- The final states of a leaf-shaped run: memory and everything but `x0` and `pc` kept. -/
structure LeafFin (s S' : Bool → State) (v : Bool → BitVec 64) : Prop where
  mem : ∀ b, (S' b).mem = (s b).mem
  st : ∀ b, (S' b).status = (s b).status
  vregs : ∀ b, (S' b).vregs = (s b).vregs
  tp : ∀ b, (S' b).tpidrEl0 = (s b).tpidrEl0
  fpsr : ∀ b, (S' b).fpsr = (s b).fpsr
  dit : ∀ b, (S' b).dit = (s b).dit
  excl : ∀ b, (S' b).exclFails = (s b).exclFails
  os : ∀ b, (S' b).os = (s b).os
  sp : ∀ b, (S' b).sp = (s b).sp
  pc : ∀ b, (S' b).pc = (s b).regs.read 30#5
  x0 : ∀ b, (S' b).regs.read 0#5 = v b
  regs : ∀ b (i : BitVec 5), i ≠ 0#5 → (S' b).regs.read i = (s b).regs.read i

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q791.CtxApi
/-!
# M16: facts at the entry of an API function on a context object

From `ApiPre`, `ObjOk` and `CtxHolds CInv`: the argument registers, the object's bytes
read-write, the `ctx->aead` pointer (the same in both runs: it is fixed by the public `ae`,
`zeroed`), and the success-path postcondition of a leaf-shaped run (`LeafFin`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789

variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s : State}

/-- The `ctx->aead` word of a represented context: fixed by the public `zeroed`, `ae`. -/
noncomputable def aeadWord (p : ApiArgs) : BitVec 64 := if p.zeroed then 0#64 else aeadAddr p.ae

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q791.CtxObjW
/-!
# M16: runs that also write the context object, and tail calls

`GWO p sh s₀`: the write set of an API function that may write its context object (stack below
the entry `sp`, outputs, cells, and `CtxObj p.q`). `apiPost_quietO` is `Q789.apiPost_quiet` for
it. `reach_tail`: a tail call (`b f` with the entry `sp` and `x30`) whose callee meets a
`CtCallOut` contract ends the caller's run at the callee's stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State}

/-- The write set, the context object included. -/
noncomputable def GWO (p : ApiArgs) (sh : Shape) (s₀ : State) (a : BitVec 64) : Prop :=
  GW p sh s₀ a ∨ CtxObj p.q a

end

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q791.CtxFin
/-!
# M16: the end of an API function that wrote its stack frame and its object

`RegFin s S' W`: the final states `S'` of runs from `s` that wrote only bytes of `W` (stack below
the entry `sp`, the context object), restored `sp`, `x0` and the callee-saved registers, and
returned to `x30`. From it: `LowEq` with `Secrets.afterCall sec (x0 public) M` for `W ⊆ M`,
`AbiReturn`, `Quiet`, `ImageLoaded`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789 Q789.SealErr

structure RegFin (s S' : Bool → State) (W : BitVec 64 → Prop) : Prop where
  wrote : ∀ b, Wrote W (s b).mem (S' b).mem
  st : ∀ b, (S' b).status = (s b).status
  vregs : ∀ b, (S' b).vregs = (s b).vregs
  tp : ∀ b, (S' b).tpidrEl0 = (s b).tpidrEl0
  fpsr : ∀ b, (S' b).fpsr = (s b).fpsr
  dit : ∀ b, (S' b).dit = (s b).dit
  excl : ∀ b, (S' b).exclFails = (s b).exclFails
  os : ∀ b, (S' b).os = (s b).os
  sp : ∀ b, (S' b).sp = (s b).sp
  pc : ∀ b, (S' b).pc = (s b).regs.read 30#5
  keep : ∀ b (i : BitVec 5), (i = 0#5 ∨ 19 ≤ i.toNat) → (S' b).regs.read i = (s b).regs.read i

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q791.CtxGetIv
/-!
# M16 `CtxOk.getIv`: `EVP_AEAD_CTX_get_iv`

```
1005f90 ldr x8, [x0]             ; ctx->aead = aeadAddr p.ae
1005f94 ldr x3, [x8, #0x38]      ; aead->get_iv = NULL for both AEADs (.rodata)
1005f98 cbz x3, 1005fa0          ; taken
1005fa0 stp x29, x30, [sp, #-16]!
1005fa4 adrp x3, 0x1000000
1005fa8 add x3, x3, #0x280
1005fac mov w0, #30
1005fb0 mov w1, wzr
1005fb4 mov w2, #66
1005fb8 mov w4, #591
1005fbc mov x29, sp
1005fc0 bl ERR_put_error         ; ErrOk.put, lib 30, reason 66
1005fc4 mov w0, wzr
1005fc8 ldp x29, x30, [sp], #16
1005fcc ret
```
The put is called with the secrets `secG`: `x5`–`x29`, the caller's `x30`/`x31` if secret (the
argument registers `x0`–`x4` hold public constants), the caller's vector registers, the flags, the
caller's secret memory and the stack below the entry `sp`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.Ctx

open Q789 Q789.SealErr

/-- The secrets at the call to `ERR_put_error`. -/
noncomputable def secG (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := 5 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo := p.sec.vlo
  vhi := p.sec.vhi
  flags := True
  mem a := p.sec.mem a ∨ stackBelow p.stackLo top a

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q791.CtxZero
/-!
# M16 `CtxOk.zero`: `EVP_AEAD_CTX_zero`

`mov w1, wzr; mov w2, #576; b memset` (0x1005168): a tail call of musl's `memset(ctx, 0, 576)`
(M2 `MemOk.memset`, `reach_tail`). Afterwards every byte of the object is zero, so the `aead` word
is `NULL`: the object represents `{c with zeroed := true}` for every `c` it represented.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789 Q789.SealErr

/-- The secrets at the `memset` call: the caller's, with `x0`–`x2` public. -/
noncomputable def zeroSec (p : ApiArgs) : Secrets := { p.sec with regs := fun i => p.sec.regs i ∧ 3 ≤ i.toNat }

/-- `memset`'s public parameter. -/
noncomputable def zeroSetArgs (p : ApiArgs) : PlainArgs SetArgs :=
  { sec := zeroSec p, stackLo := p.stackLo, arg := { dst := p.q, c := 0#8, n := ctxSize } }

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q798.InitPut
/-!
# q798: q789's quiet-segment composition with the context object in the write set

`errCallPre_ofO`, `apiPost_putO`: `Q789.errCallPre_of` and `Q789.apiPost_put` for segments that
also write the context object (`GWO`, `CtxObjW.lean`), as `init`'s paths do (`ctx->aead` stored
before the method's `ERR_put_error`, `NULL` stored after the API's).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-! ## The final states of an `init`-shaped run -/

/-- The final states `S'` of runs from `s` that wrote only bytes of `W`, restored `sp` and
`x19`–`x30`, wrote at most `v0`, `v1` among the vector registers, returned the same `x0` in
both runs, and returned to `x30`. -/
structure FinI (s S' : Bool → State) (W : BitVec 64 → Prop) : Prop where
  wrote : ∀ b, Wrote W (s b).mem (S' b).mem
  st : ∀ b, (S' b).status = (s b).status
  vregs : ∀ b (i : BitVec 5), 2 ≤ i.toNat → (S' b).vregs.read i = (s b).vregs.read i
  tp : ∀ b, (S' b).tpidrEl0 = (s b).tpidrEl0
  fpsr : ∀ b, (S' b).fpsr = (s b).fpsr
  dit : ∀ b, (S' b).dit = (s b).dit
  excl : ∀ b, (S' b).exclFails = (s b).exclFails
  os : ∀ b, (S' b).os = (s b).os
  sp : ∀ b, (S' b).sp = (s b).sp
  pc : ∀ b, (S' b).pc = (s b).regs.read 30#5
  x0 : (S' false).regs.read 0#5 = (S' true).regs.read 0#5
  keep : ∀ b (i : BitVec 5), 19 ≤ i.toNat → (S' b).regs.read i = (s b).regs.read i

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.InitKey
/-!
# q798: the method's key store

`aead_chacha20_poly1305_init` loads the 32 key bytes with `ldp q1, q0, [x1]` and stores them with
`stur q0, [x0, #0x18]; stur q1, [x0, #8]` after the tag-length byte (`strb w8, [x0, #0x238]`):
`key_store` reads the 32 bytes at `q + 8` back.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-! ## The contract's pieces, named -/

/-- `init`'s entry condition (`CtCallOut`'s and the field's). -/
noncomputable def InitPre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : State) : Prop :=
  EnvOk s ∧ s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites ctxInitAddr ∧
    (ApiPre HInv EInv env p (initShape p) s ∧ ObjOk p ∧ p.k1 < 2 ^ 64)

/-- `init`'s postcondition. -/
noncomputable def InitPost (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (w : Live × List (BitVec 32)) (s₀ s : State) : Prop :=
  ApiPost HInv EInv env p (initShape p) [] w s₀ s ∧
    retInt s = boolInt (decide (p.key.2 = 32 ∧ p.k1 ≤ 16)) ∧
    (decide (p.key.2 = 32 ∧ p.k1 ≤ 16) = true →
      Q791.Ctx.CInv env p.q ⟨p.ae, bufBytes s₀.mem p.key, effTagLen p.k1, false⟩ s)

/-- What the lockstep runs of `init` must reach. -/
noncomputable def InitQ (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s₀ S' : Bool → State) : Prop :=
  (∀ b, ImageLoaded (S' b)) ∧ ∃ w : Live × List (BitVec 32),
    LowEq (apiSecOut p (initShape p) (fun _ => False) (s₀ false)) (S' false) (S' true) ∧
    ∀ b, EnvKept (s₀ b) (S' b) ∧ (S' b).dit = (s₀ b).dit ∧ InitPost HInv EInv env p w (s₀ b) (S' b)

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.InitPre
/-!
# q798 `init`: entry facts, and the prefix to the method call (`key_len = 32`)

```
1005248 stp x29, x30, [sp, #-32]!
100524c ldr x8, [x1, #8]      ; 0x1003a94
1005250 str x19, [sp, #16]
1005254 mov x19, x0
1005258 mov x29, sp
100525c cbz x8, ...           ; not taken
1005260 ldrb w8, [x1]         ; 32
1005264 cmp x3, x8
1005268 b.ne 10052b0          ; not taken (key_len = 32)
100526c str x1, [x19]         ; ctx->aead
1005270 ldr x8, [x1, #8]      ; 0x1003a94
1005274 cbz x8, ...           ; not taken
1005278 mov x0, x19; mov x1, x2; mov x2, x3; mov x3, x4
1005288 blr x8
```
`MethodIn s₀ U`: what holds at the method's entry `U`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-- At the method's entry (`blr` done), from the API's entry states `s₀`. -/
structure MethodIn (p : ApiArgs) (s₀ U : Bool → State) : Prop where
  mem : ∀ b, (U b).mem = (((((s₀ b).mem.write64 ((s₀ false).sp - 32#64) ((s₀ b).regs.read 29#5)).write64
    ((s₀ false).sp - 32#64 + 8#64) ((s₀ b).regs.read 30#5)).write64 ((s₀ false).sp - 32#64 + 0x10#64)
      ((s₀ b).regs.read 19#5)).write64 p.q (aeadAddr p.ae))
  sp : ∀ b, (U b).sp = (s₀ false).sp - 32#64
  pc : ∀ b, (U b).pc = 0x1003a94#64
  st : ∀ b, (U b).status = .Running
  dit : ∀ b, (U b).dit = true
  os : ∀ b, (U b).os = (s₀ b).os
  tp : ∀ b, (U b).tpidrEl0 = (s₀ b).tpidrEl0
  vregs : ∀ b, (U b).vregs = (s₀ b).vregs
  fpsr : ∀ b, (U b).fpsr = (s₀ b).fpsr
  excl : ∀ b, (U b).exclFails = (s₀ b).exclFails
  x0 : ∀ b, (U b).regs.read 0#5 = p.q
  x1 : ∀ b, (U b).regs.read 1#5 = p.key.1
  x2 : ∀ b, (U b).regs.read 2#5 = 32#64
  x3 : ∀ b, (U b).regs.read 3#5 = BitVec.ofNat 64 p.k1
  x4 : ∀ b, (U b).regs.read 4#5 = BitVec.ofNat 64 p.k1
  x19 : ∀ b, (U b).regs.read 19#5 = p.q
  x29 : ∀ b, (U b).regs.read 29#5 = (s₀ false).sp - 32#64
  x30 : ∀ b, (U b).regs.read 30#5 = 0x100528c#64
  keep : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i ≠ 8#5 → i ≠ 19#5 → i ≠ 29#5 → i ≠ 30#5 →
    (U b).regs.read i = (s₀ b).regs.read i

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.DirPre
/-!
# q798 `initDir` (`EVP_AEAD_CTX_init_with_direction`): entry facts and the prefix to the method

The same as `init` (`InitPre.lean`) with the key-length check first and the method's return site
`0x10053ac`:
```
1005370 stp x29, x30, [sp, #-32]!
1005374 ldrb w8, [x1]         ; 32
1005378 str x19, [sp, #16]
100537c mov x19, x0
1005380 mov x29, sp
1005384 cmp x3, x8
1005388 b.ne 10053b4          ; path A when taken
100538c str x1, [x19]         ; ctx->aead
1005390 ldr x8, [x1, #8]      ; 0x1003a94
1005394 cbz x8, ...           ; not taken
1005398 mov x0, x19; mov x1, x2; mov x2, x3; mov x3, x4
10053a8 blr x8
10053ac cbnz w0, 10053d8; b 10053d0
10053b4 adrp x3; add x3, x3, #0x280; mov w0, #30; mov w1, wzr; mov w2, #120; mov w4, #87
10053cc bl ERR_put_error
10053d0 mov w0, wzr; str xzr, [x19]
10053d8 ldr x19, [sp, #16]; ldp x29, x30, [sp], #32; ret
```
The `direction` argument (`x5`) is not read: `aead_chacha20_poly1305_init` has no `init_with_direction`
slot (`ldr x8, [x1, #8]` is the `init` slot and is non-null).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-- `initDir`'s entry condition (without `direction ≤ 1`, which the code does not use). -/
noncomputable def DirPre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : State) : Prop :=
  EnvOk s ∧ s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites ctxInitDirAddr ∧
    (ApiPre HInv EInv env p (initDirShape p) s ∧ ObjOk p ∧ p.k1 < 2 ^ 64)

/-- `initDir`'s postcondition. -/
noncomputable def DirPost (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (w : Live × List (BitVec 32)) (s₀ s : State) : Prop :=
  ApiPost HInv EInv env p (initDirShape p) [] w s₀ s ∧
    retInt s = boolInt (decide (p.key.2 = 32 ∧ p.k1 ≤ 16)) ∧
    (decide (p.key.2 = 32 ∧ p.k1 ≤ 16) = true →
      Q791.Ctx.CInv env p.q ⟨p.ae, bufBytes s₀.mem p.key, effTagLen p.k1, false⟩ s)

/-- What the lockstep runs of `initDir` must reach. -/
noncomputable def DirQ (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s₀ S' : Bool → State) : Prop :=
  (∀ b, ImageLoaded (S' b)) ∧ ∃ w : Live × List (BitVec 32),
    LowEq (apiSecOut p (initDirShape p) (fun _ => False) (s₀ false)) (S' false) (S' true) ∧
    ∀ b, EnvKept (s₀ b) (S' b) ∧ (S' b).dit = (s₀ b).dit ∧ DirPost HInv EInv env p w (s₀ b) (S' b)

/-- At the method's entry (`blr` done), from the API's entry states `s₀`. -/
structure DirMethodIn (p : ApiArgs) (s₀ U : Bool → State) : Prop where
  mem : ∀ b, (U b).mem = (((((s₀ b).mem.write64 ((s₀ false).sp - 32#64) ((s₀ b).regs.read 29#5)).write64
    ((s₀ false).sp - 32#64 + 8#64) ((s₀ b).regs.read 30#5)).write64 ((s₀ false).sp - 32#64 + 0x10#64)
      ((s₀ b).regs.read 19#5)).write64 p.q (aeadAddr p.ae))
  sp : ∀ b, (U b).sp = (s₀ false).sp - 32#64
  pc : ∀ b, (U b).pc = 0x1003a94#64
  st : ∀ b, (U b).status = .Running
  dit : ∀ b, (U b).dit = true
  os : ∀ b, (U b).os = (s₀ b).os
  tp : ∀ b, (U b).tpidrEl0 = (s₀ b).tpidrEl0
  vregs : ∀ b, (U b).vregs = (s₀ b).vregs
  fpsr : ∀ b, (U b).fpsr = (s₀ b).fpsr
  excl : ∀ b, (U b).exclFails = (s₀ b).exclFails
  x0 : ∀ b, (U b).regs.read 0#5 = p.q
  x1 : ∀ b, (U b).regs.read 1#5 = p.key.1
  x2 : ∀ b, (U b).regs.read 2#5 = 32#64
  x3 : ∀ b, (U b).regs.read 3#5 = BitVec.ofNat 64 p.k1
  x4 : ∀ b, (U b).regs.read 4#5 = BitVec.ofNat 64 p.k1
  x19 : ∀ b, (U b).regs.read 19#5 = p.q
  x29 : ∀ b, (U b).regs.read 29#5 = (s₀ false).sp - 32#64
  x30 : ∀ b, (U b).regs.read 30#5 = 0x10053ac#64
  keep : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i ≠ 8#5 → i ≠ 19#5 → i ≠ 29#5 → i ≠ 30#5 →
    (U b).regs.read i = (s₀ b).regs.read i

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.FreeBase
/-!
# q798 `free` (`EVP_AEAD_CTX_free`): the contract's pieces and the tail call `b OPENSSL_free`

```
1005304 cbz x0, 100533c       ; not taken (`q ≠ 0`)
1005308 ldr x8, [x0]          ; ctx->aead
100530c cbz x8, 1005338       ; taken iff the context is cleared
1005310 stp x29, x30, [sp, #-32]!; ldr x8, [x8, #24]; str x19, [sp, #16]; mov x29, sp; mov x19, x0
1005324 blr x8                ; 0x1003b00: ret
1005328 mov x0, x19; str xzr, [x19]; ldr x19, [sp, #16]; ldp x29, x30, [sp], #32
1005338 b OPENSSL_free        ; tail call (`free_tail`): `OsslOk.free` of the block `(q - 8, 584)`
```
`free_tail`: from the states at `0x1005338` (entry registers but `x8`, entry `sp`, bytes written
only in the stack below `sp` and the object) the runs reach the field's postcondition through
`OsslOk.free`, whose secrets are the caller's plus the stack below `sp` and the object.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-- `free`'s entry condition (`CtCall`'s and the field's). -/
noncomputable def FreePre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : State) : Prop :=
  EnvOk s ∧ s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites ctxFreeAddr ∧
    (ApiPre HInv EInv env p (ctxOnlyShape p) s ∧
      OsslBlock p.L p.idx s p.q ctxSize ∧ (p.q - 8#64, ctxSize + 8) ∉ p.O ∧
      (∀ a, OsslPrefix p.q a → ¬ p.sec.mem a) ∧
      ∃ c, CtxHolds Q791.Ctx.CInv env p c s)

/-- What the lockstep runs of `free` must reach. -/
noncomputable def FreeQ (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s₀ S' : Bool → State) : Prop :=
  (∀ b, ImageLoaded (S' b)) ∧ ∃ _w : Unit,
    LowEq ((apiSecOut p (ctxOnlyShape p) (fun _ => False) (s₀ false)).minusMem
      (InRange (p.q - 8#64) (ctxSize + 8))) (S' false) (S' true) ∧
    ∀ b, EnvKept (s₀ b) (S' b) ∧ (S' b).dit = (s₀ b).dit ∧
      (HeapCallPost env p.L p.stackLo (InRange (p.q - 8#64) (ctxSize + 8))
        (InRange (p.q - 8#64) (ctxSize + 8)) (s₀ b) (S' b) ∧
      HInv env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund (ctxSize + 8))
        (p.n + mapCountCost (ctxSize + 8)) (p.t + mapByteCost (ctxSize + 8)) (S' b) ∧
      EInv env p.O p.Q (S' b))

/-- The secrets at the tail call: the caller's, the stack below `sp` and the object. -/
noncomputable def freeSec (p : ApiArgs) (sp : BitVec 64) : Secrets :=
  { p.sec with mem := fun a => p.sec.mem a ∨ stackBelow p.stackLo sp a ∨ CtxObj p.q a }

/-- `OPENSSL_free`'s parameter at the tail call. -/
noncomputable def freeArgs (p : ApiArgs) (sp : BitVec 64) : HeapArgs :=
  { sec := freeSec p sp, L := p.L, R := p.R, b := p.b, n := p.n, t := p.t, req := ctxSize,
    req2 := 0, idx := p.idx, stackLo := p.stackLo }

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.MethBase
/-!
# q798 `new`: the method `aead_chacha20_poly1305_init` (0x1003a94) as a reusable block

`EVP_AEAD_CTX_new` calls the method with `blr` from inside its own frame (return site
`0x10051e0`, not a direct-call site, so the method has no `CtCallOut` contract). `reach_meth`
(`MethC`, `MethB`) runs the method from states `U` meeting `MethIn` (an `ApiPre` of the
method's own shape `methShape` at `U`, the object's first word already `aead`) and hands the
continuation the method's `ApiPost`, its status and, on success, `CInv`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-- The method's arguments (`ctx, key, key_len, tag_len`); its stack need is the API's but for
`new`'s 64-byte frame. -/
noncomputable def methShape (p : ApiArgs) : Shape :=
  { args := [p.q, p.key.1, len64 p.key.2, len64 p.k1], ins := [p.key], outs := [], cells := [],
    arrays := [], allocs := [], need := ctxStackNeed - 64 }

/-- At the method's entry, returning to `ret`. -/
structure MethIn (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (ret : BitVec 64) (U : Bool → State) : Prop where
  A : ∀ b, ApiPre HInv EInv env p (methShape p) (U b)
  obj : ObjOk p
  k1 : p.k1 < 2 ^ 64
  k32 : p.key.2 = 32
  aead : ∀ b, (U b).mem.read64 p.q = aeadAddr p.ae
  env : ∀ b, EnvOk (U b)
  dit : ∀ b, (U b).dit = true
  st : ∀ b, (U b).status = .Running
  il : ∀ b, ImageLoaded (U b)
  pc : ∀ b, (U b).pc = 0x1003a94#64
  x30 : ∀ b, (U b).regs.read 30#5 = ret
  al : ∀ b, (U b).sp.toNat % 16 = 0
  low : LowEq p.sec (U false) (U true)

/-- The method's postcondition. -/
noncomputable def MethPost (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (w : Live × List (BitVec 32)) (s₀ s : State) : Prop :=
  ApiPost HInv EInv env p (methShape p) [] w s₀ s ∧
    retInt s = boolInt (decide (p.k1 ≤ 16)) ∧ (p.k1 ≤ 16 → w.1 = []) ∧
    (p.k1 ≤ 16 → Q791.Ctx.CInv env p.q ⟨p.ae, bufBytes s₀.mem p.key, effTagLen p.k1, false⟩ s)

/-- The continuation `reach_meth` hands the method's results to. -/
noncomputable def MethCont (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (k : State → State) (s₀ U : Bool → State) (Q : (Bool → State) → Prop) : Prop :=
  ∀ (T : Bool → State) (w : Live × List (BitVec 32)), (∀ b, ImageLoaded (T b)) →
    LowEq (apiSecOut p (methShape p) (fun _ => False) (U false)) (T false) (T true) →
    (∀ b, EnvKept (U b) (T b) ∧ (T b).dit = (U b).dit ∧ MethPost HInv EInv env p w (U b) (T b)) →
    Reach k s₀ T Q

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.NewBase
/-!
# q798 `new` (`EVP_AEAD_CTX_new`): the plan and the shared pieces

Frame `B = sp - 64`: `[B]` x29, `[B+8]` x30, `[B+16]` x23, `[B+32]` x22, `[B+40]` x21,
`[B+48]` x20, `[B+56]` x19; then `x22 = aead`, `x21 = key`, `x20 = key_len`, `x19 = tag_len`.

1. `NewPro`: the prologue, `OPENSSL_malloc(576)` (`OsslOk.malloc`: a fresh block `(u - 8, 584)`,
   never null, so `cbz x0` falls through), `memset(u, 0, 576)` (`MemOk.memset`), `x23 = u`:
   the states `NewMid` at 0x10051b4.
2. From `NewMid`, `ldr x8, [x22, #8]` is the method (non-null), `ldrb w9, [x22]` is 32:
   - `key_len ≠ 32`: `ERR_put_error(30, 0, 120, ..., 87)` (`NewA`);
   - else `ctx->aead = aead`, `blr x8`: the method (`reach_meth`, `MethB`/`MethC`) on the
     parameter `newP p u 4` (`ApiPre` of `methShape` at the call), then `cbz w0`;
   - failure (`NewTail`): `str xzr, [u]`, `OPENSSL_free(u)` (`OsslOk.free`, the block's index
     `L.length`), `x0 = 0`;
   - the epilogue restores the frame (`NewEpi`) and `NewFin` assembles `ApiPost` with the
     credits: success keeps the block (`K = [(u - 8, 584)]`), failure refunds it.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-- `new`'s entry condition (`CtCallOut`'s and the field's). -/
noncomputable def NewPre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : State) : Prop :=
  EnvOk s ∧ s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites ctxNewAddr ∧
    (ApiPre HInv EInv env p (newShape p) s ∧ p.q = 0#64 ∧ p.k1 < 2 ^ 64)

/-- `new`'s postcondition. -/
noncomputable def NewPost (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (w : Live × List (BitVec 32)) (s₀ s : State) : Prop :=
  let q := s.regs.read 0
  let ok := decide (p.key.2 = 32 ∧ p.k1 ≤ 16)
  (q ≠ 0#64 ↔ ok = true) ∧
  ApiPost HInv EInv env p (newShape p) (if q = 0#64 then [] else [(q - 8#64, ctxSize + 8)])
    w s₀ s ∧
  (q ≠ 0#64 → readLe s.mem (q - 8#64) 8 = ctxSize ∧
    Q791.Ctx.CInv env q ⟨p.ae, bufBytes s₀.mem p.key, effTagLen p.k1, false⟩ s)

/-- What the lockstep runs of `new` must reach. -/
noncomputable def NewQ (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s₀ S' : Bool → State) : Prop :=
  (∀ b, ImageLoaded (S' b)) ∧ ∃ w : Live × List (BitVec 32),
    LowEq (apiSecOut p (newShape p)
      (fun a => (S' false).regs.read 0 ≠ 0#64 ∧ CtxObj ((S' false).regs.read 0) a) (s₀ false))
      (S' false) (S' true) ∧
    ∀ b, EnvKept (s₀ b) (S' b) ∧ (S' b).dit = (s₀ b).dit ∧ NewPost HInv EInv env p w (s₀ b) (S' b)

/-- The secrets inside `new` (`top` the entry `sp`): the caller's, the registers from `x r` to
`x29`, the caller-saved vector registers, the flags, the stack below the entry `sp`. -/
noncomputable def secR (p : ApiArgs) (top : BitVec 64) (r : Nat) : Secrets where
  regs i := (r ≤ i.toNat ∧ i.toNat ≤ 29) ∨ p.sec.regs i
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ stackBelow p.stackLo top a

/-- The block of the object `u`. -/
noncomputable def blkOf (u : BitVec 64) : BitVec 64 × Nat := (u - 8#64, ctxSize + 8)

/-- The parameter after `OPENSSL_malloc`: the object `u`, its block live, its credits spent. -/
noncomputable def newP (p : ApiArgs) (top u : BitVec 64) (r : Nat) : ApiArgs :=
  { p with
    sec := secR p top r
    q := u
    L := p.L ++ [blkOf u]
    b := p.b - mallocPhysCost (ctxSize + 8)
    n := p.n - mapCountCost (ctxSize + 8)
    t := p.t - mapByteCost (ctxSize + 8) }

/-- The operating-system fields `HeapCallPost` keeps. -/
noncomputable def OsK (s₀ s : State) : Prop :=
  s.os.brkStart = s₀.os.brkStart ∧
  s.os.fs = s₀.os.fs ∧ s.os.trace = s₀.os.trace ∧ s.os.sigActions = s₀.os.sigActions ∧
  s.os.sigAltStack = s₀.os.sigAltStack ∧ s.os.sigMask = s₀.os.sigMask ∧
  s.os.sigPending = s₀.os.sigPending

/-- At 0x10051b4, after `memset`: the fresh object `u`, from the entry states `s₀`. -/
structure NewMid (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s₀ M : Bool → State) (u : BitVec 64) : Prop where
  pc : ∀ b, (M b).pc = 0x10051b4#64
  st : ∀ b, (M b).status = .Running
  dit : ∀ b, (M b).dit = true
  il : ∀ b, ImageLoaded (M b)
  envOk : ∀ b, EnvOk (M b)
  sp : ∀ b, (M b).sp = (s₀ false).sp - 64#64
  r19 : ∀ b, (M b).regs.read 19#5 = len64 p.k1
  r20 : ∀ b, (M b).regs.read 20#5 = len64 p.key.2
  r21 : ∀ b, (M b).regs.read 21#5 = p.key.1
  r22 : ∀ b, (M b).regs.read 22#5 = aeadAddr p.ae
  r23 : ∀ b, (M b).regs.read 23#5 = u
  keep : ∀ b (i : BitVec 5), 24 ≤ i.toNat → i.toNat ≤ 28 → (M b).regs.read i = (s₀ b).regs.read i
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((M b).vregs.read i).extractLsb' 0 64 = ((s₀ b).vregs.read i).extractLsb' 0 64
  f0 : ∀ b, (M b).mem.read64 ((s₀ false).sp - 64#64) = (s₀ b).regs.read 29#5
  f8 : ∀ b, (M b).mem.read64 ((s₀ false).sp - 64#64 + 8#64) = (s₀ b).regs.read 30#5
  f16 : ∀ b, (M b).mem.read64 ((s₀ false).sp - 64#64 + 0x10#64) = (s₀ b).regs.read 23#5
  f32 : ∀ b, (M b).mem.read64 ((s₀ false).sp - 64#64 + 0x20#64) = (s₀ b).regs.read 22#5
  f40 : ∀ b, (M b).mem.read64 ((s₀ false).sp - 64#64 + 0x28#64) = (s₀ b).regs.read 21#5
  f48 : ∀ b, (M b).mem.read64 ((s₀ false).sp - 64#64 + 0x30#64) = (s₀ b).regs.read 20#5
  f56 : ∀ b, (M b).mem.read64 ((s₀ false).sp - 64#64 + 0x38#64) = (s₀ b).regs.read 19#5
  fresh : ∀ b, FreshBlock env.others p.L (M b).mem (u - 8#64) (ctxSize + 8)
  hdr : ∀ b, readLe (M b).mem (u - 8#64) 8 = ctxSize
  hinv : ∀ b, HInv env (p.L ++ [blkOf u]) p.R (p.b - mallocPhysCost (ctxSize + 8))
    (p.n - mapCountCost (ctxSize + 8)) (p.t - mapByteCost (ctxSize + 8)) (M b)
  einv : ∀ b, EInv env p.O p.Q (M b)
  mf : ∀ b, MemFrame (HeapCallFp env p.L p.stackLo (s₀ b) (fun _ => False)) (s₀ b) (M b)
  pk : ∀ b, PermKept (fun a => env.others a ∨ InLive p.L a) (s₀ b) (M b)
  os : ∀ b, OsK (s₀ b) (M b)
  ek : ∀ b, EnvKept (s₀ b) (M b)
  low : LowEq (secR p (s₀ false).sp 1) (M false) (M true)

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.NewPro1
/-!
# q798 `new`: the prologue, up to `bl OPENSSL_malloc`

```
1005174 stp x29, x30, [sp, #-64]!; stp x22, x21, [sp, #32]; mov x22, x0; mov w0, #576
1005184 str x23, [sp, #16]; mov x29, sp; mov x21, x1; stp x20, x19, [sp, #48]
1005194 mov x19, x3; mov x20, x2
100519c bl OPENSSL_malloc
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-- The frame's stores. -/
noncomputable def frameMem (m : Memory) (B v29 v30 v22 v21 v23 v20 v19 : BitVec 64) : Memory :=
  ((((((m.write64 B v29).write64 (B + 8#64) v30).write64 (B + 0x20#64) v22).write64
    (B + 0x20#64 + 8#64) v21).write64 (B + 0x10#64) v23).write64 (B + 0x30#64) v20).write64
    (B + 0x30#64 + 8#64) v19

/-- At `OPENSSL_malloc`'s entry, from the entry states `s₀`. -/
structure AtMalloc (p : ApiArgs) (s₀ S : Bool → State) : Prop where
  pc : ∀ b, (S b).pc = osslMallocAddr
  st : ∀ b, (S b).status = .Running
  dit : ∀ b, (S b).dit = true
  mem : ∀ b, (S b).mem = frameMem (s₀ b).mem ((s₀ false).sp - 64#64) ((s₀ b).regs.read 29#5)
    ((s₀ b).regs.read 30#5) ((s₀ b).regs.read 22#5) ((s₀ b).regs.read 21#5)
    ((s₀ b).regs.read 23#5) ((s₀ b).regs.read 20#5) ((s₀ b).regs.read 19#5)
  sp : ∀ b, (S b).sp = (s₀ false).sp - 64#64
  x0 : ∀ b, (S b).regs.read 0#5 = BitVec.ofNat 64 ctxSize
  x1 : ∀ b, (S b).regs.read 1#5 = p.key.1
  x2 : ∀ b, (S b).regs.read 2#5 = len64 p.key.2
  x3 : ∀ b, (S b).regs.read 3#5 = len64 p.k1
  x19 : ∀ b, (S b).regs.read 19#5 = len64 p.k1
  x20 : ∀ b, (S b).regs.read 20#5 = len64 p.key.2
  x21 : ∀ b, (S b).regs.read 21#5 = p.key.1
  x22 : ∀ b, (S b).regs.read 22#5 = aeadAddr p.ae
  x29 : ∀ b, (S b).regs.read 29#5 = (s₀ false).sp - 64#64
  x30 : ∀ b, (S b).regs.read 30#5 = 0x10051a0#64
  keep : ∀ b (i : BitVec 5), (4 ≤ i.toNat ∧ i.toNat ≤ 18) ∨ (23 ≤ i.toNat ∧ i.toNat ≤ 28) ∨
    i = 31#5 → (S b).regs.read i = (s₀ b).regs.read i
  vregs : ∀ b, (S b).vregs = (s₀ b).vregs
  pstate : ∀ b, (S b).pstate = (s₀ b).pstate
  fpsr : ∀ b, (S b).fpsr = (s₀ b).fpsr
  excl : ∀ b, (S b).exclFails = (s₀ b).exclFails
  tp : ∀ b, (S b).tpidrEl0 = (s₀ b).tpidrEl0
  os : ∀ b, (S b).os = (s₀ b).os

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.NewPro2
/-!
# q798 `new`: `OPENSSL_malloc(576)` and `memset(u, 0, 576)`, to `NewMid`

```
100519c bl OPENSSL_malloc      ; OsslOk.malloc: a fresh block (u - 8, 584), u ≠ 0
10051a0 cbz x0, 1005234        ; not taken
10051a4 mov w1, wzr; mov w2, #576; mov x23, x0
10051b0 bl memset              ; MemOk.memset
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-- `OPENSSL_malloc`'s parameter. -/
noncomputable def mallocArgs (p : ApiArgs) (top : BitVec 64) : HeapArgs :=
  { sec := secR p top 3, L := p.L, R := p.R, b := p.b, n := p.n, t := p.t, req := ctxSize,
    req2 := 0, idx := 0, stackLo := p.stackLo }

/-- `memset`'s parameter. -/
noncomputable def msetArgs (p : ApiArgs) (top u : BitVec 64) : PlainArgs SetArgs :=
  { sec := secR p top 3, stackLo := p.stackLo, arg := { dst := u, c := 0#8, n := ctxSize } }

/-- At `memset` (0x100d800), after `OPENSSL_malloc` and the argument moves. -/
structure AtMset (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s₀ U : Bool → State) (u : BitVec 64) : Prop where
  pc : ∀ b, (U b).pc = memsetAddr
  st : ∀ b, (U b).status = .Running
  dit : ∀ b, (U b).dit = true
  il : ∀ b, ImageLoaded (U b)
  ek : ∀ b, EnvKept (s₀ b) (U b)
  sp : ∀ b, (U b).sp = (s₀ false).sp - 64#64
  x0 : ∀ b, (U b).regs.read 0#5 = u
  x1 : ∀ b, (U b).regs.read 1#5 = 0#64
  x2 : ∀ b, (U b).regs.read 2#5 = len64 ctxSize
  x30 : ∀ b, (U b).regs.read 30#5 = 0x10051b4#64
  r19 : ∀ b, (U b).regs.read 19#5 = len64 p.k1
  r20 : ∀ b, (U b).regs.read 20#5 = len64 p.key.2
  r21 : ∀ b, (U b).regs.read 21#5 = p.key.1
  r22 : ∀ b, (U b).regs.read 22#5 = aeadAddr p.ae
  r23 : ∀ b, (U b).regs.read 23#5 = u
  keep : ∀ b (i : BitVec 5), 24 ≤ i.toNat → i.toNat ≤ 28 → (U b).regs.read i = (s₀ b).regs.read i
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((U b).vregs.read i).extractLsb' 0 64 = ((s₀ b).vregs.read i).extractLsb' 0 64
  frame : ∀ b, ∀ a, InRange ((s₀ false).sp - 64#64) 64 a → (U b).mem.read8 a =
    (frameMem (s₀ b).mem ((s₀ false).sp - 64#64) ((s₀ b).regs.read 29#5)
      ((s₀ b).regs.read 30#5) ((s₀ b).regs.read 22#5) ((s₀ b).regs.read 21#5)
      ((s₀ b).regs.read 23#5) ((s₀ b).regs.read 20#5) ((s₀ b).regs.read 19#5)).read8 a
  fresh : ∀ b, FreshBlock env.others p.L (U b).mem (u - 8#64) (ctxSize + 8)
  hdr : ∀ b, readLe (U b).mem (u - 8#64) 8 = ctxSize
  hinv : ∀ b, HInv env (p.L ++ [blkOf u]) p.R (p.b - mallocPhysCost (ctxSize + 8))
    (p.n - mapCountCost (ctxSize + 8)) (p.t - mapByteCost (ctxSize + 8)) (U b)
  einv : ∀ b, EInv env p.O p.Q (U b)
  mf : ∀ b, MemFrame (HeapCallFp env p.L p.stackLo (s₀ b) (fun _ => False)) (s₀ b) (U b)
  pk : ∀ b, PermKept (fun a => env.others a ∨ InLive p.L a) (s₀ b) (U b)
  os : ∀ b, OsK (s₀ b) (U b)
  low : LowEq (secR p (s₀ false).sp 3) (U false) (U true)

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.NewEpi
/-!
# q798 `new`: the epilogue at 0x1005234, shared by every path

```
1005234 ldp x20, x19, [sp, #48]
1005238 ldr x23, [sp, #16]
100523c ldp x22, x21, [sp, #32]
1005240 ldp x29, x30, [sp], #64
1005244 ret
```
`AtEpi`: the states at 0x1005234 with `x0 = x` (the object, or zero), the frame slots intact, and
what every path established (`fin`: `NewPost` for any state with the same memory that returns).
`new_epi`: from there the runs reach `NewQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-- The secrets at the epilogue: `secR … 1` and the returned object. -/
noncomputable def secX (p : ApiArgs) (top x : BitVec 64) : Secrets :=
  { secR p top 1 with mem := fun a => (secR p top 1).mem a ∨ (x ≠ 0#64 ∧ CtxObj x a) }

/-- At the epilogue. -/
structure AtEpi (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s₀ E : Bool → State) (w : Live × List (BitVec 32)) (x : BitVec 64) : Prop where
  pc : ∀ b, (E b).pc = 0x1005234#64
  st : ∀ b, (E b).status = .Running
  dit : ∀ b, (E b).dit = true
  il : ∀ b, ImageLoaded (E b)
  sp : ∀ b, (E b).sp = (s₀ false).sp - 64#64
  x0 : ∀ b, (E b).regs.read 0#5 = x
  keep : ∀ b (i : BitVec 5), 24 ≤ i.toNat → i.toNat ≤ 28 → (E b).regs.read i = (s₀ b).regs.read i
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((E b).vregs.read i).extractLsb' 0 64 = ((s₀ b).vregs.read i).extractLsb' 0 64
  f0 : ∀ b, (E b).mem.read64 ((s₀ false).sp - 64#64) = (s₀ b).regs.read 29#5
  f8 : ∀ b, (E b).mem.read64 ((s₀ false).sp - 64#64 + 8#64) = (s₀ b).regs.read 30#5
  f16 : ∀ b, (E b).mem.read64 ((s₀ false).sp - 64#64 + 0x10#64) = (s₀ b).regs.read 23#5
  f32 : ∀ b, (E b).mem.read64 ((s₀ false).sp - 64#64 + 0x20#64) = (s₀ b).regs.read 22#5
  f40 : ∀ b, (E b).mem.read64 ((s₀ false).sp - 64#64 + 0x28#64) = (s₀ b).regs.read 21#5
  f48 : ∀ b, (E b).mem.read64 ((s₀ false).sp - 64#64 + 0x30#64) = (s₀ b).regs.read 20#5
  f56 : ∀ b, (E b).mem.read64 ((s₀ false).sp - 64#64 + 0x38#64) = (s₀ b).regs.read 19#5
  sk : ∀ b, PermKept (fun a => stackBelow p.stackLo (s₀ false).sp a) (s₀ b) (E b)
  low : LowEq (secX p (s₀ false).sp x) (E false) (E true)
  fin : ∀ b (S' : State), S'.mem = (E b).mem → S'.os = (E b).os → S'.tpidrEl0 = (E b).tpidrEl0 →
    S'.regs.read 0 = x → AbiReturn (s₀ b) S' →
    NewPost HInv EInv env p w (s₀ b) S' ∧ EnvKept (s₀ b) S'

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.NewFree
/-!
# q798 `new`: the failure tail at 0x1005224 (`OPENSSL_free` of the object)

```
1005224 mov x0, x23
1005228 str xzr, [x23]
100522c bl OPENSSL_free        ; OsslOk.free of the block (u - 8, 584), index |L| of L ++ [blk] ++ N
1005230 mov x0, xzr
1005234 ...                    ; new_epi
```
`AtFree`: the states at 0x1005224 after an `ERR_put_error` (path A, or the method's), the
queue's first-use blocks `N` after the object's block. `new_free`: from there the runs reach `NewQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-- The secrets on the failure tail: `secR … 1` and the object. -/
noncomputable def secF (p : ApiArgs) (top u : BitVec 64) : Secrets :=
  { secR p top 1 with mem := fun a => p.sec.mem a ∨ stackBelow p.stackLo top a ∨ CtxObj u a }

/-- At 0x1005224. -/
structure AtFree (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s₀ F : Bool → State) (u : BitVec 64) (N : Live) (Q' : List (BitVec 32)) : Prop where
  pc : ∀ b, (F b).pc = 0x1005224#64
  st : ∀ b, (F b).status = .Running
  dit : ∀ b, (F b).dit = true
  il : ∀ b, ImageLoaded (F b)
  sp : ∀ b, (F b).sp = (s₀ false).sp - 64#64
  x23 : ∀ b, (F b).regs.read 23#5 = u
  keep : ∀ b (i : BitVec 5), 24 ≤ i.toNat → i.toNat ≤ 28 → (F b).regs.read i = (s₀ b).regs.read i
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((F b).vregs.read i).extractLsb' 0 64 = ((s₀ b).vregs.read i).extractLsb' 0 64
  f0 : ∀ b, (F b).mem.read64 ((s₀ false).sp - 64#64) = (s₀ b).regs.read 29#5
  f8 : ∀ b, (F b).mem.read64 ((s₀ false).sp - 64#64 + 8#64) = (s₀ b).regs.read 30#5
  f16 : ∀ b, (F b).mem.read64 ((s₀ false).sp - 64#64 + 0x10#64) = (s₀ b).regs.read 23#5
  f32 : ∀ b, (F b).mem.read64 ((s₀ false).sp - 64#64 + 0x20#64) = (s₀ b).regs.read 22#5
  f40 : ∀ b, (F b).mem.read64 ((s₀ false).sp - 64#64 + 0x28#64) = (s₀ b).regs.read 21#5
  f48 : ∀ b, (F b).mem.read64 ((s₀ false).sp - 64#64 + 0x30#64) = (s₀ b).regs.read 20#5
  f56 : ∀ b, (F b).mem.read64 ((s₀ false).sp - 64#64 + 0x38#64) = (s₀ b).regs.read 19#5
  ub : (u - 8#64).toNat + (ctxSize + 8) ≤ 2 ^ 48
  blk : ∀ b a, InRange (u - 8#64) (ctxSize + 8) a →
    IsRw (F b).mem a ∧ ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a
  hdr : ∀ b, readLe (F b).mem (u - 8#64) 8 = ctxSize
  hN : ∀ b, ∀ e ∈ N, FreshBlock env.others (p.L ++ [blkOf u]) (F b).mem e.1 e.2
  wO : p.O ≠ [] → N = []
  hinv : ∀ b, HInv env (p.L ++ [blkOf u] ++ N) p.R
    (p.b - mallocPhysCost (ctxSize + 8) - apiKeptPhys N [])
    (p.n - mapCountCost (ctxSize + 8) - apiKeptCount N [])
    (p.t - mapByteCost (ctxSize + 8) - apiKeptBytes N []) (F b)
  einv : ∀ b, EInv env (p.O ++ N) Q' (F b)
  mf : ∀ b, MemFrame (HeapCallFp env p.L p.stackLo (s₀ b) (fun a => ErrStatic a ∨ InLive p.O a))
    (s₀ b) (F b)
  pk : ∀ b, PermKept (fun a => env.others a ∨ InLive p.L a) (s₀ b) (F b)
  os : ∀ b, OsK (s₀ b) (F b)
  ek : ∀ b, EnvKept (s₀ b) (F b)
  low : LowEq (secF p (s₀ false).sp u) (F false) (F true)
  bad : decide (p.key.2 = 32 ∧ p.k1 ≤ 16) = false

/-- `OPENSSL_free`'s parameter. -/
noncomputable def freeA (p : ApiArgs) (top u : BitVec 64) (N : Live) : HeapArgs :=
  { sec := secF p top u, L := p.L ++ [blkOf u] ++ N, R := p.R,
    b := p.b - mallocPhysCost (ctxSize + 8) - apiKeptPhys N [],
    n := p.n - mapCountCost (ctxSize + 8) - apiKeptCount N [],
    t := p.t - mapByteCost (ctxSize + 8) - apiKeptBytes N [],
    req := ctxSize, req2 := 0, idx := p.L.length, stackLo := p.stackLo }

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.NewBr
/-!
# q798 `new`: the method-table checks after `memset`

```
10051b4 ldr x8, [x22, #8]      ; aead->init = 0x1003a94, non-null
10051b8 cbz x8, 10051ec        ; not taken
10051bc ldrb w9, [x22]         ; aead->key_len = 32
10051c0 cmp x20, x9
10051c4 b.ne 1005208           ; taken iff key_len ≠ 32
```
`new_br`: from `NewMid`, the runs reach 0x1005208 (`key_len ≠ 32`) or 0x10051c8 (`= 32`), in states
`BrOut`: `x8` the method, `x9`, the flags and `pc` changed, nothing else.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-- After the checks: `M` with `x8`, `x9`, the flags and `pc` changed. -/
structure BrOut (M V : Bool → State) (pcv : BitVec 64) : Prop where
  pc : ∀ b, (V b).pc = pcv
  mem : ∀ b, (V b).mem = (M b).mem
  sp : ∀ b, (V b).sp = (M b).sp
  st : ∀ b, (V b).status = (M b).status
  dit : ∀ b, (V b).dit = (M b).dit
  os : ∀ b, (V b).os = (M b).os
  tp : ∀ b, (V b).tpidrEl0 = (M b).tpidrEl0
  vregs : ∀ b, (V b).vregs = (M b).vregs
  fpsr : ∀ b, (V b).fpsr = (M b).fpsr
  excl : ∀ b, (V b).exclFails = (M b).exclFails
  r : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → (V b).regs.read i = (M b).regs.read i
  r8 : ∀ b, (V b).regs.read 8#5 = 0x1003a94#64

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.NewA
/-!
# q798 `new`, path A: `key_len ≠ 32` (`ERR_put_error(30, 0, 120, …, 87)`, then the failure tail)

```
1005208 adrp x3, …; add x3, x3, #0x280; mov w0, #30; mov w1, wzr; mov w2, #120; mov w4, #87
1005220 bl ERR_put_error       ; ErrOk.put, the object's block live after L
1005224 ...                    ; AtFree, new_free
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-- The secrets at an `ERR_put_error` call of `new`: `x0`–`x4` public. -/
noncomputable def secP (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := 5 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ stackBelow p.stackLo top a

/-- `ERR_put_error`'s parameter in `new`, the object's block live. -/
noncomputable def putN (p : ApiArgs) (top u : BitVec 64) (reason : Nat) : ErrArgs :=
  { sec := secP p top, L := p.L ++ [blkOf u], R := p.R, b := p.b - mallocPhysCost (ctxSize + 8),
    n := p.n - mapCountCost (ctxSize + 8), t := p.t - mapByteCost (ctxSize + 8), O := p.O,
    Q := p.Q, lib := 30, reason := reason, stackLo := p.stackLo }

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.NewB1
/-!
# q798 `new`, path B (`key_len = 32`): to the method's entry

```
10051c8 mov x0, x23; mov x1, x21; mov x2, x20; mov x3, x19
10051d8 str x22, [x23]         ; ctx->aead
10051dc blr x8                 ; the method (0x1003a94), returning to 0x10051e0
```
`AtMeth`: the states at the method's entry, `MethIn` for the parameter `newP … u 4` (the object
`u`, its block live after `L`, the secrets `secR … 4`), and what the epilogue and the
postconditions need of them.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-- At the method's entry. -/
structure AtMeth (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s₀ W : Bool → State) (u : BitVec 64) : Prop where
  mi : MethIn HInv EInv env (newP p (s₀ false).sp u 4) 0x10051e0#64 W
  sp : ∀ b, (W b).sp = (s₀ false).sp - 64#64
  x23 : ∀ b, (W b).regs.read 23#5 = u
  keep : ∀ b (i : BitVec 5), 24 ≤ i.toNat → i.toNat ≤ 28 → (W b).regs.read i = (s₀ b).regs.read i
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((W b).vregs.read i).extractLsb' 0 64 = ((s₀ b).vregs.read i).extractLsb' 0 64
  f0 : ∀ b, (W b).mem.read64 ((s₀ false).sp - 64#64) = (s₀ b).regs.read 29#5
  f8 : ∀ b, (W b).mem.read64 ((s₀ false).sp - 64#64 + 8#64) = (s₀ b).regs.read 30#5
  f16 : ∀ b, (W b).mem.read64 ((s₀ false).sp - 64#64 + 0x10#64) = (s₀ b).regs.read 23#5
  f32 : ∀ b, (W b).mem.read64 ((s₀ false).sp - 64#64 + 0x20#64) = (s₀ b).regs.read 22#5
  f40 : ∀ b, (W b).mem.read64 ((s₀ false).sp - 64#64 + 0x28#64) = (s₀ b).regs.read 21#5
  f48 : ∀ b, (W b).mem.read64 ((s₀ false).sp - 64#64 + 0x30#64) = (s₀ b).regs.read 20#5
  f56 : ∀ b, (W b).mem.read64 ((s₀ false).sp - 64#64 + 0x38#64) = (s₀ b).regs.read 19#5
  ub : (u - 8#64).toNat + (ctxSize + 8) ≤ 2 ^ 48
  ne : u - 8#64 ≠ 0#64
  al : (u - 8#64).toNat % 16 = 0
  blk : ∀ b a, InRange (u - 8#64) (ctxSize + 8) a →
    IsRw (W b).mem a ∧ ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a
  hdr : ∀ b, readLe (W b).mem (u - 8#64) 8 = ctxSize
  key : ∀ b a, InBuf p.key a → (W b).mem.read8 a = (s₀ b).mem.read8 a
  mf : ∀ b, MemFrame (HeapCallFp env p.L p.stackLo (s₀ b) (fun _ => False)) (s₀ b) (W b)
  pk : ∀ b, PermKept (fun a => env.others a ∨ InLive p.L a) (s₀ b) (W b)
  os : ∀ b, OsK (s₀ b) (W b)
  ek : ∀ b, EnvKept (s₀ b) (W b)

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.SealvAcc
/-!
# q798 `EVP_AEAD_CTX_sealv` (M16 `CtxOk.sealv`): the plan, and `ApiPost` from inner calls

## Plan

`EVP_AEAD_CTX_sealv` (0x10054d8-0x1005687), frame `B = sp - 80` (`[B+16]` x29, `[B+24]` x30,
`[B+32]` x24, `[B+40]` x23, `[B+48]` x22, `[B+56]` x21, `[B+64]` x20, `[B+72]` x19; `x29 = B+16`;
the stack arguments `advAt`, `num_aadvec` at `B+80`), callee-saved copies `x19 = out_tag_len`,
`x20 = max_out_tag_len`, `x21 = out_tag`, `x22 = num_iovec`, `x23 = iovec`, `x24 = 24 num_iovec`.

Paths (all branches are on public data: the argument arrays, lengths, the method's status):
1. prologue (0x10054d8-0x1005508), then `SealvLoop`:
   - loop 1 (0x100551c-0x100552c): `IsValid(iovecs)`, overflow of the length sum exits to
     0x10055b8 (`TOO_LARGE`);
   - loop 2 (0x1005544-0x1005554): the same for the AD chunks;
   - loop 3 (0x1005574-0x1005598): `check_iovec_internal_alias`; under `ApiPre` (each iovec's
     output is disjoint from its input or starts at it) the error exit 0x100559c is never taken.
2. `SealvCall`: 0x1005638 loads `ctx->aead` (`aeadAddr p.ae`, public by `CInv`) and
   `aead->sealv = glueSealAddr p.ae` (`.rodata`, non-null: 0x100566c never taken), stores the AD
   span as the method's stack arguments, `blr x10`: M13's contract `hS env p.ae` with
   `p' = {p with sec := callSec}` (`GluePre` from `CInv` and loops 1-2); its `ApiPost` composes
   (`acc_meth`). `cbz w0`: status 1 goes to the epilogue (`*out_tag_len = tagLen ≤ tag.2`),
   status 0 to the cleanup tail 0x10055d4.
3. `SealvErr`: 0x10055b8 sets up `ERR_put_error(30, 0, 117, file, 336)` (`ErrOk.put`,
   `acc_put`), then the cleanup tail.
4. `SealvTail`: 0x10055d4: `memset(iov[j].out, 0, iov[j].len)` for each nonzero length (loop
   0x10055e0-0x1005600, `MemOk.memset`), `memset(out_tag, 0, max_out_tag_len)` if nonzero,
   `*out_tag_len = 0`, `w0 = 0`; all quiet (`acc_quiet`).
5. `SealvEpi`: 0x1005620 restores x19-x24, x29, x30, `sp`, `ret`: `acc_final` gives `ApiPost`,
   `ObjKept`, `EnvKept`; `CtxKept` from `ObjKept` (`cinv_of_read8`); `LowEq` from the running
   secret bound `CS` and the restored registers.

Order of composition: `Acc` lemmas (this file) → epilogue → tail → error path → method call →
loops → the theorem `ctx_sealv` (`Sealv.lean`).

## This file

`Acc`: `ApiPost` without the return, with `ObjKept` and `EnvKept`, from the entry `s₀` to a
state inside the function after inner calls. `acc_quiet` (own steps and leaf calls),
`acc_put` (one `ERR_put_error`), `acc_meth` (a call of an `ApiPre`/`ApiPost` method on the same
public parameter but its own secrets, with the same outputs and cells), `acc_final`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

/-- `HeapCallPost` without the AAPCS64 return. -/
noncomputable def HeapMid (env : HeapEnv) (L : Live) (lo : BitVec 64) (extra freed : BitVec 64 → Prop)
    (s₀ s : State) : Prop :=
  MemFrame (HeapCallFp env L lo s₀ extra) s₀ s ∧
  PermKept (fun a => env.others a ∨ (InLive L a ∧ ¬ freed a)) s₀ s ∧
  s.os.brkStart = s₀.os.brkStart ∧
  s.os.fs = s₀.os.fs ∧ s.os.trace = s₀.os.trace ∧ s.os.sigActions = s₀.os.sigActions ∧
  s.os.sigAltStack = s₀.os.sigAltStack ∧ s.os.sigMask = s₀.os.sigMask ∧
  s.os.sigPending = s₀.os.sigPending

/-- `ApiPost` (no blocks left to the caller) without the return, with `ObjKept`, `EnvKept`. -/
noncomputable def Acc (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv)
    (p : ApiArgs) (sh : Shape) (w : Live × List (BitVec 32)) (s₀ s : State) : Prop :=
  HeapMid env p.L p.stackLo (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
    ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) (fun _ => False) s₀ s ∧
  (p.O ≠ [] → w.1 = []) ∧
  (∀ e ∈ w.1 ++ [], FreshBlock env.others p.L s.mem e.1 e.2) ∧
  HInv env (p.L ++ w.1 ++ []) p.R (p.b - apiKeptPhys w.1 []) (p.n - apiKeptCount w.1 [])
    (p.t - apiKeptBytes w.1 []) s ∧
  EInv env (p.O ++ w.1) w.2 s ∧ ObjKept p.q s₀ s ∧ EnvKept s₀ s

end Q798.Sealv
end

section
-- module Solutions.Q853X.Q798.SealvBase
/-!
# q798 `EVP_AEAD_CTX_sealv`: entry facts, the secret bounds, the invariants

`Hyp p s B`: the entry facts (`ApiPre`, `ObjOk`, a live context, the argument arrays, the frame
base `B = sp - 80`). `G p s B X`: the states before any call (only the frame `[B, B+80)` written).
`Hc p s B w T`: the states after an inner call (`Acc`, the running secret bound `CS`, the saved
registers in the frame). `FinQ`: what the runs must reach.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

/-! ## Addresses -/

/-! ## Secret bounds -/

/-- The running bound on the secrets after an inner call (`top` the entry `sp`). -/
noncomputable def CS (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i ∨ i.toNat ≤ 29
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ ((∃ x ∈ (sealvShape p).outs, InBuf x a) ∨ stackBelow p.stackLo top a ∨
    CtxObj p.q a ∨ False)

/-- The secrets at the method call: everything but `x0`–`x7`, `x30` (and the caller's `x31`),
the caller's vector registers, the caller's memory and the stack below the entry `sp`, except the
two stack arguments `[B, B+16)` (which hold public values, whatever the caller's bound said). -/
noncomputable def callSec (p : ApiArgs) (B : BitVec 64) : Secrets where
  regs i := 8 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo := p.sec.vlo
  vhi := p.sec.vhi
  flags := True
  mem a := (p.sec.mem a ∨ stackBelow p.stackLo (B + 80#64) a) ∧ ¬ InRange B 16 a

/-- The secrets at a `memset` of the cleanup: everything but `x0`–`x2`, `x30` (and the caller's
`x31`), within the running bound. -/
noncomputable def setSec (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := 3 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem := (CS p top).mem

/-! ## Entry facts -/

/-- The saved registers in the frame. -/
noncomputable def Slots (s : State) (B : BitVec 64) (m : Memory) : Prop :=
  m.read64 (B + 16#64) = s.regs.read 29#5 ∧ m.read64 (B + 24#64) = s.regs.read 30#5 ∧
  m.read64 (B + 32#64) = s.regs.read 24#5 ∧ m.read64 (B + 40#64) = s.regs.read 23#5 ∧
  m.read64 (B + 48#64) = s.regs.read 22#5 ∧ m.read64 (B + 56#64) = s.regs.read 21#5 ∧
  m.read64 (B + 64#64) = s.regs.read 20#5 ∧ m.read64 (B + 72#64) = s.regs.read 19#5

/-- `sealvShape` with the stack the function itself needs: its frame (80 bytes) above the
method's `glueStackNeed`. `ctx_sealv` is proved for it (`ctx_sealvL`), so that callers whose own
frames use part of `ctxStackNeed` can call it. -/
noncomputable def sealvShapeL (p : ApiArgs) : Shape := { sealvShape p with need := 24656 }

structure Hyp (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) : Prop where
  A : ∀ b, ApiPre HInv EInv env p (sealvShapeL p) (s b)
  obj : ObjOk p
  z : p.zeroed = false
  iov : ∀ b, IovecsAt (s b).mem p.iovAt p.iov
  adv : ∀ b, IvecsAt (s b).mem p.advAt p.adv
  ctx : ∀ b, ∃ c, CtxHolds CInv env p c (s b)
  env : ∀ b, EnvOk (s b)
  dit : ∀ b, (s b).dit = true
  run : ∀ b, (s b).status = .Running
  il : ∀ b, ImageLoaded (s b)
  sp : ∀ b, (s b).sp = B + 80#64
  al : B.toNat % 16 = 0
  lo : p.stackLo.toNat + 24576 ≤ B.toNat
  h48 : B.toNat + 80 ≤ 2 ^ 48
  ra : ∀ b, (s b).regs.read 30 ∈ returnSites ctxSealvAddr
  low : LowEq p.sec (s false) (s true)

/-- What the runs must reach. -/
noncomputable def FinQ (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s S' : Bool → State) : Prop :=
  (∀ b, ImageLoaded (S' b)) ∧ ∃ w : Live × List (BitVec 32),
    LowEq (apiSecOut p (sealvShape p) (fun _ => False) (s false)) (S' false) (S' true) ∧
    ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧
      (ApiPost HInv EInv env p (sealvShape p) [] w (s b) (S' b) ∧
        CtxKept Q791.Ctx.CInv env p (s b) (S' b) ∧ ObjKept p.q (s b) (S' b) ∧
        (retInt (S' b) ≠ 0#32 → readLe (S' b).mem p.cell 8 ≤ p.tag.2))

/-! ## The invariant before any call -/

/-- States before any call: only the frame written, the callee-saved copies of the arguments. -/
structure G (p : ApiArgs) (s : Bool → State) (B : BitVec 64) (X : Bool → State) : Prop where
  good : Good X
  sp : ∀ b, (X b).sp = B
  mem : ∀ b, Wrote (InRange B 80) (s b).mem (X b).mem
  slot : ∀ b, Slots (s b) B (X b).mem
  os : ∀ b, (X b).os = (s b).os
  tp : ∀ b, (X b).tpidrEl0 = (s b).tpidrEl0
  vregs : ∀ b, (X b).vregs = (s b).vregs
  fpsr : ∀ b, (X b).fpsr = (s b).fpsr
  excl : ∀ b, (X b).exclFails = (s b).exclFails
  r0 : ∀ b, (X b).regs.read 0#5 = p.q
  r6 : ∀ b, (X b).regs.read 6#5 = p.nonce.1
  r7 : ∀ b, (X b).regs.read 7#5 = len64 p.nonce.2
  r19 : ∀ b, (X b).regs.read 19#5 = p.cell
  r20 : ∀ b, (X b).regs.read 20#5 = len64 p.tag.2
  r21 : ∀ b, (X b).regs.read 21#5 = p.tag.1
  r22 : ∀ b, (X b).regs.read 22#5 = len64 p.iov.length
  r23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  r24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 (24 * p.iov.length)
  r29 : ∀ b, (X b).regs.read 29#5 = B + 16#64
  keep : ∀ b (i : BitVec 5), (25 ≤ i.toNat ∧ i.toNat ≤ 28) ∨ i = 30#5 ∨ i = 31#5 →
    (X b).regs.read i = (s b).regs.read i

/-- The registers `G` records. -/
noncomputable def GReg (i : BitVec 5) : Prop := i = 0#5 ∨ i = 6#5 ∨ i = 7#5 ∨ 19 ≤ i.toNat

/-! ## The invariant after an inner call -/

/-- States after an inner call (the put or the method), at `sp = B`, with `Acc` from the entry. -/
structure Hc (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) (w : Live × List (BitVec 32)) (T : Bool → State) :
    Prop where
  good : Good T
  il : ∀ b, ImageLoaded (T b)
  sp : ∀ b, (T b).sp = B
  acc : ∀ b, Acc HInv EInv env p (sealvShape p) w (s b) (T b)
  slot : ∀ b, Slots (s b) B (T b).mem
  low : LowEq (CS p (B + 80#64)) (T false) (T true)
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((T b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  keep : ∀ b (i : BitVec 5), 25 ≤ i.toNat → i.toNat ≤ 28 → (T b).regs.read i = (s b).regs.read i
  r19 : ∀ b, (T b).regs.read 19#5 = p.cell
  r20 : ∀ b, (T b).regs.read 20#5 = len64 p.tag.2
  r21 : ∀ b, (T b).regs.read 21#5 = p.tag.1
  r23 : ∀ b, (T b).regs.read 23#5 = p.iovAt

end Q798.Sealv
end

section
-- module Solutions.Q853X.Q798.SealvSet
/-!
# q798 `EVP_AEAD_CTX_sealv`: own steps and `memset` calls after an inner call

`Hc.step`: `Hc` across own steps writing scratch registers and flags. `reach_set`: a `memset` of
an output buffer (`MemOk.memset`) from `Hc` states, back in `Hc` states.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

/-- `memset`'s public parameter for an output buffer. -/
noncomputable def setArgs (p : ApiArgs) (B dst : BitVec 64) (n : Nat) : PlainArgs SetArgs :=
  { sec := setSec p (B + 80#64), stackLo := p.stackLo, arg := { dst := dst, c := 0#8, n := n } }

end Q798.Sealv
end

section
-- module Solutions.Q853X.Q798.SealvPre
/-!
# q798 `EVP_AEAD_CTX_sealv`: the method's precondition

At the `blr` to `aead->sealv` (`sp = B`, only the frame written, the AD span stored at `[B, B+16)`),
`ApiPre` of `glueSealShape` and `GluePre` hold for the public parameter `callP p B` (the caller's
with the secrets `callSec p B`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

/-- The method's public parameter. -/
noncomputable def callP (p : ApiArgs) (B : BitVec 64) : ApiArgs := { p with sec := callSec p B }

end Q798.Sealv
end

section
-- module Solutions.Q853X.Q798.SealvAlias
/-!
# q798 `EVP_AEAD_CTX_sealv`: the in-place check over the iovecs (0x1005558-0x1005598)

```
1005558 cbz x22, 1005638          ; num_iovec == 0
100555c add x10, x23, #0x10       ; &iovec[0].len
1005560 mov x11, x22
1005564 b 1005574
1005568 subs x11, x11, #1         ; latch
100556c add x10, x10, #0x18
1005570 b.eq 1005638              ; the method call
1005574 ldp x13, x12, [x10, #-0x10]   ; out, in
1005578 cmp x12, x13
100557c b.eq 1005568              ; in place
1005580 ldr x14, [x10]            ; len
1005584 add x15, x14, x12
1005588 cmp x15, x13
100558c b.ls 1005568              ; in + len <= out
1005590 add x13, x14, x13
1005594 cmp x13, x12
1005598 b.ls 1005568              ; out + len <= in
100559c ...                       ; never: ApiPre's aliasing clause
```
`al_entry`: from `G` states at 0x1005558 (with `x8`, `x9` the AD span) to `FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-- The loop's state: `x10` at `iovec[j].len`, `x11 = m + 1` iovecs left. -/
structure L3 (p : ApiArgs) (s : Bool → State) (B : BitVec 64) (X : Bool → State) (j m : Nat) :
    Prop where
  g : G p s B X
  r8 : ∀ b, (X b).regs.read 8#5 = p.advAt
  r9 : ∀ b, (X b).regs.read 9#5 = len64 p.adv.length
  r10 : ∀ b, (X b).regs.read 10#5 = p.iovAt + BitVec.ofNat 64 (24 * j + 16)
  r11 : ∀ b, (X b).regs.read 11#5 = BitVec.ofNat 64 (m + 1)

end

end Q798.Sealv
end

section
-- module Solutions.Q853X.Q798.SealvSum1
/-!
# q798 `EVP_AEAD_CTX_sealv`: the iovec length sum (0x100550c-0x100552c)

```
100550c cbz x2, 1005530           ; num_iovec == 0
1005510 add x8, x23, #0x10        ; &iovec[0].len
1005514 mov x9, #-1               ; SIZE_MAX
1005518 mov x10, x24              ; 24 num_iovec
100551c ldr x11, [x8], #0x18
1005520 subs x9, x9, x11
1005524 b.lo 10055b8              ; the lengths overflow: TOO_LARGE
1005528 subs x10, x10, #0x18
100552c b.ne 100551c
```
`s1_entry`: from `G` states at 0x100550c either to 0x10055b8 or to 0x1005530 with
`sizesValid` of the iovec lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-- The first loop's state: `x8` at `iovec[d].len`, `x9 = SIZE_MAX - Σ_{<d}`, `m + 1` left. -/
structure L1 (p : ApiArgs) (s : Bool → State) (B : BitVec 64) (X : Bool → State) (d m : Nat) :
    Prop where
  g : G p s B X
  r8 : ∀ b, (X b).regs.read 8#5 = p.iovAt + BitVec.ofNat 64 (24 * d + 16)
  r9 : ∀ b, ((X b).regs.read 9#5).toNat + ((p.iov.map fun v => v.2.2).take d).sum = 2 ^ 64 - 1
  r10 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 (24 * (m + 1))

end

end Q798.Sealv
end

section
-- module Solutions.Q853X.Q798.SealvSum2
/-!
# q798 `EVP_AEAD_CTX_sealv`: the AD length sum (0x1005530-0x1005554)

```
1005530 ldp x8, x9, [x29, #0x40]  ; aadvec, num_aadvec (the stack arguments)
1005534 cbz x9, 1005558
1005538 lsl x10, x9, #4
100553c add x11, x8, #0x8         ; &aadvec[0].len
1005540 mov x12, #-1
1005544 ldr x13, [x11], #0x10
1005548 subs x12, x12, x13
100554c b.lo 10055b8              ; TOO_LARGE
1005550 subs x10, x10, #0x10
1005554 b.ne 1005544
```
`s2_entry`: from `G` states at 0x1005530 to 0x10055b8, or to 0x1005558 with `x8`, `x9` the AD
span and `sizesValid` of the AD lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-- The second loop's state: `x11` at `aadvec[d].len`, `x12 = SIZE_MAX - Σ_{<d}`, `m + 1`
left. -/
structure L2 (p : ApiArgs) (s : Bool → State) (B : BitVec 64) (X : Bool → State) (d m : Nat) :
    Prop where
  g : G p s B X
  r8 : ∀ b, (X b).regs.read 8#5 = p.advAt
  r9 : ∀ b, (X b).regs.read 9#5 = len64 p.adv.length
  r11 : ∀ b, (X b).regs.read 11#5 = p.advAt + BitVec.ofNat 64 (16 * d + 8)
  r12 : ∀ b, ((X b).regs.read 12#5).toNat + ((p.adv.map Prod.snd).take d).sum = 2 ^ 64 - 1
  r10 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 (16 * (m + 1))

end

end Q798.Sealv
end

section
-- module Solutions.Q853X.Q798.OpenvdBase
/-!
# q798 `EVP_AEAD_CTX_openv_detached` (M16 `CtxOk.openvDetached`): plan, entry facts, invariants

## Plan

`EVP_AEAD_CTX_openv_detached` (0x10058dc-0x1005a83), frame `B = sp - 64` (`[B+16]` x29,
`[B+24]` x30, `[B+32]` x21, `[B+48]` x20, `[B+56]` x19; `x29 = B+16`; the stack argument
`num_aadvec` at `B+64`; `[B, B+16)` the method's stack arguments), callee-saved copies
`x19 = num_iovec`, `x20 = iovec`, `x21 = 24 num_iovec`. The structure mirrors `Q798.Sealv`:
1. prologue (`OpenvdPro`), then loop 1 (0x1005910, iovec length sum; overflow to 0x1005970,
   `TOO_LARGE`), loop 2 (0x1005938, AD length sum; overflow to 0x1005970), the tag length check
   (`in_tag_len ≥ 321` to 0x1005954, `BAD_DECRYPT`), the in-place loop (0x10059f0; under `ApiPre`
   the error 0x1005a18 is never taken); all error exits have `p.ok = false` (`openvdOk`).
2. the method call 0x1005a34-0x1005a4c through `GlueOpenOk` (`aead->openv_detached` at +0x30 of
   the static `EVP_AEAD`, `.rodata`, never null) with `callP p B`; its verdict is `p.ok`
   (`glueOpenOk` from `openvdOk` and `ctxOfBytes_of_cinv`); `cset w0, ne`; on failure the cleanup.
3. errors: 0x1005988 `ERR_put_error`, then the cleanup 0x100598c: `memset` of each nonempty output
   (`MemOk.memset`), `w0 = 0`, the epilogue 0x10059c0.

This file: addresses, the secret bounds, `Hyp`, `G` (before any call), `Hc` (after one),
`FinQ`, and the verdict facts.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Openvd

open Q789 Q789.SealErr Q791.Ctx
open Q798.Sealv (Acc HeapMid )

/-! ## Addresses -/

/-! ## Secret bounds -/

/-- The running bound on the secrets after an inner call (`top` the entry `sp`). -/
noncomputable def CS (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i ∨ i.toNat ≤ 29
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ ((∃ x ∈ (openvdShape p).outs, InBuf x a) ∨ stackBelow p.stackLo top a ∨
    CtxObj p.q a ∨ False)

/-- The secrets at the method call: everything but `x0`–`x7`, `x30` (and the caller's `x31`),
the caller's vector registers, the caller's memory and the stack below the entry `sp`, except the
two stack arguments `[B, B+16)`. -/
noncomputable def callSec (p : ApiArgs) (B : BitVec 64) : Secrets where
  regs i := 8 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo := p.sec.vlo
  vhi := p.sec.vhi
  flags := True
  mem a := (p.sec.mem a ∨ stackBelow p.stackLo (B + 64#64) a) ∧ ¬ InRange B 16 a

/-- The secrets at a `memset` of the cleanup. -/
noncomputable def setSec (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := 3 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem := (CS p top).mem

/-! ## Entry facts -/

/-- The saved registers in the frame. -/
noncomputable def Slots (s : State) (B : BitVec 64) (m : Memory) : Prop :=
  m.read64 (B + 16#64) = s.regs.read 29#5 ∧ m.read64 (B + 24#64) = s.regs.read 30#5 ∧
  m.read64 (B + 32#64) = s.regs.read 21#5 ∧ m.read64 (B + 48#64) = s.regs.read 20#5 ∧
  m.read64 (B + 56#64) = s.regs.read 19#5

/-- `openvdShape` with the stack the function itself needs: its frame (64 bytes) above the
method's `glueStackNeed`. -/
noncomputable def openvdShapeL (p : ApiArgs) : Shape := { openvdShape p with need := 24640 }

/-- The verdict the precondition fixes. -/
noncomputable def OkAt (env : HeapEnv) (p : ApiArgs) (s : State) : Prop :=
  ∃ c, CtxHolds CInv env p c s ∧
    openvdOk c (bufBytes s.mem p.nonce) (p.adv.map (bufBytes s.mem))
      (p.iov.map fun v => bufBytes s.mem v.inBuf) (bufBytes s.mem p.tag) = p.ok

structure Hyp (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) : Prop where
  A : ∀ b, ApiPre HInv EInv env p (openvdShapeL p) (s b)
  obj : ObjOk p
  z : p.zeroed = false
  iov : ∀ b, IovecsAt (s b).mem p.iovAt p.iov
  adv : ∀ b, IvecsAt (s b).mem p.advAt p.adv
  ctx : ∀ b, OkAt env p (s b)
  env : ∀ b, EnvOk (s b)
  dit : ∀ b, (s b).dit = true
  run : ∀ b, (s b).status = .Running
  il : ∀ b, ImageLoaded (s b)
  sp : ∀ b, (s b).sp = B + 64#64
  al : B.toNat % 16 = 0
  lo : p.stackLo.toNat + 24576 ≤ B.toNat
  h48 : B.toNat + 64 ≤ 2 ^ 48
  ra : ∀ b, (s b).regs.read 30 ∈ returnSites ctxOpenvDetachedAddr
  low : LowEq p.sec (s false) (s true)

/-- What the runs must reach. -/
noncomputable def FinQ (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s S' : Bool → State) : Prop :=
  (∀ b, ImageLoaded (S' b)) ∧ ∃ w : Live × List (BitVec 32),
    LowEq (apiSecOut p (openvdShape p) (fun _ => False) (s false)) (S' false) (S' true) ∧
    ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧
      (ApiPost HInv EInv env p (openvdShape p) [] w (s b) (S' b) ∧
        CtxKept Q791.Ctx.CInv env p (s b) (S' b) ∧ ObjKept p.q (s b) (S' b) ∧
        retInt (S' b) = boolInt p.ok)

/-! ## The verdict -/

/-! ## The invariant before any call -/

/-- States before any call: only the frame written, the callee-saved copies of the arguments. -/
structure G (p : ApiArgs) (s : Bool → State) (B : BitVec 64) (X : Bool → State) : Prop where
  good : Good X
  sp : ∀ b, (X b).sp = B
  mem : ∀ b, Wrote (InRange B 64) (s b).mem (X b).mem
  slot : ∀ b, Slots (s b) B (X b).mem
  os : ∀ b, (X b).os = (s b).os
  tp : ∀ b, (X b).tpidrEl0 = (s b).tpidrEl0
  vregs : ∀ b, (X b).vregs = (s b).vregs
  fpsr : ∀ b, (X b).fpsr = (s b).fpsr
  excl : ∀ b, (X b).exclFails = (s b).exclFails
  r0 : ∀ b, (X b).regs.read 0#5 = p.q
  r3 : ∀ b, (X b).regs.read 3#5 = p.nonce.1
  r4 : ∀ b, (X b).regs.read 4#5 = len64 p.nonce.2
  r5 : ∀ b, (X b).regs.read 5#5 = p.tag.1
  r6 : ∀ b, (X b).regs.read 6#5 = len64 p.tag.2
  r7 : ∀ b, (X b).regs.read 7#5 = p.advAt
  r19 : ∀ b, (X b).regs.read 19#5 = len64 p.iov.length
  r20 : ∀ b, (X b).regs.read 20#5 = p.iovAt
  r21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (24 * p.iov.length)
  r29 : ∀ b, (X b).regs.read 29#5 = B + 16#64
  keep : ∀ b (i : BitVec 5), (22 ≤ i.toNat ∧ i.toNat ≤ 28) ∨ i = 30#5 ∨ i = 31#5 →
    (X b).regs.read i = (s b).regs.read i

/-- The registers `G` records. -/
noncomputable def GReg (i : BitVec 5) : Prop := i = 0#5 ∨ (3 ≤ i.toNat ∧ i.toNat ≤ 7) ∨ 19 ≤ i.toNat

/-! ## The invariant after an inner call -/

/-- States after an inner call (the put or the method), at `sp = B`, with `Acc` from the entry. -/
structure Hc (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) (w : Live × List (BitVec 32)) (T : Bool → State) :
    Prop where
  good : Good T
  il : ∀ b, ImageLoaded (T b)
  sp : ∀ b, (T b).sp = B
  acc : ∀ b, Acc HInv EInv env p (openvdShape p) w (s b) (T b)
  slot : ∀ b, Slots (s b) B (T b).mem
  low : LowEq (CS p (B + 64#64)) (T false) (T true)
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((T b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  keep : ∀ b (i : BitVec 5), 22 ≤ i.toNat → i.toNat ≤ 28 → (T b).regs.read i = (s b).regs.read i
  r20 : ∀ b, (T b).regs.read 20#5 = p.iovAt

end Q798.Openvd
end

section
-- module Solutions.Q853X.Q798.OpenvdMem
/-!
# q798 `EVP_AEAD_CTX_openv_detached`: memory facts, own steps and `memset` calls after a call

What `ApiPre` gives about the buffers of `openvdShape`, and what survives inner calls (`Acc`).
`Hc.step`: `Hc` across own steps; `reach_set`: a `memset` of an output buffer (`MemOk.memset`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Openvd

open Q789 Q789.SealErr Q791.Ctx
open Q798.Sealv (Acc HeapMid )

/-! ## After inner calls -/

/-- `memset`'s public parameter for an output buffer. -/
noncomputable def setArgs (p : ApiArgs) (B dst : BitVec 64) (n : Nat) : PlainArgs SetArgs :=
  { sec := setSec p (B + 64#64), stackLo := p.stackLo, arg := { dst := dst, c := 0#8, n := n } }

end Q798.Openvd
end

section
-- module Solutions.Q853X.Q798.OpenvdPre
/-!
# q798 `EVP_AEAD_CTX_openv_detached`: the method's precondition

At the `blr` to `aead->openv_detached` (`sp = B`, only the frame written, the AD span stored at
`[B, B+16)`), `ApiPre` of `glueOpenShape`, `GluePre` and the verdict `glueOpenOk = p.ok` hold for
the public parameter `callP p B` (the caller's with the secrets `callSec p B`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Openvd

open Q789 Q789.SealErr Q791.Ctx
open Q798.Sealv (Acc HeapMid )

/-- The method's public parameter. -/
noncomputable def callP (p : ApiArgs) (B : BitVec 64) : ApiArgs := { p with sec := callSec p B }

/-- The argument registers at the call. -/
noncomputable def callArgs (p : ApiArgs) : List (BitVec 64) :=
  [p.q, p.iovAt, len64 p.iov.length, p.nonce.1, len64 p.nonce.2, p.tag.1, len64 p.tag.2, p.advAt]

/-! ## Instructions after the call -/

end Q798.Openvd
end

section
-- module Solutions.Q853X.Q798.OpenvdAlias
/-!
# q798 `EVP_AEAD_CTX_openv_detached`: the in-place check over the iovecs (0x10059d4-0x1005a14)

```
10059d4 cbz x19, 1005a34          ; num_iovec == 0
10059d8 add x9, x20, #0x10        ; &iovec[0].len
10059dc mov x10, x19
10059e0 b 10059f0
10059e4 subs x10, x10, #1         ; latch
10059e8 add x9, x9, #0x18
10059ec b.eq 1005a34              ; the method call
10059f0 ldp x12, x11, [x9, #-0x10]    ; out, in
10059f4 cmp x11, x12
10059f8 b.eq 10059e4              ; in place
10059fc ldr x13, [x9]             ; len
1005a00 add x14, x13, x11
1005a04 cmp x14, x12
1005a08 b.ls 10059e4              ; in + len <= out
1005a0c add x12, x13, x12
1005a10 cmp x12, x11
1005a14 b.ls 10059e4              ; out + len <= in
1005a18 ...                       ; never: ApiPre's aliasing clause
```
`al_entry`: from `G` states at 0x10059d4 (with `x8` the AD count) to `FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Openvd

open Q789 Q789.SealErr Q791.Ctx
open Q798.Sealv (Acc HeapMid )

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-- The loop's state: `x10` at `iovec[j].len`, `x11 = m + 1` iovecs left. -/
structure L3 (p : ApiArgs) (s : Bool → State) (B : BitVec 64) (X : Bool → State) (j m : Nat) :
    Prop where
  g : G p s B X
  r8 : ∀ b, (X b).regs.read 8#5 = len64 p.adv.length
  r10 : ∀ b, (X b).regs.read 9#5 = p.iovAt + BitVec.ofNat 64 (24 * j + 16)
  r11 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 (m + 1)

end

end Q798.Openvd
end

section
-- module Solutions.Q853X.Q798.OpenvdSum1
/-!
# q798 `EVP_AEAD_CTX_openv_detached`: the iovec length sum (0x1005900-0x1005920)

```
1005900 cbz x2, 1005924           ; num_iovec == 0
1005904 add x8, x20, #0x10        ; &iovec[0].len
1005908 mov x9, #-1               ; SIZE_MAX
100590c mov x10, x21              ; 24 num_iovec
1005910 ldr x11, [x8], #0x18
1005914 subs x9, x9, x11
1005918 b.lo 1005970              ; the lengths overflow: TOO_LARGE
100591c subs x10, x10, #0x18
1005920 b.ne 1005910
```
`s1_entry`: from `G` states at 0x1005900 either to 0x1005970 or to 0x1005924 with
`sizesValid` of the iovec lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Openvd

open Q789 Q789.SealErr Q791.Ctx

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-- The first loop's state: `x8` at `iovec[d].len`, `x9 = SIZE_MAX - Σ_{<d}`, `m + 1` left. -/
structure L1 (p : ApiArgs) (s : Bool → State) (B : BitVec 64) (X : Bool → State) (d m : Nat) :
    Prop where
  g : G p s B X
  r8 : ∀ b, (X b).regs.read 8#5 = p.iovAt + BitVec.ofNat 64 (24 * d + 16)
  r9 : ∀ b, ((X b).regs.read 9#5).toNat + ((p.iov.map fun v => v.2.2).take d).sum = 2 ^ 64 - 1
  r10 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 (24 * (m + 1))

end

end Q798.Openvd
end

section
-- module Solutions.Q853X.Q798.OpenvdSum2
/-!
# q798 `EVP_AEAD_CTX_openv_detached`: the AD length sum (0x1005924-0x1005948)

```
1005924 ldr x8, [x29, #0x30]      ; num_aadvec (the stack argument)
1005928 cbz x8, 100594c
100592c lsl x9, x8, #4
1005930 add x10, x7, #0x8         ; &aadvec[0].len
1005934 mov x11, #-1
1005938 ldr x12, [x10], #0x10
100593c subs x11, x11, x12
1005940 b.lo 1005970              ; TOO_LARGE
1005944 subs x9, x9, #0x10
1005948 b.ne 1005938
```
`s2_entry`: from `G` states at 0x1005924 to 0x1005970, or to 0x100594c with `x8` the AD count
and `sizesValid` of the AD lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Openvd

open Q789 Q789.SealErr Q791.Ctx

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-- The second loop's state: `x11` at `aadvec[d].len`, `x12 = SIZE_MAX - Σ_{<d}`, `m + 1`
left. -/
structure L2 (p : ApiArgs) (s : Bool → State) (B : BitVec 64) (X : Bool → State) (d m : Nat) :
    Prop where
  g : G p s B X
  r9 : ∀ b, (X b).regs.read 8#5 = len64 p.adv.length
  r11 : ∀ b, (X b).regs.read 10#5 = p.advAt + BitVec.ofNat 64 (16 * d + 8)
  r12 : ∀ b, ((X b).regs.read 11#5).toNat + ((p.adv.map Prod.snd).take d).sum = 2 ^ 64 - 1
  r10 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (16 * (m + 1))

end

end Q798.Openvd
end

section
-- module Solutions.Q853X.Q798.OpenvdWBase
/-!
# q798 `EVP_AEAD_CTX_open_gather`: the wrapper frame (adapted from `SealWBase`)

Generic over the wrapper's shape `sh`, its frame size `F` (frame `[B, B+F)`, `sp = B + F` at
the entry) and its entry `ent`: `WHyp` (the entry facts), `WG` (the states before any call),
`WHc` (the states after an inner call), `WFinQ` (the field's postcondition, the verdict
returned), `acc_methW` (`Acc` after a call of an `ApiPost` callee whose outputs lie in the
wrapper's).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvdW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

/-- The running bound on the secrets after an inner call (`top` the entry `sp`). -/
noncomputable def WCS (p : ApiArgs) (sh : Shape) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i ∨ i.toNat ≤ 29
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ ((∃ x ∈ sh.outs, InBuf x a) ∨ stackBelow p.stackLo top a ∨
    CtxObj p.q a ∨ False)

structure WHyp (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (sh : Shape) (ent : BitVec 64) (F : Nat) (s : Bool → State) (B : BitVec 64) : Prop where
  A : ∀ b, ApiPre HInv EInv env p sh (s b)
  obj : ObjOk p
  z : p.zeroed = false
  ctx : ∀ b, ∃ c, CtxHolds CInv env p c (s b)
  env : ∀ b, EnvOk (s b)
  dit : ∀ b, (s b).dit = true
  run : ∀ b, (s b).status = .Running
  il : ∀ b, ImageLoaded (s b)
  sp : ∀ b, (s b).sp = B + BitVec.ofNat 64 F
  al : B.toNat % 16 = 0
  hF : F ≤ 256
  hF0 : 16 ≤ F
  lo : p.stackLo.toNat + 32768 ≤ B.toNat + F
  h48 : B.toNat + F ≤ 2 ^ 48
  ra : ∀ b, (s b).regs.read 30 ∈ returnSites ent
  low : LowEq p.sec (s false) (s true)
  allocs : sh.allocs = []

/-- What the runs must reach. -/
noncomputable def WFinQ (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (sh : Shape) (s S' : Bool → State) : Prop :=
  (∀ b, ImageLoaded (S' b)) ∧ ∃ w : Live × List (BitVec 32),
    LowEq (apiSecOut p sh (fun _ => False) (s false)) (S' false) (S' true) ∧
    ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧
      (ApiPost HInv EInv env p sh [] w (s b) (S' b) ∧
        CtxKept Q791.Ctx.CInv env p (s b) (S' b) ∧ ObjKept p.q (s b) (S' b) ∧
        retInt (S' b) = boolInt p.ok)

/-! ## Before any call -/

/-- States before any call: only the frame written. -/
structure WG (s : Bool → State) (B : BitVec 64) (F : Nat) (X : Bool → State) : Prop where
  good : Good X
  sp : ∀ b, (X b).sp = B
  mem : ∀ b, Wrote (InRange B F) (s b).mem (X b).mem
  os : ∀ b, (X b).os = (s b).os
  tp : ∀ b, (X b).tpidrEl0 = (s b).tpidrEl0
  vregs : ∀ b, (X b).vregs = (s b).vregs
  fpsr : ∀ b, (X b).fpsr = (s b).fpsr
  excl : ∀ b, (X b).exclFails = (s b).exclFails
  r31 : ∀ b, (X b).regs.read 31#5 = (s b).regs.read 31#5

/-! ## After an inner call -/

/-- States after an inner call, at `sp = B`, with `Acc` from the entry; the frame holds the bytes
of `M`, the callee-saved registers are `R`. -/
structure WHc (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (sh : Shape) (s : Bool → State) (B : BitVec 64) (F : Nat) (M : Bool → Memory)
    (R : Bool → BitVec 5 → BitVec 64) (w : Live × List (BitVec 32)) (T : Bool → State) :
    Prop where
  good : Good T
  il : ∀ b, ImageLoaded (T b)
  sp : ∀ b, (T b).sp = B
  acc : ∀ b, Acc HInv EInv env p sh w (s b) (T b)
  fr : ∀ b a, InRange B F a → (T b).mem.read8 a = (M b).read8 a
  low : LowEq (WCS p sh (B + BitVec.ofNat 64 F)) (T false) (T true)
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((T b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  keep : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = R b i

end Q798.OpenvdW
end

section
-- module Solutions.Q853X.Q798.OpenvdWStep
/-!
# q798 `open_gather`: `WHc` across own steps and `memset` calls (adapted from `SealWStep`)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvdW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

/-- The secrets at a `memset`: everything but `x0`–`x2`, `x30` (and the caller's `x31`), within
the running bound. -/
noncomputable def setSecW (p : ApiArgs) (sh : Shape) (top : BitVec 64) : Secrets where
  regs i := 3 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem := (WCS p sh top).mem

/-- `memset`'s public parameter for an output buffer. -/
noncomputable def setArgsW (p : ApiArgs) (sh : Shape) (top dst : BitVec 64) (n : Nat) : PlainArgs SetArgs :=
  { sec := setSecW p sh top, stackLo := p.stackLo, arg := { dst := dst, c := 0#8, n := n } }

end Q798.OpenvdW
end

section
-- module Solutions.Q853X.Q798.OpenvdGBase
/-!
# q798 `EVP_AEAD_CTX_open_gather` (M16 `CtxOk.openGather`): entry facts

```
1005d54 sub sp, sp, #0x60          ; frame [B, B+96)
...                                ; aadvec {ad, ad_len} at B+8, iovec {out, in, in_len} at
                                   ; B+0x18, num_aadvec = 1 at [B]
1005dac bl EVP_AEAD_CTX_openv_detached
1005db0 cbnz w0, 1005dcc
1005db4 cbz x19, 1005dc8
1005db8 ... bl memset             ; memset(out, 0, in_len)
1005dc8 mov w21, wzr
1005dcc ...                        ; the epilogue, return w21
```
The callee's public parameter `gP p B`: the wrapper's, with the one-entry arrays in the frame
and the secrets `gSec p B` (the wrapper's and its stack, except the arrays and the stack
argument `[B, B+48)`; registers `x8`-`x29` too).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvdW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

/-- The saved registers in `open_gather`'s frame. -/
noncomputable def SlotsG (s : State) (B : BitVec 64) (m : Memory) : Prop :=
  m.read64 (B + 48#64) = s.regs.read 29#5 ∧ m.read64 (B + 56#64) = s.regs.read 30#5 ∧
  m.read64 (B + 64#64) = s.regs.read 21#5 ∧ m.read64 (B + 80#64) = s.regs.read 20#5 ∧
  m.read64 (B + 88#64) = s.regs.read 19#5

/-- The secrets at the `openv_detached` call. -/
noncomputable def gSec (p : ApiArgs) (B : BitVec 64) : Secrets where
  regs i := 8 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo := p.sec.vlo
  vhi := p.sec.vhi
  flags := True
  mem a := (p.sec.mem a ∨ stackBelow p.stackLo (B + 96#64) a) ∧ ¬ InRange B 48 a

/-- The callee's public parameter. -/
noncomputable def gP (p : ApiArgs) (B : BitVec 64) : ApiArgs :=
  { p with
    sec := gSec p B
    iovAt := B + 0x18#64
    iov := [(p.out.1, p.inp.1, p.inp.2)]
    advAt := B + 8#64
    adv := [p.ad] }

end Q798.OpenvdW
end

section
-- module Solutions.Q853X.Q798.OpenvdGPre
/-!
# q798 `open_gather`: the callee's precondition at the `openv_detached` call

`gpre`: at a state that differs from the entry only in the frame `[B, B+96)`, with `sp = B`, the
argument registers `gArgs p B` and the frame holding `num_aadvec = 1` at `B`, the `CRYPTO_IVEC`
`{ad, ad_len}` at `B+8` and the `CRYPTO_IOVEC` `{out, in, in_len}` at `B+0x18`, the callee's
precondition holds for `gP p B` (and its verdict is the wrapper's).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvdW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

/-- The argument registers at the call. -/
noncomputable def gArgs (p : ApiArgs) (B : BitVec 64) : List (BitVec 64) :=
  [p.q, B + 0x18#64, len64 1, p.nonce.1, len64 p.nonce.2, p.tag.1, len64 p.tag.2, B + 8#64]

end Q798.OpenvdW
end

section
-- module Solutions.Q853X.Q798.SealWBase
/-!
# q798 `EVP_AEAD_CTX_seal` and `_seal_scatter` (M16 `CtxOk.seal_`, `.sealScatter`): the
common frame

Both wrappers build `CRYPTO_IOVEC`/`CRYPTO_IVEC` arrays in their own frame and call
`EVP_AEAD_CTX_sealv` (`Q798.Sealv.ctx_sealvL`); on failure they clear their outputs (`memset`)
and `*cell = 0`; on success they add a length to `*cell`.

Generic over the wrapper's shape `sh`, its frame size `F` (frame `[B, B+F)`, `sp = B + F` at
the entry) and its entry `ent`:
- `WHyp`: the entry facts;
- `WG`: the states before any call (only the frame written);
- `WHc`: the states after an inner call (`Acc` from the entry, the running secret bound `WCS`,
  the frame's bytes those of a snapshot `M`, the callee-saved registers `R`);
- `WFinQ`: what the runs must reach (the field's postcondition, with the cell bound `lim`);
- `acc_methW`: `Acc` after a call of an `ApiPost` callee whose outputs lie in the wrapper's.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

/-- The running bound on the secrets after an inner call (`top` the entry `sp`). -/
noncomputable def WCS (p : ApiArgs) (sh : Shape) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i ∨ i.toNat ≤ 29
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ ((∃ x ∈ sh.outs, InBuf x a) ∨ stackBelow p.stackLo top a ∨
    CtxObj p.q a ∨ False)

structure WHyp (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (sh : Shape) (ent : BitVec 64) (F : Nat) (s : Bool → State) (B : BitVec 64) : Prop where
  A : ∀ b, ApiPre HInv EInv env p sh (s b)
  obj : ObjOk p
  z : p.zeroed = false
  ctx : ∀ b, ∃ c, CtxHolds CInv env p c (s b)
  env : ∀ b, EnvOk (s b)
  dit : ∀ b, (s b).dit = true
  run : ∀ b, (s b).status = .Running
  il : ∀ b, ImageLoaded (s b)
  sp : ∀ b, (s b).sp = B + BitVec.ofNat 64 F
  al : B.toNat % 16 = 0
  hF : F ≤ 256
  hF0 : 16 ≤ F
  lo : p.stackLo.toNat + 32768 ≤ B.toNat + F
  h48 : B.toNat + F ≤ 2 ^ 48
  ra : ∀ b, (s b).regs.read 30 ∈ returnSites ent
  low : LowEq p.sec (s false) (s true)
  allocs : sh.allocs = []
  cells : sh.cells = [p.cell]

/-- What the runs must reach. -/
noncomputable def WFinQ (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (sh : Shape) (lim : Nat) (s S' : Bool → State) : Prop :=
  (∀ b, ImageLoaded (S' b)) ∧ ∃ w : Live × List (BitVec 32),
    LowEq (apiSecOut p sh (fun _ => False) (s false)) (S' false) (S' true) ∧
    ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧
      (ApiPost HInv EInv env p sh [] w (s b) (S' b) ∧
        CtxKept Q791.Ctx.CInv env p (s b) (S' b) ∧ ObjKept p.q (s b) (S' b) ∧
        (retInt (S' b) ≠ 0#32 → readLe (S' b).mem p.cell 8 ≤ lim))

/-! ## Before any call -/

/-- States before any call: only the frame written. -/
structure WG (s : Bool → State) (B : BitVec 64) (F : Nat) (X : Bool → State) : Prop where
  good : Good X
  sp : ∀ b, (X b).sp = B
  mem : ∀ b, Wrote (InRange B F) (s b).mem (X b).mem
  os : ∀ b, (X b).os = (s b).os
  tp : ∀ b, (X b).tpidrEl0 = (s b).tpidrEl0
  vregs : ∀ b, (X b).vregs = (s b).vregs
  fpsr : ∀ b, (X b).fpsr = (s b).fpsr
  excl : ∀ b, (X b).exclFails = (s b).exclFails
  r31 : ∀ b, (X b).regs.read 31#5 = (s b).regs.read 31#5

/-! ## After an inner call -/

/-- States after an inner call, at `sp = B`, with `Acc` from the entry; the frame holds the bytes
of `M`, the callee-saved registers are `R`. -/
structure WHc (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (sh : Shape) (s : Bool → State) (B : BitVec 64) (F : Nat) (M : Bool → Memory)
    (R : Bool → BitVec 5 → BitVec 64) (w : Live × List (BitVec 32)) (T : Bool → State) :
    Prop where
  good : Good T
  il : ∀ b, ImageLoaded (T b)
  sp : ∀ b, (T b).sp = B
  acc : ∀ b, Acc HInv EInv env p sh w (s b) (T b)
  fr : ∀ b a, InRange B F a → (T b).mem.read8 a = (M b).read8 a
  low : LowEq (WCS p sh (B + BitVec.ofNat 64 F)) (T false) (T true)
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((T b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  keep : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = R b i

end Q798.SealW
end

section
-- module Solutions.Q853X.Q798.SealWStep
/-!
# q798 seal wrappers: `WHc` across own steps, a store to the cell, and `memset` calls

`WHc.step`: own steps writing scratch registers. `WHc.st`: a store of a public value to the
result cell. `reach_setW`: a `memset(dst, 0, n)` of an output buffer (`MemOk.memset`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

/-- The secrets at a `memset`: everything but `x0`–`x2`, `x30` (and the caller's `x31`), within
the running bound. -/
noncomputable def setSecW (p : ApiArgs) (sh : Shape) (top : BitVec 64) : Secrets where
  regs i := 3 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem := (WCS p sh top).mem

/-- `memset`'s public parameter for an output buffer. -/
noncomputable def setArgsW (p : ApiArgs) (sh : Shape) (top dst : BitVec 64) (n : Nat) : PlainArgs SetArgs :=
  { sec := setSecW p sh top, stackLo := p.stackLo, arg := { dst := dst, c := 0#8, n := n } }

end Q798.SealW
end

section
-- module Solutions.Q853X.Q798.SealWPre
/-!
# q798 `seal`/`seal_scatter`: `sealv`'s precondition at the call

Generic over the wrapper: at the `bl` to `EVP_AEAD_CTX_sealv` (`sp = B`, only the frame
written, the `aadvec` stack arguments at `[B, B+16)`), `ApiPre` of `sealvShapeL` holds for the
caller's parameter with new secrets, `iovec`s, `aadvec`s and tag (`sealvArgs`), given the facts
about the new buffers that depend on the wrapper (`preW`). Also: `agree_w64` (bytes two memories
agree on after equal 64-bit stores), `ctxW` (the context still holds).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

/-- The parameter of the inner `sealv` call. -/
noncomputable def sealvArgs (p : ApiArgs) (S : Secrets) (iv : List Iovec) (av : List Buf) (tg : Buf)
    (ia aa : BitVec 64) : ApiArgs :=
  { p with sec := S, iov := iv, adv := av, tag := tg, iovAt := ia, advAt := aa }

end Q798.SealW
end

section
-- module Solutions.Q853X.Q798.SealWSBase
/-!
# q798 `EVP_AEAD_CTX_seal` (0x1005408-0x10054d7): frame, entry facts, invariants

Frame `B = sp - 0x70`: `[B]` `&aadvec`, `[B+8]` 1 (sealv's stack arguments), `[B+0x18]` the
`CRYPTO_IVEC` `{ad, ad_len}`, `[B+0x28]` the `CRYPTO_IOVEC` `{out, in, in_len}`, `[B+0x40]` x29,
`[B+0x48]` x30, `[B+0x50]` x22, `[B+0x58]` x21, `[B+0x60]` x20, `[B+0x68]` x19. Callee-saved copies:
`x19 = out_len`, `x20 = max_out_len`, `x21 = out`, `x22 = in_len`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

/-- The saved registers in `seal`'s frame. -/
noncomputable def SlotsS (s : State) (B : BitVec 64) (m : Memory) : Prop :=
  m.read64 (B + 64#64) = s.regs.read 29#5 ∧ m.read64 (B + 72#64) = s.regs.read 30#5 ∧
  m.read64 (B + 80#64) = s.regs.read 22#5 ∧ m.read64 (B + 88#64) = s.regs.read 21#5 ∧
  m.read64 (B + 96#64) = s.regs.read 20#5 ∧ m.read64 (B + 104#64) = s.regs.read 19#5

/-- The callee-saved registers of `seal` after its prologue. -/
structure RS (p : ApiArgs) (s : Bool → State) (R : Bool → BitVec 5 → BitVec 64) : Prop where
  r19 : ∀ b, R b 19#5 = p.cell
  r20 : ∀ b, R b 20#5 = len64 p.out.2
  r21 : ∀ b, R b 21#5 = p.out.1
  r22 : ∀ b, R b 22#5 = len64 p.inp.2
  keep : ∀ b (i : BitVec 5), 23 ≤ i.toNat → i.toNat ≤ 28 → R b i = (s b).regs.read i

/-- `seal`'s states before any call. -/
structure GS (p : ApiArgs) (s : Bool → State) (B : BitVec 64) (X : Bool → State) : Prop where
  g : WG s B 112 X
  slot : ∀ b, SlotsS (s b) B (X b).mem
  rs : RS p s (fun b i => (X b).regs.read i)
  r0 : ∀ b, (X b).regs.read 0#5 = p.q
  r4 : ∀ b, (X b).regs.read 4#5 = p.nonce.1
  r6 : ∀ b, (X b).regs.read 6#5 = p.inp.1
  r7 : ∀ b, (X b).regs.read 7#5 = len64 p.nonce.2
  r29 : ∀ b, (X b).regs.read 29#5 = B + 64#64
  r30 : ∀ b, (X b).regs.read 30#5 = (s b).regs.read 30#5

/-! ## Reading the frame after inner calls -/

end Q798.SealW
end

section
-- module Solutions.Q853X.Q798.SealWSAt
/-!
# q798 `EVP_AEAD_CTX_seal`: at the `bl EVP_AEAD_CTX_sealv` (0x100548c)

The frame at the call (`callMemS`): `[B]` `&aadvec = B+24`, `[B+8]` 1, `[B+24]` `{ad, ad_len}`,
`[B+40]` `{out, in, in_len}`. `sealv`'s parameter `sealP`: one `iovec` `(out, in, in_len)`, one
`aadvec` `ad`, the tag `(out + in_len, max_out_len - in_len)`; its secrets `sealSecS` (the caller's,
`x8`-`x29`, the stack below the entry `sp` except the words written for the call).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

/-- `seal`'s frame at the call. -/
noncomputable def callMemS (m : Memory) (p : ApiArgs) (B : BitVec 64) : Memory :=
  ((((((m.write64 (B + BitVec.ofNat 64 40) p.out.1).write64 (B + BitVec.ofNat 64 48) p.inp.1).write64
    (B + BitVec.ofNat 64 24) p.ad.1).write64 (B + BitVec.ofNat 64 32) (len64 p.ad.2)).write64
    (B + BitVec.ofNat 64 56) (len64 p.inp.2)).write64 (B + BitVec.ofNat 64 0)
    (B + BitVec.ofNat 64 24)).write64 (B + BitVec.ofNat 64 8) 1#64

/-- The secrets at the call. -/
noncomputable def sealSecS (p : ApiArgs) (B : BitVec 64) : Secrets where
  regs i := 8 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo := p.sec.vlo
  vhi := p.sec.vhi
  flags := True
  mem a := (p.sec.mem a ∨ stackBelow p.stackLo (B + BitVec.ofNat 64 112) a) ∧ ¬ InRange B 16 a ∧
    ¬ InRange (B + BitVec.ofNat 64 24) 40 a

/-- `sealv`'s parameter. -/
noncomputable def sealP (p : ApiArgs) (B : BitVec 64) : ApiArgs :=
  sealvArgs p (sealSecS p B) [(p.out.1, p.inp.1, p.inp.2)] [p.ad]
    (p.out.1 + len64 p.inp.2, p.out.2 - p.inp.2) (B + BitVec.ofNat 64 40) (B + BitVec.ofNat 64 24)

end Q798.SealW
end

section
-- module Solutions.Q853X.Q798.OpenWBase
/-!
# q798 `EVP_AEAD_CTX_open` (0x100578c-0x10058db): frame, entry facts, invariants

Frame `B = sp - 0x60`: `[B]` `num_aadvec = 1` (openv_detached's stack argument), `[B+8]` the
`CRYPTO_IVEC` `{ad, ad_len}`, `[B+0x18]` the `CRYPTO_IOVEC` `{out, in, in_len - tag_len}`,
`[B+0x30]` x29, `[B+0x38]` x30, `[B+0x40]` x22, `[B+0x48]` x21, `[B+0x50]` x20, `[B+0x58]` x19.
Callee-saved copies: `x19 = out_len`, `x20 = max_out_len`, `x21 = out`, `x22 = in_len - tag_len`
(then the verdict). Stack arguments at the entry `sp = B + 0x60`: `ad`, `ad_len`.

The wrapper is run in the `SealW` framework (`WHyp`, `WG`, `WHc`, with the cell `out_len`);
`WFinO` is the field's postcondition (`WFinQ` with the verdict and `OutWithin`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv Q798.SealW

noncomputable def w32' (x : BitVec 64) : BitVec 64 := (x.truncate 32).zeroExtend 64

/-- What the runs must reach: the field's postcondition. -/
noncomputable def WFinO (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s S' : Bool → State) : Prop :=
  (∀ b, ImageLoaded (S' b)) ∧ ∃ w : Live × List (BitVec 32),
    LowEq (apiSecOut p (sealOpenShape p) (fun _ => False) (s false)) (S' false) (S' true) ∧
    ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧
      (ApiPost HInv EInv env p (sealOpenShape p) [] w (s b) (S' b) ∧
        CtxKept Q791.Ctx.CInv env p (s b) (S' b) ∧ ObjKept p.q (s b) (S' b) ∧
        retInt (S' b) = boolInt p.ok ∧
        (p.ok = true → readLe (S' b).mem p.cell 8 ≤ p.out.2 ∧
          OutWithin p.out p.inp.2 (s b) (S' b)))

/-- The saved registers in `open`'s frame. -/
noncomputable def SlotsO (s : State) (B : BitVec 64) (m : Memory) : Prop :=
  m.read64 (B + 48#64) = s.regs.read 29#5 ∧ m.read64 (B + 56#64) = s.regs.read 30#5 ∧
  m.read64 (B + 64#64) = s.regs.read 22#5 ∧ m.read64 (B + 72#64) = s.regs.read 21#5 ∧
  m.read64 (B + 80#64) = s.regs.read 20#5 ∧ m.read64 (B + 88#64) = s.regs.read 19#5

/-- The callee-saved registers of `open` after its prologue. -/
structure RO (p : ApiArgs) (s : Bool → State) (R : Bool → BitVec 5 → BitVec 64) : Prop where
  r19 : ∀ b, R b 19#5 = p.cell
  r20 : ∀ b, R b 20#5 = len64 p.out.2
  r21 : ∀ b, R b 21#5 = p.out.1
  keep : ∀ b (i : BitVec 5), 23 ≤ i.toNat → i.toNat ≤ 28 → R b i = (s b).regs.read i

/-- `open`'s states before any call (after the prologue). -/
structure GO (p : ApiArgs) (s : Bool → State) (B : BitVec 64) (X : Bool → State) : Prop where
  g : WG s B 96 X
  slot : ∀ b, SlotsO (s b) B (X b).mem
  rs : RO p s (fun b i => (X b).regs.read i)
  r0 : ∀ b, (X b).regs.read 0#5 = p.q
  r4 : ∀ b, (X b).regs.read 4#5 = p.nonce.1
  r5 : ∀ b, (X b).regs.read 5#5 = len64 p.nonce.2
  r6 : ∀ b, (X b).regs.read 6#5 = p.inp.1
  r7 : ∀ b, (X b).regs.read 7#5 = len64 p.inp.2
  r8 : ∀ b, (X b).regs.read 8#5 = len64 p.tagLen
  r9 : ∀ b, (X b).regs.read 9#5 = len64 p.ad.2
  r10 : ∀ b, (X b).regs.read 10#5 = p.ad.1
  r29 : ∀ b, (X b).regs.read 29#5 = B + 48#64
  r30 : ∀ b, (X b).regs.read 30#5 = (s b).regs.read 30#5

end Q798.OpenW
end

section
-- module Solutions.Q853X.Q798.OpenWPre
/-!
# q798 `EVP_AEAD_CTX_open`: the callee's precondition at the `openv_detached` call

`oP p B`: the callee's public parameter, the wrapper's with the one-entry arrays in the frame
(`iovec {out, in, in_len - tag_len}` at `B+0x18`, `aadvec {ad, ad_len}` at `B+8`), the tag
`(in + (in_len - tag_len), tag_len)` and the secrets `OpenvdW.gSec p B`.
`opre`: at a state that differs from the entry only in the frame, with `sp = B`, the argument
registers `oArgs p B` and the frame holding the arrays, the callee's precondition holds for
`oP p B`, and its verdict is the wrapper's (`openOk` with both length checks passed).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv Q798.SealW

/-- The plaintext length. -/
noncomputable abbrev plen (p : ApiArgs) : Nat := p.inp.2 - p.tagLen

/-- The callee's public parameter. -/
noncomputable def oP (p : ApiArgs) (B : BitVec 64) : ApiArgs :=
  { p with
    sec := Q798.OpenvdW.gSec p B
    iovAt := B + 0x18#64
    iov := [(p.out.1, p.inp.1, plen p)]
    advAt := B + 8#64
    adv := [p.ad]
    tag := (p.inp.1 + len64 (plen p), p.tagLen) }

/-- The argument registers at the call. -/
noncomputable def oArgs (p : ApiArgs) (B : BitVec 64) : List (BitVec 64) :=
  [p.q, B + 0x18#64, len64 1, p.nonce.1, len64 p.nonce.2, p.inp.1 + len64 (plen p),
    len64 p.tagLen, B + 8#64]

end Q798.OpenW
end

section
-- module Solutions.Q853X.Q798.OpenvSpec
/-!
# q798: the interface between `EVP_AEAD_CTX_open` and `EVP_AEAD_CTX_openv`

`EVP_AEAD_CTX_open` (frame 0x60) calls `EVP_AEAD_CTX_openv` when `ctx->tag_len = 0`. Its own `ApiPre`
promises only `ctxStackNeed = 32768` bytes below its entry `sp`, so the callee contract it composes
with asks `openvNeedL = 32768 - 96` bytes. `OpenvLSpec` is `CtxOk.openv` with that need; the `openv`
field follows from it (`StackOk` weakens), and `open_` assumes it.
-/

open Arm64 ChachaPolyCt

namespace Q798.OpenvSpec

noncomputable def openvNeedL : Nat := 32672

noncomputable def openvShapeL (p : ApiArgs) : Shape := { openvShape p with need := openvNeedL }

end Q798.OpenvSpec
end

section
-- module Solutions.Q853X.Q798.OpenvXModel
/-!
# q798 `EVP_AEAD_CTX_openv`: the list model of `bssl::iovec::GetAndRemoveSuffix`

`GetAndRemoveSuffix(tagbuf, iovecs)` takes the last `tl` bytes of the concatenated inputs as the
tag and shortens the (copied) iovecs so that they cover the bytes before the cut
`cut = total - tl`. The lengths it leaves are `clampLens ls cut`: chunk `k` keeps
`min ls[k] (cut - Σ_{<k})` bytes. `flatten_clamp`: the shortened chunks concatenate to
`data.take cut`.
-/

namespace Q798.OpenvX

/-- Chunk lengths clamped at the cut `c`. -/
noncomputable def clampLens : List Nat → Nat → List Nat
  | [], _ => []
  | l :: ls, c => min l c :: clampLens ls (c - l)

theorem clampLens_length (ls : List Nat) (c : Nat) : (clampLens ls c).length = ls.length := by
  induction ls generalizing c with
  | nil => rfl
  | cons l ls ih => simp [clampLens, ih]

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXBase
/-!
# q798 `EVP_AEAD_CTX_openv` (M16 `CtxOk.openv`): plan, addresses, entry facts

## Plan

`EVP_AEAD_CTX_openv` (0x1005a84-0x1005d53): `stp x29, x30, [sp, #-0x60]!`, x19-x28 saved above,
then `sub sp, sp, #0x210`; with `B` the `sp` after the prologue (`B = entry sp - 0x270`), the
frame record is at `F = B + 0x210` (`[F]` x29, `[F+8]` x30, `[F+0x10..0x58]` x28..x19), `x29 = F`.
Locals: `[B, B+16)` the method's stack arguments, `[B+0x18, B+0x29)` the optional result of
`GetAndRemoveSuffix`, `[B+0x30, B+0x40)` the tag buffer, `[B+0x70, B+0x201)` the
`MaybeInplaceArray<iovec, 16>` (heap pointer, size, 16 inline iovecs at `B+0x80`, inline count
byte at `B+0x200`).

1. loops: the iovec length sum (0x1005ac8), the AD sum (0x1005aec), overflow to 0x1005b60
   (`TOO_LARGE`, `p.ok = false`); the alias loop 0x1005b1c (error never taken under `ApiPre`);
2. `aead->openv` (+0x20 of the static `EVP_AEAD`) is NULL for both AEADs; `ctx->tag_len`, which is
   `p.tagLen`: `0` goes to `CTRL_NOT_IMPLEMENTED` (this is where the field needs
   `1 ≤ c.tagLen`, which `CInv` does not record), `≥ 65` aborts (never: `tagLen ≤ 16`);
3. `CopyFrom` copies the iovecs into the stack array (`n ≤ 16`) or an `OPENSSL_malloc`ed array
   (`n > 16`); `GetAndRemoveSuffix` cuts the tag (in place or assembled by `memmove` into the tag
   buffer), the shortened lengths are `clampLens` (`OpenvXModel`); short input goes to
   `BAD_DECRYPT`;
4. the method `aead->openv_detached` (`GlueOpenOk`), the output total into `*out_total_bytes`,
   `OPENSSL_free` of the array, on failure the `memset` cleanup and `*out_total_bytes = 0`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-! ## Addresses -/

/-! ## Entry facts -/

/-- The verdict the precondition fixes. -/
noncomputable def OkAt (env : HeapEnv) (p : ApiArgs) (s : State) : Prop :=
  ∃ c, CtxHolds CInv env p c s ∧
    openvOk c (bufBytes s.mem p.nonce) (p.adv.map (bufBytes s.mem))
      (p.iov.map fun v => bufBytes s.mem v.inBuf) = p.ok

/-- The frame is `0x270` bytes; `B` is the `sp` after the prologue. -/
structure Hyp (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) : Prop where
  A : ∀ b, ApiPre HInv EInv env p (openvShapeL p) (s b)
  obj : ObjOk p
  z : p.zeroed = false
  iov : ∀ b, IovecsAt (s b).mem p.iovAt p.iov
  adv : ∀ b, IvecsAt (s b).mem p.advAt p.adv
  ctx : ∀ b, OkAt env p (s b)
  env : ∀ b, EnvOk (s b)
  dit : ∀ b, (s b).dit = true
  run : ∀ b, (s b).status = .Running
  il : ∀ b, ImageLoaded (s b)
  sp : ∀ b, (s b).sp = B + 0x270#64
  al : B.toNat % 16 = 0
  lo : p.stackLo.toNat + 32048 ≤ B.toNat
  h48 : B.toNat + 0x270 ≤ 2 ^ 48
  ra : ∀ b, (s b).regs.read 30 ∈ returnSites ctxOpenvAddr
  low : LowEq p.sec (s false) (s true)
  /-- The tag length is positive (not recorded by `CInv`; see the module doc). -/
  tl1 : 1 ≤ p.tagLen

/-- What the runs must reach. -/
noncomputable def FinQ (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s S' : Bool → State) : Prop :=
  (∀ b, ImageLoaded (S' b)) ∧ ∃ w : Live × List (BitVec 32),
    LowEq (apiSecOut p (openvShape p) (fun _ => False) (s false)) (S' false) (S' true) ∧
    ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧
      (ApiPost HInv EInv env p (openvShape p) [] w (s b) (S' b) ∧
        CtxKept Q791.Ctx.CInv env p (s b) (S' b) ∧ ObjKept p.q (s b) (S' b) ∧
        retInt (S' b) = boolInt p.ok)

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXAcc
/-!
# q798 `EVP_AEAD_CTX_openv`: `ApiPost` accumulated across inner calls, with an extra live block

`AccX … w Lx s₀ s`: `Sealv.Acc` with the extra blocks `Lx` (none, or the `OPENSSL_malloc`ed
iovec array) live and their credits spent. Composition: `accX_init`, `accX_quiet` (own steps and
leaf calls, which may also write the blocks `Lx`), `accX_put` (one `ERR_put_error` with
`L ++ Lx`), `accX_meth` (the method, on `L ++ Lx`), `accX_heap` (an allocator call that keeps the
representation's indices: `OPENSSL_free(NULL)`), `accX_malloc`, `accX_free`, `accX_acc` (back to
`Sealv.Acc` when `Lx = []`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx
open Q798.Sealv (Acc HeapMid )

/-- The credits of the extra blocks. -/
noncomputable def xPhys (Lx : Live) : Nat := (Lx.map fun e => mallocPhysCost e.2).sum
noncomputable def xCount (Lx : Live) : Nat := (Lx.map fun e => mapCountCost e.2).sum
noncomputable def xBytes (Lx : Live) : Nat := (Lx.map fun e => mapByteCost e.2).sum

/-- The footprint of `AccX`'s `HeapMid`. -/
noncomputable def accFp (p : ApiArgs) (sh : Shape) (a : BitVec 64) : Prop :=
  ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨ ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a

noncomputable def AccX (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv)
    (p : ApiArgs) (sh : Shape) (w : Live × List (BitVec 32)) (Lx : Live) (s₀ s : State) : Prop :=
  HeapMid env p.L p.stackLo (accFp p sh) (fun _ => False) s₀ s ∧
  (p.O ≠ [] → w.1 = []) ∧
  (∀ e ∈ Lx ++ w.1, FreshBlock env.others p.L s.mem e.1 e.2) ∧
  HInv env (p.L ++ Lx ++ w.1) p.R (p.b - xPhys Lx - apiKeptPhys w.1 [])
    (p.n - xCount Lx - apiKeptCount w.1 []) (p.t - xBytes Lx - apiKeptBytes w.1 []) s ∧
  EInv env (p.O ++ w.1) w.2 s ∧ ObjKept p.q s₀ s ∧ EnvKept s₀ s

/-- The write set of quiet segments: `GW` and the extra blocks. -/
noncomputable def GWX (p : ApiArgs) (sh : Shape) (s₀ : State) (Lx : Live) (a : BitVec 64) : Prop :=
  GW p sh s₀ a ∨ InLive Lx a

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State} {w : Live × List (BitVec 32)} {Lx : Live}

/-- The put's arguments with the extra blocks live. -/
noncomputable def putX (p : ApiArgs) (Lx : Live) (sec' : Secrets) (lib reason : Nat) : ErrArgs :=
  { sec := sec', L := p.L ++ Lx, R := p.R, b := p.b - xPhys Lx, n := p.n - xCount Lx,
    t := p.t - xBytes Lx, O := p.O, Q := p.Q, lib := lib, reason := reason,
    stackLo := p.stackLo }

end

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXJ
/-!
# q798 `EVP_AEAD_CTX_openv`: the frame, the secret bound, the invariant `J`

`Slots`: the 12 saved registers at `F = B + 0x210`. `CS`: the running secret bound (as in
`Openvd`). `J … w Lx T`: states inside the body at `sp = B` with `AccX` from the entry (extra
blocks `Lx`, queue output `w`), the slots, `LowEq (CS …)`, the callee-saved `d8-d15` kept.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid )

/-- The running bound on the secrets after an inner call (`top` the entry `sp`). -/
noncomputable def CS (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i ∨ i.toNat ≤ 29
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ ((∃ x ∈ (openvShape p).outs, InBuf x a) ∨ stackBelow p.stackLo top a ∨
    CtxObj p.q a ∨ False)

/-- The saved registers: `[B+0x210]` x29, `[B+0x218]` x30, then x28 … x19. -/
noncomputable def Slots (s : State) (B : BitVec 64) (m : Memory) : Prop :=
  m.read64 (B + 0x210#64) = s.regs.read 29#5 ∧ m.read64 (B + 0x218#64) = s.regs.read 30#5 ∧
  m.read64 (B + 0x220#64) = s.regs.read 28#5 ∧ m.read64 (B + 0x228#64) = s.regs.read 27#5 ∧
  m.read64 (B + 0x230#64) = s.regs.read 26#5 ∧ m.read64 (B + 0x238#64) = s.regs.read 25#5 ∧
  m.read64 (B + 0x240#64) = s.regs.read 24#5 ∧ m.read64 (B + 0x248#64) = s.regs.read 23#5 ∧
  m.read64 (B + 0x250#64) = s.regs.read 22#5 ∧ m.read64 (B + 0x258#64) = s.regs.read 21#5 ∧
  m.read64 (B + 0x260#64) = s.regs.read 20#5 ∧ m.read64 (B + 0x268#64) = s.regs.read 19#5

/-- States in the body (or in an inner function of it) at `sp = SP`, after the prologue. -/
structure JN (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) (w : Live × List (BitVec 32)) (Lx : Live)
    (SP : BitVec 64) (T : Bool → State) : Prop where
  good : Good T
  il : ∀ b, ImageLoaded (T b)
  sp : ∀ b, (T b).sp = SP
  acc : ∀ b, AccX HInv EInv env p (openvShapeL p) w Lx (s b) (T b)
  slot : ∀ b, Slots (s b) B (T b).mem
  low : LowEq (CS p (B + 0x270#64)) (T false) (T true)
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((T b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64

/-- States in the body at `sp = B`, after the prologue. -/
noncomputable abbrev J (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) (w : Live × List (BitVec 32)) (Lx : Live)
    (T : Bool → State) : Prop := JN HInv EInv env p s B w Lx B T

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXMem2
/-!
# q798 `EVP_AEAD_CTX_openv`: `J` across own steps and `memset` calls
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid )

/-- The secrets at a `memset` of the cleanup. -/
noncomputable def setSec (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := 3 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem := (CS p top).mem

/-- `memset`'s public parameter for an output buffer. -/
noncomputable def setArgs (p : ApiArgs) (B dst : BitVec 64) (n : Nat) : PlainArgs SetArgs :=
  { sec := setSec p (B + 0x270#64), stackLo := p.stackLo, arg := { dst := dst, c := 0#8, n := n } }

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXOssl
/-!
# q798 `EVP_AEAD_CTX_openv`: `OsslCallPre` for the array's `OPENSSL_malloc`/`OPENSSL_free`

`hargs`: an allocator call's parameter from `AccX`'s representation indices; `osslPre`: its
precondition at a state below the frame with `AccX` from the entry.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid )

/-- The secrets at an allocator call: `CS` without `x0` and `x30`. -/
noncomputable def heapSec (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := 1 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo := (CS p top).vlo
  vhi _ := True
  flags := True
  mem := (CS p top).mem

/-- An allocator call's parameter on `L ++ Lx ++ N`. -/
noncomputable def hargs (p : ApiArgs) (Lx N : Live) (top : BitVec 64) (req idx : Nat) : HeapArgs :=
  { sec := heapSec p top, L := p.L ++ Lx ++ N, R := p.R,
    b := p.b - xPhys Lx - apiKeptPhys N [], n := p.n - xCount Lx - apiKeptCount N [],
    t := p.t - xBytes Lx - apiKeptBytes N [], req := req, req2 := 0, idx := idx,
    stackLo := p.stackLo }

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXFree
/-!
# q798 `EVP_AEAD_CTX_openv`: `OPENSSL_free` of the array and the two endings (0x1005d3c-0x1005d4c)

```
1005d3c ldr x0, [sp, #0x70]       ; the heap array (0 when inline)
1005d40 strb wzr, [sp, #0x200]
1005d44 bl OPENSSL_free
1005d48 tbz w23, #0, 1005b80       ; failure: the cleanup
1005d4c b 1005bb4                  ; success: the epilogue
```
`J.afterHeap`: `J` after an allocator call from `J` states. `free_end`: from `J` at 0x1005d3c with
the array state (`ArrSt`) and the status `v` in `w22`, `w23`, the runs reach `FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid )

/-- The heap array's block. -/
noncomputable def blkU (p : ApiArgs) (u : BitVec 64) : BitVec 64 × Nat := (u - 8#64, 24 * p.iov.length + 8)

/-- The extra blocks: the heap array's when there are more than 16 iovecs. -/
noncomputable def arrLx (p : ApiArgs) (u : BitVec 64) : Live := if 16 < p.iov.length then [blkU p u] else []

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXPro
/-!
# q798 `EVP_AEAD_CTX_openv`: the prologue (0x1005a84-0x1005ab4)

```
1005a84 stp x29, x30, [sp, #-0x60]!
1005a88 stp x28, x27, [sp, #0x10]
1005a8c mov x29, sp
1005a90 stp x26, x25, [sp, #0x20]
1005a94 stp x24, x23, [sp, #0x30]
1005a98 stp x22, x21, [sp, #0x40]
1005a9c stp x20, x19, [sp, #0x50]
1005aa0 sub sp, sp, #0x210
1005aa4 add x8, x2, x2, lsl #1
1005aa8 mov x20, x2
1005aac mov x19, x3
1005ab0 mov x21, x1
1005ab4 lsl x24, x8, #3           ; 24 num_iovec
```
`RA`: the argument registers and their copies. `J.mk0`: `J` from states that only wrote frame
bytes. `prologue`: from the entry to `J` with `RA` at 0x1005ab8.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid )

/-- The argument registers and their callee-saved copies before the array copy. -/
structure RA (p : ApiArgs) (X : Bool → State) : Prop where
  r0 : ∀ b, (X b).regs.read 0#5 = p.q
  r1 : ∀ b, (X b).regs.read 1#5 = p.iovAt
  r2 : ∀ b, (X b).regs.read 2#5 = len64 p.iov.length
  r3 : ∀ b, (X b).regs.read 3#5 = p.cell
  r4 : ∀ b, (X b).regs.read 4#5 = p.nonce.1
  r5 : ∀ b, (X b).regs.read 5#5 = len64 p.nonce.2
  r6 : ∀ b, (X b).regs.read 6#5 = p.advAt
  r7 : ∀ b, (X b).regs.read 7#5 = len64 p.adv.length
  r19 : ∀ b, (X b).regs.read 19#5 = p.cell
  r20 : ∀ b, (X b).regs.read 20#5 = len64 p.iov.length
  r21 : ∀ b, (X b).regs.read 21#5 = p.iovAt
  r24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 (24 * p.iov.length)

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXSum1
/-!
# q798 `EVP_AEAD_CTX_openv`: the iovec length sum (0x1005ab8-0x1005ad8)

```
1005ab8 cbz x2, 1005adc           ; num_iovec == 0
1005abc add x8, x21, #0x10        ; &iovec[0].len
1005ac0 mov x9, #-1               ; SIZE_MAX
1005ac4 mov x10, x24              ; 24 num_iovec
1005ac8 ldr x11, [x8], #0x18
1005acc subs x9, x9, x11
1005ad0 b.lo 1005b60              ; the lengths overflow: TOO_LARGE
1005ad4 subs x10, x10, #0x18
1005ad8 b.ne 1005ac8
```
(ported from `OpenvdSum1`). `GX`: `J` before any call with `RA`. `s1_entry`: from `GX` at
0x1005ab8 either to 0x1005b60 or to 0x1005adc with `sizesValid` of the iovec lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- `J` before any call, with the argument registers. -/
structure GX (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) (X : Bool → State) : Prop where
  j : J HInv EInv env p s B ([], p.Q) [] X
  ra : RA p X
  fw : ∀ b, Wrote (InRange B 0x270) (s b).mem (X b).mem

/-- The first loop's state: `x8` at `iovec[d].len`, `x9 = SIZE_MAX - Σ_{<d}`, `m + 1` left. -/
structure L1 (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) (X : Bool → State) (d m : Nat) : Prop where
  g : GX HInv EInv env p s B X
  r8 : ∀ b, (X b).regs.read 8#5 = p.iovAt + BitVec.ofNat 64 (24 * d + 16)
  r9 : ∀ b, ((X b).regs.read 9#5).toNat + ((p.iov.map fun v => v.2.2).take d).sum = 2 ^ 64 - 1
  r10 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 (24 * (m + 1))

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXSum2
/-!
# q798 `EVP_AEAD_CTX_openv`: the AD length sum (0x1005adc-0x1005afc)

```
1005adc cbz x7, 1005b00
1005ae0 lsl x8, x7, #4
1005ae4 add x9, x6, #0x8          ; &aadvec[0].len
1005ae8 mov x10, #-1
1005aec ldr x11, [x9], #0x10
1005af0 subs x10, x10, x11
1005af4 b.lo 1005b60              ; TOO_LARGE
1005af8 subs x8, x8, #0x10
1005afc b.ne 1005aec
```
(ported from `OpenvdSum2`, registers shifted down by one). `s2_entry`: from `GX` at 0x1005adc to
0x1005b60, or to 0x1005b00 with `sizesValid` of the AD lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- The second loop's state: `x11` at `aadvec[d].len`, `x12 = SIZE_MAX - Σ_{<d}`, `m + 1`
left. -/
structure L2 (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) (X : Bool → State) (d m : Nat) : Prop where
  g : GX HInv EInv env p s B X
  r9 : ∀ b, (X b).regs.read 7#5 = len64 p.adv.length
  r11 : ∀ b, (X b).regs.read 9#5 = p.advAt + BitVec.ofNat 64 (16 * d + 8)
  r12 : ∀ b, ((X b).regs.read 10#5).toNat + ((p.adv.map Prod.snd).take d).sum = 2 ^ 64 - 1
  r10 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 (16 * (m + 1))

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXAlias
/-!
# q798 `EVP_AEAD_CTX_openv`: the in-place check over the iovecs (0x1005b00-0x1005b40)

```
1005b00 cbz x20, 1005bd8          ; num_iovec == 0
1005b04 add x8, x21, #0x10        ; &iovec[0].len
1005b08 mov x9, x20
1005b0c b 1005b1c
1005b10 subs x9, x9, #1           ; latch
1005b14 add x8, x8, #0x18
1005b18 b.eq 1005bd8
1005b1c ldp x11, x10, [x8, #-0x10]    ; out, in
1005b20 cmp x10, x11
1005b24 b.eq 1005b10              ; in place
1005b28 ldr x12, [x8]             ; len
1005b2c add x13, x12, x10
1005b30 cmp x13, x11
1005b34 b.ls 1005b10              ; in + len <= out
1005b38 add x11, x12, x11
1005b3c cmp x11, x10
1005b40 b.ls 1005b10              ; out + len <= in
1005b44 ...                       ; never: ApiPre's aliasing clause
```
(ported from `OpenvdAlias`, registers shifted down by one). `al_entry`: from `GX` at 0x1005b00 to
`GX` at 0x1005bd8.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid )

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-- The loop's state: `x10` at `iovec[j].len`, `x11 = m + 1` iovecs left. -/
structure L3 (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) (X : Bool → State) (j m : Nat) : Prop where
  g : GX HInv EInv env p s B X
  r8 : ∀ b, (X b).regs.read 7#5 = len64 p.adv.length
  r10 : ∀ b, (X b).regs.read 8#5 = p.iovAt + BitVec.ofNat 64 (24 * j + 16)
  r11 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (m + 1)

end

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXPut
/-!
# q798 `EVP_AEAD_CTX_openv`: `ERR_put_error` from `J` states

`putSec`: the secrets at the call (`CS` without `x0`-`x4`, `x30`). `errPreX`: `ErrCallPre` for
`putX` (the extra blocks `Lx` live, their credits spent). `reach_putJ`: the call, continuing from
`J` states at the return address with `x19`-`x29` and the extra blocks' bytes kept.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid )

/-- The secrets at an `ERR_put_error` call: `CS` without `x0`-`x4` and `x30`. -/
noncomputable def putSec (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := 5 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo := (CS p top).vlo
  vhi _ := True
  flags := True
  mem := (CS p top).mem

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXN
/-!
# q798 `EVP_AEAD_CTX_openv`: `JN`, states in inner functions (`sp = SP ≤ B`)

`JN.step`, `JN.regs`, `JN.stkW` (stack writes in `[SP, B + 0x210)`), `JN.afterHeap` (with the
bytes from `SP` to the entry `sp` kept), `reach_freeNN`: `OPENSSL_free(NULL)` from `JN` states.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid )

/-- The stack bytes from `SP` up to the entry `sp` (`B + 0x270`). -/
noncomputable def Above (B SP : BitVec 64) (a : BitVec 64) : Prop :=
  SP.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x270

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXSet
/-!
# q798 `EVP_AEAD_CTX_openv`: the setup (0x1005bd8-0x1005c38)

```
1005bd8 ldr x9, [x0]              ; ctx->aead
1005bdc ldr x8, [x9, #0x20]       ; aead->openv: NULL for both AEADs
1005be0 cbz x8, 1005c00
1005c00 ldrb w8, [x0, #0x238]     ; ctx->tag_len (1 ≤ tagLen)
1005c04 cbz w8, 1005cfc
1005c08 ldr x8, [x9, #0x30]       ; aead->openv_detached
1005c0c cbz x8, 1005cfc
1005c10 mov x28, x0; add x0, sp, #0x70; mov x1, x21; mov x2, x20; mov x23, x4; mov x26, x7
1005c28 mov x22, x5; mov x25, x6
1005c30 stp xzr, xzr, [sp, #0x70]; strb wzr, [sp, #0x200]
1005c38 bl MaybeInplaceArray::CopyFrom
```
`RB`: the callee-saved registers from here on. `setup`: from `GX` at 0x1005bd8 to the entry of
`CopyFrom` with the empty array.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- The callee-saved registers after the setup. -/
structure RB (p : ApiArgs) (X : Bool → State) : Prop where
  r19 : ∀ b, (X b).regs.read 19#5 = p.cell
  r20 : ∀ b, (X b).regs.read 20#5 = len64 p.iov.length
  r21 : ∀ b, (X b).regs.read 21#5 = p.iovAt
  r22 : ∀ b, (X b).regs.read 22#5 = len64 p.nonce.2
  r23 : ∀ b, (X b).regs.read 23#5 = p.nonce.1
  r24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 (24 * p.iov.length)
  r25 : ∀ b, (X b).regs.read 25#5 = p.advAt
  r26 : ∀ b, (X b).regs.read 26#5 = len64 p.adv.length
  r28 : ∀ b, (X b).regs.read 28#5 = p.q

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXDefs
/-!
# q798 `EVP_AEAD_CTX_openv`: the state after `CopyFrom` and after `GetAndRemoveSuffix`

`arrAt`: where the copied iovecs live (the inline array at `B+0x80`, or the heap block `u` when
there are more than 16). `ArrSt … ls m`: the `MaybeInplaceArray` header and the copied iovecs
(outputs, inputs, lengths `ls`) in `m`. `IK`: the inputs' bytes as at entry. `TagLoc`: where
`GetAndRemoveSuffix` leaves the tag (the tag buffer `B+0x30`, or the tail of one input).
-/

open Arm64 ChachaPolyCt

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- The input lengths. -/
noncomputable def lensOf (p : ApiArgs) : List Nat := p.iov.map fun v => v.2.2

/-- Where the tag starts in the concatenated inputs. -/
noncomputable def cutOf (p : ApiArgs) : Nat := (lensOf p).sum - p.tagLen

/-- The lengths `GetAndRemoveSuffix` leaves. -/
noncomputable def clampOf (p : ApiArgs) : List Nat := clampLens (lensOf p) (cutOf p)

/-- The copied iovec array. -/
noncomputable def arrAt (p : ApiArgs) (B u : BitVec 64) : BitVec 64 :=
  if 16 < p.iov.length then u else B + 0x80#64

/-- Input bytes. -/
noncomputable def InsA (p : ApiArgs) (a : BitVec 64) : Prop := ∃ x ∈ (openvShape p).ins, InBuf x a

/-- The concatenated inputs. -/
noncomputable def dataOf (p : ApiArgs) (m : Memory) : Bytes := (p.iov.map fun v => bufBytes m v.inBuf).flatten

/-- The inputs' bytes as at entry. -/
noncomputable def IK (p : ApiArgs) (s T : Bool → State) : Prop :=
  ∀ b a, InsA p a → (T b).mem.read8 a = (s b).mem.read8 a

/-- The array header and the copied iovecs, with lengths `ls`. -/
structure ArrSt (p : ApiArgs) (B u : BitVec 64) (ls : List Nat) (m : Memory) : Prop where
  h70 : m.read64 (B + 0x70#64) = if 16 < p.iov.length then u else 0#64
  h78 : m.read64 (B + 0x78#64) = if 16 < p.iov.length then len64 p.iov.length else 0#64
  h200 : m.read8 (B + 0x200#64) =
    if 16 < p.iov.length then 0#8 else BitVec.ofNat 8 p.iov.length
  out : ∀ j (hj : j < p.iov.length),
    m.read64 (arrAt p B u + BitVec.ofNat 64 (24 * j)) = (p.iov[j]'hj).1
  inp : ∀ j (hj : j < p.iov.length),
    m.read64 (arrAt p B u + BitVec.ofNat 64 (24 * j + 8)) = (p.iov[j]'hj).2.1
  len : ∀ j (hj : j < p.iov.length),
    m.read64 (arrAt p B u + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (ls.getD j 0)

/-- Where the tag is: the tag buffer, or the tail of input `j` past its shortened length. -/
noncomputable def TagLoc (p : ApiArgs) (B tp : BitVec 64) : Prop :=
  tp = B + 0x30#64 ∨ ∃ j, ∃ hj : j < p.iov.length,
    tp = (p.iov[j]'hj).2.1 + BitVec.ofNat 64 ((clampOf p).getD j 0) ∧
    (clampOf p).getD j 0 + p.tagLen = (p.iov[j]'hj).2.2

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXCpyLoop
/-!
# q798 `EVP_AEAD_CTX_openv`: the inline copy loop of `CopyFrom` (0x1005e2c-0x1005e40)

```
1005e2c ldr x10, [x1, #0x10]      ; iovec[j].len
1005e30 ldr q0, [x1], #0x18       ; iovec[j].out, .in
1005e34 subs x8, x8, #0x18
1005e38 str x10, [x9, #0x10]
1005e3c str q0, [x9], #0x18       ; into the inline array
1005e40 b.ne 1005e2c
```
`LI … U j T`: `CopyFrom`'s frame at `C = B - 0x20` (`[C+8]` the return address, `[C+16]` the
caller's `x19`), `j` entries copied to `C + 0xa0` (`= B + 0x80`), the header still empty.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- The inline copy loop's state. -/
structure LI (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) (U : Bool → State) (j : Nat) (T : Bool → State) : Prop where
  jn : JN HInv EInv env p s B ([], p.Q) [] (B - 0x20#64) T
  r1 : ∀ b, (T b).regs.read 1#5 = p.iovAt + BitVec.ofNat 64 (24 * j)
  r2 : ∀ b, (T b).regs.read 2#5 = len64 p.iov.length
  r8 : ∀ b, (T b).regs.read 8#5 = BitVec.ofNat 64 (24 * (p.iov.length - j))
  r9 : ∀ b, (T b).regs.read 9#5 = B - 0x20#64 + BitVec.ofNat 64 (0xa0 + 24 * j)
  r19 : ∀ b, (T b).regs.read 19#5 = B - 0x20#64 + BitVec.ofNat 64 0x90
  rU : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 28 → (T b).regs.read i = (U b).regs.read i
  m8 : ∀ b, (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 8) = 0x1005c3c#64
  m16 : ∀ b, (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 16) = p.cell
  m90 : ∀ b, (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 0x90) = 0#64
  m98 : ∀ b, (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 0x98) = 0#64
  m220 : ∀ b, (T b).mem.read8 (B - 0x20#64 + BitVec.ofNat 64 0x220) = 0#8
  ent : ∀ b k (hk : k < p.iov.length), k < j →
    (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 (0xa0 + 24 * k)) = (p.iov[k]'hk).1 ∧
    (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 (0xa8 + 24 * k)) = (p.iov[k]'hk).2.1 ∧
    (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 (0xb0 + 24 * k)) =
      BitVec.ofNat 64 (p.iov[k]'hk).2.2
  ik : IK p s T

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXCpyPro
/-!
# q798 `EVP_AEAD_CTX_openv`: `CopyFrom`'s prologue and the inline checks (0x1005de4-0x1005e28)

```
1005de4 stp x29, x30, [sp, #-0x20]!; str x19, [sp, #0x10]
1005dec cmp x2, #0x10; mov x19, x0; mov x29, sp
1005df8 b.hi 1005e5c              ; more than 16: Array::CopyFrom
1005dfc add x8, x2, x2, lsl #1; ldrb w10, [x19, #0x190]; mov w11, #0x18; add x9, x19, #0x10
1005e0c lsl x8, x8, #3; umaddl x10, w10, w11, x9; add x11, x8, x1
1005e18 cmp x11, x9; ccmp x10, x1, #0, hi; b.hi abort    ; never: the iovecs are off the frame
1005e24 strb wzr, [x19, #0x190]; cbz x2, 1005e44
```
`HS0 … U T`: `CopyFrom`'s frame at `C = B - 0x20`, the header empty.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- `CopyFrom`'s state after its prologue. -/
structure HS0 (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) (U : Bool → State) (T : Bool → State) : Prop where
  jn : JN HInv EInv env p s B ([], p.Q) [] (B - 0x20#64) T
  r1 : ∀ b, (T b).regs.read 1#5 = p.iovAt
  r2 : ∀ b, (T b).regs.read 2#5 = len64 p.iov.length
  r19 : ∀ b, (T b).regs.read 19#5 = B - 0x20#64 + BitVec.ofNat 64 0x90
  rU : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 28 → (T b).regs.read i = (U b).regs.read i
  m8 : ∀ b, (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 8) = 0x1005c3c#64
  m16 : ∀ b, (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 16) = p.cell
  m90 : ∀ b, (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 0x90) = 0#64
  m98 : ∀ b, (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 0x98) = 0#64
  m220 : ∀ b, (T b).mem.read8 (B - 0x20#64 + BitVec.ofNat 64 0x220) = 0#8
  ik : IK p s T

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXHp1
/-!
# q798 `EVP_AEAD_CTX_openv`: the heap case of `CopyFrom`, up to `OPENSSL_free` (0x1005e5c-0x1006098)

```
1005e5c mov x0, x19; bl Array::CopyFrom
1006058 stp x29, x30, [sp, #-0x30]!; stp x22, x21, [sp, #0x10]; mov x22, x0; mov w8, #0x18
1006068 ldp x0, x9, [x0]           ; the old array: (0, 0)
100606c add x10, x2, x2, lsl #1; stp x20, x19, [sp, #0x20]; mov x29, sp; lsl x19, x10, #3
100607c madd x8, x9, x8, x0; add x9, x19, x1; cmp x9, x0; ccmp x8, x1, #0, hi
100608c b.hi abort                 ; never: the old array is empty
1006090 mov x21, x2; mov x20, x1; bl OPENSSL_free
```
`HP2 … U T`: at `OPENSSL_free`'s entry, `Array::CopyFrom`'s frame at `D = B - 0x50`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- At `OPENSSL_free`'s entry in `Array::CopyFrom`. -/
structure HP2 (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) (U : Bool → State) (T : Bool → State) : Prop where
  jn : JN HInv EInv env p s B ([], p.Q) [] (B - 0x50#64) T
  r0 : ∀ b, (T b).regs.read 0#5 = 0#64
  r30 : ∀ b, (T b).regs.read 30#5 = 0x100609c#64
  r19 : ∀ b, (T b).regs.read 19#5 = BitVec.ofNat 64 (24 * p.iov.length)
  r20 : ∀ b, (T b).regs.read 20#5 = p.iovAt
  r21 : ∀ b, (T b).regs.read 21#5 = len64 p.iov.length
  r22 : ∀ b, (T b).regs.read 22#5 = B - 0x50#64 + BitVec.ofNat 64 0xc0
  rU : ∀ b (i : BitVec 5), 23 ≤ i.toNat → i.toNat ≤ 28 → (T b).regs.read i = (U b).regs.read i
  s8 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 8) = 0x1005e64#64
  s10 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x10) = (U b).regs.read 22#5
  s18 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x18) = (U b).regs.read 21#5
  s20 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x20) = (U b).regs.read 20#5
  s28 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x28) =
    B - 0x50#64 + BitVec.ofNat 64 0xc0
  m38 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x38) = 0x1005c3c#64
  m40 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x40) = p.cell
  mc0 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0xc0) = 0#64
  mc8 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0xc8) = 0#64
  m250 : ∀ b, (T b).mem.read8 (B - 0x50#64 + BitVec.ofNat 64 0x250) = 0#8
  ik : IK p s T

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXHp2
/-!
# q798 `EVP_AEAD_CTX_openv`: the heap case of `CopyFrom`, `OPENSSL_free` to the copy loop
(0x1006098-0x10060ec)

```
1006098 bl OPENSSL_free            ; of the old (empty) array
100609c stp xzr, xzr, [x22]; cbz x21, ...
10060a4 mov x8, #0x0aaaaaaaaaaaaaab; cmp x21, x8; b.cc 10060dc
10060dc mov x0, x19; bl OPENSSL_malloc
10060e4 str x0, [x22]; cbz x0, ...; str x21, [x22, #8]
```
`LH … U u j T`: round `j` of the heap copy loop (0x10060f0) into the block `u`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- The heap copy loop's state. -/
structure LH (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (B : BitVec 64) (U : Bool → State) (u : BitVec 64) (j : Nat)
    (T : Bool → State) : Prop where
  jn : JN HInv EInv env p s B ([], p.Q) [blkU p u] (B - 0x50#64) T
  r0 : ∀ b, (T b).regs.read 0#5 = u + BitVec.ofNat 64 (24 * j)
  r19 : ∀ b, (T b).regs.read 19#5 = BitVec.ofNat 64 (24 * (p.iov.length - j))
  r20 : ∀ b, (T b).regs.read 20#5 = p.iovAt + BitVec.ofNat 64 (24 * j)
  rU : ∀ b (i : BitVec 5), 23 ≤ i.toNat → i.toNat ≤ 28 → (T b).regs.read i = (U b).regs.read i
  s8 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 8) = 0x1005e64#64
  s10 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x10) = (U b).regs.read 22#5
  s18 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x18) = (U b).regs.read 21#5
  s20 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x20) = (U b).regs.read 20#5
  s28 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x28) =
    B - 0x50#64 + BitVec.ofNat 64 0xc0
  m38 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x38) = 0x1005c3c#64
  m40 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x40) = p.cell
  mc0 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0xc0) = u
  mc8 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0xc8) = len64 p.iov.length
  m250 : ∀ b, (T b).mem.read8 (B - 0x50#64 + BitVec.ofNat 64 0x250) = 0#8
  pre : ∀ b, readLe (T b).mem (u - 8#64) 8 = 24 * p.iov.length
  ent : ∀ b k (hk : k < p.iov.length), k < j →
    (T b).mem.read64 (u + BitVec.ofNat 64 (24 * k)) = (p.iov[k]'hk).1 ∧
    (T b).mem.read64 (u + BitVec.ofNat 64 (24 * k + 8)) = (p.iov[k]'hk).2.1 ∧
    (T b).mem.read64 (u + BitVec.ofNat 64 (24 * k + 16)) = BitVec.ofNat 64 (p.iov[k]'hk).2.2
  ik : IK p s T

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXMmv
/-!
# q798 `EVP_AEAD_CTX_openv`: `memmove` from input bytes into the stack (for `GetAndRemoveSuffix`)

`reach_mmv`: from `JN` states at `SP`, `memmove(dst, src, n)` with `dst` in the frame below the
saved registers and `src` inside an input buffer: `JN` after, `dst` holding the source bytes,
other bytes kept off the stack below `SP`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- The secrets at a `memmove` of `GetAndRemoveSuffix`. -/
noncomputable def mmvSec (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := 3 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem := (CS p top).mem

/-- `memmove`'s public parameter. -/
noncomputable def mmvArgs (p : ApiArgs) (B dst src : BitVec 64) (n : Nat) : PlainArgs CopyArgs :=
  { sec := mmvSec p (B + 0x270#64), stackLo := p.stackLo, arg := { dst := dst, src := src, n := n } }

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXG2
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s frame and epilogue (0x1005f6c-0x1005f84)

```
1005f6c strb w8, [x19, #0x10]      ; has
1005f70 ldp x20, x19, [sp, #0x40]; ldp x22, x21, [sp, #0x30]; ldr x25, [sp, #0x10]
1005f7c ldp x24, x23, [sp, #0x20]; ldp x29, x30, [sp], #0x50; ret
```
`GS … W T`: the saved registers in the frame at `G = B - 0x50`, `x19 = B + 0x18`, and `x26`-`x28`
as at the call `W`. `gars_epi`: from 0x1005f6c back to `J` at 0x1005c74.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- `GetAndRemoveSuffix`'s saved registers. -/
structure GS (B : BitVec 64) (W T : Bool → State) : Prop where
  m0 : ∀ b, (T b).mem.read64 (B - 0x50#64) = (W b).regs.read 29#5
  m8 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 8) = 0x1005c74#64
  m10 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x10) = (W b).regs.read 25#5
  m20 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x20) = (W b).regs.read 24#5
  m28 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x28) = (W b).regs.read 23#5
  m30 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x30) = (W b).regs.read 22#5
  m38 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x38) = (W b).regs.read 21#5
  m40 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x40) = (W b).regs.read 20#5
  m48 : ∀ b, (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 0x48) = (W b).regs.read 19#5
  r19 : ∀ b, (T b).regs.read 19#5 = B + 0x18#64
  r26 : ∀ b, (T b).regs.read 26#5 = (W b).regs.read 26#5
  r27 : ∀ b, (T b).regs.read 27#5 = (W b).regs.read 27#5
  r28 : ∀ b, (T b).regs.read 28#5 = (W b).regs.read 28#5

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXG4
/-!
# q798 `EVP_AEAD_CTX_openv`: what `GetAndRemoveSuffix` writes

`GWr`: the stack below `B + 0x40` (its frame, scratch below it, the result `B + 0x18` and the tag
buffer `B + 0x30`) and the entries' lengths. `GT … W T`: the frame (`GS`), memory as at the call `W` off `GWr`. `GT.arrSt`: the array state from the
entries' lengths; `GT.h70`, `GT.pfx`, `GT.ik`: the header, the heap block's prefix, the inputs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- Bytes `GetAndRemoveSuffix` may write. -/
noncomputable def GWr (p : ApiArgs) (B u : BitVec 64) (a : BitVec 64) : Prop :=
  (p.stackLo.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x40) ∨
  ∃ j, j < p.iov.length ∧ InRange (arrAt p B u + BitVec.ofNat 64 (24 * j + 16)) 8 a

/-- Memory as at the call off `GWr`. -/
noncomputable def GK (p : ApiArgs) (B u : BitVec 64) (W T : Bool → State) : Prop :=
  ∀ b a, ¬ GWr p B u a → (T b).mem.read8 a = (W b).mem.read8 a

/-- `GetAndRemoveSuffix`'s common state. -/
structure GT (p : ApiArgs) (B u : BitVec 64) (W T : Bool → State) : Prop where
  gs : GS B W T
  kept : GK p B u W T

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXG5
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s prologue (0x1005e88-0x1005ec0)

```
1005e88 stp x29, x30, [sp, #-0x50]!; stp x22, x21, [sp, #0x30]; mov x21, x0; mov x29, sp
1005e98 stp x20, x19, [sp, #0x40]; mov x19, x8; str x25, [sp, #0x10]; stp x24, x23, [sp, #0x20]
1005ea8 cbz x1, ...                 ; never: t ≥ 1
1005eac mov x22, x3; cbz x3, 1005ed8
1005eb4 mov w8, #0x18; mov x20, x1; madd x8, x22, x8, x2; sub x24, x8, #8
```
`SK … i`: the skip loop's state at 0x1005ec4 (entries from `i` on are empty). `gt_bad`: from `GT`
at 0x1005ed8 to `hbad`. `gars_pro`: the prologue.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- The skip loop's state at 0x1005ec4: entries from `i` on are empty. -/
structure SK (p : ApiArgs) (B u : BitVec 64) (W T : Bool → State) (i : Nat) : Prop where
  gt : GT p B u W T
  r20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.tagLen
  r21 : ∀ b, (T b).regs.read 21#5 = B + 0x30#64
  r22 : ∀ b, (T b).regs.read 22#5 = BitVec.ofNat 64 i
  r24 : ∀ b, (T b).regs.read 24#5 = arrAt p B u + BitVec.ofNat 64 (24 * (i - 1) + 16)
  i1 : 1 ≤ i
  iN : i ≤ p.iov.length
  zero : ∀ j, i ≤ j → (lensOf p).getD j 0 = 0
  ln : ∀ b j, j < p.iov.length →
    (T b).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * j + 16)) =
      BitVec.ofNat 64 ((lensOf p).getD j 0)

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXG7
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s skip loop (0x1005ec4-0x1005ed4)

```
1005ec4 ldr x8, [x24]; cbnz x8, 1005eec     ; the last non-empty entry
1005ecc sub x22, x22, #1; sub x24, x24, #0x18; cbnz x22, 1005ec4
```
`FD … j`: entry `j` is the last non-empty one, at 0x1005eec. `gars_skip`: from `SK … i` to
`FD` or (all empty) `GT` at 0x1005ed8.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- Entry `j` is the last non-empty one (at 0x1005eec). -/
structure FD (p : ApiArgs) (B u : BitVec 64) (W T : Bool → State) (j : Nat) : Prop where
  gt : GT p B u W T
  r8 : ∀ b, (T b).regs.read 8#5 = BitVec.ofNat 64 ((lensOf p).getD j 0)
  r20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.tagLen
  r21 : ∀ b, (T b).regs.read 21#5 = B + 0x30#64
  r22 : ∀ b, (T b).regs.read 22#5 = BitVec.ofNat 64 (j + 1)
  r24 : ∀ b, (T b).regs.read 24#5 = arrAt p B u + BitVec.ofNat 64 (24 * j + 16)
  jN : j < p.iov.length
  pos : (lensOf p).getD j 0 ≠ 0
  zero : ∀ i, j < i → (lensOf p).getD i 0 = 0
  ln : ∀ b i, i < p.iov.length →
    (T b).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * i + 16)) =
      BitVec.ofNat 64 ((lensOf p).getD i 0)

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXG9
/-!
# q798 `EVP_AEAD_CTX_openv`: list facts for `GetAndRemoveSuffix`

`csOf p m`: the input chunks; lengths, drops and the tag's bytes.
-/

open Arm64 ChachaPolyCt

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- The input chunks. -/
noncomputable def csOf (p : ApiArgs) (m : Memory) : List Bytes := p.iov.map fun v => bufBytes m v.inBuf

theorem csOf_length (p : ApiArgs) (m : Memory) : (csOf p m).length = p.iov.length := by
  simp [csOf]

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXG10
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s last entry (0x1005eec)

```
1005eec subs x8, x8, x20; b.cs 1005f2c  ; l_j ≥ t: in place
1005ef4 mov x23, x20; b 1005f0c          ; else copy
1005f2c ldur x9, [x24, #-8]; str x8, [x24]; add x8, x9, x8; stp x8, x20, [x19]; b 1005f68
```
`CP … i rem`: the copy loop's state at 0x1005f0c (`rem` bytes left; the tag's last `t - rem` bytes
copied to `B + 0x30 + rem`; entries from `i` on emptied). `gars_fd`: from `FD` to `gars_ok` or `CP`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- The copy loop's state at 0x1005f0c. -/
structure CP (p : ApiArgs) (s : Bool → State) (B u : BitVec 64) (W T : Bool → State)
    (i rem : Nat) : Prop where
  gt : GT p B u W T
  r20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.tagLen
  r21 : ∀ b, (T b).regs.read 21#5 = B + 0x30#64
  r22 : ∀ b, (T b).regs.read 22#5 = BitVec.ofNat 64 i
  r23 : ∀ b, (T b).regs.read 23#5 = BitVec.ofNat 64 rem
  r24 : ∀ b, (T b).regs.read 24#5 = arrAt p B u + BitVec.ofNat 64 (24 * (i - 1) + 16)
  i1 : 1 ≤ i
  iN : i ≤ p.iov.length
  rem1 : 1 ≤ rem
  remT : rem ≤ p.tagLen
  sumS : ((lensOf p).drop i).sum + rem = p.tagLen
  ln : ∀ b k, k < p.iov.length →
    (T b).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * k + 16)) =
      BitVec.ofNat 64 (if k < i then (lensOf p).getD k 0 else 0)
  tag : ∀ b, readBytes (T b).mem (B + 0x30#64 + BitVec.ofNat 64 rem) (p.tagLen - rem) =
    ((csOf p (s b).mem).drop i).flatten

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXG12
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s copy loop, the test (0x1005f0c-0x1005f14)

```
1005f0c ldp x1, x2, [x24, #-8]; subs x25, x23, x2; b.ls 1005f40  ; rem ≤ l: the last piece
```
`FN … j rem`: at 0x1005f40, entry `j` holds the tag's first `rem` bytes. `cp_test`: from `CP … i rem`
to `FN … (i-1) rem` or (`l < rem`) to 0x1005f18 (`CQ`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- At 0x1005f40: entry `j` holds the tag's first `rem` bytes. -/
structure FN (p : ApiArgs) (s : Bool → State) (B u : BitVec 64) (W T : Bool → State)
    (j rem : Nat) : Prop where
  jN : j < p.iov.length
  gt : GT p B u W T
  r1 : ∀ b, (T b).regs.read 1#5 = (p.iov[j]'jN).2.1
  r2 : ∀ b, (T b).regs.read 2#5 = BitVec.ofNat 64 ((lensOf p).getD j 0)
  r20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.tagLen
  r21 : ∀ b, (T b).regs.read 21#5 = B + 0x30#64
  r23 : ∀ b, (T b).regs.read 23#5 = BitVec.ofNat 64 rem
  r24 : ∀ b, (T b).regs.read 24#5 = arrAt p B u + BitVec.ofNat 64 (24 * j + 16)
  rem1 : 1 ≤ rem
  remL : rem ≤ (lensOf p).getD j 0
  sumS : ((lensOf p).drop (j + 1)).sum + rem = p.tagLen
  ln : ∀ b k, k < p.iov.length →
    (T b).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * k + 16)) =
      BitVec.ofNat 64 (if k < j + 1 then (lensOf p).getD k 0 else 0)
  tag : ∀ b, readBytes (T b).mem (B + 0x30#64 + BitVec.ofNat 64 rem) (p.tagLen - rem) =
    ((csOf p (s b).mem).drop (j + 1)).flatten

/-- At 0x1005f18: entry `i - 1` (length `l < rem`) is copied next. -/
structure CQ (p : ApiArgs) (s : Bool → State) (B u : BitVec 64) (W T : Bool → State)
    (i rem : Nat) : Prop where
  cp : CP p s B u W T i rem
  r1 : ∀ b, (T b).regs.read 1#5 = (p.iov[i - 1]'(by have := cp.i1; have := cp.iN; omega)).2.1
  r2 : ∀ b, (T b).regs.read 2#5 = BitVec.ofNat 64 ((lensOf p).getD (i - 1) 0)
  r25 : ∀ b, (T b).regs.read 25#5 = BitVec.ofNat 64 (rem - (lensOf p).getD (i - 1) 0)
  lt : (lensOf p).getD (i - 1) 0 < rem

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXG13
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s copy loop, a whole entry (0x1005f18-0x1005f28)

```
1005f18 cbz x2, 1005efc
1005f1c add x8, x21, x23; sub x0, x8, x2; bl memmove   ; memmove(out + rem - l, in, l)
1005f28 b 1005efc
```
`CE … i rem`: at 0x1005efc, entry `i - 1` copied (`rem` is the new count). `cp_copy`: from `CQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- At 0x1005efc: entry `i - 1` copied, `rem` bytes left. -/
structure CE (p : ApiArgs) (s : Bool → State) (B u : BitVec 64) (W T : Bool → State)
    (i rem : Nat) : Prop where
  gt : GT p B u W T
  r20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.tagLen
  r21 : ∀ b, (T b).regs.read 21#5 = B + 0x30#64
  r22 : ∀ b, (T b).regs.read 22#5 = BitVec.ofNat 64 i
  r24 : ∀ b, (T b).regs.read 24#5 = arrAt p B u + BitVec.ofNat 64 (24 * (i - 1) + 16)
  r25 : ∀ b, (T b).regs.read 25#5 = BitVec.ofNat 64 rem
  i1 : 1 ≤ i
  iN : i ≤ p.iov.length
  rem1 : 1 ≤ rem
  remT : rem ≤ p.tagLen
  sumS : ((lensOf p).drop (i - 1)).sum + rem = p.tagLen
  ln : ∀ b k, k < p.iov.length →
    (T b).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * k + 16)) =
      BitVec.ofNat 64 (if k < i then (lensOf p).getD k 0 else 0)
  tag : ∀ b, readBytes (T b).mem (B + 0x30#64 + BitVec.ofNat 64 rem) (p.tagLen - rem) =
    ((csOf p (s b).mem).drop (i - 1)).flatten

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXH1
/-!
# q798 `EVP_AEAD_CTX_openv`: the method's parameter after `GetAndRemoveSuffix`

`iovM p`: the copied iovecs with the shortened lengths `clampOf p`. `mSec`: the secrets at the
call (`CS` without `x0`-`x6`, `x30`, the stack-passed AD span and the copied array). `mP`: the
method's public parameter (the extra block live and its credits spent, the copied array, the tag
`(tp, tagLen)`). `mP_ok`: the method's verdict is `p.ok`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- The iovecs the method gets: the inputs' pointers, the shortened lengths. -/
noncomputable def iovM (p : ApiArgs) : List Iovec :=
  List.zipWith (fun v l => (v.1, v.2.1, l)) p.iov (clampOf p)

/-- The secrets at the method call. -/
noncomputable def mSec (p : ApiArgs) (B u : BitVec 64) : Secrets where
  regs i := 7 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo := (CS p (B + 0x270#64)).vlo
  vhi _ := True
  flags := True
  mem a := (CS p (B + 0x270#64)).mem a ∧ ¬ InRange B 16 a ∧
    ¬ InBuf (arrAt p B u, 24 * p.iov.length) a

/-- The method's public parameter. -/
noncomputable def mP (p : ApiArgs) (B u tp : BitVec 64) : ApiArgs :=
  { p with
    sec := mSec p B u
    L := p.L ++ arrLx p u
    b := p.b - xPhys (arrLx p u)
    n := p.n - xCount (arrLx p u)
    t := p.t - xBytes (arrLx p u)
    iov := iovM p
    iovAt := arrAt p B u
    tag := (tp, p.tagLen) }

/-! ## Lists -/

theorem clampOf_length (p : ApiArgs) : (clampOf p).length = p.iov.length := by
  simp [clampOf, clampLens_length, lensOf]

theorem iovM_length (p : ApiArgs) : (iovM p).length = p.iov.length := by
  simp [iovM, clampOf_length]

/-! ## The verdict -/

/-! ## The secrets -/

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXH2
/-!
# q798 `EVP_AEAD_CTX_openv`: the method's buffers inside the caller's

`Shr x y`: `x` starts where `y` does and is no longer. The method's inputs are the caller's
(shortened) and the tag; its outputs are the caller's, shortened; its arrays are the copied iovec
array and the caller's AD array.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- `x` lies inside `y`, from the same start. -/
noncomputable def Shr (x y : Buf) : Prop := x.1 = y.1 ∧ x.2 ≤ y.2

section
variable {p : ApiArgs} {B u tp : BitVec 64}

theorem ins'_eq : (glueOpenShape (mP p B u tp)).ins =
    ([p.nonce] ++ p.adv ++ (iovM p).map Iovec.inBuf) ++ [(tp, p.tagLen)] := rfl

theorem outs'_eq : (glueOpenShape (mP p B u tp)).outs = (iovM p).map Iovec.outBuf := rfl

theorem ins_eq : (openvShape p).ins = [p.nonce] ++ p.adv ++ p.iov.map Iovec.inBuf := rfl

theorem insC_length :
    ([p.nonce] ++ p.adv ++ (iovM p).map Iovec.inBuf).length = (openvShape p).ins.length := by
  rw [ins_eq]; simp [iovM_length]

theorem ins'_length : (glueOpenShape (mP p B u tp)).ins.length = (openvShape p).ins.length + 1 := by
  rw [ins'_eq, List.length_append, insC_length]; rfl

theorem outs'_length : (glueOpenShape (mP p B u tp)).outs.length = (openvShape p).outs.length := by
  rw [outs'_eq]; simp [openvShape, iovM_length]

end

/-! ## The tag's bytes -/

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.OpenvXH6
/-!
# q798 `EVP_AEAD_CTX_openv`: the secrets at the method call, and what the call keeps

`m_low`: the two runs agree outside `mSec` at the call (the argument registers, the AD span and
the copied array are public). `ArrSt.congr`: the array state survives memory that agrees on it.
`m_notExtra`, `m_blkKeep`: the frame and the extra block are outside the method's footprint.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {u tp : BitVec 64}

/-- The method's extra footprint bytes. -/
noncomputable def mExtra (p : ApiArgs) (B u tp : BitVec 64) (a : BitVec 64) : Prop :=
  ErrStatic a ∨ InLive (mP p B u tp).O a ∨ CtxObj (mP p B u tp).q a ∨
    ∃ x ∈ (glueOpenShape (mP p B u tp)).outs ++
      (glueOpenShape (mP p B u tp)).cells.map cellBuf, InBuf x a

end

end Q798.OpenvX
end

section
-- module Solutions.Q853X.Q798.SealWCBase
/-!
# q798 `EVP_AEAD_CTX_seal_scatter` (0x1005688-0x100578b): frame, entry facts, invariants

Frame `B = sp - 0x90`: `[B]` `&aadvec`, `[B+8]` 1 (sealv's stack arguments), `[B+0x10]` the
`CRYPTO_IVEC` `{ad, ad_len}`, `[B+0x20]` the two `CRYPTO_IOVEC`s `{out, in, in_len}`,
`{out_tag, extra_in, extra_in_len}`, `[B+0x50]` x29, x30, `[B+0x60]` x24, x23, `[B+0x70]` x22, x21,
`[B+0x80]` x20, x19. Callee-saved copies: `x19 = out_tag_len`, `x20 = max_out_tag_len`,
`x21 = out_tag`, `x22 = out`, `x23 = in_len`, `x24 = extra_in_len`. Stack arguments at the entry
`sp = B + 0x90`: `in_len`, `extra_in`, `extra_in_len`, `ad`, `ad_len`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

/-- The saved registers in `seal_scatter`'s frame. -/
noncomputable def SlotsC (s : State) (B : BitVec 64) (m : Memory) : Prop :=
  m.read64 (B + 80#64) = s.regs.read 29#5 ∧ m.read64 (B + 88#64) = s.regs.read 30#5 ∧
  m.read64 (B + 96#64) = s.regs.read 24#5 ∧ m.read64 (B + 104#64) = s.regs.read 23#5 ∧
  m.read64 (B + 112#64) = s.regs.read 22#5 ∧ m.read64 (B + 120#64) = s.regs.read 21#5 ∧
  m.read64 (B + 128#64) = s.regs.read 20#5 ∧ m.read64 (B + 136#64) = s.regs.read 19#5

/-- The callee-saved registers of `seal_scatter` after its prologue. -/
structure RC (p : ApiArgs) (s : Bool → State) (R : Bool → BitVec 5 → BitVec 64) : Prop where
  r19 : ∀ b, R b 19#5 = p.cell
  r20 : ∀ b, R b 20#5 = len64 p.tag.2
  r21 : ∀ b, R b 21#5 = p.tag.1
  r22 : ∀ b, R b 22#5 = p.out.1
  r23 : ∀ b, R b 23#5 = len64 p.inp.2
  r24 : ∀ b, R b 24#5 = len64 p.extra.2
  keep : ∀ b (i : BitVec 5), 25 ≤ i.toNat → i.toNat ≤ 28 → R b i = (s b).regs.read i

/-- `seal_scatter`'s states before any call. -/
structure GC (p : ApiArgs) (s : Bool → State) (B : BitVec 64) (X : Bool → State) : Prop where
  g : WG s B 144 X
  slot : ∀ b, SlotsC (s b) B (X b).mem
  rs : RC p s (fun b i => (X b).regs.read i)
  r0 : ∀ b, (X b).regs.read 0#5 = p.q
  r6 : ∀ b, (X b).regs.read 6#5 = p.nonce.1
  r7 : ∀ b, (X b).regs.read 7#5 = p.inp.1
  r8 : ∀ b, (X b).regs.read 8#5 = len64 p.nonce.2
  r29 : ∀ b, (X b).regs.read 29#5 = B + 80#64
  r30 : ∀ b, (X b).regs.read 30#5 = (s b).regs.read 30#5

end Q798.SealW
end

section
-- module Solutions.Q853X.Q798.SealWCAt
/-!
# q798 `EVP_AEAD_CTX_seal_scatter`: at the `bl EVP_AEAD_CTX_sealv` (0x1005728)

The frame at the call (`callMemC`): `[B]` `&aadvec = B+16`, `[B+8]` 1, `[B+16]` `{ad, ad_len}`,
`[B+32]` `{out, in, in_len}`, `[B+56]` `{out_tag, extra_in, extra_in_len}`. `sealv`'s parameter
`scatP`: the `iovec`s `scatIov` (the second only if `extra_in_len != 0`), one `aadvec` `ad`, the tag
`(out_tag + extra_in_len, max_out_tag_len - extra_in_len)`; its secrets `scatSec` (the caller's,
`x8`-`x29`, the stack below the entry `sp` except the 80 bytes written for the call).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

/-- `seal_scatter`'s frame at the call. -/
noncomputable def callMemC (m : Memory) (p : ApiArgs) (B : BitVec 64) : Memory :=
  (((((((((m.write64 (B + BitVec.ofNat 64 32) p.out.1).write64 (B + BitVec.ofNat 64 40)
    p.inp.1).write64 (B + BitVec.ofNat 64 56) p.tag.1).write64 (B + BitVec.ofNat 64 64)
    p.extra.1).write64 (B + BitVec.ofNat 64 48) (len64 p.inp.2)).write64 (B + BitVec.ofNat 64 72)
    (len64 p.extra.2)).write64 (B + BitVec.ofNat 64 16) p.ad.1).write64 (B + BitVec.ofNat 64 24)
    (len64 p.ad.2)).write64 (B + BitVec.ofNat 64 0) (B + BitVec.ofNat 64 16)).write64
    (B + BitVec.ofNat 64 8) 1#64

/-- The secrets at the call. -/
noncomputable def scatSec (p : ApiArgs) (B : BitVec 64) : Secrets where
  regs i := 8 ≤ i.toNat ∧ (i.toNat ≤ 29 ∨ p.sec.regs i)
  vlo := p.sec.vlo
  vhi := p.sec.vhi
  flags := True
  mem a := (p.sec.mem a ∨ stackBelow p.stackLo (B + BitVec.ofNat 64 144) a) ∧ ¬ InRange B 80 a

/-- The `iovec`s: `{out, in, in_len}`, and `{out_tag, extra_in, extra_in_len}` unless
`extra_in_len` is zero. -/
noncomputable def scatIov (p : ApiArgs) : List Iovec :=
  if p.extra.2 = 0 then [(p.out.1, p.inp.1, p.inp.2)]
  else [(p.out.1, p.inp.1, p.inp.2), (p.tag.1, p.extra.1, p.extra.2)]

/-- `sealv`'s parameter. -/
noncomputable def scatP (p : ApiArgs) (B : BitVec 64) : ApiArgs :=
  sealvArgs p (scatSec p B) (scatIov p) [p.ad]
    (p.tag.1 + len64 p.extra.2, p.tag.2 - p.extra.2) (B + BitVec.ofNat 64 32) (B + BitVec.ofNat 64 16)

end Q798.SealW
end


