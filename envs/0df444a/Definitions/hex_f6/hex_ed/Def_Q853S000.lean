-- Prove2me | Definitions.hex_f6.hex_ed.Def_Q853S000
-- name    : Q853S000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T17:08:06.08987+00:00
-- url     : https://prove2.me/theorems/f6ed4247-428f-5ef3-9d6b-c3efb1336bd8
-- title:
--   Definitions bundle Q853S000
-- statement:
--   A definitions bundle of the split of the formal proof of `ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2` and `ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proofs of the seal and open methods (M13, M14, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The declarations and their proofs are that development's. It formalizes the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2 and ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 353 declarations of that development: 131 definitions, 218 inductive types or structures and 4 theorems. The definitions and types are `Q789.Apart`, `Q789.Clean`, `Q789.Code`, `Q789.GW`, `Q789.Good`, `Q789.NStop`, `Q789.Off`, `Q789.Quiet`, `Q789.Reach`, `Q789.RwN`, `Q789.SealErr.AtPut`, `Q789.SealErr.Fin`, `Q789.SealErr.Fr`, `Q789.SealErr.InSet`, `Q789.SealErr.Mid0`, `Q789.SealErr.Slots`, `Q789.SealErr.Wrote`, `Q789.SealErr.secP`, `Q789.SealErr.sp3`, `Q789.SealErr2.AtPut2`, `Q789.SealErr2.Fr2`, `Q789.SealErr2.Mid02`, `Q789.SealErr2.secP2`, `Q789.SealErrQ`, `Q789.SealPre`, `Q789.ldVal`, `Q789.putArgs`, `Q789.word`, `Q791.Assemble.pair`, `Q791.CalcTag.Agree`, `Q791.CalcTag.Entry`, `Q791.CalcTag.Exit`, `Q791.CalcTag.MidB`, `Q791.CalcTag.le64`, `Q791.CalcTag.lsec`, `Q791.CalcTag.padLen`, `Q791.CalcTag.pr2`, `Q791.CalcTag.pr3`, `Q791.CalcTag.tailMsg`, `Q791.GOpen.ApiAt` and 309 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Q789.Compose`, `Q789.Fw.Common`, `Q789.Fw.Exec`, `Q789.Fw.Mem`, `Q789.SealErr`, `Q789.SealErr2`, `Q789.SealErr2Path`, `Q789.SealErr2Pre`, `Q789.SealErrBP`, `Q789.SealErrBase`, `Q789.SealErrPost`, `Q789.SealErrPre`, `Q791.Assemble`, `Q791.CalcTagBase`, `Q791.CalcTagCall`, `Q791.GOpenAsm1Args`, `Q791.GOpenAsm1Base`, `Q791.GOpenAsm1Epi`, `Q791.GOpenAsm1Kern`, `Q791.GOpenAsm1KeyA`, `Q791.GOpenAsm1Path`, `Q791.GOpenAsm1Pre`, `Q791.GOpenBase`, `Q791.GOpenCAd`, `Q791.GOpenCBase`, `Q791.GOpenCByte`, `Q791.GOpenCCall`, `Q791.GOpenCCmp`, `Q791.GOpenCFacts`, `Q791.GOpenCGath`, `Q791.GOpenCHeadA`, `Q791.GOpenCInv`, `Q791.GOpenCKey`, `Q791.GOpenCLast`, `Q791.GOpenCScan`, `Q791.GOpenCScat`, `Q791.GOpenCStep`, `Q791.GOpenCTag`, `Q791.GOpenErr`, `Q791.GOpenErrPath`, `Q791.GOpenErrPost`, `Q791.GOpenErrPre`, `Q791.GSealAsm1Call`, `Q791.GSealAsm1Kern`, `Q791.GSealAsm1Key`, `Q791.GSealAsm1Mid`, `Q791.GSealAsm1Tail`, `Q791.GSealAsm2Gen`, `Q791.GSealAsm2Join`, `Q791.GSealAsm2Key`, `Q791.GSealAsm2Ks`, `Q791.GSealAsm2Mid`, `Q791.GSealAsm2Tail`, `Q791.GSealAsm2Xor`, `Q791.GSealBase`, `Q791.GSealCAd`, `Q791.GSealCBranch`, `Q791.GSealCCall`, `Q791.GSealCFacts`, `Q791.GSealCFirst`, `Q791.GSealCGath`, `Q791.GSealCHead`, `Q791.GSealCInv`, `Q791.GSealCKey`, `Q791.GSealCLast`, `Q791.GSealCScan`, `Q791.GSealCScat`, `Q791.GSealCTag`, `Q791.GSealErrBr`, `Q791.GSealErrPost`, `Q791.GSealErrPre`, `Q791.OpenAsm1Args`, `Q791.OpenAsm1Bad`, `Q791.OpenAsm1Base`, `Q791.OpenAsm1Chk`, `Q791.OpenAsm1Epi`, `Q791.OpenAsm1Kern`, `Q791.OpenAsm1KeyA`, `Q791.OpenAsm1Pre`, `Q791.OpenAsm1Tail`, `Q791.OpenCAd`, `Q791.OpenCBase`, `Q791.OpenCByte`, `Q791.OpenCCall`, `Q791.OpenCCmp`, `Q791.OpenCFacts`, `Q791.OpenCGath`, `Q791.OpenCHeadA`, `Q791.OpenCInv`, `Q791.OpenCKey`, `Q791.OpenCLast`, `Q791.OpenCScan`, `Q791.OpenCScat`, `Q791.OpenCStep`, `Q791.OpenCTag`, `Q791.OpenErr`, `Q791.OpenErrBP`, `Q791.OpenErrBase`, `Q791.OpenErrPath`, `Q791.OpenErrPost`, `Q791.SealAsm1Base`, `Q791.SealAsm1Branch`, `Q791.SealAsm1Call`, `Q791.SealAsm1Kern`, `Q791.SealAsm1Key`, `Q791.SealAsm1Mid`, `Q791.SealAsm1Pre`, `Q791.SealAsm1Tail`, `Q791.SealAsm2Gen`, `Q791.SealAsm2Join`, `Q791.SealAsm2Key`, `Q791.SealAsm2Ks`, `Q791.SealAsm2Loop`, `Q791.SealAsm2Mid`, `Q791.SealAsm2Tail`, `Q791.SealAsm2Xor`, `Q791.SealCAd`, `Q791.SealCBranch`, `Q791.SealCCall`, `Q791.SealCFacts`, `Q791.SealCFirst`, `Q791.SealCGath`, `Q791.SealCHead`, `Q791.SealCInv`, `Q791.SealCKey`, `Q791.SealCLast`, `Q791.SealCScan`, `Q791.SealCScat`, `Q791.SealCTag`, `Q791.XOpenEpi`, `Q791.XOpenErr`, `Q791.XOpenErrBP`, `Q791.XOpenErrPre`, `Q791.XOpenPro1`, `Q791.XOpenPro2`, `Q791.XOpenPro3`, `Q791.XSealArgs`, `Q791.XSealBP`, `Q791.XSealErrN`, `Q791.XSealHC`, `Q791.XSealJoin`, `Q791.XSealPro`, `Q791.XSealSet`.
--
--   **Imports.** It imports the published bundles `Def_Arm64v080Ct_Lib`, `Def_ChachaPolyCt_Calls`, `Def_ChachaPolyCt_ErrQ`, `Def_ChachaPolyCt_Glue`, `Def_ChachaPolyCt_Heap`, `Def_ChachaPolyCt_Heap_v2` and `Def_ChachaPolyCt_Leaf`.
--
--   **Imported by** (directly, in this split): the statements `Q789.ctCallOut_of_nruns_q853s`, `Q791.Assemble.nruns_of_reach_q853s`, `Q791.Assemble.pair_facts_q853s`, `Q791.GOpenAsm1.acaseB_q853s`, `Q791.GOpenAsm1.static_asm1_q853s`, `Q791.GSealC.gseal_cN_q853s`, `Q791.GSeal.Asm1.gkeySeg_q853s`, `Q791.GSeal.Asm1.gseal_asm1N_q853s`, `Q791.GSeal.Asm2.gseal_asm2N_q853s`, `Q791.OpenAsm1.caseB_q853s`, `Q791.OpenAsm1.open_asm1_chacha_q853s`, `Q791.OpenC.open_c_chacha_q853s`, `Q791.SealAsm1.keySeg_q853s`, `Q791.SealAsm1.seal_asm1_chacha_q853s`, `Q791.SealAsm2.keySeg2_q853s`, `Q791.SealC.seal_c_chacha_q853s` and `Q791.XOpen.glueOpen_xchacha_of_q853s`; the proofs of `ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2`, `ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2`, `Q789.ctCallOut_of_nruns_q853s`, `Q791.Assemble.nruns_of_reach_q853s`, `Q791.Assemble.pair_facts_q853s`, `Q791.GOpenAsm1.acaseB_q853s`, `Q791.GOpenAsm1.static_asm1_q853s`, `Q791.GOpenC.glueOpen_xchacha_q853s`, `Q791.GSealC.gseal_cN_q853s`, `Q791.GSeal.Asm1.gkeySeg_q853s`, `Q791.GSeal.Asm1.gseal_asm1N_q853s`, `Q791.GSeal.Asm2.gseal_asm2N_q853s`, `Q791.OpenAsm1.caseB_q853s`, `Q791.OpenAsm1.open_asm1_chacha_q853s`, `Q791.OpenC.open_c_chacha_q853s`, `Q791.SealAsm1.keySeg_q853s`, `Q791.SealAsm1.seal_asm1_chacha_q853s`, `Q791.SealAsm2.keySeg2_q853s`, `Q791.SealC.seal_c_chacha_q853s` and `Q791.XOpen.glueOpen_xchacha_of_q853s`.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proofs of the seal and open methods (M13, M14, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2 and ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64; definitions carved from that development

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q853S.Q789.Compose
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
-- module Solutions.Q853S.Q789.Fw.Common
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
-- module Solutions.Q853S.Q789.Fw.Mem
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
-- module Solutions.Q853S.Q789.Fw.Exec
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
-- module Solutions.Q853S.Q789.SealErrBP
/-!
# q789 Blueprint: M13 (`GlueSealOk`), ChaCha20 method, the loop-free error paths

`aead_chacha20_poly1305_sealv` (0x1003b04) calls the static `chacha20_poly1305_sealv` (0x1003b64),
which first checks `max_out_tag_len (x4) ≥ tag_len` (the stack argument loaded at 0x1003b88, from
the context's byte 568) and then `nonce_len (x7) = 12`; on either failure it calls
`ERR_put_error(30, 0, reason, file, line)` at 0x1003c20 (return 0x1003c24) and returns 0.

`SealErrQ` is everything `ctCallOut_of_nruns` asks at the stop, for the two runs from the
admissible entry pair `s`.
-/

open Arm64 ChachaPolyCt

namespace Q789

/-- The precondition of M13's `CtCallOut`, for the ChaCha20 method, at `s`. -/
noncomputable def SealPre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : State) : Prop :=
  EnvOk s ∧ s.dit = true ∧ s.sp.toNat % 16 = 0 ∧
    s.regs.read 30 ∈ returnSites (glueSealAddr .chacha) ∧
    (ApiPre HInv EInv env p (glueSealShape p) s ∧ p.ae = .chacha ∧ GluePre p s)

/-- What the runs must reach (the stop's obligations of `ctCallOut_of_nruns`). -/
noncomputable def SealErrQ (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (S' : Bool → State) : Prop :=
  (∀ b, ImageLoaded (S' b)) ∧
  ∃ w : Live × List (BitVec 32),
    LowEq (apiSecOut p (glueSealShape p) (fun _ => False) (s false)) (S' false) (S' true) ∧
    ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧
      (ApiPost HInv EInv env p (glueSealShape p) [] w (s b) (S' b) ∧ ObjKept p.q (s b) (S' b) ∧
        retInt (S' b) = boolInt (glueSealOk p) ∧
        (glueSealOk p = true → readLe (S' b).mem p.cell 8 = p.tagLen))

end Q789
end

section
-- module Solutions.Q853S.Q789.SealErrBase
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
-- module Solutions.Q853S.Q789.SealErrPre
/-!
# q789 seal error path: from the wrapper's entry to the static's `cmp x4, x25`

Both runs execute the wrapper `aead_chacha20_poly1305_sealv` (frame, the tag length byte, the
two stack arguments, the call) and the static `chacha20_poly1305_sealv`'s prologue (frame, the
callee-saved registers, `sp` aligned to 64, `tag_len` reloaded into `x25`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

/-- The static's `sp` after `and sp, x9, #~0x3f`, with `b2` its frame base. -/
noncomputable def sp3 (b2 : BitVec 64) : BitVec 64 := (b2 - 864#64) &&& 0xffffffffffffffc0#64

/-- The frame slots, at `b2 + o`, after the two prologues of the run from `s`. -/
structure Slots (s : State) (b2 : BitVec 64) (tl : Nat) (m : Memory) : Prop where
  o0 : m.read64 (b2 + BitVec.ofNat 64 0) = b2 + BitVec.ofNat 64 128
  o8 : m.read64 (b2 + BitVec.ofNat 64 8) = 0x1003b28#64
  o16 : m.read64 (b2 + BitVec.ofNat 64 16) = s.regs.read 28#5
  o24 : m.read64 (b2 + BitVec.ofNat 64 24) = s.regs.read 27#5
  o32 : m.read64 (b2 + BitVec.ofNat 64 32) = s.regs.read 26#5
  o40 : m.read64 (b2 + BitVec.ofNat 64 40) = s.regs.read 25#5
  o48 : m.read64 (b2 + BitVec.ofNat 64 48) = s.regs.read 24#5
  o56 : m.read64 (b2 + BitVec.ofNat 64 56) = s.regs.read 23#5
  o64 : m.read64 (b2 + BitVec.ofNat 64 64) = s.regs.read 22#5
  o72 : m.read64 (b2 + BitVec.ofNat 64 72) = s.regs.read 21#5
  o80 : m.read64 (b2 + BitVec.ofNat 64 80) = s.regs.read 20#5
  o88 : m.read64 (b2 + BitVec.ofNat 64 88) = s.regs.read 19#5
  o112 : m.read64 (b2 + BitVec.ofNat 64 112) = BitVec.ofNat 64 tl
  o128 : m.read64 (b2 + BitVec.ofNat 64 128) = s.regs.read 29#5
  o136 : m.read64 (b2 + BitVec.ofNat 64 136) = s.regs.read 30#5

/-- What holds between the static's prologue and the call to `ERR_put_error`. -/
structure Fr (s : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (V : Bool → State) : Prop where
  good : Good V
  il : ∀ b, ImageLoaded (V b)
  sp : ∀ b, (V b).sp = sp3 b2
  st : ∀ b, (V b).status = (s b).status
  dit : ∀ b, (V b).dit = (s b).dit
  tp : ∀ b, (V b).tpidrEl0 = (s b).tpidrEl0
  fpsr : ∀ b, (V b).fpsr = (s b).fpsr
  excl : ∀ b, (V b).exclFails = (s b).exclFails
  os : ∀ b, (V b).os = (s b).os
  vregs : ∀ b, (V b).vregs = (s b).vregs
  keep : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 28 → i ≠ 25#5 →
    (V b).regs.read i = (s b).regs.read i
  x25 : ∀ b, (V b).regs.read 25#5 = BitVec.ofNat 64 tl
  x29 : ∀ b, (V b).regs.read 29#5 = b2 + BitVec.ofNat 64 0
  mem : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem (V b).mem
  slot : ∀ b, Slots (s b) b2 tl (V b).mem
  x31 : ∀ b, (V b).regs.read 31#5 = (s b).regs.read 31#5

/-- At `cmp x4, x25` (0x1003b8c). -/
structure Mid0 (s : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (V : Bool → State) : Prop where
  fr : Fr s lo b2 tl V
  pc : ∀ b, (V b).pc = 0x1003b8c#64
  x4 : ∀ b, (V b).regs.read 4#5 = (s b).regs.read 4#5
  x7 : ∀ b, (V b).regs.read 7#5 = (s b).regs.read 7#5

/-- At the call `bl ERR_put_error` (0x1004f38 entered, return 0x1003c24). -/
structure AtPut (s : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (reason line : Nat)
    (U : Bool → State) : Prop where
  fr : Fr s lo b2 tl U
  pc : ∀ b, (U b).pc = 0x1004f38#64
  x0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 30
  x1 : ∀ b, (U b).regs.read 1#5 = 0#64
  x2 : ∀ b, (U b).regs.read 2#5 = BitVec.ofNat 64 reason
  x3 : ∀ b, (U b).regs.read 3#5 = 0x10002c6#64
  x4 : ∀ b, (U b).regs.read 4#5 = BitVec.ofNat 64 line
  x30 : ∀ b, (U b).regs.read 30#5 = 0x1003c24#64

end Q789.SealErr
end

section
-- module Solutions.Q853S.Q789.SealErrPost
/-!
# q789 seal error path: from `ERR_put_error`'s return to the wrapper's return
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

/-- The stop state's description, from the put's return state `T`. -/
structure Fin (s T S' : Bool → State) : Prop where
  mem : ∀ b, (S' b).mem = (T b).mem
  st : ∀ b, (S' b).status = (T b).status
  vregs : ∀ b, (S' b).vregs = (T b).vregs
  tp : ∀ b, (S' b).tpidrEl0 = (T b).tpidrEl0
  fpsr : ∀ b, (S' b).fpsr = (T b).fpsr
  dit : ∀ b, (S' b).dit = (T b).dit
  excl : ∀ b, (S' b).exclFails = (T b).exclFails
  os : ∀ b, (S' b).os = (T b).os
  sp : ∀ b, (S' b).sp = (s b).sp
  pc : ∀ b, (S' b).pc = (s b).regs.read 30#5
  x31 : ∀ b, (S' b).regs.read 31#5 = (T b).regs.read 31#5
  x0 : ∀ b, (S' b).regs.read 0#5 = 0#64
  lo : ∀ b (i : BitVec 5), 1 ≤ i.toNat → i.toNat ≤ 18 → (S' b).regs.read i = (T b).regs.read i
  hi : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 → (S' b).regs.read i = (s b).regs.read i

end Q789.SealErr
end

section
-- module Solutions.Q853S.Q789.SealErr
/-!
# q789: `seal_err_chacha`, the loop-free error paths of the ChaCha20 seal method

The two runs execute the wrapper and the static's prologue (`prologue`), take the same branch on
the public `max_out_tag_len < tag_len` or `nonce_len ≠ 12` (`branches`), call `ERR_put_error`
(`reach_call` with `ErrOk.put`), and return through both epilogues (`epilogue`). The stop state's
obligations come from `apiPost_put` and the two `LowEq`s.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

/-- The secrets at the call to `ERR_put_error`: the caller's, the scratch registers `x5`–`x18`,
the flags, and the stack below the method's entry `sp`. -/
noncomputable def secP (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i ∨ (5 ≤ i.toNat ∧ i.toNat ≤ 18)
  vlo := p.sec.vlo
  vhi := p.sec.vhi
  flags := True
  mem a := p.sec.mem a ∨ stackBelow p.stackLo top a

end Q789.SealErr
end

section
-- module Solutions.Q853S.Q789.SealErr2Pre
/-!
# q789 seal method: the prologue again, remembering `x1`, `x2` and the frame bytes at `b2 + 96`

A copy of `Q789.SealErr.prologue` whose continuation also receives the iovec arguments `x1`, `x2`
(untouched by the prologue) and the writability of the frame (`Mid02`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr2

open Q789.SealErr

/-- `Mid0` with the argument registers `x1`, `x2` and `x3` kept. -/
structure Mid02 (s : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (V : Bool → State) : Prop where
  m0 : Mid0 s lo b2 tl V
  x1 : ∀ b, (V b).regs.read 1#5 = (s b).regs.read 1#5
  x2 : ∀ b, (V b).regs.read 2#5 = (s b).regs.read 2#5
  x3 : ∀ b, (V b).regs.read 3#5 = (s b).regs.read 3#5

end Q789.SealErr2
end

section
-- module Solutions.Q853S.Q789.SealErr2Path
/-!
# q789 seal method: from the checks to `ERR_put_error` along the "too large" path

Both checks pass (`max_out_tag_len ≥ tag_len`, `nonce_len = 12`); `ldp x19, x20, [x29, #96]`
loads the AD span; `cbz x2` falls through (at least one iovec); the iovec lengths are summed
(`sum_loop`); the sum is at least `2^38 - 64` (`b.cc` not taken), so the runs reach
`bl ERR_put_error` with `(30, 0, 117, file, 140)`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr2

open Q789.SealErr

/-- `Fr` with only `x21`–`x28` (not `x25`) kept: this path loads `x19`, `x20`. -/
structure Fr2 (s : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (V : Bool → State) : Prop where
  good : Good V
  il : ∀ b, ImageLoaded (V b)
  sp : ∀ b, (V b).sp = sp3 b2
  st : ∀ b, (V b).status = (s b).status
  dit : ∀ b, (V b).dit = (s b).dit
  tp : ∀ b, (V b).tpidrEl0 = (s b).tpidrEl0
  fpsr : ∀ b, (V b).fpsr = (s b).fpsr
  excl : ∀ b, (V b).exclFails = (s b).exclFails
  os : ∀ b, (V b).os = (s b).os
  vregs : ∀ b, (V b).vregs = (s b).vregs
  keep : ∀ b (i : BitVec 5), 21 ≤ i.toNat → i.toNat ≤ 28 → i ≠ 25#5 →
    (V b).regs.read i = (s b).regs.read i
  x25 : ∀ b, (V b).regs.read 25#5 = BitVec.ofNat 64 tl
  x29 : ∀ b, (V b).regs.read 29#5 = b2 + BitVec.ofNat 64 0
  mem : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem (V b).mem
  slot : ∀ b, Slots (s b) b2 tl (V b).mem
  x31 : ∀ b, (V b).regs.read 31#5 = (s b).regs.read 31#5

/-- At the call `bl ERR_put_error` on the "too large" path. -/
structure AtPut2 (s : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (U : Bool → State) : Prop where
  fr : Fr2 s lo b2 tl U
  pc : ∀ b, (U b).pc = 0x1004f38#64
  x0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 30
  x1 : ∀ b, (U b).regs.read 1#5 = 0#64
  x2 : ∀ b, (U b).regs.read 2#5 = BitVec.ofNat 64 117
  x3 : ∀ b, (U b).regs.read 3#5 = 0x10002c6#64
  x4 : ∀ b, (U b).regs.read 4#5 = BitVec.ofNat 64 140
  x30 : ∀ b, (U b).regs.read 30#5 = 0x1003c24#64

end Q789.SealErr2
end

section
-- module Solutions.Q853S.Q789.SealErr2
/-!
# q789: `seal_err2_chacha`, the "input too large" error path of the ChaCha20 seal method

The two runs execute the wrapper and the static's prologue (`prologue2`), pass both checks, load
`x19`, `x20`, sum the iovec lengths (`sum_loop`) and, the sum being at least `2^38 - 64`, call
`ERR_put_error(30, 0, 117, file, 140)` (`branches2`, `tail2`); from there the proof is that of
`seal_err_chacha` (the put via `reach_call`, the epilogue), with `x19`, `x20` among the secrets
at the call (`secP2`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr2

open Q789.SealErr

/-- The secrets at the call to `ERR_put_error`: the caller's, `x5`–`x20`, the flags, and the
stack below the method's entry `sp`. -/
noncomputable def secP2 (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i ∨ (5 ≤ i.toNat ∧ i.toNat ≤ 20)
  vlo := p.sec.vlo
  vhi := p.sec.vhi
  flags := True
  mem a := p.sec.mem a ∨ stackBelow p.stackLo top a

end Q789.SealErr2
end

section
-- module Solutions.Q853S.Q791.OpenErrBP
/-!
# q791 Blueprint: M14 (`GlueOpenOk`), ChaCha20 method, the error paths

`aead_chacha20_poly1305_openv_detached` (0x1003b34) calls the static
`chacha20_poly1305_openv_detached` (0x100429c), which checks `nonce_len (x4) = 12`
(0x10042c0, else 0x1004328), `in_tag_len (x6) = ctx tag length` (0x10042cc, else 0x1004344), then
sums the iovec lengths and compares with `2^38 - 64` (0x1004304, too large falls through); each
failure calls `ERR_put_error` and returns 0. `OpenQ` is everything `ctCallOut_of_nruns` asks at the
stop for M14 (compare `Q789.SealErrQ`).
-/

open Arm64 ChachaPolyCt

namespace Q791

/-- The precondition of M14's `CtCallOut`, for the ChaCha20 method, at `s`. -/
noncomputable def OpenPre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : State) : Prop :=
  EnvOk s ∧ s.dit = true ∧ s.sp.toNat % 16 = 0 ∧
    s.regs.read 30 ∈ returnSites (glueOpenAddr .chacha) ∧
    (ApiPre HInv EInv env p (glueOpenShape p) s ∧ p.ae = .chacha ∧ GluePre p s ∧
      glueOpenOk p s.mem = p.ok)

/-- What the runs must reach (the stop's obligations of `ctCallOut_of_nruns`, M14). -/
noncomputable def OpenQ (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (S' : Bool → State) : Prop :=
  (∀ b, ImageLoaded (S' b)) ∧
  ∃ w : Live × List (BitVec 32),
    LowEq (apiSecOut p (glueOpenShape p) (fun _ => False) (s false)) (S' false) (S' true) ∧
    ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧
      (ApiPost HInv EInv env p (glueOpenShape p) [] w (s b) (S' b) ∧ ObjKept p.q (s b) (S' b) ∧
        retInt (S' b) = boolInt p.ok)

end Q791
end

section
-- module Solutions.Q853S.Q791.OpenErrBase
/-!
# q791 open error paths: from the wrapper's entry to the static's `cmp x4, #12`

Both runs execute the wrapper `aead_chacha20_poly1305_openv_detached` (0x1003b34: frame, the tag
length byte, the two stack arguments, the call) and the static
`chacha20_poly1305_openv_detached`'s prologue (0x100429c: frame, the callee-saved registers,
`sp` aligned to 64). A copy of `Q789.SealErr.prologue` at the open method's addresses.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr Q789.SealErr2

/-- The two return sites of the open method (`returnSites (glueOpenAddr .chacha)`). -/
noncomputable def RA (x : BitVec 64) : Prop := x = 0x1005a50#64 ∨ x = 0x1005cb0#64

/-- The frame slots, at `b2 + o`, after the two prologues of the run from `s`. -/
structure Slots (s : State) (b2 : BitVec 64) (tl : Nat) (m : Memory) : Prop where
  o0 : m.read64 (b2 + BitVec.ofNat 64 0) = b2 + BitVec.ofNat 64 128
  o8 : m.read64 (b2 + BitVec.ofNat 64 8) = 0x1003b58#64
  o16 : m.read64 (b2 + BitVec.ofNat 64 16) = s.regs.read 28#5
  o24 : m.read64 (b2 + BitVec.ofNat 64 24) = s.regs.read 27#5
  o32 : m.read64 (b2 + BitVec.ofNat 64 32) = s.regs.read 26#5
  o40 : m.read64 (b2 + BitVec.ofNat 64 40) = s.regs.read 25#5
  o48 : m.read64 (b2 + BitVec.ofNat 64 48) = s.regs.read 24#5
  o56 : m.read64 (b2 + BitVec.ofNat 64 56) = s.regs.read 23#5
  o64 : m.read64 (b2 + BitVec.ofNat 64 64) = s.regs.read 22#5
  o72 : m.read64 (b2 + BitVec.ofNat 64 72) = s.regs.read 21#5
  o80 : m.read64 (b2 + BitVec.ofNat 64 80) = s.regs.read 20#5
  o88 : m.read64 (b2 + BitVec.ofNat 64 88) = s.regs.read 19#5
  o112 : m.read64 (b2 + BitVec.ofNat 64 112) = BitVec.ofNat 64 tl
  o128 : m.read64 (b2 + BitVec.ofNat 64 128) = s.regs.read 29#5
  o136 : m.read64 (b2 + BitVec.ofNat 64 136) = s.regs.read 30#5

/-- What holds between the static's prologue and the call to `ERR_put_error` (`x19`, `x20`, `x24`
may have been loaded). -/
structure Fr (s : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (V : Bool → State) : Prop where
  good : Good V
  il : ∀ b, ImageLoaded (V b)
  sp : ∀ b, (V b).sp = sp3 b2
  st : ∀ b, (V b).status = (s b).status
  dit : ∀ b, (V b).dit = (s b).dit
  tp : ∀ b, (V b).tpidrEl0 = (s b).tpidrEl0
  fpsr : ∀ b, (V b).fpsr = (s b).fpsr
  excl : ∀ b, (V b).exclFails = (s b).exclFails
  os : ∀ b, (V b).os = (s b).os
  vregs : ∀ b, (V b).vregs = (s b).vregs
  keep : ∀ b (i : BitVec 5), 21 ≤ i.toNat → i.toNat ≤ 28 → i ≠ 24#5 →
    (V b).regs.read i = (s b).regs.read i
  x29 : ∀ b, (V b).regs.read 29#5 = b2 + BitVec.ofNat 64 0
  mem : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem (V b).mem
  slot : ∀ b, Slots (s b) b2 tl (V b).mem
  x31 : ∀ b, (V b).regs.read 31#5 = (s b).regs.read 31#5

/-- At `cmp x4, #12` (0x10042c0). -/
structure Mid0 (s : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (V : Bool → State) : Prop where
  fr : Fr s lo b2 tl V
  pc : ∀ b, (V b).pc = 0x10042c0#64
  x1 : ∀ b, (V b).regs.read 1#5 = (s b).regs.read 1#5
  x2 : ∀ b, (V b).regs.read 2#5 = (s b).regs.read 2#5
  x4 : ∀ b, (V b).regs.read 4#5 = (s b).regs.read 4#5
  x6 : ∀ b, (V b).regs.read 6#5 = (s b).regs.read 6#5

end Q791.OpenErr
end

section
-- module Solutions.Q853S.Q791.OpenErrPath
/-!
# q791 open method: from the static's checks to `bl ERR_put_error` (0x1004838)

From `cmp x4, #12` (0x10042c0), the three error paths:
* `nonce_len ≠ 12`: `b.ne 0x1004328`, `ERR_put_error(30, 0, 121, file, 265)`;
* `in_tag_len ≠ tag_len` (`x24` loaded from the stack argument, the context's tag length byte):
  `b.ne 0x1004344`, `ERR_put_error(30, 0, 101, file, 270)`;
* the iovec lengths sum to at least `2^38 - 64`: `x19`, `x20` loaded, the loop `sum_loop`, `b.cc`
  not taken, `ERR_put_error(30, 0, 117, file, 282)`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr Q789.SealErr2

/-- At the call `bl ERR_put_error` (0x1004f38 entered, return 0x100483c). -/
structure AtPut (s : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (reason line : Nat)
    (U : Bool → State) : Prop where
  fr : Fr s lo b2 tl U
  pc : ∀ b, (U b).pc = 0x1004f38#64
  x0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 30
  x1 : ∀ b, (U b).regs.read 1#5 = 0#64
  x2 : ∀ b, (U b).regs.read 2#5 = BitVec.ofNat 64 reason
  x3 : ∀ b, (U b).regs.read 3#5 = 0x10002c6#64
  x4 : ∀ b, (U b).regs.read 4#5 = BitVec.ofNat 64 line
  x30 : ∀ b, (U b).regs.read 30#5 = 0x100483c#64

end Q791.OpenErr
end

section
-- module Solutions.Q853S.Q791.SealAsm1Base
/-!
# q791 `seal_asm1_chacha`: instruction and memory lemmas

Execution lemmas for the instructions of the assembly-kernel success path of
`chacha20_poly1305_sealv` that the error paths (q789) did not use (`mov xd, xm`, `cbz`/`cbnz`
taken, `ldp`/`stp` of `q` registers, loads from readable memory), and byte-level memory facts.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

/-! ## Execution -/

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Memory -/

/-- `n` zero bytes at `a`. -/
noncomputable def Zero (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → m.read8 (a + BitVec.ofNat 64 i) = 0#8

/-! ## Conditions -/

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm1Call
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

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

/-- The secrets at a leaf call: everything except the argument registers `pr` (with `x30`) and the
memory `pm`; `x31` as the caller's. -/
noncomputable def callSec (p : ApiArgs) (pr : BitVec 5 → Prop) (pm : BitVec 64 → Prop) : Secrets where
  regs i := (i = 31#5 ∧ p.sec.regs 31) ∨ (i ≠ 31#5 ∧ ¬ pr i)
  vlo _ := True
  vhi _ := True
  flags := True
  mem a := ¬ pm a

/-- Facts about the method's entry states. -/
structure Hyp (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) : Prop where
  sp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144
  ra : ∀ b, (s b).regs.read 30 = 0x1005660#64
  al : b2.toNat % 16 = 0
  lo : p.stackLo.toNat + 24432 ≤ b2.toNat
  h48 : b2.toNat + 144 ≤ 2 ^ 48
  env : ∀ b, EnvOk (s b)
  stk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a ∧ ¬ InImage a
  gwI : ∀ b a, GW p (glueSealShape p) (s b) a → ¬ InImage a
  low : LowEq p.sec (s false) (s true)

/-- What every state of the path keeps. -/
structure Gen (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (X : Bool → State) : Prop where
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
  slot : ∀ b, Slots (s b) b2 p.tagLen (X b).mem
  x29 : ∀ b, (X b).regs.read 29#5 = b2 + BitVec.ofNat 64 0
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm1Pre
/-!
# q791 `seal_asm1_chacha`: the two prologues, remembering what the success path needs

A copy of `Q789.SealErr2.prologue2` whose continuation also receives `x0` (the key's address
`q + 8`), `x5` (`out_tag_len`), `x6` (the nonce) and the two stack-passed words the wrapper copied
to `b2 + 96`, `b2 + 104` (the AD array and its length) (`Mid03`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

/-- `Mid02` with `x0`, `x5`, `x6` and the copied stack arguments. -/
structure Mid03 (s : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (q : BitVec 64)
    (V : Bool → State) : Prop where
  m2 : Mid02 s lo b2 tl V
  x0 : ∀ b, (V b).regs.read 0#5 = q + 8#64
  x5 : ∀ b, (V b).regs.read 5#5 = (s b).regs.read 5#5
  x6 : ∀ b, (V b).regs.read 6#5 = (s b).regs.read 6#5
  o96 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 96) = (s b).mem.read64 (b2 + BitVec.ofNat 64 144)
  o104 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 104) = (s b).mem.read64 (b2 + BitVec.ofNat 64 152)

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm1Branch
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

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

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

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm1Key
/-!
# q791 `seal_asm1_chacha`: the key copy and the nonce `memmove` (0x1003c7c → 0x1003ca4)

`ldp q0, q1, [x0]` loads the key from the context, `str wzr, [sp, #0x290]` zeroes the counter,
`stp q0, q1, [sp, #0x270]` stores the key in the data block, and `memmove(sp + 0x294, nonce, 12)`
copies the nonce.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

section
variable {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64}

/-- The write set of our own frame stores: written bytes and away from the saved registers. -/
noncomputable abbrev GA (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (b : Bool) (a : BitVec 64) : Prop :=
  GW p (glueSealShape p) (s b) a ∧ ¬ InRange b2 144 a

/-- Frame facts kept to the end: the saved `out_tag_len` cell and tag pointer. -/
structure Loc (p : ApiArgs) (b2 : BitVec 64) (m : Memory) : Prop where
  o96 : m.read64 (sp3 b2 + BitVec.ofNat 64 96) = p.cell
  o104 : m.read64 (sp3 b2 + BitVec.ofNat 64 104) = p.tag.1

end

/-- After the nonce copy (0x1003ca4). -/
structure AtA (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (T : Bool → State) : Prop where
  gen : Gen p s b2 T
  pc : ∀ b, (T b).pc = 0x1003ca4#64
  loc : ∀ b, Loc p b2 (T b).mem
  z656 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 656) 4
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (T b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (T b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length

/-- The public argument registers of a leaf call (and `x30`). -/
noncomputable def pr3 (i : BitVec 5) : Prop := i.toNat ≤ 2 ∨ i = 30#5

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm1Kern
/-!
# q791 `seal_asm1_chacha`: the kernel call (0x10040e4 → 0x10041d4)

`add x5, sp, #0x270; bl chacha20_poly1305_seal` with the iovec's buffers (or zeros) in `x0`–`x2`
and the AD chunk (or zeros) in `x3`, `x4`; then `b 0x10041d4`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

/-- After the kernel (0x10041d4). -/
structure AtB (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (T : Bool → State) : Prop where
  gen : Gen p s b2 T
  pc : ∀ b, (T b).pc = 0x10041d4#64
  loc : ∀ b, Loc p b2 (T b).mem

/-- The kernel's public argument registers (and `x30`). -/
noncomputable def pk (i : BitVec 5) : Prop := i.toNat ≤ 5 ∨ i = 30#5

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm1Mid
/-!
# q791 `seal_asm1_chacha`: from the nonce copy to the kernel call (0x1003ca4 → 0x10040e4)

`cmp x23, #2; b.cc 0x1003dd4` (at most one iovec), the extra-ciphertext words zeroed
(`str xzr, [sp, #0x2a8]`, `[sp, #0x2a0]`), then the kernel's arguments: the iovec's `out`, `in`,
`len` (`ldp x0, x1, [x22]; ldr x2, [x22, #16]`) or zeros, the AD chunk (`ldp x3, x4, [x19]`) or
zeros.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

/-- A caller buffer: below `2^48`, off the stack below the method's entry `sp`. -/
noncomputable def CBuf (p : ApiArgs) (b2 : BitVec 64) (x : Buf) : Prop :=
  x.1.toNat + x.2 ≤ 2 ^ 48 ∧ ∀ a, InBuf x a → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a

/-- What the kernel call needs of the iovec `v`. -/
structure IovOk (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (v : Iovec) : Prop where
  ci : CBuf p b2 (v.2.1, v.2.2)
  co : CBuf p b2 (v.1, v.2.2)
  rd : ∀ b a, InBuf (v.2.1, v.2.2) a → IsReadable (s b).mem a
  rw : ∀ b a, InBuf (v.1, v.2.2) a → IsRw (s b).mem a
  gw : ∀ b a, InBuf (v.1, v.2.2) a → GW p (glueSealShape p) (s b) a
  sd : SameOrDisjoint (v.1, v.2.2) (v.2.1, v.2.2)
  n : v.2.2 < 2 ^ 38 - 64

/-- What the kernel call needs of the AD chunk `a`. -/
structure AdOk (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (a : Buf) : Prop where
  c : CBuf p b2 a
  rd : ∀ b x, InBuf a x → IsReadable (s b).mem x
  n : a.2 < 2 ^ 63

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm1Tail
/-!
# q791 `seal_asm1_chacha`: the tag copy, `*out_tag_len`, and the epilogue (0x10041d4 → return)

`ldp x8, x0, [sp, #0x60]` (the cell and the tag pointer), `cmp x25, #0x11; b.cs` (not taken: the
tag length is at most 16), `cbz x25` (no copy for an empty tag), `memmove(out_tag, sp + 0x270,
tag_len)`, `mov w0, #1; str x25, [x8]`, `b 0x1003c28`, and the static's and the wrapper's
epilogues (`epilogue1`: q789's `epilogue` from 0x1003c28, keeping `x0`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

/-- The stop state's description, from the put's return state `T`. -/
structure Fin1 (s T S' : Bool → State) : Prop where
  mem : ∀ b, (S' b).mem = (T b).mem
  st : ∀ b, (S' b).status = (T b).status
  vregs : ∀ b, (S' b).vregs = (T b).vregs
  tp : ∀ b, (S' b).tpidrEl0 = (T b).tpidrEl0
  fpsr : ∀ b, (S' b).fpsr = (T b).fpsr
  dit : ∀ b, (S' b).dit = (T b).dit
  excl : ∀ b, (S' b).exclFails = (T b).exclFails
  os : ∀ b, (S' b).os = (T b).os
  sp : ∀ b, (S' b).sp = (s b).sp
  pc : ∀ b, (S' b).pc = (s b).regs.read 30#5
  x31 : ∀ b, (S' b).regs.read 31#5 = (T b).regs.read 31#5
  lo : ∀ b (i : BitVec 5), i.toNat ≤ 18 → (S' b).regs.read i = (T b).regs.read i
  hi : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 → (S' b).regs.read i = (s b).regs.read i

/-- At the static's epilogue (0x1003c28), returning 1. -/
structure EndSt (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (E : Bool → State) : Prop where
  gen : Gen p s b2 E
  pc : ∀ b, (E b).pc = 0x1003c28#64
  x0 : ∀ b, (E b).regs.read 0#5 = 1#64
  cell : ∀ b, ∃ M, Wrote (GW p (glueSealShape p) (s b)) (s b).mem M ∧
    (E b).mem = M.write64 p.cell (BitVec.ofNat 64 p.tagLen)

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.OpenAsm1Base
/-!
# q791 `open_asm1_chacha`: the invariant of the assembly-kernel path, leaf calls

`OHyp p s b2`: facts about the open method's entry states. `OGen p s b2 X`: what every state of the
path keeps (frame slots of `Q791.OpenErr.Slots`, `x24 = tag_len`, `x29`, `sp`, memory written only
in the method's write set). `oreach_leaf` runs a leaf call in lockstep from an `OGen` state. Copies
of the `Q791.SealAsm1` versions for the open method's frame.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-- Facts about the method's entry states. -/
structure OHyp (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) : Prop where
  sp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144
  ra : ∀ b, OpenErr.RA ((s b).regs.read 30)
  al : b2.toNat % 16 = 0
  lo : p.stackLo.toNat + 24432 ≤ b2.toNat
  h48 : b2.toNat + 144 ≤ 2 ^ 48
  env : ∀ b, EnvOk (s b)
  stk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a ∧ ¬ InImage a
  gwI : ∀ b a, GW p (glueOpenShape p) (s b) a → ¬ InImage a
  low : LowEq p.sec (s false) (s true)

/-- What every state of the path keeps. -/
structure OGen (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (X : Bool → State) : Prop where
  good : Good X
  il : ∀ b, ImageLoaded (X b)
  sp : ∀ b, (X b).sp = sp3 b2
  mem : ∀ b, Wrote (GW p (glueOpenShape p) (s b)) (s b).mem (X b).mem
  os : ∀ b, (X b).os = (s b).os
  tp : ∀ b, (X b).tpidrEl0 = (s b).tpidrEl0
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((X b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  fpsr : (X false).fpsr = (X true).fpsr
  excl : (X false).exclFails = (X true).exclFails
  x31 : ¬ p.sec.regs 31 → (X false).regs.read 31 = (X true).regs.read 31
  slot : ∀ b, OpenErr.Slots (s b) b2 p.tagLen (X b).mem
  x29 : ∀ b, (X b).regs.read 29#5 = b2 + BitVec.ofNat 64 0
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

section
variable {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64}

variable {k : State → State} {Q : (Bool → State) → Prop}


/-- The write set of our own frame stores: written bytes and away from the saved registers. -/
noncomputable abbrev OGA (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (b : Bool) (a : BitVec 64) : Prop :=
  GW p (glueOpenShape p) (s b) a ∧ ¬ InRange b2 144 a

end

end Q791.OpenAsm1
end

section
-- module Solutions.Q853S.Q791.OpenAsm1Pre
/-!
# q791 `open_asm1_chacha`: the two prologues, remembering what the success path needs

A copy of `Q791.OpenErr.prologue` whose continuation also receives `x0` (the key's address
`q + 8`), `x3` (the nonce), `x5` (the tag) and the two stack-passed words the wrapper copied to
`b2 + 96`, `b2 + 104` (the AD array and its length) (`Mid0x`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA )

/-- `Mid0` with `x0`, `x3`, `x5` and the copied stack arguments. -/
structure Mid0x (s : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (q : BitVec 64)
    (V : Bool → State) : Prop where
  m0 : OpenErr.Mid0 s lo b2 tl V
  x0 : ∀ b, (V b).regs.read 0#5 = q + 8#64
  x3 : ∀ b, (V b).regs.read 3#5 = (s b).regs.read 3#5
  x5 : ∀ b, (V b).regs.read 5#5 = (s b).regs.read 5#5
  o96 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 96) = (s b).mem.read64 (b2 + BitVec.ofNat 64 144)
  o104 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 104) = (s b).mem.read64 (b2 + BitVec.ofNat 64 152)

end Q791.OpenAsm1
end

section
-- module Solutions.Q853S.Q791.OpenAsm1Chk
/-!
# q791 `open_asm1_chacha`: from the checks to the key load

From `cmp x4, #12` (0x10042c0), both checks pass (`nonce_len = 12`, `in_tag_len = tag_len`),
`ldp x19, x20, [x29, #96]` loads the AD array and its length. With no iovec, `cbz x2` goes to
0x1004360 (`cmp x20, #1`, `str x5, [sp, #120]`, `b.hi` not taken) and reaches the key load at
0x100436c; with one, the length sum loop runs, the sum is below `2^38 - 64` (`b.cc` to 0x10043a4),
`str x5, [sp, #120]`, and neither `b.ne` (not exactly one iovec) nor `b.hi` (more than one AD
chunk) is taken: the key load at 0x10043b8 (`AtKO`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA )

/-- At the key load, described from the state `V` at `cmp x4, #12`. -/
structure AtKO (p : ApiArgs) (b2 : BitVec 64) (pcK : BitVec 64) (V W : Bool → State) : Prop where
  pc : ∀ b, (W b).pc = pcK
  regs : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 19#5 → i ≠ 20#5 →
    i ≠ 24#5 → (W b).regs.read i = (V b).regs.read i
  x19 : ∀ b, (W b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x24 : ∀ b, (W b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen
  mem : ∀ b, (W b).mem = (V b).mem.write64 (sp3 b2 + BitVec.ofNat 64 120) p.tag.1
  vregs : ∀ b, (W b).vregs = (V b).vregs
  sp : ∀ b, (W b).sp = (V b).sp
  st : ∀ b, (W b).status = (V b).status
  dit : ∀ b, (W b).dit = (V b).dit
  tp : ∀ b, (W b).tpidrEl0 = (V b).tpidrEl0
  fpsr : ∀ b, (W b).fpsr = (V b).fpsr
  excl : ∀ b, (W b).exclFails = (V b).exclFails
  os : ∀ b, (W b).os = (V b).os

/-- The key-load address of the path: 0x100436c with no iovec, 0x10043b8 with one. -/
noncomputable def pcKey (n : Nat) : BitVec 64 := if n = 0 then 0x100436c#64 else 0x10043b8#64

end Q791.OpenAsm1
end

section
-- module Solutions.Q853S.Q791.OpenAsm1KeyA
/-!
# q791 `open_asm1_chacha`: the key copy and the nonce `memmove`, no iovec (0x100436c → 0x100438c)

`ldp q0, q1, [x0]` loads the key from the context, `str wzr, [sp, #0x2a0]` zeroes the counter,
`stp q0, q1, [sp, #0x280]` stores the key in the data block, and `memmove(sp + 0x2a4, nonce, 12)`
copies the nonce. The data block then holds the context's key, a zero counter and the nonce
(`AtM`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA )

/-- After the nonce copy, at `pcR`: the data block holds the key, a zero counter and the nonce. -/
structure AtM (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (pcR : BitVec 64)
    (T : Bool → State) : Prop where
  gen : OGen p s b2 T
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (T b).mem
  pc : ∀ b, (T b).pc = pcR
  o120 : ∀ b, (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  key : ∀ b, readBytes (T b).mem (sp3 b2 + BitVec.ofNat 64 640) 32 =
    readBytes (s b).mem (p.q + 8#64) 32
  z672 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 672) 4
  non : ∀ b, readBytes (T b).mem (sp3 b2 + BitVec.ofNat 64 676) 12 =
    readBytes (s b).mem p.nonce.1 12
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length

end Q791.OpenAsm1
end

section
-- module Solutions.Q853S.Q791.OpenAsm1Kern
/-!
# q791 `open_asm1_chacha`: the kernel call (0x10043f0 → 0x100480c)

`add x5, sp, #0x280; bl chacha20_poly1305_open; b 0x100480c`, with the iovec's buffers (or zeros)
in `x0`–`x2` and the AD chunk (or zeros) in `x3`, `x4`. After it, the first 16 bytes of the data
block hold RFC 8439's tag over the AD and the ciphertext under the context's key and the nonce,
all as on entry to the method; the given tag is unchanged.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA )

/-- After the kernel (0x100480c). -/
structure AtK (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (inp : BitVec 64) (n : Nat)
    (ad : BitVec 64) (adLen : Nat) (T : Bool → State) : Prop where
  gen : OGen p s b2 T
  pc : ∀ b, (T b).pc = 0x100480c#64
  o120 : ∀ b, (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  tagv : ∀ b, readBytes (T b).mem (sp3 b2 + BitVec.ofNat 64 640) 16 =
    ChachaPolyBoringssl.aeadTag (readBytes (s b).mem (p.q + 8#64) 32) (readBytes (s b).mem p.nonce.1 12)
      (readBytes (s b).mem ad adLen) (readBytes (s b).mem inp n)
  tagk : ∀ b, readBytes (T b).mem p.tag.1 p.tagLen = readBytes (s b).mem p.tag.1 p.tagLen

end Q791.OpenAsm1
end

section
-- module Solutions.Q853S.Q791.OpenAsm1Args
/-!
# q791 `open_asm1_chacha`: the kernel's arguments (0x100438c / 0x10043dc → 0x10043f0)

No iovec: `mov x1, xzr; mov x0, xzr; mov x2, xzr; cbz x20`; one iovec:
`ldp x0, x1, [x21]; ldr x2, [x21, #16]; cbnz x20`. Then the AD chunk: `ldp x3, x4, [x19]; b`
(0x100439c) or `mov x3, xzr; mov x4, xzr` (0x10043e8).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA )

/-- What the kernel call needs of its buffers. -/
structure KIn (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (out inp : BitVec 64) (n : Nat)
    (ad : BitVec 64) (adLen : Nat) : Prop where
  hb : ∀ x ∈ [(inp, n), (ad, adLen), (out, n)], x.1.toNat + x.2 ≤ 2 ^ 48
  hns : ∀ x ∈ [(inp, n), (ad, adLen), (out, n)], ∀ a, InBuf x a →
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a
  hrd : ∀ b, ∀ x ∈ [(inp, n), (ad, adLen)], ∀ a, InBuf x a → IsReadable (s b).mem a
  hrw : ∀ b a, InBuf (out, n) a → IsRw (s b).mem a
  hgw : ∀ b a, InBuf (out, n) a → GW p (glueOpenShape p) (s b) a
  hsd : SameOrDisjoint (out, n) (inp, n)
  hn : n < 2 ^ 38 - 64
  hl : adLen < 2 ^ 63
  htb : p.tag.1.toNat + p.tagLen ≤ 2 ^ 48
  htg : ∀ a, InBuf (p.tag.1, p.tagLen) a →
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a ∧ ¬ InBuf (out, n) a

/-- The AD chunk passed to the kernel. -/
noncomputable def adO (p : ApiArgs) : Buf := match p.adv with
  | [a] => a
  | _ => (0#64, 0)

/-- The iovec passed to the kernel. -/
noncomputable def iovO (p : ApiArgs) : Iovec := match p.iov with
  | [v] => v
  | _ => (0#64, 0#64, 0)

/-- The data-block facts the kernel call needs, kept by register-only steps. -/
structure DB (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (Z : Bool → State) : Prop where
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (Z b).mem
  o120 : ∀ b, (Z b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  key : ∀ b, readBytes (Z b).mem (sp3 b2 + BitVec.ofNat 64 640) 32 =
    readBytes (s b).mem (p.q + 8#64) 32
  z672 : ∀ b, Zero (Z b).mem (sp3 b2 + BitVec.ofNat 64 672) 4
  non : ∀ b, readBytes (Z b).mem (sp3 b2 + BitVec.ofNat 64 676) 12 =
    readBytes (s b).mem p.nonce.1 12

end Q791.OpenAsm1
end

section
-- module Solutions.Q853S.Q791.OpenAsm1Epi
/-!
# q791 `open_asm1_chacha`: the success return, from 0x1004840 to the wrapper's return

A copy of `Q791.OpenErr.epilogue` without its first instruction (`mov w0, wzr`): `w0` keeps the
value set before the jump to 0x1004840.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr
open Q791.OpenErr (RA )

/-- The stop state's description, from the put's return state `T`. -/
structure Fin1 (s T S' : Bool → State) : Prop where
  mem : ∀ b, (S' b).mem = (T b).mem
  st : ∀ b, (S' b).status = (T b).status
  vregs : ∀ b, (S' b).vregs = (T b).vregs
  tp : ∀ b, (S' b).tpidrEl0 = (T b).tpidrEl0
  fpsr : ∀ b, (S' b).fpsr = (T b).fpsr
  dit : ∀ b, (S' b).dit = (T b).dit
  excl : ∀ b, (S' b).exclFails = (T b).exclFails
  os : ∀ b, (S' b).os = (T b).os
  sp : ∀ b, (S' b).sp = (s b).sp
  pc : ∀ b, (S' b).pc = (s b).regs.read 30#5
  x31 : ∀ b, (S' b).regs.read 31#5 = (T b).regs.read 31#5
  x0 : ∀ b, (S' b).regs.read 0#5 = (T b).regs.read 0#5
  lo : ∀ b (i : BitVec 5), 1 ≤ i.toNat → i.toNat ≤ 18 → (S' b).regs.read i = (T b).regs.read i
  hi : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 → (S' b).regs.read i = (s b).regs.read i

end Q791.OpenAsm1
end

section
-- module Solutions.Q853S.Q791.OpenErrPost
/-!
# q791 open error paths: from `ERR_put_error`'s return (0x100483c) to the wrapper's return

A copy of `Q789.SealErr.epilogue` at the open method's addresses.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr

/-- The stop state's description, from the put's return state `T`. -/
structure Fin (s T S' : Bool → State) : Prop where
  mem : ∀ b, (S' b).mem = (T b).mem
  st : ∀ b, (S' b).status = (T b).status
  vregs : ∀ b, (S' b).vregs = (T b).vregs
  tp : ∀ b, (S' b).tpidrEl0 = (T b).tpidrEl0
  fpsr : ∀ b, (S' b).fpsr = (T b).fpsr
  dit : ∀ b, (S' b).dit = (T b).dit
  excl : ∀ b, (S' b).exclFails = (T b).exclFails
  os : ∀ b, (S' b).os = (T b).os
  sp : ∀ b, (S' b).sp = (s b).sp
  pc : ∀ b, (S' b).pc = (s b).regs.read 30#5
  x31 : ∀ b, (S' b).regs.read 31#5 = (T b).regs.read 31#5
  x0 : ∀ b, (S' b).regs.read 0#5 = 0#64
  lo : ∀ b (i : BitVec 5), 1 ≤ i.toNat → i.toNat ≤ 18 → (S' b).regs.read i = (T b).regs.read i
  hi : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 → (S' b).regs.read i = (s b).regs.read i

end Q791.OpenErr
end

section
-- module Solutions.Q853S.Q791.OpenAsm1Bad
/-!
# q791 `open_asm1_chacha`: the tags differ, `ERR_put_error` and return 0 (0x1004820 → return)

`nop; adr x3; mov w0, #30; mov w1, wzr; mov w2, #101; mov w4, #328; bl ERR_put_error`, then the
error epilogue (`OpenErr.epilogue`, `w0 = 0`). The put is called with the secrets `secB`: the
caller's, `x5`–`x29`, the low halves of `v0`–`v7`, `v16`–`v31`, the high halves, the flags, and
the bytes the method may have written (stack below its entry `sp`, the outputs).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA )

/-- The secrets at the call to `ERR_put_error`. -/
noncomputable def secB (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i ∨ (5 ≤ i.toNat ∧ i.toNat ≤ 29)
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ stackBelow p.stackLo top a ∨ ∃ x ∈ (glueOpenShape p).outs, InBuf x a

end Q791.OpenAsm1
end

section
-- module Solutions.Q853S.Q791.OpenAsm1Tail
/-!
# q791 `open_asm1_chacha`: the two key-load paths to the end

`MCtx` bundles what the segments use of the method's precondition. `tailAll`: from the kernel's
return, the tag comparison and either return. `caseA` (no iovec) and `caseB` (one iovec): from the
key load to the end.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA )

/-- What the segments use of the method's precondition. -/
structure MCtx (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (b2 : BitVec 64) : Prop where
  H : OHyp p s b2
  hA : ∀ b, ApiPre HInv EInv env p (glueOpenShape p) (s b)
  hGP : ∀ b, GluePre p (s b)
  hrun : ∀ b, (s b).status = .Running
  hdit : ∀ b, (s b).dit = true
  h30 : ¬ p.sec.regs 30
  hreg7 : ∀ i : BitVec 5, i.toNat < 7 → ¬ p.sec.regs i
  hstkO : ∀ (b : Bool) a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a → env.others a
  hok : ∀ b, glueOpenOk p (s b).mem = p.ok
  hae : p.ae = .chacha
  hnonce : p.nonce.2 = 12
  htag : p.tag.2 = p.tagLen
  hsmall : (p.iov.map fun v => v.2.2).sum < callLimit
  hiov : p.iov.length ≤ 1
  hadv : p.adv.length ≤ 1
  htl16 : p.tagLen ≤ 16

end Q791.OpenAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm2Gen
/-!
# q791 `seal_asm2_chacha`: instructions, and the invariant without `x25`

Between 0x1003cbc and 0x1004094 the static keeps `tag_len` in `x28` and uses `x25` for
`len0 % 64`, so `SealAsm1.Gen` (which fixes `x25`) does not hold there. `GenB` is `Gen` without
its `x25` clause; `reach_leafB` runs a leaf call from a `GenB` state.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-! ## Instructions -/

/-- The flags of `ands`. -/
noncomputable def andsPS (v imm : BitVec 64) : PState := { n := v.msb && imm.msb, z := v &&& imm == 0#64 }

/-- `add wd, wn, #imm`. -/
noncomputable def addw (x : BitVec 64) (imm : BitVec 12) : BitVec 64 :=
  BitVec.setWidth 64 (AddWithCarry32 (BitVec.setWidth 32 x) (BitVec.setWidth 32 imm) false).fst

/-- `eor wd, wn, wm`. -/
noncomputable def eorw (x y : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (BitVec.setWidth 32 x) ^^^ BitVec.setWidth 64 (BitVec.setWidth 32 y)

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## The invariant without `x25` -/

section
variable {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64}

/-- `Gen` without the `x25` clause. -/
structure GenB (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (X : Bool → State) : Prop where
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
  slot : ∀ b, Slots (s b) b2 p.tagLen (X b).mem
  x29 : ∀ b, (X b).regs.read 29#5 = b2 + BitVec.ofNat 64 0

end

end Q791.SealAsm2
end

section
-- module Solutions.Q853S.Q791.OpenCBase
/-!
# q791 `open_c_chacha`: the C fallback of the ChaCha20 open method, the invariant

## The control-flow graph (0x10043fc-0x1004874)

```
10043fc  key:   v0 = 0; x8 = key; x22 = n_iov; x23 = iovAt; [sp+104] = key, [sp+112] = nonce;
                [sp+0x300..0x320) = 0; CRYPTO_chacha_20(sp+0x300, sp+0x300, 32, key, nonce, 0)
1004430         CRYPTO_poly1305_init(sp+0x80, sp+0x300)
100443c  AD:    cbz x20 -> 1004490 (x21 = 0); else for each AD chunk: update(in, len), x21 += len;
1004468         if x21 % 16: update(padding, 16 - x21 % 16)
1004488         cbnz x22 -> 1004498 else 10044c4;  1004490: x21 = 0; cbz x22 -> 10044c4
1004498  scan:  from the last iovec backwards, the last one with a nonzero length (x8 = -index);
                all lengths zero -> 10044c4
10044c4  empty: update(0, 0); CRYPTO_chacha_20(0, 0, 0, key, nonce, 1); x22 = 0; b 10047f8
10044f4  first: x22, x25 = out0, in0; [sp+96] = len0; x8 == 0 (only iovec 0 nonempty) -> 10047c0
1004504         [sp+56] = x24; x24 = 0; x9 = L; x26 = iovAt + 24; w23 = 1; b 1004530
100451c  after a 64-byte bounce: x23, x24 = [sp+64], [sp+72]; x22 = [sp+80]; x9 = x20; x26 = x19;
                cbz x20 -> 1004868
1004530  head:  x27 = [sp+96] (left in the current iovec); full blocks: update(x25, len & ~63),
                CRYPTO_chacha_20(x19, x25, len & ~63, key, nonce, w23); x28 = out + done
100458c         x27 = left % 64; cbz x27 -> 100465c (next iovec: -> 1004524)
1004598  gather: bytes of the current and following iovecs into the bounce buffer sp+0x300, the fill
                byte at [sp+832]; no more iovecs -> 1004720; the bounce filled (64) -> 100467c
100467c  bounce: update(sp+0x300, 64); CRYPTO_chacha_20(sp+0x2c0, sp+0x300, 64, ..., w23);
10046d8  scatter: memmove the 64 bytes back to the iovecs' outputs -> 100451c
1004720  last bounce (fill <= 64): update, chacha, scatter (1004770) -> 10047b8: x24 = [sp+56]
10047c0  single: x19 = 0; w23 = 1;  1004868: x19 = x24, x24 = [sp+56]
10047c8  final: update(x25, [sp+96]); CRYPTO_chacha_20(x22, x25, [sp+96], key, nonce, w23);
                x22 = total
10047f8  calc_tag_post(sp+0x80, sp+0x280, x22, x21)
100480c  CRYPTO_memcmp(sp+0x280, tag, tag_len): return 1, or ERR_put_error and return 0
1004874  abort (unreachable: the fill never exceeds 64, the scatter never runs out of iovecs)
```

`CG p s b2 X`: `OGen` without `x24` (the multi-iovec loop uses it, then restores it from
`[sp+56]`), and the frame lemmas of `OHyp` for the whole 864-byte frame below the saved registers.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1
open Q791.OpenErr (RA )

/-- `OGen` without `x24`. -/
structure CG (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (X : Bool → State) : Prop where
  good : Good X
  il : ∀ b, ImageLoaded (X b)
  sp : ∀ b, (X b).sp = sp3 b2
  mem : ∀ b, Wrote (GW p (glueOpenShape p) (s b)) (s b).mem (X b).mem
  os : ∀ b, (X b).os = (s b).os
  tp : ∀ b, (X b).tpidrEl0 = (s b).tpidrEl0
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((X b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  fpsr : (X false).fpsr = (X true).fpsr
  excl : (X false).exclFails = (X true).exclFails
  x31 : ¬ p.sec.regs 31 → (X false).regs.read 31 = (X true).regs.read 31
  slot : ∀ b, OpenErr.Slots (s b) b2 p.tagLen (X b).mem
  x29 : ∀ b, (X b).regs.read 29#5 = b2 + BitVec.ofNat 64 0

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenCCall
/-!
# q791 `open_c_chacha`: a `bl` to a leaf function, in lockstep

`leafC`: from a `CG` state at a `bl` (the arguments in place, the first `nregs` argument registers
equal in both runs), both runs return to the next instruction; memory changes only in the call's
outputs and the stack below `sp3`, permissions are kept, `x19`-`x29` are kept. The leaf contracts
are taken with every memory byte, every other register, the flags and the SIMD registers secret
(`callSec`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1
open Q791.OpenErr (RA )

/-- The public registers of a call with `n` public argument registers. -/
noncomputable def prN (n : Nat) (i : BitVec 5) : Prop := i.toNat < n ∨ i = 30#5

/-- The state entering a leaf at `entry` from a `bl` returning to `ret`. -/
noncomputable def blS (t : State) (ret entry : BitVec 64) : State :=
  { t with regs := t.regs.write 30#5 ret, pc := entry }

/-- What the caller sees after a leaf call. -/
structure After (sh : PlainShape) (lo sp3v : BitVec 64) (Y T : State) : Prop where
  regs : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → T.regs.read i = Y.regs.read i
  mem : ∀ a, ¬ PlainOut sh a → ¬ stackBelow lo sp3v a → T.mem.read8 a = Y.mem.read8 a
  perm : ∀ a, T.mem.perm a = Y.mem.perm a ∧ T.mem.vmMeta a = Y.mem.vmMeta a

end Q791.OpenC

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1

section
variable {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64}
variable {k : State → State} {Q : (Bool → State) → Prop}

/-- The common hypotheses of a `bl` at `pcv` (file offset `o`) to `entry`. -/
structure BL (pcv : BitVec 64) (o : Nat) (entry : BitVec 64) : Prop where
  dec : ∃ off, decode (word o) = some (.bl off) ∧ pcv + off = entry
  ha : pcv = BitVec.ofNat 64 (0x1001000 + o)
  ho : o + 4 ≤ 0xe000
  h4 : o % 4 = 0
  hm : ¬ InMain pcv
  ret : pcv + 4#64 ∈ returnSites entry
  ne0 : pcv ≠ 0x1005a50#64
  ne0' : pcv ≠ 0x1005cb0#64
  ne1 : entry ≠ pcv + 4#64

end

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.CalcTagBase
/-!
# q791 `calc_tag_post` (0x1004210-0x1004298): definitions and the leaf calls inside it

`calc_tag_post(state, tag, ct_len, ad_len)` is a local function of the static that both C
fallbacks (seal and open) call:

```
0x1004210  sub  sp, sp, #0x40                ; frame fr = sp - 64
0x1004214  stp  x22, x21, [sp, #32]
0x1004218  mov  x22, x3                      ; ad_len
0x100421c  mov  x21, x2                      ; ct_len
0x1004220  stp  x20, x19, [sp, #48]
0x1004224  mov  x19, x1                      ; tag
0x1004228  ands x8, x2, #0xf
0x100422c  mov  x20, x0                      ; state
0x1004230  stp  x29, x30, [sp, #16]
0x1004234  add  x29, sp, #0x10
0x1004238  b.eq 0x1004254
0x100423c  mov  w9, #0x10                    ; ct_len % 16 ≠ 0: the padding
0x1004240  nop
0x1004244  adr  x1, 0x10003c0                ; 16 zero bytes in .rodata
0x1004248  sub  x2, x9, x8
0x100424c  mov  x0, x20
0x1004250  bl   CRYPTO_poly1305_update
0x1004254  add  x1, sp, #0x8
0x1004258  mov  x0, x20
0x100425c  mov  w2, #0x8
0x1004260  str  x22, [sp, #8]
0x1004264  bl   CRYPTO_poly1305_update       ; le64(ad_len)
0x1004268  add  x1, sp, #0x8
0x100426c  mov  x0, x20
0x1004270  mov  w2, #0x8
0x1004274  str  x21, [sp, #8]
0x1004278  bl   CRYPTO_poly1305_update       ; le64(ct_len)
0x100427c  mov  x0, x20
0x1004280  mov  x1, x19
0x1004284  bl   CRYPTO_poly1305_finish
0x1004288  ldp  x20, x19, [sp, #48]
0x100428c  ldp  x22, x21, [sp, #32]
0x1004290  ldp  x29, x30, [sp, #16]
0x1004294  add  sp, sp, #0x40
0x1004298  ret
```

This module: the message `tailMsg` the function appends, the entry and exit conditions
(`Entry`, `Exit`), the in-function invariant `MidB`, and `call_mid` (a `bl` to a leaf from a
`MidB` state, in lockstep).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.CalcTag

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2

/-- The little-endian bytes of a 64-bit word. -/
noncomputable def le64 (v : BitVec 64) : Bytes := (List.range 8).map fun i => v.extractLsb' (8 * i) 8

/-- The number of zero bytes padding `ct_len` to a multiple of 16. -/
noncomputable def padLen (clen : BitVec 64) : Nat := (16 - clen.toNat % 16) % 16

/-- What `calc_tag_post` appends to the Poly1305 message (RFC 8439): the ciphertext's zero
padding, then `le64(ad_len)`, `le64(ct_len)`. -/
noncomputable def tailMsg (clen adlen : BitVec 64) : Bytes :=
  List.replicate (padLen clen) 0#8 ++ le64 adlen ++ le64 clen

/-- The secrets of a leaf call from `calc_tag_post`: everything except the argument registers
`pr` and `x30`; `x31` secret exactly when `c31`. -/
noncomputable def lsec (c31 : Prop) (pr : BitVec 5 → Prop) : Secrets where
  regs i := (i = 31#5 ∧ c31) ∨ (i ≠ 31#5 ∧ ¬ pr i)
  vlo _ := True
  vhi _ := True
  flags := True
  mem _ := True

/-- What the two runs agree on besides the explicitly tracked values. -/
structure Agree (c31 : Prop) (X : Bool → State) : Prop where
  perm : ∀ a, (X false).mem.perm a = (X true).mem.perm a
  vm : ∀ a, (X false).mem.vmMeta a = (X true).mem.vmMeta a
  os : OsLowEq (X false).os (X true).os
  tp : (X false).tpidrEl0 = (X true).tpidrEl0
  fpsr : (X false).fpsr = (X true).fpsr
  excl : (X false).exclFails = (X true).exclFails
  x31 : ¬ c31 → (X false).regs.read 31 = (X true).regs.read 31

/-- The two runs at the entry of `calc_tag_post(st, tag, clen, adlen)` (called from a caller run
entered at `s₀`, returning to `ret`), with the Poly1305 state at `st` holding a message of `mlen`
bytes. -/
structure Entry (s₀ : Bool → State) (PRep : PolyRep) (c31 : Prop)
    (stackLo spv st tag ret clen adlen : BitVec 64) (mlen : Nat) (U : Bool → State) : Prop where
  good : Good U
  il : ∀ b, ImageLoaded (U b)
  env : ∀ b, EnvOk (U b)
  pc : ∀ b, (U b).pc = 0x1004210#64
  x0 : ∀ b, (U b).regs.read 0#5 = st
  x1 : ∀ b, (U b).regs.read 1#5 = tag
  x2 : ∀ b, (U b).regs.read 2#5 = clen
  x3 : ∀ b, (U b).regs.read 3#5 = adlen
  x30 : ∀ b, (U b).regs.read 30#5 = ret
  sp : ∀ b, (U b).sp = spv
  al : spv.toNat % 16 = 0
  below : ∀ b, spv.toNat < (s₀ b).sp.toNat
  ra : ∀ b (a : BitVec 64), 0x1004210 ≤ a.toNat → a.toNat < 0x100429c → a ≠ (s₀ b).regs.read 30
  lo : stackLo.toNat + 1088 ≤ spv.toNat
  h48 : spv.toNat ≤ 2 ^ 48
  stk : ∀ b a, stackBelow stackLo spv a → IsRw (U b).mem a ∧ ¬ InImage a
  stB : st.toNat + 512 ≤ 2 ^ 64
  tagB : tag.toNat + 16 ≤ 2 ^ 64
  stRw : ∀ b a, InBuf (stBuf st) a → IsRw (U b).mem a
  tagRw : ∀ b a, InBuf (tag, 16) a → IsRw (U b).mem a
  stNs : ∀ a, InBuf (stBuf st) a → ¬ stackBelow stackLo spv a
  tagNs : ∀ a, InBuf (tag, 16) a → ¬ stackBelow stackLo spv a
  stNi : ∀ a, InBuf (stBuf st) a → ¬ InImage a
  tagNf : ∀ a, InBuf (tag, 16) a → ¬ FrozenStatic a
  dis : BufDisjoint (stBuf st) (tag, 16)
  poly : ∀ b, PolyHolds PRep st mlen (U b)
  agree : Agree c31 U

/-- The two runs at the return of `calc_tag_post`, against its entry states `U`. -/
structure Exit (PRep : PolyRep) (c31 : Prop) (stackLo spv st tag ret clen adlen : BitVec 64)
    (U T : Bool → State) : Prop where
  good : Good T
  il : ∀ b, ImageLoaded (T b)
  env : ∀ b, EnvOk (T b)
  pc : ∀ b, (T b).pc = ret
  sp : ∀ b, (T b).sp = spv
  regs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 → (T b).regs.read i = (U b).regs.read i
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((T b).vregs.read i).extractLsb' 0 64 = ((U b).vregs.read i).extractLsb' 0 64
  mem : ∀ b a, ¬ InBuf (stBuf st) a → ¬ InBuf (tag, 16) a → ¬ stackBelow stackLo spv a →
    (T b).mem.read8 a = (U b).mem.read8 a
  perm : ∀ b a, (T b).mem.perm a = (U b).mem.perm a
  vm : ∀ b a, (T b).mem.vmMeta a = (U b).mem.vmMeta a
  os : ∀ b, (T b).os = (U b).os
  tp : ∀ b, (T b).tpidrEl0 = (U b).tpidrEl0
  dit : ∀ b, (T b).dit = (U b).dit
  agree : Agree c31 T
  tagv : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
    readBytes (T b).mem tag 16 = Poly1305Boringssl.poly1305Mac (m ++ tailMsg clen adlen) key

/-- Inside `calc_tag_post`, with its frame at `spv - 64`: what every state keeps, against the
entry states `U`. -/
structure MidB (stackLo spv st tag ret clen adlen : BitVec 64) (c31 : Prop) (U X : Bool → State)
    (pcv : BitVec 64) : Prop where
  good : Good X
  il : ∀ b, ImageLoaded (X b)
  env : ∀ b, EnvOk (X b)
  pc : ∀ b, (X b).pc = pcv
  sp : ∀ b, (X b).sp = spv - 64#64
  x19 : ∀ b, (X b).regs.read 19#5 = tag
  x20 : ∀ b, (X b).regs.read 20#5 = st
  x21 : ∀ b, (X b).regs.read 21#5 = clen
  x22 : ∀ b, (X b).regs.read 22#5 = adlen
  hi : ∀ b (i : BitVec 5), 23 ≤ i.toNat → i.toNat ≤ 28 → (X b).regs.read i = (U b).regs.read i
  s16 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 16) = (U b).regs.read 29#5
  s24 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 24) = ret
  s32 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 32) = (U b).regs.read 22#5
  s40 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 40) = (U b).regs.read 21#5
  s48 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 48) = (U b).regs.read 20#5
  s56 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 56) = (U b).regs.read 19#5
  mem : ∀ b a, ¬ InBuf (stBuf st) a → ¬ InBuf (tag, 16) a → ¬ stackBelow stackLo spv a →
    (X b).mem.read8 a = (U b).mem.read8 a
  perm : ∀ b a, (X b).mem.perm a = (U b).mem.perm a
  vm : ∀ b a, (X b).mem.vmMeta a = (U b).mem.vmMeta a
  os : ∀ b, (X b).os = (U b).os
  tp : ∀ b, (X b).tpidrEl0 = (U b).tpidrEl0
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((X b).vregs.read i).extractLsb' 0 64 = ((U b).vregs.read i).extractLsb' 0 64
  agree : Agree c31 X

end Q791.CalcTag
end

section
-- module Solutions.Q853S.Q791.CalcTagCall
/-!
# q791 `calc_tag_post`: the Poly1305 calls inside it, and register/store updates of `MidB`

`upd_mid`: a `bl CRYPTO_poly1305_update` from a `MidB` state, tracking the message the state at
`st` holds; `fin_mid`: a `bl CRYPTO_poly1305_finish`, giving the tag. Memory facts: the bytes of an
8-byte store (`le64`), and the padding constant at 0x10003c0 (16 zero bytes in `.rodata`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.CalcTag

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2

/-! ## Memory -/

/-! ## `MidB` updates -/

/-! ## The Poly1305 calls -/

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The public argument registers of `CRYPTO_poly1305_update`. -/
noncomputable def pr3 (i : BitVec 5) : Prop := i.toNat ≤ 2 ∨ i = 30#5
/-- The public argument registers of `CRYPTO_poly1305_finish`. -/
noncomputable def pr2 (i : BitVec 5) : Prop := i.toNat ≤ 1 ∨ i = 30#5

end Q791.CalcTag
end

section
-- module Solutions.Q853S.Q791.OpenCFacts
/-!
# q791 `open_c_chacha`: facts from the method's precondition about every iovec and AD chunk

`iv p j` is the `j`-th iovec, `pre p j` the total length of the iovecs before it. For each iovec:
its array words, its buffers' bounds, readability and writability; an output byte equals an
input byte only for the same iovec at the same offset (`oi_eq`, the in-place rule of `aead.h`).
Inputs without an in-place partner (the nonce, the AD chunks, the tag) are outside the method's
write set (`ins_ngw`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2

/-- The `j`-th iovec. -/
noncomputable def iv (p : ApiArgs) (j : Nat) : Iovec := p.iov.getD j (0#64, 0#64, 0)

/-- The `j`-th AD chunk. -/
noncomputable def av (p : ApiArgs) (j : Nat) : Buf := p.adv.getD j (0#64, 0)

/-- The lengths of the iovecs. -/
noncomputable def lens (p : ApiArgs) : List Nat := p.iov.map fun v => v.2.2

/-- The total length of the iovecs before the `j`-th. -/
noncomputable def pre (p : ApiArgs) (j : Nat) : Nat := ((lens p).take j).sum

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s0 : State}

theorem oins_len : (glueOpenShape p).ins.length = p.adv.length + p.iov.length + 2 := by
  simp [glueOpenShape]; omega

end

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenCKey
/-!
# q791 `open_c_chacha`: the Poly1305 key and `CRYPTO_poly1305_init` (0x10043fc → 0x100443c)

`CC`: what the segments use of the method's precondition, with the Poly1305 representation
`PRep` of `exists_polyOk`. `keyC`: from 0x10043fc (`AtKO`), the 32 zero bytes at `sp + 0x300`
become `chacha20_encrypt(key, 0, nonce, 0^32)`, which is `poly1305_key_gen(key, nonce)`
(`keygen_eq`), and `CRYPTO_poly1305_init` makes the state at `sp + 0x80` represent that key and
the empty message (`K1`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2
open Q791.OpenErr (RA )

/-! ## RFC 8439: the Poly1305 key -/

/-! ## The context -/

/-- What the segments use of the method's precondition. -/
structure CC (k : State → State) (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) : Prop where
  H : OHyp p s b2
  hH : HeapOk_v2 (kernelProgram k) HInv
  hA : ∀ b, ApiPre HInv EInv env p (glueOpenShape p) (s b)
  hGP : ∀ b, GluePre p (s b)
  hrun : ∀ b, (s b).status = .Running
  hdit : ∀ b, (s b).dit = true
  h30 : ¬ p.sec.regs 30
  hreg7 : ∀ i : BitVec 5, i.toNat < 7 → ¬ p.sec.regs i
  hstkO : ∀ (b : Bool) a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a → env.others a
  hok : ∀ b, glueOpenOk p (s b).mem = p.ok
  hae : p.ae = .chacha
  hnonce : p.nonce.2 = 12
  htag : p.tag.2 = p.tagLen
  hsmall : (p.iov.map fun v => v.2.2).sum < callLimit
  htl16 : p.tagLen ≤ 16
  hc : 1 < p.iov.length ∨ 1 < p.adv.length
  hP : PolyOk (kernelProgram k) PRep

/-- The key bytes of run `b`. -/
noncomputable def ckey (p : ApiArgs) (s : Bool → State) (b : Bool) : Bytes := readBytes (s b).mem (p.q + 8#64) 32
/-- The nonce bytes of run `b`. -/
noncomputable def cnon (p : ApiArgs) (s : Bool → State) (b : Bool) : Bytes := readBytes (s b).mem p.nonce.1 12
/-- The Poly1305 key of run `b`. -/
noncomputable def pkey (p : ApiArgs) (s : Bool → State) (b : Bool) : Bytes := poly1305KeyGen (ckey p s b) (cnon p s b)

/-- The Poly1305 state's address, `sp + 0x80`. -/
noncomputable abbrev qst (b2 : BitVec 64) : BitVec 64 := sp3 b2 + BitVec.ofNat 64 128

/-- After `CRYPTO_poly1305_init` (0x100443c). -/
structure K1 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  gen : CG p s b2 X
  pc : ∀ b, (X b).pc = 0x100443c#64
  x19 : ∀ b, (X b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen
  o104 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 104) = p.q + 8#64
  o112 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 112) = p.nonce.1
  o120 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (X b).mem
  rep : ∀ b, PRep (qst b2) (readBytes (X b).mem (qst b2) 512) (pkey p s b) []

/-! ## The stores before the key stream -/

/-- `stp x8, x4, [sp, #104]; stp q0, q0, [sp, #768]` (q0 = 0). -/
noncomputable def kmem (b2 : BitVec 64) (m : Memory) (x y : BitVec 64) : Memory :=
  (((m.write64 (sp3 b2 + BitVec.ofNat 64 104) x).write64
    (sp3 b2 + BitVec.ofNat 64 104 + 8#64) y).write128 (sp3 b2 + BitVec.ofNat 64 768) 0#128).write128
    (sp3 b2 + BitVec.ofNat 64 768 + 16#64) 0#128

/-- The bytes `kmem` writes. -/
noncomputable def KA (b2 : BitVec 64) (a : BitVec 64) : Prop :=
  InRange (sp3 b2 + BitVec.ofNat 64 104) 16 a ∨ InRange (sp3 b2 + BitVec.ofNat 64 768) 32 a

/-- After the key stream (0x1004430): the 32 bytes at `sp + 0x300` are the Poly1305 key. -/
structure K0 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (X : Bool → State) : Prop where
  gen : CG p s b2 X
  pc : ∀ b, (X b).pc = 0x1004430#64
  x19 : ∀ b, (X b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen
  o104 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 104) = p.q + 8#64
  o112 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 112) = p.nonce.1
  o120 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (X b).mem
  ks : ∀ b, readBytes (X b).mem (sp3 b2 + BitVec.ofNat 64 768) 32 = pkey p s b

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenCInv
/-!
# q791 `open_c_chacha`: the messages and the loop invariant

`adB`/`ctB`: the AD and the ciphertext of run `b` (entry memory), as `glueOpenOk` reads them.
`msgC p s b T`: the Poly1305 message after the AD, its padding and the first `T` ciphertext bytes.
`InOk p s T X`: every input byte at a global position `≥ T` still holds its entry value.
`LB`: what every state of the ciphertext loop keeps.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2

/-- The AD of run `b`. -/
noncomputable def adB (p : ApiArgs) (s : Bool → State) (b : Bool) : Bytes := (p.adv.map (bufBytes (s b).mem)).flatten

/-- The ciphertext of run `b`. -/
noncomputable def ctB (p : ApiArgs) (s : Bool → State) (b : Bool) : Bytes :=
  (p.iov.map fun v => bufBytes (s b).mem v.inBuf).flatten

/-- The AD's total length. -/
noncomputable def adLen (p : ApiArgs) : Nat := (p.adv.map fun v => v.2).sum

/-- The ciphertext's total length. -/
noncomputable def ctLen (p : ApiArgs) : Nat := (lens p).sum

/-- The Poly1305 message after the AD, its padding and `T` ciphertext bytes. -/
noncomputable def msgC (p : ApiArgs) (s : Bool → State) (b : Bool) (T : Nat) : Bytes :=
  adB p s b ++ pad16 (adB p s b) ++ (ctB p s b).take T

/-- Every input byte at a global position `≥ T` still holds its entry value. -/
noncomputable def InOk (p : ApiArgs) (s : Bool → State) (T : Nat) (X : Bool → State) : Prop :=
  ∀ b j i, j < p.iov.length → i < (iv p j).2.2 → T ≤ pre p j + i →
    (X b).mem.read8 ((iv p j).2.1 + BitVec.ofNat 64 i) = (s b).mem.read8 ((iv p j).2.1 + BitVec.ofNat 64 i)

/-! ## Lists -/

/-! ## The states -/

/-- What every state from the AD loop's end on keeps, `T` ciphertext bytes absorbed. -/
structure LB (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (T : Nat)
    (X : Bool → State) : Prop where
  gen : CG p s b2 X
  o104 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 104) = p.q + 8#64
  o112 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 112) = p.nonce.1
  o120 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  x21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (adLen p)
  inok : InOk p s T X
  rep : ∀ b, PRep (qst b2) (readBytes (X b).mem (qst b2) 512) (pkey p s b) (msgC p s b T)

/-- At `calc_tag_post`'s call (0x10047f8): the whole ciphertext absorbed. -/
structure AtF (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  lb : LB p s b2 PRep (ctLen p) X
  pc : ∀ b, (X b).pc = 0x10047f8#64
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 (ctLen p)
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

/-- No ciphertext (0x10044c4). -/
structure AtE (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  lb : LB p s b2 PRep 0 X
  pc : ∀ b, (X b).pc = 0x10044c4#64
  zero : ctLen p = 0
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

/-- The scan for the last nonempty iovec (0x1004498). -/
structure AtS (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  lb : LB p s b2 PRep 0 X
  pc : ∀ b, (X b).pc = 0x1004498#64
  n0 : p.iov.length ≠ 0
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

/-- `L` is the last nonempty iovec. -/
structure Last (p : ApiArgs) (L : Nat) : Prop where
  lt : L < p.iov.length
  ne : (iv p L).2.2 ≠ 0
  tail : ∀ j, L < j → j < p.iov.length → (iv p j).2.2 = 0

/-- The last nonempty iovec found (0x10044f4). -/
structure AtL (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s b2 PRep 0 X
  pc : ∀ b, (X b).pc = 0x10044f4#64
  last : Last p L
  x8 : ∀ b, (X b).regs.read 8#5 = 0#64 - BitVec.ofNat 64 L
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

/-- The loop's head (0x1004530): iovec `c < L` at offset `o`, `pre c + o` a multiple of 64. -/
structure AtH (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L c o : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s b2 PRep (pre p c + o) X
  pc : ∀ b, (X b).pc = 0x1004530#64
  last : Last p L
  cL : c < L
  o_le : o ≤ (iv p c).2.2
  m64 : (pre p c + o) % 64 = 0
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p c).2.1 + BitVec.ofNat 64 o
  x22 : ∀ b, (X b).regs.read 22#5 = (iv p c).1 + BitVec.ofNat 64 o
  o96 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 96) = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - c)
  x26 : ∀ b, (X b).regs.read 26#5 = p.iovAt + BitVec.ofNat 64 (24 * (c + 1))
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 (pre p c + o)
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen

/-- The last chunk (0x10047c8): the rest of iovec `c` ends the ciphertext. -/
structure AtZ (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (c o : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s b2 PRep (pre p c + o) X
  pc : ∀ b, (X b).pc = 0x10047c8#64
  c_lt : c < p.iov.length
  o_le : o ≤ (iv p c).2.2
  ends : pre p (c + 1) = ctLen p
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p c).2.1 + BitVec.ofNat 64 o
  x22 : ∀ b, (X b).regs.read 22#5 = (iv p c).1 + BitVec.ofNat 64 o
  o96 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 96) = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x19 : ∀ b, (X b).regs.read 19#5 = BitVec.ofNat 64 (pre p c + o)
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenCCmp
/-!
# q791 `open_c_chacha`: the tag comparison (0x100480c), for any computed tag

`cmpSegC`: `OpenAsm1.cmpSeg` with the computed tag at `sp + 0x280` an arbitrary `tv b` (`AtKC`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1
open Q791.OpenErr (RA )

/-- After `calc_tag_post` (0x100480c), the computed tag `tv b` at `sp + 0x280`. -/
structure AtKC (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (tv : Bool → Bytes)
    (T : Bool → State) : Prop where
  gen : OGen p s b2 T
  pc : ∀ b, (T b).pc = 0x100480c#64
  o120 : ∀ b, (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  tagv : ∀ b, readBytes (T b).mem (sp3 b2 + BitVec.ofNat 64 640) 16 = tv b
  tagk : ∀ b, readBytes (T b).mem p.tag.1 p.tagLen = readBytes (s b).mem p.tag.1 p.tagLen

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenCTag
/-!
# q791 `open_c_chacha`: `calc_tag_post` (0x10047f8), `CRYPTO_memcmp` and the verdict

`tagSeg`: from `AtF` (the whole ciphertext absorbed), `calc_tag_post(sp+0x80, sp+0x280, ct_len,
ad_len)` (`CalcTag.calc_tag`) leaves RFC 8439's tag at `sp + 0x280` (`tail_eq`), then the shared
comparison (`cmpSegC`) and `finS`/`finF`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2
open Q791.OpenErr (RA )

/-! ## The message -/

/-- The length of `msgC`. -/
noncomputable def mlenC (p : ApiArgs) (T : Nat) : Nat :=
  adLen p + (if adLen p % 16 = 0 then 0 else 16 - adLen p % 16) + min T (ctLen p)

/-! ## Helpers -/

/-! ## The segment -/

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenCStep
/-!
# q791 `open_c_chacha`: abstract one-instruction steps from a `CG` state

Each wrapper runs one instruction in lockstep and hands the continuation an opaque state `U` with
`CG`, its `pc`, the registers kept (`KR U S l`: every register outside `l`), the written values,
and memory and flags as before. Proofs chain these facts instead of normalizing state terms.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2

/-- Registers outside `l` unchanged from `S` to `U`. -/
noncomputable def KR (U S : Bool → State) (l : List (BitVec 5)) : Prop :=
  ∀ b j, j ∉ l → (U b).regs.read j = (S b).regs.read j

/-- The low word of a register, zero-extended. -/
noncomputable def w32 (x : BitVec 64) : BitVec 64 := (x.truncate 32).zeroExtend 64

/-! ## Small facts -/

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenCAd
/-!
# q791 `open_c_chacha`: the AD loop and its padding (0x100443c-0x1004494)

`AdI j`: at the loop's head (0x1004448) with the first `j` AD chunks absorbed. `AdE`: after the
loop (0x1004468), the whole AD absorbed. `AdP`: after the padding (0x1004488).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2
open Q791.OpenErr (RA )

/-- The first `j` AD chunks of run `b`. -/
noncomputable def adPre (p : ApiArgs) (s : Bool → State) (b : Bool) (j : Nat) : Bytes :=
  ((p.adv.take j).map (bufBytes (s b).mem)).flatten

/-- The length of the first `j` AD chunks. -/
noncomputable def adPL (p : ApiArgs) (j : Nat) : Nat := ((p.adv.take j).map fun v => v.2).sum

/-- The loop's head (0x1004448): `j` chunks absorbed. -/
structure AdI (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (j : Nat)
    (X : Bool → State) : Prop where
  gen : CG p s b2 X
  pc : ∀ b, (X b).pc = 0x1004448#64
  lt : j < p.adv.length
  x19 : ∀ b, (X b).regs.read 19#5 = p.advAt + BitVec.ofNat 64 (16 * j)
  x20 : ∀ b, (X b).regs.read 20#5 = p.advAt + BitVec.ofNat 64 (16 * p.adv.length)
  x21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (adPL p j)
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen
  o104 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 104) = p.q + 8#64
  o112 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 112) = p.nonce.1
  o120 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (X b).mem
  rep : ∀ b, PRep (qst b2) (readBytes (X b).mem (qst b2) 512) (pkey p s b) (adPre p s b j)

/-- After the loop (0x1004468): the whole AD absorbed. -/
structure AdE (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  gen : CG p s b2 X
  pc : ∀ b, (X b).pc = 0x1004468#64
  x21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (adLen p)
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen
  o104 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 104) = p.q + 8#64
  o112 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 112) = p.nonce.1
  o120 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (X b).mem
  rep : ∀ b, PRep (qst b2) (readBytes (X b).mem (qst b2) 512) (pkey p s b) (adB p s b)

/-- After the padding (0x1004488). -/
structure AdP (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  gen : CG p s b2 X
  pc : ∀ b, (X b).pc = 0x1004488#64
  x21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (adLen p)
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen
  o104 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 104) = p.q + 8#64
  o112 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 112) = p.nonce.1
  o120 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (X b).mem
  rep : ∀ b, PRep (qst b2) (readBytes (X b).mem (qst b2) 512) (pkey p s b)
    (adB p s b ++ pad16 (adB p s b))

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenCByte
/-!
# q791 `open_c_chacha`: byte loads and stores, and the other instructions of the gather/scatter

Exec lemmas for `ldrb`/`strb` (post-index, register offset, `sp` offset), the 32-bit `and`/`cmp`/
`add`, `csel`, `add .., lsr #6`, and abstract step wrappers for them in the style of `sW`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2

/-- A zero-extended byte as a 64-bit value. -/
noncomputable def zb (v : BitVec 8) : BitVec 64 := v.zeroExtend 64

end Q791.OpenC

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2

/-- The flags of `cmp wn, #imm`. -/
noncomputable def cmpwPS (x : BitVec 64) (imm : BitVec 12) : PState :=
  (AddWithCarry32 (x.truncate 32) (~~~((imm.zeroExtend 64 : BitVec 64).truncate 32)) true).2

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenCGath
/-!
# q791 `open_c_chacha`: the gather of a 64-byte block into the bounce buffer (0x1004598-0x1004658)

The head left `r = ℓ_c - o` bytes (`0 < r < 64`) of iovec `c` at the global position `T`
(a multiple of 64). The gather copies them, then whole iovecs, into the bounce buffer at
`sp + 768`, until 64 bytes are gathered (`B64`, the bounce of a full block) or the iovecs run out
(`LBE`, the last bounce). `GK`: what the whole gather keeps.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2
open Q791.OpenErr (RA )

/-- What the gather keeps: the head's iovec `c`, offset `o`, and its registers. -/
structure GK (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L c o T : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s b2 PRep T X
  last : Last p L
  cL : c < L
  hT : T = pre p c + o
  m64 : T % 64 = 0
  o_lt : o < (iv p c).2.2
  r64 : (iv p c).2.2 - o < 64
  x14 : ∀ b, (X b).regs.read 14#5 = BitVec.ofNat 64 64
  x15 : ∀ b, (X b).regs.read 15#5 = sp3 b2 + BitVec.ofNat 64 768
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 T
  x26 : ∀ b, (X b).regs.read 26#5 = p.iovAt + BitVec.ofNat 64 (24 * (c + 1))
  x27 : ∀ b, (X b).regs.read 27#5 = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x28 : ∀ b, (X b).regs.read 28#5 = (iv p c).1 + BitVec.ofNat 64 o
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen
  o88 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 88) = BitVec.ofNat 64 (L - c)

/-- The bounce buffer holds the ciphertext `[T, T + f)`. -/
noncomputable def BufOk (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (T f : Nat) (X : Bool → State) : Prop :=
  ∀ b, (ctB p s b).take (T + f) = (ctB p s b).take T ++ readBytes (X b).mem (sp3 b2 + BitVec.ofNat 64 768) f

/-- The gather loop's head (0x10045b0): `f` bytes gathered, `n` to copy from iovec `j` at `i0`. -/
structure GL (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L c o T : Nat)
    (f j i0 n : Nat) (X : Bool → State) : Prop where
  gk : GK p s b2 PRep L c o T X
  pc : ∀ b, (X b).pc = 0x10045b0#64
  cj : c ≤ j
  jL : j ≤ L
  hpos : T + f = pre p j + i0
  hfull : i0 + n = (iv p j).2.2
  hfn : f + n ≤ 64
  pos : 0 < f + n
  x17 : ∀ b, (X b).regs.read 17#5 = BitVec.ofNat 64 n
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 f
  x13 : ∀ b, (X b).regs.read 13#5 = BitVec.ofNat 64 f
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p j).2.1 + BitVec.ofNat 64 i0
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - j)
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 f
  buf : BufOk p s b2 T f X

/-- After copying iovec `j` (0x10045d8): `g` bytes gathered, `f` before it. -/
structure GJ (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L c o T : Nat)
    (f g j : Nat) (X : Bool → State) : Prop where
  gk : GK p s b2 PRep L c o T X
  pc : ∀ b, (X b).pc = 0x10045d8#64
  cj : c ≤ j
  jL : j ≤ L
  hpos : T + g = pre p (j + 1)
  fg : f ≤ g
  g0 : 0 < g
  g64 : g ≤ 64
  x12 : ∀ b, (X b).regs.read 12#5 = BitVec.ofNat 64 f
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (g - f)
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - j)
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 f
  buf : BufOk p s b2 T g X

/-- A full block gathered (0x1004640): `g` bytes before iovec `m`, `64 - g` of it after. -/
structure G40 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L c o T : Nat)
    (g m : Nat) (X : Bool → State) : Prop where
  gk : GK p s b2 PRep L c o T X
  pc : ∀ b, (X b).pc = 0x1004640#64
  cm : c < m
  mL : m ≤ L
  hpos : T + g = pre p m
  g64 : g ≤ 64
  lt : 64 - g < (iv p m).2.2
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 g
  x11 : ∀ b, (X b).regs.read 11#5 = BitVec.ofNat 64 (64 - g)
  x10 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 ((iv p m).2.2 - (64 - g))
  x16 : ∀ b, (X b).regs.read 16#5 = (iv p m).1
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p m).2.1
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  buf : BufOk p s b2 T 64 X

/-- The bounce of a full block (0x100467c): the gather stopped at offset `e` of iovec `m`. -/
structure B64 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L c o T : Nat)
    (m e : Nat) (X : Bool → State) : Prop where
  gk : GK p s b2 PRep L c o T X
  pc : ∀ b, (X b).pc = 0x100467c#64
  cm : c < m
  mL : m ≤ L
  hpos : T + 64 = pre p m + e
  lt : e < (iv p m).2.2
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 64
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p m).2.1 + BitVec.ofNat 64 e
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p m).1 + BitVec.ofNat 64 e
  o96 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 96) = BitVec.ofNat 64 ((iv p m).2.2 - e)
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 64
  buf : BufOk p s b2 T 64 X

/-- The last bounce (0x1004720): the ciphertext ends `g` bytes after `T`. -/
structure LBE (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L c o T : Nat)
    (g : Nat) (X : Bool → State) : Prop where
  gk : GK p s b2 PRep L c o T X
  pc : ∀ b, (X b).pc = 0x1004720#64
  hpos : T + g = ctLen p
  g0 : 0 < g
  g64 : g ≤ 64
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 g
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 g
  buf : BufOk p s b2 T g X

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenCScan
/-!
# q791 `open_c_chacha`: the scan for the last nonempty iovec (0x1004498) and the empty path (0x10044c4)

`ScI c`: at the scan loop (0x10044ac) about to read the length of iovec `c`; every later iovec is
empty; `x8 = -c`, `x9 = 24 c + 16`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2
open Q791.OpenErr (RA )

/-- The scan loop's head (0x10044ac). -/
structure ScI (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (c : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s b2 PRep 0 X
  pc : ∀ b, (X b).pc = 0x10044ac#64
  lt : c < p.iov.length
  tail : ∀ j, c < j → j < p.iov.length → (iv p j).2.2 = 0
  x8 : ∀ b, (X b).regs.read 8#5 = 0#64 - BitVec.ofNat 64 c
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (24 * c + 16)
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenCScat
/-!
# q791 `open_c_chacha`: the scatter of a bounced block, and the return to the loop's head

`BK`: what the bounce of a full block keeps (the block absorbed: `LB (T + 64)`; the iovec `m` and
offset `e` where the gather stopped, saved in `x19`, `x20`, `x25`, `[sp, #80]`, `[sp, #96]`).
`SC`: the scatter loop (0x10046d8), at iovec `j` from offset `i`, `u` bytes of the block done.
`N24` (0x1004524): the next chunk is iovec `m` from offset `e`, to the head or the last chunk.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2
open Q791.OpenErr (RA )

/-- What the bounce of a full block keeps. -/
structure BK (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L c o T m e : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s b2 PRep (T + 64) X
  last : Last p L
  cL : c < L
  hT : T = pre p c + o
  m64 : T % 64 = 0
  o_lt : o < (iv p c).2.2
  cm : c < m
  mL : m ≤ L
  hpos : T + 64 = pre p m + e
  e_lt : e < (iv p m).2.2
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p m).2.1 + BitVec.ofNat 64 e
  o64 : (X false).mem.read64 (sp3 b2 + BitVec.ofNat 64 64) =
    (X true).mem.read64 (sp3 b2 + BitVec.ofNat 64 64)
  o72 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 72) = BitVec.ofNat 64 (T + 64)
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p m).1 + BitVec.ofNat 64 e
  o96 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 96) = BitVec.ofNat 64 ((iv p m).2.2 - e)
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen

/-- The scatter loop (0x10046d8): iovec `j` from offset `i`; `x8 = a8` points at its output
pointer (the frame slot `[sp, #688]` for the head's iovec `c`). -/
structure SC (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L c o T m e : Nat)
    (j i u : Nat) (a8 : BitVec 64) (X : Bool → State) : Prop where
  bk : BK p s b2 PRep L c o T m e X
  pc : ∀ b, (X b).pc = 0x10046d8#64
  cj : c ≤ j
  jm : j ≤ m
  hj : (j = c ∧ i = o ∧ a8 = sp3 b2 + BitVec.ofNat 64 688 ∧
      ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 688) = (iv p c).1 + BitVec.ofNat 64 o) ∨
    (c < j ∧ i = 0 ∧ a8 = p.iovAt + BitVec.ofNat 64 (24 * j))
  i_le : i ≤ (iv p j).2.2
  hu : T + u = pre p j + i
  u64 : u < 64
  x23 : ∀ b, (X b).regs.read 23#5 = BitVec.ofNat 64 (64 - u)
  x27 : ∀ b, (X b).regs.read 27#5 = BitVec.ofNat 64 ((iv p j).2.2 - i)
  x8 : ∀ b, (X b).regs.read 8#5 = a8
  x28 : ∀ b, (X b).regs.read 28#5 = sp3 b2 + BitVec.ofNat 64 (704 + u)
  x24 : ∀ b, (X b).regs.read 24#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)
  x26 : ∀ b, (X b).regs.read 26#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - j)

/-- The next chunk (0x1004524): iovec `m` from offset `e`. -/
structure N24 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L m e : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s b2 PRep (pre p m + e) X
  pc : ∀ b, (X b).pc = 0x1004524#64
  last : Last p L
  mL : m ≤ L
  e_le : e ≤ (iv p m).2.2
  m64 : (pre p m + e) % 64 = 0
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x22 : ∀ b, (X b).regs.read 22#5 = (iv p m).1 + BitVec.ofNat 64 e
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p m).2.1 + BitVec.ofNat 64 e
  o96 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 96) = BitVec.ofNat 64 ((iv p m).2.2 - e)
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 (pre p m + e)
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenCLast
/-!
# q791 `open_c_chacha`: the last bounce (0x1004720-0x10047bc)

The ciphertext ends `g` bytes after the block start `T`: they are absorbed and decrypted into
`sp + 704`, then scattered (`S2`, 0x1004770) into the outputs, and the tag computation starts
(`AtF`, 0x10047f8).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2
open Q791.OpenErr (RA )

/-- The last scatter loop (0x1004770): iovec `j` from offset `i`, `u` of the `g` bytes done. -/
structure S2 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L c o T g : Nat)
    (j i u : Nat) (a8 : BitVec 64) (X : Bool → State) : Prop where
  lb : LB p s b2 PRep (ctLen p) X
  pc : ∀ b, (X b).pc = 0x1004770#64
  last : Last p L
  cj : c ≤ j
  jL : j ≤ L
  hj : (j = c ∧ i = o ∧ a8 = sp3 b2 + BitVec.ofNat 64 696 ∧
      ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 696) = (iv p c).1 + BitVec.ofNat 64 o) ∨
    (c < j ∧ i = 0 ∧ a8 = p.iovAt + BitVec.ofNat 64 (24 * j))
  i_le : i ≤ (iv p j).2.2
  hu : T + u = pre p j + i
  ug : u < g
  hg : T + g = ctLen p
  g64 : g ≤ 64
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 (g - u)
  x27 : ∀ b, (X b).regs.read 27#5 = BitVec.ofNat 64 ((iv p j).2.2 - i)
  x8 : ∀ b, (X b).regs.read 8#5 = a8
  x23 : ∀ b, (X b).regs.read 23#5 = sp3 b2 + BitVec.ofNat 64 (704 + u)
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)
  x26 : ∀ b, (X b).regs.read 26#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - j)
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 (ctLen p)
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenCHeadA
/-!
# q791 `open_c_chacha`: the loop's head after the whole blocks (0x100458c)

`H8`: iovec `c` is consumed up to offset `o`, fewer than 64 bytes of it remain. Either none
remain and the next iovec is loaded (to `N24`), or the rest starts a gather (to `GL`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2
open Q791.OpenErr (RA )

/-- At 0x100458c: iovec `c` is consumed up to `o`, with fewer than 64 bytes left. -/
structure H8 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L c o : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s b2 PRep (pre p c + o) X
  pc : ∀ b, (X b).pc = 0x100458c#64
  last : Last p L
  cL : c < L
  o_le : o ≤ (iv p c).2.2
  r64 : (iv p c).2.2 - o < 64
  m64 : (pre p c + o) % 64 = 0
  x27 : ∀ b, (X b).regs.read 27#5 = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x28 : ∀ b, (X b).regs.read 28#5 = (iv p c).1 + BitVec.ofNat 64 o
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p c).2.1 + BitVec.ofNat 64 o
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 (pre p c + o)
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - c)
  x26 : ∀ b, (X b).regs.read 26#5 = p.iovAt + BitVec.ofNat 64 (24 * (c + 1))
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen
  o88 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 88) = BitVec.ofNat 64 (L - c)

end Q791.OpenC
end

section
-- module Solutions.Q853S.Q791.OpenErr
/-!
# q791: `open_err_chacha`, the three error paths of the ChaCha20 open method

The two runs execute the wrapper and the static's prologue (`prologue`), take the same branch on
the public `nonce_len ≠ 12` (`path_nonce`), `in_tag_len ≠ tag_len` or the total length (iovec
lengths summed by `sum_loop`) at least `2^38 - 64` (`path_tag_big`), call `ERR_put_error`
(`reach_call` with `ErrOk.put`), and return through both epilogues (`epilogue`) with `w0 = 0`.
The verdict `glueOpenOk` on the bytes in memory is false on each path (`glueOpenOk_false`), so the
precondition's `glueOpenOk p s.mem = p.ok` gives `p.ok = false` and the return value is
`boolInt p.ok`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr Q789.SealErr2

/-- The secrets at the call to `ERR_put_error`: the caller's, the scratch registers `x5`–`x20`,
`x24`, the flags, and the stack below the method's entry `sp`. -/
noncomputable def secP (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i ∨ (5 ≤ i.toNat ∧ i.toNat ≤ 20) ∨ i = 24#5
  vlo := p.sec.vlo
  vhi := p.sec.vhi
  flags := True
  mem a := p.sec.mem a ∨ stackBelow p.stackLo top a

end Q791.OpenErr
end

section
-- module Solutions.Q853S.Q791.SealAsm2Key
/-!
# q791 `seal_asm2_chacha`: the key copy and the nonce `memmove`, keeping `x21`, `x27`

`SealAsm1.keySeg`, whose continuation also learns `x21 = q + 8` (the key) and `x27` (the nonce),
which the two-iovec path passes to `CRYPTO_chacha_20`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-- `AtA` with the key and nonce registers. -/
structure AtA2 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (T : Bool → State) : Prop where
  a : AtA p s b2 T
  x21 : ∀ b, (T b).regs.read 21#5 = p.q + 8#64
  x27 : ∀ b, (T b).regs.read 27#5 = p.nonce.1

end Q791.SealAsm2
end

section
-- module Solutions.Q853S.Q791.SealAsm2Mid
/-!
# q791 `seal_asm2_chacha`: from 0x1003de0 to the kernel call, two iovecs

After the second iovec's encryption the static is back at 0x1003de0 (`AtE`), with the second
output's address and length at `sp + 672`, `sp + 680`. `ldp x0, x1, [x22]; ldr x2, [x22, #16]`
load the first iovec, `cbz x20` picks the AD chunk or zeros, and the kernel runs (`adSeg2`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-- At 0x1003de0 after the second iovec's encryption. -/
structure AtE (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (v1 : Iovec) (T : Bool → State) :
    Prop where
  gen : Gen p s b2 T
  pc : ∀ b, (T b).pc = 0x1003de0#64
  loc : ∀ b, Loc p b2 (T b).mem
  z656 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 656) 4
  o672 : ∀ b, (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 672) = v1.1
  o680 : ∀ b, (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 680) = BitVec.ofNat 64 v1.2.2
  pub : ∀ i, i < 16 → (T false).mem.read8 (sp3 b2 + BitVec.ofNat 64 672 + BitVec.ofNat 64 i)
      = (T true).mem.read8 (sp3 b2 + BitVec.ofNat 64 672 + BitVec.ofNat 64 i)
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (T b).regs.read 22#5 = p.iovAt

end Q791.SealAsm2
end

section
-- module Solutions.Q853S.Q791.SealAsm2Tail
/-!
# q791 `seal_asm2_chacha`: the second iovec's ciphertext words (0x10040bc → 0x1003de0)

`ldr x8, [x22, #24]` loads the second output pointer, `str x9, [sp, #0x2a8]`,
`str x8, [sp, #0x2a0]` store the length and pointer for the kernel, and `cbnz x24` (two iovecs)
goes back to 0x1003de0 (`AtE`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-- At 0x10040bc, the second iovec's length in `x9`. -/
structure AtK (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (v1 : Iovec) (T : Bool → State) :
    Prop where
  gen : Gen p s b2 T
  pc : ∀ b, (T b).pc = 0x10040bc#64
  loc : ∀ b, Loc p b2 (T b).mem
  z656 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 656) 4
  x9 : ∀ b, (T b).regs.read 9#5 = BitVec.ofNat 64 v1.2.2
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (T b).regs.read 22#5 = p.iovAt
  x24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 2

end Q791.SealAsm2
end

section
-- module Solutions.Q853S.Q791.SealAsm2Join
/-!
# q791 `seal_asm2_chacha`: the rest of the second iovec (0x1004090 → 0x10040bc)

At 0x1004090 the first `c` bytes of the second iovec are done (`c = 0`, or `min len1 (64 - r)`
after the XOR loop), `w5` holds the next block counter. `ldr x9, [x22, #40]; mov x25, x28;
subs x2, x9, x8; b.ls`: when `len1 > c`, `CRYPTO_chacha_20(out1 + c, in1 + c, len1 - c, key,
nonce, w5)` encrypts the rest and `ldr x9, [x22, #40]` reloads `len1`. Both reach 0x10040bc
(`AtK`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-- At 0x1004090: `c` bytes of the second iovec done, the next block counter in `x5`. -/
structure AtJ (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (c : Nat) (w5 : BitVec 64)
    (T : Bool → State) : Prop where
  gen : GenB p s b2 T
  pc : ∀ b, (T b).pc = 0x1004090#64
  loc : ∀ b, Loc p b2 (T b).mem
  z656 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 656) 4
  x5 : ∀ b, (T b).regs.read 5#5 = w5
  x8 : ∀ b, (T b).regs.read 8#5 = BitVec.ofNat 64 c
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x21 : ∀ b, (T b).regs.read 21#5 = p.q + 8#64
  x22 : ∀ b, (T b).regs.read 22#5 = p.iovAt
  x24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 2
  x27 : ∀ b, (T b).regs.read 27#5 = p.nonce.1
  x28 : ∀ b, (T b).regs.read 28#5 = BitVec.ofNat 64 p.tagLen

/-- What the second chacha call needs of the second iovec, the key and the nonce. -/
structure V1Ok (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (v1 : Iovec) : Prop where
  ci : CBuf p b2 (v1.2.1, v1.2.2)
  co : CBuf p b2 (v1.1, v1.2.2)
  rd : ∀ b a, InBuf (v1.2.1, v1.2.2) a → IsReadable (s b).mem a
  rw : ∀ b a, InBuf (v1.1, v1.2.2) a → IsRw (s b).mem a
  gw : ∀ b a, InBuf (v1.1, v1.2.2) a → GW p (glueSealShape p) (s b) a
  sd : SameOrDisjoint (v1.1, v1.2.2) (v1.2.1, v1.2.2)
  kc : CBuf p b2 (p.q + 8#64, 32)
  kr : ∀ b a, InBuf (p.q + 8#64, 32) a → IsReadable (s b).mem a
  nc : CBuf p b2 (p.nonce.1, 12)
  nr : ∀ b a, InBuf (p.nonce.1, 12) a → IsReadable (s b).mem a
  v24 : ∀ b, (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 24) = v1.1
  v32 : ∀ b, (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 32) = v1.2.1
  v40 : ∀ b, (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 40) = BitVec.ofNat 64 v1.2.2
  ivR : ∀ b i, i < 48 → IsReadable (s b).mem (p.iovAt + BitVec.ofNat 64 i) ∧
    ¬ GW p (glueSealShape p) (s b) (p.iovAt + BitVec.ofNat 64 i)

end Q791.SealAsm2
end

section
-- module Solutions.Q853S.Q791.SealAsm2Loop
/-!
# q791 `seal_asm2_chacha`: the byte XOR loop (0x1003d04-0x1003d34)

```
0x1003d04  ldr  x11, [x22, #40]        len1
0x1003d08  cmp  x8, x11
0x1003d0c  b.cs 0x1003d38               done when x8 ≥ len1
0x1003d10  ldp  x12, x11, [x22, #24]   out1, in1
0x1003d14  ldrb w13, [x10, x8]         keystream byte
0x1003d18  ldrb w11, [x11, x8]         input byte
0x1003d1c  eor  w11, w13, w11
0x1003d20  strb w11, [x12, x8]         output byte
0x1003d24  add  x8, x8, #1
0x1003d28  add  x11, x25, x8
0x1003d2c  cmp  x11, #0x40
0x1003d30  b.ne 0x1003d04
0x1003d34  mov  x8, x9                  x9 = 64 - x25
```

`xor_loop`: from 0x1003d04 with `x8 = 0`, `x25 = r` (`0 < r < 64`), `x9 = 64 - r`, both runs reach
0x1003d38 with `x8 = min len1 (64 - r)`, having written only output bytes of the second iovec; the
addresses touched (`ks + i`, `in1 + i`, `out1 + i`) and the trip count are public.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-- The loop's registers. -/
noncomputable def LoopReg (i : BitVec 5) : Prop := i = 8#5 ∨ i = 11#5 ∨ i = 12#5 ∨ i = 13#5

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The registers after one pass of the body (0x1003d04-0x1003d28), the bytes loaded `K`, `I`. -/
noncomputable def bodyRegs (R : RegFile) (len1 : Nat) (out1 in1 K I : BitVec 64) : RegFile :=
  let r2 := ((((R.write 11#5 (BitVec.ofNat 64 len1)).write 12#5 out1).write 11#5 in1).write 13#5
    K).write 11#5 I
  let r3 := r2.write 11#5 (eorw (r2.read 13#5) (r2.read 11#5))
  let r4 := r3.write 8#5 (r3.read 8#5 + (0x001#12).zeroExtend 64)
  r4.write 11#5 (r4.read 25#5 + r4.read 8#5)

/-- The loaded bytes. -/
noncomputable def ldb (m : Memory) (a : BitVec 64) : BitVec 64 := ldVal .W32 (m.readSized .B8 false a)

/-- The loop's registers after a pass. -/
noncomputable def R1 (R : Bool → RegFile) (len1 : Nat) (out1 in1 : BitVec 64) (M : Bool → Memory)
    (kb : BitVec 64) (i : Nat) (b : Bool) : RegFile :=
  bodyRegs (R b) len1 out1 in1 (ldb (M b) (kb + BitVec.ofNat 64 i)) (ldb (M b) (in1 + BitVec.ofNat 64 i))

/-- The loop's memory after a pass. -/
noncomputable def M1 (M : Bool → Memory) (out1 kb in1 : BitVec 64) (i : Nat) (b : Bool) : Memory :=
  (M b).writeSized .B8 (out1 + BitVec.ofNat 64 i)
    (eorw (ldb (M b) (kb + BitVec.ofNat 64 i)) (ldb (M b) (in1 + BitVec.ofNat 64 i)))

end Q791.SealAsm2
end

section
-- module Solutions.Q853S.Q791.SealAsm2Xor
/-!
# q791 `seal_asm2_chacha`: the partial block's keystream over the second iovec (0x1003cf8 → 0x1004090)

After `CRYPTO_chacha_20` wrote one keystream block at `sp + 0x70` (`AtC`): `mov x8, xzr;
sub x9, x26, x25; add x10, x24, x25`, the XOR loop (`xor_loop`) over the first
`min len1 (64 - r)` bytes of the second iovec, `ldr x24, [sp, #88]` (2 again),
`add w5, w23, #2` (the next block counter) and `b 0x1004090` (`AtJ`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-- At 0x1003cf8, after the keystream block for the partial block (`r = len0 % 64 ≠ 0`). -/
structure AtC (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (len0 r : Nat)
    (T : Bool → State) : Prop where
  gen : GenB p s b2 T
  pc : ∀ b, (T b).pc = 0x1003cf8#64
  loc : ∀ b, Loc p b2 (T b).mem
  z656 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 656) 4
  o88 : ∀ b, (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 88) = BitVec.ofNat 64 2
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x21 : ∀ b, (T b).regs.read 21#5 = p.q + 8#64
  x22 : ∀ b, (T b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (T b).regs.read 23#5 = BitVec.ofNat 64 len0 >>> 6
  x24 : ∀ b, (T b).regs.read 24#5 = sp3 b2 + BitVec.ofNat 64 112
  x25 : ∀ b, (T b).regs.read 25#5 = BitVec.ofNat 64 r
  x26 : ∀ b, (T b).regs.read 26#5 = BitVec.ofNat 64 64
  x27 : ∀ b, (T b).regs.read 27#5 = p.nonce.1
  x28 : ∀ b, (T b).regs.read 28#5 = BitVec.ofNat 64 p.tagLen

end Q791.SealAsm2
end

section
-- module Solutions.Q853S.Q791.SealAsm2Ks
/-!
# q791 `seal_asm2_chacha`: the keystream block for the partial block (0x1003cc8 → 0x1003cf8)

With `r = len0 % 64 ≠ 0` (`AtR`): `movi v0.2d, #0`, the arguments `x0 = x1 = sp + 0x70`,
`w2 = 64`, `x3 = key`, `x4 = nonce` (`w5` already the block counter), `str x24, [sp, #88]`,
`mov w26, #64`, `add x24, sp, #0x70`, two `stp q0, q0` zeroing `[sp + 0x70, sp + 0xb0)`, and
`bl CRYPTO_chacha_20` (`chcall`) writes one keystream block there (`AtC`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-- At 0x1003cc8, `r = len0 % 64 ≠ 0`. -/
structure AtR (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (len0 r : Nat)
    (T : Bool → State) : Prop where
  gen : GenB p s b2 T
  pc : ∀ b, (T b).pc = 0x1003cc8#64
  loc : ∀ b, Loc p b2 (T b).mem
  z656 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 656) 4
  x5 : ∀ b, (T b).regs.read 5#5 = addw (BitVec.ofNat 64 len0 >>> 6) 0x001#12
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x21 : ∀ b, (T b).regs.read 21#5 = p.q + 8#64
  x22 : ∀ b, (T b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (T b).regs.read 23#5 = BitVec.ofNat 64 len0 >>> 6
  x24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 2
  x25 : ∀ b, (T b).regs.read 25#5 = BitVec.ofNat 64 r
  x27 : ∀ b, (T b).regs.read 27#5 = p.nonce.1
  x28 : ∀ b, (T b).regs.read 28#5 = BitVec.ofNat 64 p.tagLen

/-- The two `stp q0, q0` of the keystream buffer `[x + 112, x + 176)`. -/
noncomputable def ksMem (m : Memory) (x : BitVec 64) (V : BitVec 128) : Memory :=
  (((m.write128 (x + BitVec.ofNat 64 112) V).write128 (x + BitVec.ofNat 64 112 + 16#64) V).write128
    (x + BitVec.ofNat 64 144) V).write128 (x + BitVec.ofNat 64 144 + 16#64) V

end Q791.SealAsm2
end

section
-- module Solutions.Q853S.Q791.SealCBranch
/-!
# q791 `seal_c_chacha`: from the checks to the C fallback (0x1003d44)

`SealAsm2.branchK2` for the C fallback: the dispatch reaches 0x1003d44 by one of three edges:

* no iovec (`cbz x2` taken to 0x1003c48): `mov x23, x2; mov x22, x1; cmp x20, #2; stp x5, x3,
  [sp, #96]`, `b.cc` not taken (at least two AD chunks), `b` 0x1003d44;
* more than two iovecs: the length sum loop, `b.cc` taken to 0x1003c60, `mov x22, x1;
  mov x23, x2; cmp x2, #2; stp x5, x3, [sp, #96]`, `b.hi` taken;
* one or two iovecs and more than one AD chunk: as above, `b.hi` not taken, `cmp x20, #1`,
  `b.hi` taken.

`AtC`: the state at 0x1003d44, `AtKey` of the states with `pc` moved to 0x1003c7c (so
`SealAsm1.gen_key` applies).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2

/-- At 0x1003d44, described from the state `V` at `cmp x4, x25`. -/
structure AtC (p : ApiArgs) (b2 : BitVec 64) (V W : Bool → State) : Prop where
  pc : ∀ b, (W b).pc = 0x1003d44#64
  key : AtKey p b2 V (fun b => { W b with pc := 0x1003c7c#64 })

end Q791.SealC
end

section
-- module Solutions.Q853S.Q791.SealCTag
/-!
# q791 `seal_c_chacha`: the call of `calc_tag_post` (0x10041c0-0x10041d0)

`AtT`: the state at 0x10041c0, after the C fallback's encryption: `Gen`, `Loc`, `x19` the total
ciphertext length `clen`, `x21` the AD length `adlen` (the same in both runs), and the Poly1305
state at `sp3 + 0x70` holding a message of `mlen` bytes. `tagC`: `add x0, sp, #0x70;
add x1, sp, #0x270; mov x2, x19; mov x3, x21; bl calc_tag_post` and `CalcTag.calc_tag`, to
`AtB` at 0x10041d4 (`SealAsm1.tailSeg`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.CalcTag

/-- The state at 0x10041c0. -/
structure AtT (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep)
    (clen adlen : BitVec 64) (mlen : Nat) (T : Bool → State) : Prop where
  gen : Gen p s b2 T
  pc : ∀ b, (T b).pc = 0x10041c0#64
  loc : ∀ b, Loc p b2 (T b).mem
  x19 : ∀ b, (T b).regs.read 19#5 = clen
  x21 : ∀ b, (T b).regs.read 21#5 = adlen
  poly : ∀ b, PolyHolds PRep (sp3 b2 + BitVec.ofNat 64 112) mlen (T b)

end Q791.SealC
end

section
-- module Solutions.Q853S.Q791.SealCCall
/-!
# q791 `seal_c_chacha`: a `bl` to a leaf function, in lockstep

`leafC`: from a `GenB` state at a `bl` (the arguments in place, the first `nregs` argument registers
equal in both runs), both runs return to the next instruction; memory changes only in the call's
outputs and the stack below `sp3`, permissions are kept, `x19`-`x29` are kept. The leaf contracts
are taken with every memory byte, every other register, the flags and the SIMD registers secret
(`callSec`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2

/-- The public registers of a call with `n` public argument registers. -/
noncomputable def prN (n : Nat) (i : BitVec 5) : Prop := i.toNat < n ∨ i = 30#5

/-- The state entering a leaf at `entry` from a `bl` returning to `ret`. -/
noncomputable def blS (t : State) (ret entry : BitVec 64) : State :=
  { t with regs := t.regs.write 30#5 ret, pc := entry }

/-- What the caller sees after a leaf call. -/
structure After (sh : PlainShape) (lo sp3v : BitVec 64) (Y T : State) : Prop where
  regs : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → T.regs.read i = Y.regs.read i
  mem : ∀ a, ¬ PlainOut sh a → ¬ stackBelow lo sp3v a → T.mem.read8 a = Y.mem.read8 a
  perm : ∀ a, T.mem.perm a = Y.mem.perm a ∧ T.mem.vmMeta a = Y.mem.vmMeta a

end Q791.SealC

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2

section
variable {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64}
variable {k : State → State} {Q : (Bool → State) → Prop}

/-- The common hypotheses of a `bl` at `pcv` (file offset `o`) to `entry`. -/
structure BL (pcv : BitVec 64) (o : Nat) (entry : BitVec 64) : Prop where
  dec : ∃ off, decode (word o) = some (.bl off) ∧ pcv + off = entry
  ha : pcv = BitVec.ofNat 64 (0x1001000 + o)
  ho : o + 4 ≤ 0xe000
  h4 : o % 4 = 0
  hm : ¬ InMain pcv
  ret : pcv + 4#64 ∈ returnSites entry
  ne0 : pcv ≠ 0x1005660#64
  ne1 : entry ≠ pcv + 4#64

end

end Q791.SealC
end

section
-- module Solutions.Q853S.Q791.SealCFacts
/-!
# q791 `seal_c_chacha`: facts from the method's precondition about every iovec and AD chunk

`CS`: what the segments use of the method's precondition. For each iovec (`OpenC.iv p j`) and AD
chunk (`OpenC.av p j`): its array words (readable, as on entry), its buffers' bounds, readability
and writability; each iovec's output is its input or disjoint from it.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2
open Q791.OpenC (iv av lens pre ctLen adLen )

section
variable {p : ApiArgs}

theorem ins_len : (glueSealShape p).ins.length = p.adv.length + p.iov.length + 1 := by
  simp [glueSealShape]

end

/-- What the segments use of the method's precondition. -/
structure CS (k : State → State) (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) : Prop where
  H : Hyp p s b2
  hk : KernelOk k
  hH : HeapOk_v2 (kernelProgram k) HInv
  hA : ∀ b, ApiPre HInv EInv env p (glueSealShape p) (s b)
  hGP : ∀ b, GluePre p (s b)
  hnonce : p.nonce.2 = 12
  hsmall : (p.iov.map fun v => v.2.2).sum < callLimit
  hP : PolyOk (kernelProgram k) PRep

end Q791.SealC
end

section
-- module Solutions.Q853S.Q791.SealCInv
/-!
# q791 `seal_c_chacha`: what every state after the Poly1305 key keeps

`SB ml X`: `GenB`, the frame words `Loc` (`[96]`, `[104]`), the key pointer `[88]`, `x21` (the AD
length) the same in both runs, and the Poly1305 state at `sp3 + 112` holding a message of the public length `ml`.
`SL ml X`: `SB` with `tag_len` at `[32]` and the nonce pointer at `[64]` (the iovec loop).

`Keeps B X Y`: memory changed only in the buffer `B` and the stack below `sp3`; `Avoid b2 B lo hi`:
`B` misses the frame bytes `[lo, hi)`. The leaf calls from an `SB` state (`chaS`, `updS`, `mmS`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2
open Q791.OpenC (KR iv av lens pre ctLen adLen )

/-- The Poly1305 state's address, `sp + 0x70`. -/
noncomputable abbrev qs (b2 : BitVec 64) : BitVec 64 := sp3 b2 + BitVec.ofNat 64 112

/-- What every state from the Poly1305 key on keeps, `ml` message bytes absorbed. -/
structure SB (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml : Nat)
    (X : Bool → State) : Prop where
  gen : GenB p s b2 X
  loc : ∀ b, Loc p b2 (X b).mem
  o88 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 88) = p.q + 8#64
  x21 : (X false).regs.read 21#5 = (X true).regs.read 21#5
  poly : ∀ b, PolyHolds PRep (qs b2) ml (X b)

/-- `SB` with `tag_len` at `[32]` and the nonce pointer at `[64]`. -/
structure SL (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml : Nat)
    (X : Bool → State) : Prop where
  sb : SB p s b2 PRep ml X
  o32 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 32) = BitVec.ofNat 64 p.tagLen
  o64 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 64) = p.nonce.1

/-- Memory changed only in `B` and the stack below `sp3`. -/
noncomputable def Keeps (p : ApiArgs) (b2 : BitVec 64) (B : Buf) (X Y : Bool → State) : Prop :=
  ∀ b a, ¬ InBuf B a → ¬ stackBelow p.stackLo (sp3 b2) a → (Y b).mem.read8 a = (X b).mem.read8 a

/-- `B` misses the frame bytes `[lo, hi)`. -/
noncomputable def Avoid (b2 : BitVec 64) (B : Buf) (lo hi : Nat) : Prop :=
  ∀ o, lo ≤ o → o < hi → ¬ InBuf B (sp3 b2 + BitVec.ofNat 64 o)

end Q791.SealC
end

section
-- module Solutions.Q853S.Q791.SealCKey
/-!
# q791 `seal_c_chacha`: the Poly1305 key and `CRYPTO_poly1305_init` (0x1003d44 → 0x1003d7c)

`keyC`: from `AtM`, the key pointer goes to `[88]`, `x24` = nonce, the 32 bytes at `sp + 0x300`
are zeroed and run through ChaCha20, and `CRYPTO_poly1305_init(sp + 0x70, sp + 0x300)` makes the
state at `sp + 0x70` hold the empty message (`K1`). The key bytes are secret and not tracked.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2
open Q791.OpenC (KR )

/-- The state at 0x1003d44. -/
structure AtM (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (W : Bool → State) : Prop where
  gen : Gen p s b2 W
  pc : ∀ b, (W b).pc = 0x1003d44#64
  loc : ∀ b, Loc p b2 (W b).mem
  x0 : ∀ b, (W b).regs.read 0#5 = p.q + 8#64
  x6 : ∀ b, (W b).regs.read 6#5 = p.nonce.1
  x19 : ∀ b, (W b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (W b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length

/-- After `CRYPTO_poly1305_init` (0x1003d7c). -/
structure K1 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  gen : GenB p s b2 X
  pc : ∀ b, (X b).pc = 0x1003d7c#64
  loc : ∀ b, Loc p b2 (X b).mem
  o88 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 88) = p.q + 8#64
  poly : ∀ b, PolyHolds PRep (qs b2) 0 (X b)
  x19 : ∀ b, (X b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (X b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (X b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length
  x24 : ∀ b, (X b).regs.read 24#5 = p.nonce.1
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

end Q791.SealC
end

section
-- module Solutions.Q853S.Q791.SealCAd
/-!
# q791 `seal_c_chacha`: the AD loop and its padding (0x1003d7c → 0x1003e00 / 0x1003e2c)

`AdI j`: at the loop's head (0x1003d88) with the first `j` AD chunks absorbed (`adPL p j` bytes).
`AdE`: after the loop (0x1003da8). `AD2 ml pcv`: at the scan (0x1003e00, some iovec) or the
empty path (0x1003e2c), `x4` = nonce, `ml` bytes absorbed.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2
open Q791.OpenC (KR av adLen adPL )

/-- The AD loop's head (0x1003d88): `j` chunks absorbed. -/
structure AdI (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (j : Nat)
    (X : Bool → State) : Prop where
  sb : SB p s b2 PRep (adPL p j) X
  pc : ∀ b, (X b).pc = 0x1003d88#64
  lt : j < p.adv.length
  x19 : ∀ b, (X b).regs.read 19#5 = p.advAt + BitVec.ofNat 64 (16 * j)
  x20 : ∀ b, (X b).regs.read 20#5 = p.advAt + BitVec.ofNat 64 (16 * p.adv.length)
  x21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (adPL p j)
  x22 : ∀ b, (X b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (X b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length
  x24 : ∀ b, (X b).regs.read 24#5 = p.nonce.1
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

/-- After the AD loop (0x1003da8). -/
structure AdE (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  sb : SB p s b2 PRep (adLen p) X
  pc : ∀ b, (X b).pc = 0x1003da8#64
  x21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (adLen p)
  x22 : ∀ b, (X b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (X b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length
  x24 : ∀ b, (X b).regs.read 24#5 = p.nonce.1
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

/-- After the AD (0x1003dc8 or at the scan / the empty path). -/
structure AD2 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml : Nat)
    (pcv : BitVec 64) (X : Bool → State) : Prop where
  sb : SB p s b2 PRep ml X
  pc : ∀ b, (X b).pc = pcv
  x22 : ∀ b, (X b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (X b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length
  x24 : ∀ b, (X b).regs.read 24#5 = p.nonce.1
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

/-- `AD2` with `x4` = nonce. -/
structure AD3 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml : Nat)
    (pcv : BitVec 64) (X : Bool → State) : Prop where
  ad : AD2 p s b2 PRep ml pcv X
  x4 : ∀ b, (X b).regs.read 4#5 = p.nonce.1

end Q791.SealC
end

section
-- module Solutions.Q853S.Q791.SealCScan
/-!
# q791 `seal_c_chacha`: the scan for the last nonempty iovec and the empty path

`scanSeg` (0x1003e00): from the last iovec backwards to the last nonempty one (`AtL L`, at
0x1003e5c), or, all lengths zero, to the empty path (0x1003e2c). `emptySeg`: the empty path,
`CRYPTO_chacha_20(0, 0, 0, key, nonce, 1)`, `update(st, 0, 0)`, `x19 = 0`, to `AtT`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2
open Q791.OpenC (KR iv Last )

/-- The last nonempty iovec found (0x1003e5c). -/
structure AtL (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml L : Nat)
    (X : Bool → State) : Prop where
  sb : SB p s b2 PRep ml X
  pc : ∀ b, (X b).pc = 0x1003e5c#64
  last : Last p L
  x8 : ∀ b, (X b).regs.read 8#5 = 0#64 - BitVec.ofNat 64 L
  x22 : ∀ b, (X b).regs.read 22#5 = p.iovAt
  x4 : ∀ b, (X b).regs.read 4#5 = p.nonce.1
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

/-- The scan loop's head (0x1003e14). -/
structure ScI (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml c : Nat)
    (X : Bool → State) : Prop where
  sb : SB p s b2 PRep ml X
  pc : ∀ b, (X b).pc = 0x1003e14#64
  lt : c < p.iov.length
  tail : ∀ j, c < j → j < p.iov.length → (iv p j).2.2 = 0
  x8 : ∀ b, (X b).regs.read 8#5 = 0#64 - BitVec.ofNat 64 c
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (24 * c + 16)
  x4 : ∀ b, (X b).regs.read 4#5 = p.nonce.1
  x22 : ∀ b, (X b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (X b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length
  x24 : ∀ b, (X b).regs.read 24#5 = p.nonce.1
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

end Q791.SealC
end

section
-- module Solutions.Q853S.Q791.SealCFirst
/-!
# q791 `seal_c_chacha`: the first iovec, the loop's dispatch and the last chunk

`AtH L c o` (0x1003ea0): the loop's head at iovec `c < L` (`L` the last nonempty iovec), offset `o`.
`NN L m e` (0x1003e90): the next chunk is iovec `m ≤ L` from offset `e`. `AtZ c o` (0x1004194): the
rest of iovec `c` from offset `o` is the last chunk, encrypted and absorbed directly (`finSeg`,
to `AtT`). `firstSeg`: from `AtL` (0x1003e5c) to `AtH L 0 0`, or to `AtZ 0 0` when `L = 0`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2
open Q791.OpenC (KR iv Last w32 )

/-- The loop's head (0x1003ea0): iovec `c < L` at offset `o`. -/
structure AtH (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L c o : Nat)
    (X : Bool → State) : Prop where
  sl : ∃ ml, SL p s b2 PRep ml X
  pc : ∀ b, (X b).pc = 0x1003ea0#64
  last : Last p L
  cL : c < L
  o_le : o ≤ (iv p c).2.2
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p c).2.1 + BitVec.ofNat 64 o
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p c).1 + BitVec.ofNat 64 o
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x25 : ∀ b, (X b).regs.read 25#5 = p.iovAt + BitVec.ofNat 64 (24 * (c + 1))
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - c)
  x4 : ∀ b, (X b).regs.read 4#5 = p.nonce.1
  x22 : (X false).regs.read 22#5 = (X true).regs.read 22#5
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5

/-- The next chunk (0x1003e90): iovec `m ≤ L` from offset `e`. -/
structure NN (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (L m e : Nat)
    (X : Bool → State) : Prop where
  sl : ∃ ml, SL p s b2 PRep ml X
  pc : ∀ b, (X b).pc = 0x1003e90#64
  last : Last p L
  mL : m ≤ L
  e_le : e ≤ (iv p m).2.2
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p m).2.1 + BitVec.ofNat 64 e
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p m).1 + BitVec.ofNat 64 e
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p m).2.2 - e)
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  x22 : (X false).regs.read 22#5 = (X true).regs.read 22#5
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5

/-- The last chunk (0x1004194): the rest of iovec `c` from offset `o`. -/
structure AtZ (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (c o : Nat)
    (X : Bool → State) : Prop where
  sb : ∃ ml, SB p s b2 PRep ml X
  pc : ∀ b, (X b).pc = 0x1004194#64
  c_lt : c < p.iov.length
  o_le : o ≤ (iv p c).2.2
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p c).2.1 + BitVec.ofNat 64 o
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p c).1 + BitVec.ofNat 64 o
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x4 : ∀ b, (X b).regs.read 4#5 = p.nonce.1
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen
  x22 : (X false).regs.read 22#5 = (X true).regs.read 22#5
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5

end Q791.SealC
end

section
-- module Solutions.Q853S.Q791.SealCGath
/-!
# q791 `seal_c_chacha`: the gather of a 64-byte block into the bounce buffer (0x1003f00-0x1003fc0)

The port of `OpenC`'s gather (0x1004598-0x1004658, shifted by `-0x698`, registers `x23..x27`
renamed `x22..x26`, the rest's slot `[96]` now `[56]`, the count's `[88]` now `[72]`). The head
left `r = ℓ_c - o` bytes (`0 < r < 64`) of iovec `c` at the position `T`. The gather copies them,
then whole iovecs, into the bounce buffer at `sp + 768`, until 64 bytes are gathered (`B64`) or the
iovecs run out (`LBE`). Only the lockstep and the footprints are tracked, not the bytes.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2
open Q791.OpenC (KR iv Last pre ctLen
  zb w32 )

/-- What the gather keeps: the head's iovec `c`, offset `o`, and its registers. -/
structure GK (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml L c o T : Nat)
    (X : Bool → State) : Prop where
  sl : SL p s b2 PRep ml X
  last : Last p L
  cL : c < L
  hT : T = pre p c + o
  o_lt : o < (iv p c).2.2
  r64 : (iv p c).2.2 - o < 64
  x14 : ∀ b, (X b).regs.read 14#5 = BitVec.ofNat 64 64
  x15 : ∀ b, (X b).regs.read 15#5 = sp3 b2 + BitVec.ofNat 64 768
  x25 : ∀ b, (X b).regs.read 25#5 = p.iovAt + BitVec.ofNat 64 (24 * (c + 1))
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x28 : ∀ b, (X b).regs.read 28#5 = (iv p c).1 + BitVec.ofNat 64 o
  x22 : (X false).regs.read 22#5 = (X true).regs.read 22#5
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  o72 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 72) = BitVec.ofNat 64 (L - c)

/-- The gather loop's head (0x1003f18): `f` bytes gathered, `n` to copy from iovec `j` at `i0`. -/
structure GL (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml L c o T : Nat)
    (f j i0 n : Nat) (X : Bool → State) : Prop where
  gk : GK p s b2 PRep ml L c o T X
  pc : ∀ b, (X b).pc = 0x1003f18#64
  cj : c ≤ j
  jL : j ≤ L
  hpos : T + f = pre p j + i0
  hfull : i0 + n = (iv p j).2.2
  hfn : f + n ≤ 64
  pos : 0 < f + n
  x17 : ∀ b, (X b).regs.read 17#5 = BitVec.ofNat 64 n
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 f
  x13 : ∀ b, (X b).regs.read 13#5 = BitVec.ofNat 64 f
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p j).2.1 + BitVec.ofNat 64 i0
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - j)
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 f

/-- After copying iovec `j` (0x1003f40): `g` bytes gathered, `f` before it. -/
structure GJ (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml L c o T : Nat)
    (f g j : Nat) (X : Bool → State) : Prop where
  gk : GK p s b2 PRep ml L c o T X
  pc : ∀ b, (X b).pc = 0x1003f40#64
  cj : c ≤ j
  jL : j ≤ L
  hpos : T + g = pre p (j + 1)
  fg : f ≤ g
  g0 : 0 < g
  g64 : g ≤ 64
  x12 : ∀ b, (X b).regs.read 12#5 = BitVec.ofNat 64 f
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (g - f)
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - j)
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 f

/-- A full block gathered (0x1003fa8): `g` bytes before iovec `m`, `64 - g` of it after. -/
structure G40 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml L c o T : Nat)
    (g m : Nat) (X : Bool → State) : Prop where
  gk : GK p s b2 PRep ml L c o T X
  pc : ∀ b, (X b).pc = 0x1003fa8#64
  cm : c < m
  mL : m ≤ L
  hpos : T + g = pre p m
  g64 : g ≤ 64
  lt : 64 - g < (iv p m).2.2
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 g
  x11 : ∀ b, (X b).regs.read 11#5 = BitVec.ofNat 64 (64 - g)
  x10 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 ((iv p m).2.2 - (64 - g))
  x16 : ∀ b, (X b).regs.read 16#5 = (iv p m).1
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p m).2.1
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)

/-- The bounce of a full block (0x1003fe4): the gather stopped at offset `e` of iovec `m`. -/
structure B64 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml L c o T : Nat)
    (m e : Nat) (X : Bool → State) : Prop where
  gk : GK p s b2 PRep ml L c o T X
  pc : ∀ b, (X b).pc = 0x1003fe4#64
  cm : c < m
  mL : m ≤ L
  hpos : T + 64 = pre p m + e
  lt : e < (iv p m).2.2
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 64
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p m).2.1 + BitVec.ofNat 64 e
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p m).1 + BitVec.ofNat 64 e
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 ((iv p m).2.2 - e)
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 64

/-- The last bounce (0x10040f0): the ciphertext ends `g` bytes after `T`. -/
structure LBE (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml L c o T : Nat)
    (g : Nat) (X : Bool → State) : Prop where
  gk : GK p s b2 PRep ml L c o T X
  pc : ∀ b, (X b).pc = 0x10040f0#64
  hpos : T + g = ctLen p
  g0 : 0 < g
  g64 : g ≤ 64
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 g
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 g

end Q791.SealC
end

section
-- module Solutions.Q853S.Q791.SealCHead
/-!
# q791 `seal_c_chacha`: the loop's head (0x1003ea0-0x1003f14)

`headBlocks`: from `AtH`, the whole 64-byte blocks of the rest of iovec `c` are encrypted in
place (`chaIov`) and absorbed (`updIov`), to `H8` (0x1003ef4) with fewer than 64 bytes left.
`h8Step`: none left, the next iovec (to `NN`); else the gather starts (to `GL`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2
open Q791.OpenC (KR iv Last pre ctLen
  zb w32 )

/-- At 0x1003ef4: iovec `c` is consumed up to `o`, with fewer than 64 bytes left. -/
structure H8 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml L c o : Nat)
    (X : Bool → State) : Prop where
  sl : SL p s b2 PRep ml X
  pc : ∀ b, (X b).pc = 0x1003ef4#64
  last : Last p L
  cL : c < L
  o_le : o ≤ (iv p c).2.2
  r64 : (iv p c).2.2 - o < 64
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x28 : ∀ b, (X b).regs.read 28#5 = (iv p c).1 + BitVec.ofNat 64 o
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p c).2.1 + BitVec.ofNat 64 o
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - c)
  x25 : ∀ b, (X b).regs.read 25#5 = p.iovAt + BitVec.ofNat 64 (24 * (c + 1))
  x22 : (X false).regs.read 22#5 = (X true).regs.read 22#5
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  o72 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 72) = BitVec.ofNat 64 (L - c)

end Q791.SealC
end

section
-- module Solutions.Q853S.Q791.SealCScat
/-!
# q791 `seal_c_chacha`: the scatter of a bounced block, and the return to the next chunk

The port of `OpenC`'s scatter (0x10046d8-0x100471c, shifted by `-0x694`; registers
`x23 x27 x22 x28 x24 x26` renamed `x22 x26 x28 x27 x23 x25`).
`BK`: what the bounce of a full block keeps (the iovec `m` and offset `e` where the gather
stopped, in `x19`, `x20`, `x24`, `[sp, #80]`, `[sp, #56]`; the counter and position saved at
`[sp, #40]`, equal in both runs). `SC`: the scatter loop (0x1004044), at iovec `j` from offset
`i`, `u` bytes of the block done. At the end (0x1003e88): `NN` for iovec `m` from `e`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2
open Q791.OpenC (KR iv Last pre ctLen
  zb w32 )

/-- What the bounce of a full block keeps. -/
structure BK (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml L c o T m e : Nat)
    (X : Bool → State) : Prop where
  sl : SL p s b2 PRep ml X
  last : Last p L
  cL : c < L
  hT : T = pre p c + o
  o_lt : o < (iv p c).2.2
  cm : c < m
  mL : m ≤ L
  hpos : T + 64 = pre p m + e
  e_lt : e < (iv p m).2.2
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p m).2.1 + BitVec.ofNat 64 e
  o40 : (X false).mem.read64 (sp3 b2 + BitVec.ofNat 64 40) =
    (X true).mem.read64 (sp3 b2 + BitVec.ofNat 64 40)
  o48 : (X false).mem.read64 (sp3 b2 + BitVec.ofNat 64 48) =
    (X true).mem.read64 (sp3 b2 + BitVec.ofNat 64 48)
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p m).1 + BitVec.ofNat 64 e
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 ((iv p m).2.2 - e)

/-- The scatter loop (0x1004044): iovec `j` from offset `i`; `x8 = a8` points at its output
pointer (the frame slot `[sp, #688]` for the head's iovec `c`). -/
structure SC (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml L c o T m e : Nat)
    (j i u : Nat) (a8 : BitVec 64) (X : Bool → State) : Prop where
  bk : BK p s b2 PRep ml L c o T m e X
  pc : ∀ b, (X b).pc = 0x1004044#64
  cj : c ≤ j
  jm : j ≤ m
  hj : (j = c ∧ i = o ∧ a8 = sp3 b2 + BitVec.ofNat 64 688 ∧
      ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 688) = (iv p c).1 + BitVec.ofNat 64 o) ∨
    (c < j ∧ i = 0 ∧ a8 = p.iovAt + BitVec.ofNat 64 (24 * j))
  i_le : i ≤ (iv p j).2.2
  hu : T + u = pre p j + i
  u64 : u < 64
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 (64 - u)
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p j).2.2 - i)
  x8 : ∀ b, (X b).regs.read 8#5 = a8
  x27 : ∀ b, (X b).regs.read 27#5 = sp3 b2 + BitVec.ofNat 64 (704 + u)
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)
  x25 : ∀ b, (X b).regs.read 25#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - j)

end Q791.SealC
end

section
-- module Solutions.Q853S.Q791.SealCLast
/-!
# q791 `seal_c_chacha`: the last bounce (0x10040f0-0x1004188)

The input ends `g` bytes after the block start `T`: they are encrypted into `sp + 704` and
absorbed, then scattered (`S2`, 0x1004144) into the outputs; `x25 = [sp, #32]` (`tag_len`) and
the tag computation starts (`AtT`, 0x10041c0) with `x19 = x23 + g`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2
open Q791.OpenC (KR iv Last pre ctLen zb w32 cmpwPS )

/-- The last scatter loop (0x1004144): iovec `j` from offset `i`, `u` of the `g` bytes done. -/
structure S2 (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (PRep : PolyRep) (ml L c o T g : Nat)
    (j i u : Nat) (a8 : BitVec 64) (X : Bool → State) : Prop where
  sl : SL p s b2 PRep ml X
  pc : ∀ b, (X b).pc = 0x1004144#64
  last : Last p L
  cj : c ≤ j
  jL : j ≤ L
  hj : (j = c ∧ i = o ∧ a8 = sp3 b2 + BitVec.ofNat 64 696 ∧
      ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 696) = (iv p c).1 + BitVec.ofNat 64 o) ∨
    (c < j ∧ i = 0 ∧ a8 = p.iovAt + BitVec.ofNat 64 (24 * j))
  i_le : i ≤ (iv p j).2.2
  hu : T + u = pre p j + i
  ug : u < g
  hg : T + g = ctLen p
  g64 : g ≤ 64
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 (g - u)
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p j).2.2 - i)
  x8 : ∀ b, (X b).regs.read 8#5 = a8
  x22 : ∀ b, (X b).regs.read 22#5 = sp3 b2 + BitVec.ofNat 64 (704 + u)
  x20 : ∀ b, (X b).regs.read 20#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)
  x25 : ∀ b, (X b).regs.read 25#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x28 : ∀ b, (X b).regs.read 28#5 = BitVec.ofNat 64 (L - j)
  x19 : (X false).regs.read 19#5 = (X true).regs.read 19#5

end Q791.SealC
end

section
-- module Solutions.Q853S.Q791.Assemble
/-!
# q791: the ChaCha20 methods' `CtCallOut`s (M13/M14 at `ae = .chacha`)

`Q789.ctCallOut_of_nruns` gives two admissible entry states `s₁ s₂`; the pair
`S b = cond b s₂ s₁` meets every slice's hypotheses, and a case split on public conditions of `p`
picks the slice. Its `Reach k S S Q` (the `sp` side condition being trivial) gives the runs.
-/

open Arm64 ChachaPolyCt

namespace Q791.Assemble

/-- The pair of entry states. -/
noncomputable abbrev pair (s₁ s₂ : State) : Bool → State := fun b => cond b s₂ s₁

end Q791.Assemble
end

section
-- module Solutions.Q853S.Q791.GOpenBase
/-!
# q791 generic open framework: the static's entry (`StaticPre`) and return (`StaticOut`)

Both open methods call the same static `chacha20_poly1305_openv_detached` (0x100429c): the
ChaCha20 method from a 48-byte frame (`aead_chacha20_poly1305_openv_detached`, 0x1003b34), the
XChaCha20 method from a 160-byte frame after deriving the HChaCha20 subkey and the 12-byte nonce
(`aead_xchacha20_poly1305_openv_detached`, 0x1004950). The static's paths are stated once, from
the static's entry pair `T` to its return pair `U`, generic in the wrapper:

* `s` the method's entry pair (the stop of the runs, `ApiPre`, the secrets and the stack);
* `b2` the static's frame base (its `x29`), `(T b).sp = b2 + 96`, `(s b).sp = b2 + fs`
  (`fs = 144` for ChaCha20, `256` for XChaCha20);
* `K`, `N` the key (32 bytes) and nonce (12 bytes) pointers the static receives in `x0`, `x3`;
* `R` the return address in `(T b).x30` (0x1003b58 / 0x10049d8).

A static slice proves `Reach k s T Q` from `StaticPre … T` and the continuation
`∀ U, StaticOut … U → Reach k s U Q`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpen

open Q789 Q789.SealErr Q791.OpenErr

/-- The secrets at the static's entry: the caller's, the caller-saved registers `x7`–`x18`, the
SIMD/FP registers except the low halves of `v8`–`v15`, the flags, and the stack below `top` (the
method's entry `sp`, which holds the wrapper's frame: for XChaCha20 the secret subkey). -/
noncomputable def secT (p : ApiArgs) (top : BitVec 64) : Secrets :=
  Secrets.afterCall p.sec (fun i => i.toNat ≤ 6) (stackBelow p.stackLo top)

/-- The open verdict, with the ChaCha20-Poly1305 key and nonce read at `K`, `N` from `m` and the
additional data, ciphertext and tag read from `m0` (the method's entry memory). -/
noncomputable def VerdictT (p : ApiArgs) (m0 m : Memory) (K N : BitVec 64) : Prop :=
  p.tag.2 = p.tagLen ∧ (p.iov.map fun v => v.2.2).sum < callLimit ∧
    (ChachaPolyBoringssl.aeadTag (readBytes m K 32) (readBytes m N 12)
      (p.adv.map (bufBytes m0)).flatten ((p.iov.map fun v => bufBytes m0 v.inBuf).flatten)).take
        p.tagLen = bufBytes m0 p.tag

/-- The static's entry (0x100429c), reached from the method's entry pair `s`. -/
structure StaticPre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s T : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N R : BitVec 64) : Prop where
  -- the method's entry
  api : ∀ b, ApiPre HInv EInv env p (glueOpenShape p) (s b)
  glue : ∀ b, GluePre p (s b)
  envOk : ∀ b, EnvOk (s b)
  dit : ∀ b, (s b).dit = true
  ra : ∀ b, RA ((s b).regs.read 30)
  lowS : LowEq p.sec (s false) (s true)
  spS : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 fs
  -- the frame
  fs120 : 120 ≤ fs
  fsle : fs ≤ 512
  al : b2.toNat % 16 = 0
  lo : p.stackLo.toNat + glueStackNeed ≤ b2.toNat + fs
  h48 : b2.toNat + fs ≤ 2 ^ 48
  -- the static's entry
  good : Good T
  il : ∀ b, ImageLoaded (T b)
  pc : ∀ b, (T b).pc = 0x100429c#64
  sp : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96
  x0 : ∀ b, (T b).regs.read 0#5 = K
  x1 : ∀ b, (T b).regs.read 1#5 = p.iovAt
  x2 : ∀ b, (T b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length
  x3 : ∀ b, (T b).regs.read 3#5 = N
  x4 : ∀ b, (T b).regs.read 4#5 = BitVec.ofNat 64 12
  x5 : ∀ b, (T b).regs.read 5#5 = p.tag.1
  x6 : ∀ b, (T b).regs.read 6#5 = BitVec.ofNat 64 p.tag.2
  x30 : ∀ b, (T b).regs.read 30#5 = R
  /-- The stack arguments: the AD array, its length, the tag length. -/
  a0 : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 96) = p.advAt
  a8 : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 104) = BitVec.ofNat 64 p.adv.length
  a16 : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 112) = BitVec.ofNat 64 p.tagLen
  /-- Only the stack below the method's entry `sp` was written since the method's entry. -/
  mem : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs)) (s b).mem (T b).mem
  os : ∀ b, (T b).os = (s b).os
  tp : ∀ b, (T b).tpidrEl0 = (s b).tpidrEl0
  lowT : LowEq (secT p (b2 + BitVec.ofNat 64 fs)) (T false) (T true)
  /-- The key and nonce bytes: in the wrapper's frame (above the static's frame) or outside the
  method's write set, readable, below `2^48`. -/
  kn : ∀ b a, (InBuf (K, 32) a ∨ InBuf (N, 12) a) →
    (InRange (b2 + BitVec.ofNat 64 96) (fs - 96) a ∨ ¬ GW p (glueOpenShape p) (s b) a) ∧
      IsReadable (T b).mem a
  kb : K.toNat + 32 ≤ 2 ^ 48 ∧ N.toNat + 12 ≤ 2 ^ 48
  /-- The verdict. -/
  ok : ∀ b, p.ok = true ↔ VerdictT p (s b).mem (T b).mem K N

/-- What the method's stop obligations need of a state `U` at the static's return: any `V` with
`U`'s memory, OS state and thread pointer that returns to the method's caller (`AbiReturn`) meets
`ApiPost` (with the public output `w`), `ObjKept` and `EnvKept`. -/
noncomputable def ApiAt (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s0 U : State) (w : Live × List (BitVec 32)) : Prop :=
  ∀ V : State, V.mem = U.mem → V.os = U.os → V.tpidrEl0 = U.tpidrEl0 → AbiReturn s0 V →
    EnvKept s0 V ∧ ApiPost HInv EInv env p (glueOpenShape p) [] w s0 V ∧ ObjKept p.q s0 V

/-- The static's return (at `R`, `sp` back at the static's entry `sp`). -/
structure StaticOut (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s T : Bool → State) (b2 : BitVec 64) (fs : Nat) (R : BitVec 64) (U : Bool → State) :
    Prop where
  good : Good U
  il : ∀ b, ImageLoaded (U b)
  pc : ∀ b, (U b).pc = R
  sp : ∀ b, (U b).sp = (T b).sp
  /-- The callee-saved registers, `x29` and `x30` restored. -/
  hi : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 → (U b).regs.read i = (T b).regs.read i
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((U b).vregs.read i).extractLsb' 0 64 = ((T b).vregs.read i).extractLsb' 0 64
  /-- The result is the public verdict. -/
  ret : ∀ b, retInt (U b) = boolInt p.ok
  /-- The wrapper's frame (above the static's entry `sp`) is untouched. -/
  frame : ∀ b a, InRange (b2 + BitVec.ofNat 64 96) (fs - 96) a →
    (U b).mem.read8 a = (T b).mem.read8 a ∧ (U b).mem.perm a = (T b).mem.perm a ∧
      (U b).mem.vmMeta a = (T b).mem.vmMeta a
  /-- The two runs agree outside the method's output secrets. -/
  low : LowEq (apiSecOut p (glueOpenShape p) (fun _ => False) (s false)) (U false) (U true)
  api : ∃ w, ∀ b, ApiAt HInv EInv env p (s b) (U b) w

/-- A static slice: from `StaticPre` at `T`, for every continuation from `StaticOut`. -/
noncomputable def StaticSlice (k : State → State) (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s T : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N R : BitVec 64) : Prop :=
  StaticPre HInv EInv env p s T b2 fs K N R →
    ∀ Q : (Bool → State) → Prop,
      (∀ U, StaticOut HInv EInv env p s T b2 fs R U → Reach k s U Q) → Reach k s T Q

end Q791.GOpen
end

section
-- module Solutions.Q853S.Q791.GOpenErrPre
/-!
# q791 generic open: the static's prologue (0x100429c to `cmp x4, #12` at 0x10042c0)

```
0x100429c  stp  x29, x30, [sp, #-96]!
0x10042a0  sub  x9, sp, #0x360
0x10042a4  stp  x28, x27, [sp, #16]
0x10042a8  mov  x29, sp
0x10042ac  stp  x26, x25, [sp, #32]
0x10042b0  stp  x24, x23, [sp, #48]
0x10042b4  stp  x22, x21, [sp, #64]
0x10042b8  stp  x20, x19, [sp, #80]
0x10042bc  and  sp, x9, #0xffffffffffffffc0
```

The static half of `Q791.OpenErr.prologue`, from the static's entry pair `T` (`sp = b2 + 96`),
the frame slots holding `T`'s registers (`GSlots`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpen

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr

/-- The static's frame slots at `b2 + o` after its prologue from `t`, and the tag-length stack
argument at `b2 + 112`. -/
structure GSlots (t : State) (b2 : BitVec 64) (tl : Nat) (m : Memory) : Prop where
  o0 : m.read64 (b2 + BitVec.ofNat 64 0) = t.regs.read 29#5
  o8 : m.read64 (b2 + BitVec.ofNat 64 8) = t.regs.read 30#5
  o16 : m.read64 (b2 + BitVec.ofNat 64 16) = t.regs.read 28#5
  o24 : m.read64 (b2 + BitVec.ofNat 64 24) = t.regs.read 27#5
  o32 : m.read64 (b2 + BitVec.ofNat 64 32) = t.regs.read 26#5
  o40 : m.read64 (b2 + BitVec.ofNat 64 40) = t.regs.read 25#5
  o48 : m.read64 (b2 + BitVec.ofNat 64 48) = t.regs.read 24#5
  o56 : m.read64 (b2 + BitVec.ofNat 64 56) = t.regs.read 23#5
  o64 : m.read64 (b2 + BitVec.ofNat 64 64) = t.regs.read 22#5
  o72 : m.read64 (b2 + BitVec.ofNat 64 72) = t.regs.read 21#5
  o80 : m.read64 (b2 + BitVec.ofNat 64 80) = t.regs.read 20#5
  o88 : m.read64 (b2 + BitVec.ofNat 64 88) = t.regs.read 19#5
  o112 : m.read64 (b2 + BitVec.ofNat 64 112) = BitVec.ofNat 64 tl

/-- What holds between the static's prologue and the call to `ERR_put_error`, relative to the
static's entry pair `T` (`x19`, `x20`, `x24` may have been loaded). -/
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
  keep : ∀ b (i : BitVec 5), 21 ≤ i.toNat → i.toNat ≤ 28 → i ≠ 24#5 →
    (V b).regs.read i = (T b).regs.read i
  x29 : ∀ b, (V b).regs.read 29#5 = b2 + BitVec.ofNat 64 0
  mem : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 96)) (T b).mem (V b).mem
  slot : ∀ b, GSlots (T b) b2 tl (V b).mem
  x31 : ∀ b, (V b).regs.read 31#5 = (T b).regs.read 31#5

/-- At `cmp x4, #12` (0x10042c0). -/
structure GMid0 (T : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (V : Bool → State) : Prop where
  fr : GFr T lo b2 tl V
  pc : ∀ b, (V b).pc = 0x10042c0#64
  x1 : ∀ b, (V b).regs.read 1#5 = (T b).regs.read 1#5
  x2 : ∀ b, (V b).regs.read 2#5 = (T b).regs.read 2#5
  x4 : ∀ b, (V b).regs.read 4#5 = (T b).regs.read 4#5
  x6 : ∀ b, (V b).regs.read 6#5 = (T b).regs.read 6#5

end Q791.GOpen
end

section
-- module Solutions.Q853S.Q791.GOpenErrPath
/-!
# q791 generic open: from the static's checks to `bl ERR_put_error` (0x1004838)

`Q791.OpenErr.path_tag_big`/`tail3` relative to the static's entry pair `T`: with `nonce_len = 12`,
`in_tag_len ≠ tag_len` (`ERR_put_error(30, 0, 101, file, 270)`) or the iovec lengths summing to at
least `2^38 - 64` (`ERR_put_error(30, 0, 117, file, 282)`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpen

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr

/-- At the call `bl ERR_put_error` (0x1004f38 entered, return 0x100483c). -/
structure GAtPut (T : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (reason line : Nat)
    (U : Bool → State) : Prop where
  fr : GFr T lo b2 tl U
  pc : ∀ b, (U b).pc = 0x1004f38#64
  x0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 30
  x1 : ∀ b, (U b).regs.read 1#5 = 0#64
  x2 : ∀ b, (U b).regs.read 2#5 = BitVec.ofNat 64 reason
  x3 : ∀ b, (U b).regs.read 3#5 = 0x10002c6#64
  x4 : ∀ b, (U b).regs.read 4#5 = BitVec.ofNat 64 line
  x30 : ∀ b, (U b).regs.read 30#5 = 0x100483c#64

end Q791.GOpen
end

section
-- module Solutions.Q853S.Q791.GOpenErrPost
/-!
# q791 generic open: from `ERR_put_error`'s return (0x100483c) to the static's return

```
0x100483c  mov  w0, wzr
0x1004840  mov  sp, x29
0x1004844  ldp  x20, x19, [sp, #80]
0x1004848  ldp  x22, x21, [sp, #64]
0x100484c  ldp  x24, x23, [sp, #48]
0x1004850  ldp  x26, x25, [sp, #32]
0x1004854  ldp  x28, x27, [sp, #16]
0x1004858  ldp  x29, x30, [sp], #96
0x100485c  ret
```
The static half of `Q791.OpenErr.epilogue`, from the put's return pair `T` to the static's return
(at the static's entry `x30`), the frame slots holding the static's entry pair `T0`'s registers.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpen

open Q789 Q789.SealErr Q791.OpenErr

/-- The state at the static's return, from the put's return pair `T` and the static's entry pair
`T0`. -/
structure GFin (T0 T : Bool → State) (b2 : BitVec 64) (U : Bool → State) : Prop where
  mem : ∀ b, (U b).mem = (T b).mem
  st : ∀ b, (U b).status = (T b).status
  vregs : ∀ b, (U b).vregs = (T b).vregs
  tp : ∀ b, (U b).tpidrEl0 = (T b).tpidrEl0
  fpsr : ∀ b, (U b).fpsr = (T b).fpsr
  dit : ∀ b, (U b).dit = (T b).dit
  excl : ∀ b, (U b).exclFails = (T b).exclFails
  os : ∀ b, (U b).os = (T b).os
  sp : ∀ b, (U b).sp = b2 + BitVec.ofNat 64 96
  pc : ∀ b, (U b).pc = (T0 b).regs.read 30#5
  x31 : ∀ b, (U b).regs.read 31#5 = (T b).regs.read 31#5
  x0 : ∀ b, (U b).regs.read 0#5 = 0#64
  lo : ∀ b (i : BitVec 5), 1 ≤ i.toNat → i.toNat ≤ 18 → (U b).regs.read i = (T b).regs.read i
  hi : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 → (U b).regs.read i = (T0 b).regs.read i

end Q791.GOpen
end

section
-- module Solutions.Q853S.Q791.GOpenErr
/-!
# q791 generic open: the static's error paths with a 12-byte nonce (a `StaticSlice`)

From the static's entry pair `T` (`StaticPre`): the static's prologue (`gprologue`), the checks
with `nonce_len = 12` and `in_tag_len ≠ tag_len` or the iovec lengths summing to at least
`2^38 - 64` (`gpath_tag_big`), `ERR_put_error` (`reach_call` with `ErrOk.put`), and the static's
epilogue (`gepilogue`) to its return at `R` with `w0 = 0`, where `StaticOut` holds. The verdict is
false on these paths (`StaticPre.ok`), so `0 = boolInt p.ok`. A generic copy of the static part of
`Q791.OpenErr.open_err_chacha`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpen

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr

/-- The secrets at the call to `ERR_put_error`: the caller's, the scratch registers `x5`–`x20`,
`x24`, the SIMD/FP registers except the low halves of `v8`–`v15`, the flags, and the stack below
`top` (the method's entry `sp`). -/
noncomputable def secG (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i ∨ (5 ≤ i.toNat ∧ i.toNat ≤ 20) ∨ i = 24#5
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ stackBelow p.stackLo top a

end Q791.GOpen
end

section
-- module Solutions.Q853S.Q791.GOpenAsm1Base
/-!
# q791 generic `static_asm1`: the invariant of the assembly-kernel path, leaf calls

The generic (wrapper-parametric) copy of `Q791.OpenAsm1.OHyp`/`OGen`/`oreach_leaf`. The data:
the method's entry pair `s`, the static's entry pair `E` (`StaticPre`'s `T`), the static's frame
base `b2`, the wrapper's frame size `fs` (`(s b).sp = b2 + fs`).

Edits against the ChaCha20 copy: the frame slots hold `E`'s registers (`GSlots (E b)`) and the
wrapper's frame `[b2 + 96, b2 + fs)` keeps `E`'s bytes (`FSl`); the `v8`–`v15` low halves are
`E`'s; the region written by the static's own stores is `GW ∧ ¬ InRange b2 fs` (`AGA`); the
static's stack writes lie below its entry `sp = b2 + 96`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GOpen
open Q791.OpenErr (RA )

/-- The static's frame slots and the wrapper's frame bytes, against the static's entry `t`. -/
structure FSl (t : State) (b2 : BitVec 64) (fs tl : Nat) (m : Memory) : Prop where
  sl : GSlots t b2 tl m
  fr : ∀ a, InRange (b2 + BitVec.ofNat 64 96) (fs - 96) a → m.read8 a = t.mem.read8 a

/-- Facts about the method's and the static's entry states. -/
structure AHyp (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) : Prop where
  sp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 fs
  ra : ∀ b, RA ((s b).regs.read 30)
  al : b2.toNat % 16 = 0
  lo : p.stackLo.toNat + 24064 ≤ b2.toNat
  fs120 : 120 ≤ fs
  fsle : fs ≤ 512
  h48 : b2.toNat + fs ≤ 2 ^ 48
  env : ∀ b, EnvOk (s b)
  stkF : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a → IsRw (s b).mem a ∧ ¬ InImage a
  gwI : ∀ b a, GW p (glueOpenShape p) (s b) a → ¬ InImage a
  low : LowEq p.sec (s false) (s true)
  lowT : LowEq (secT p (b2 + BitVec.ofNat 64 fs)) (E false) (E true)
  tmem : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs)) (s b).mem (E b).mem
  tos : ∀ b, (E b).os = (s b).os
  ttp : ∀ b, (E b).tpidrEl0 = (s b).tpidrEl0

/-- What every state of the path keeps. -/
structure AGen (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (X : Bool → State) :
    Prop where
  good : Good X
  il : ∀ b, ImageLoaded (X b)
  sp : ∀ b, (X b).sp = sp3 b2
  mem : ∀ b, Wrote (GW p (glueOpenShape p) (s b)) (s b).mem (X b).mem
  os : ∀ b, (X b).os = (s b).os
  tp : ∀ b, (X b).tpidrEl0 = (s b).tpidrEl0
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((X b).vregs.read i).extractLsb' 0 64 = ((E b).vregs.read i).extractLsb' 0 64
  fpsr : (X false).fpsr = (X true).fpsr
  excl : (X false).exclFails = (X true).exclFails
  x31 : ¬ p.sec.regs 31 → (X false).regs.read 31 = (X true).regs.read 31
  slot : ∀ b, FSl (E b) b2 fs p.tagLen (X b).mem
  x29 : ∀ b, (X b).regs.read 29#5 = b2 + BitVec.ofNat 64 0
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat}

/-- The write set of the static's own stores. -/
noncomputable abbrev AGA (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (fs : Nat) (b : Bool)
    (a : BitVec 64) : Prop :=
  GW p (glueOpenShape p) (s b) a ∧ ¬ InRange b2 fs a

end

end Q791.GOpenAsm1
end

section
-- module Solutions.Q853S.Q791.GOpenAsm1Pre
/-!
# q791 generic `static_asm1`: the static's prologue, remembering `x0`, `x3`, `x5`

A copy of `Q791.GOpen.gprologue` whose continuation also receives `x0` (the key pointer), `x3`
(the nonce pointer) and `x5` (the tag) of the static's entry (`AMid0`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GOpen

/-- `GMid0` with `x0`, `x3`, `x5`. -/
structure AMid0 (T : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (V : Bool → State) : Prop where
  m0 : GMid0 T lo b2 tl V
  x0 : ∀ b, (V b).regs.read 0#5 = (T b).regs.read 0#5
  x3 : ∀ b, (V b).regs.read 3#5 = (T b).regs.read 3#5
  x5 : ∀ b, (V b).regs.read 5#5 = (T b).regs.read 5#5

end Q791.GOpenAsm1
end

section
-- module Solutions.Q853S.Q791.GOpenAsm1KeyA
/-!
# q791 generic `static_asm1`: the key copy and the nonce `memmove`, no iovec (0x100436c → 0x100438c)

A copy of `Q791.OpenAsm1.keySegA` with the key at `K` and the nonce at `N` (`StaticPre`'s `x0`,
`x3`): their bytes are those of the static's entry `E`, because the static's stores so far lie
below its entry `sp` (`b2 + 96`) and `K`, `N` do not (`hkns`, `hns`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GOpen Q791.OpenAsm1
open Q791.OpenErr (RA )

/-- After the nonce copy, at `pcR`: the data block holds the key, a zero counter and the nonce,
as at the static's entry `E`. -/
structure AAtM (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64)
    (pcR : BitVec 64) (T : Bool → State) : Prop where
  gen : AGen p s E b2 fs T
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (E b).mem (T b).mem
  pc : ∀ b, (T b).pc = pcR
  o120 : ∀ b, (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  key : ∀ b, readBytes (T b).mem (sp3 b2 + BitVec.ofNat 64 640) 32 = readBytes (E b).mem K 32
  z672 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 672) 4
  non : ∀ b, readBytes (T b).mem (sp3 b2 + BitVec.ofNat 64 676) 12 = readBytes (E b).mem N 12
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length

end Q791.GOpenAsm1
end

section
-- module Solutions.Q853S.Q791.GOpenAsm1Kern
/-!
# q791 generic `static_asm1`: the kernel call (0x10043f0 → 0x100480c)

A copy of `Q791.OpenAsm1.kcallO`: after the kernel, the first 16 bytes of the data block hold
RFC 8439's tag over the AD and the ciphertext under the key at `K` and the nonce at `N`, all as at
the static's entry `E`; the given tag is unchanged. The method's buffers lie outside the stack
below the method's `sp` (`b2 + fs`), in particular outside the wrapper's frame.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GOpen Q791.OpenAsm1
open Q791.OpenErr (RA )

/-- After the kernel (0x100480c). -/
structure AAtK (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64)
    (inp : BitVec 64) (n : Nat)
    (ad : BitVec 64) (adLen : Nat) (T : Bool → State) : Prop where
  gen : AGen p s E b2 fs T
  pc : ∀ b, (T b).pc = 0x100480c#64
  o120 : ∀ b, (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  tagv : ∀ b, readBytes (T b).mem (sp3 b2 + BitVec.ofNat 64 640) 16 =
    ChachaPolyBoringssl.aeadTag (readBytes (E b).mem K 32) (readBytes (E b).mem N 12)
      (readBytes (E b).mem ad adLen) (readBytes (E b).mem inp n)
  tagk : ∀ b, readBytes (T b).mem p.tag.1 p.tagLen = readBytes (E b).mem p.tag.1 p.tagLen

end Q791.GOpenAsm1
end

section
-- module Solutions.Q853S.Q791.GOpenAsm1Args
/-!
# q791 generic `static_asm1`: the kernel's arguments (0x100438c / 0x10043dc → 0x10043f0)

A copy of `Q791.OpenAsm1.adSegO`/`argsA`/`argsB` on `AGen`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GOpen Q791.OpenAsm1
open Q791.OpenErr (RA )

/-- What the kernel call needs of its buffers. -/
structure AKIn (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (fs : Nat) (out inp : BitVec 64) (n : Nat)
    (ad : BitVec 64) (adLen : Nat) : Prop where
  hb : ∀ x ∈ [(inp, n), (ad, adLen), (out, n)], x.1.toNat + x.2 ≤ 2 ^ 48
  hns : ∀ x ∈ [(inp, n), (ad, adLen), (out, n)], ∀ a, InBuf x a →
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a
  hrd : ∀ b, ∀ x ∈ [(inp, n), (ad, adLen)], ∀ a, InBuf x a → IsReadable (s b).mem a
  hrw : ∀ b a, InBuf (out, n) a → IsRw (s b).mem a
  hgw : ∀ b a, InBuf (out, n) a → GW p (glueOpenShape p) (s b) a
  hsd : SameOrDisjoint (out, n) (inp, n)
  hn : n < 2 ^ 38 - 64
  hl : adLen < 2 ^ 63
  htb : p.tag.1.toNat + p.tagLen ≤ 2 ^ 48
  htg : ∀ a, InBuf (p.tag.1, p.tagLen) a →
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a ∧ ¬ InBuf (out, n) a

/-- The data-block facts the kernel call needs, kept by register-only steps. -/
structure ADB (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat)
    (K N : BitVec 64) (Z : Bool → State) : Prop where
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (E b).mem (Z b).mem
  o120 : ∀ b, (Z b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  key : ∀ b, readBytes (Z b).mem (sp3 b2 + BitVec.ofNat 64 640) 32 =
    readBytes (E b).mem K 32
  z672 : ∀ b, Zero (Z b).mem (sp3 b2 + BitVec.ofNat 64 672) 4
  non : ∀ b, readBytes (Z b).mem (sp3 b2 + BitVec.ofNat 64 676) 12 =
    readBytes (E b).mem N 12

end Q791.GOpenAsm1
end

section
-- module Solutions.Q853S.Q791.GOpenAsm1Epi
/-!
# q791 generic `static_asm1`: the static's epilogue from 0x1004840 (`w0` kept)

```
0x1004840  mov  sp, x29
0x1004844  ldp  x20, x19, [sp, #80]
...
0x1004858  ldp  x29, x30, [sp], #96
0x100485c  ret
```
A copy of `Q791.GOpen.gepilogue` without its first instruction (`mov w0, wzr`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q791.OpenErr Q791.GOpen

/-- The state at the static's return, from the put's return pair `T` and the static's entry pair
`T0`. -/
structure AFin (T0 T : Bool → State) (b2 : BitVec 64) (U : Bool → State) : Prop where
  mem : ∀ b, (U b).mem = (T b).mem
  st : ∀ b, (U b).status = (T b).status
  vregs : ∀ b, (U b).vregs = (T b).vregs
  tp : ∀ b, (U b).tpidrEl0 = (T b).tpidrEl0
  fpsr : ∀ b, (U b).fpsr = (T b).fpsr
  dit : ∀ b, (U b).dit = (T b).dit
  excl : ∀ b, (U b).exclFails = (T b).exclFails
  os : ∀ b, (U b).os = (T b).os
  sp : ∀ b, (U b).sp = b2 + BitVec.ofNat 64 96
  pc : ∀ b, (U b).pc = (T0 b).regs.read 30#5
  x31 : ∀ b, (U b).regs.read 31#5 = (T b).regs.read 31#5
  lo : ∀ b (i : BitVec 5), i.toNat ≤ 18 → (U b).regs.read i = (T b).regs.read i
  hi : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 → (U b).regs.read i = (T0 b).regs.read i

end Q791.GOpenAsm1
end

section
-- module Solutions.Q853S.Q791.GOpenAsm1Path
/-!
# q791 generic `static_asm1`: from the key load to the static's return

`ACtx` bundles what the segments use of `StaticPre` and the continuation. `averdict`: the
comparison's condition is `StaticPre.ok` (the key and nonce at `K`, `N` and the method's buffers,
all read at the static's entry `E`). `atailAll`: from the kernel's return, the tag comparison and
either return. `acaseA` (no iovec), `acaseB` (one iovec): from the key load to the end.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GOpen Q791.OpenAsm1
open Q791.OpenErr (RA )

/-- What the segments use: the static's entry facts and the continuation from its return. -/
structure ACtx (k : State → State) (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N R : BitVec 64)
    (Q : (Bool → State) → Prop) : Prop where
  H : AHyp p s E b2 fs
  C : StaticPre HInv EInv env p s E b2 fs K N R
  hcont : ∀ U, StaticOut HInv EInv env p s E b2 fs R U → Reach k s U Q
  h30 : ¬ p.sec.regs 30
  hreg7 : ∀ i : BitVec 5, i.toNat < 7 → ¬ p.sec.regs i
  hstkO : ∀ (b : Bool) a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a → env.others a
  htag : p.tag.2 = p.tagLen
  hsmall : (p.iov.map fun v => v.2.2).sum < callLimit
  hiov : p.iov.length ≤ 1
  hadv : p.adv.length ≤ 1
  htl16 : p.tagLen ≤ 16

end Q791.GOpenAsm1
end

section
-- module Solutions.Q853S.Q791.XOpenErrBP
/-!
# q791 Blueprint: M14 (`GlueOpenOk`), XChaCha20 method, the nonce-length error path

`aead_xchacha20_poly1305_openv_detached` (0x1004950) opens a 160-byte frame (`sub sp, sp, #0xa0`,
`x29`, `x30`, `x19`–`x26` saved), checks `nonce_len (x4) = 24` (`cmp x4, #0x18` at 0x1004954,
`b.ne 0x10049dc` at 0x1004970), and on failure calls `ERR_put_error(30, 0, 121, file, 354)`
(0x10049f4, return 0x10049f8), sets `w0 = 0` and returns through its epilogue. `OpenQ` (the stop's
obligations of `ctCallOut_of_nruns` for M14) is the ChaCha20 one: it does not mention the AEAD.
-/

open Arm64 ChachaPolyCt

namespace Q791

/-- The precondition of M14's `CtCallOut`, for the XChaCha20 method, at `s`. -/
noncomputable def XOpenPre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : State) : Prop :=
  EnvOk s ∧ s.dit = true ∧ s.sp.toNat % 16 = 0 ∧
    s.regs.read 30 ∈ returnSites (glueOpenAddr .xchacha) ∧
    (ApiPre HInv EInv env p (glueOpenShape p) s ∧ p.ae = .xchacha ∧ GluePre p s ∧
      glueOpenOk p s.mem = p.ok)

end Q791
end

section
-- module Solutions.Q853S.Q791.XOpenErrPre
/-!
# q791 XChaCha20 open, nonce-length error path: from the entry to `bl ERR_put_error`

```
0x1004950  sub  sp, sp, #0xa0
0x1004954  cmp  x4, #0x18
0x1004958  stp  x29, x30, [sp, #0x50]
0x100495c  add  x29, sp, #0x50
0x1004960  stp  x26, x25, [sp, #0x60]
0x1004964  stp  x24, x23, [sp, #0x70]
0x1004968  stp  x22, x21, [sp, #0x80]
0x100496c  stp  x20, x19, [sp, #0x90]
0x1004970  b.ne 0x10049dc
0x10049dc  nop; adr x3, 0x10002c6; mov w0, #30; mov w1, wzr; mov w2, #121; mov w4, #354
0x10049f4  bl   ERR_put_error
```

`b2` is the method's `sp` after `sub sp, sp, #0xa0` (the entry `sp` is `b2 + 160`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpenErr

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr

/-- The saved registers at `b2 + o`. -/
structure XSlots (s : State) (b2 : BitVec 64) (m : Memory) : Prop where
  o80 : m.read64 (b2 + BitVec.ofNat 64 80) = s.regs.read 29#5
  o88 : m.read64 (b2 + BitVec.ofNat 64 88) = s.regs.read 30#5
  o96 : m.read64 (b2 + BitVec.ofNat 64 96) = s.regs.read 26#5
  o104 : m.read64 (b2 + BitVec.ofNat 64 104) = s.regs.read 25#5
  o112 : m.read64 (b2 + BitVec.ofNat 64 112) = s.regs.read 24#5
  o120 : m.read64 (b2 + BitVec.ofNat 64 120) = s.regs.read 23#5
  o128 : m.read64 (b2 + BitVec.ofNat 64 128) = s.regs.read 22#5
  o136 : m.read64 (b2 + BitVec.ofNat 64 136) = s.regs.read 21#5
  o144 : m.read64 (b2 + BitVec.ofNat 64 144) = s.regs.read 20#5
  o152 : m.read64 (b2 + BitVec.ofNat 64 152) = s.regs.read 19#5

/-- At the call `bl ERR_put_error` (0x1004f38 entered, return 0x10049f8). -/
structure XPut (s : Bool → State) (lo b2 : BitVec 64) (U : Bool → State) : Prop where
  good : Good U
  il : ∀ b, ImageLoaded (U b)
  sp : ∀ b, (U b).sp = b2 + BitVec.ofNat 64 0
  st : ∀ b, (U b).status = (s b).status
  dit : ∀ b, (U b).dit = (s b).dit
  tp : ∀ b, (U b).tpidrEl0 = (s b).tpidrEl0
  fpsr : ∀ b, (U b).fpsr = (s b).fpsr
  excl : ∀ b, (U b).exclFails = (s b).exclFails
  os : ∀ b, (U b).os = (s b).os
  vregs : ∀ b, (U b).vregs = (s b).vregs
  keep : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i.toNat ≤ 28 → (U b).regs.read i = (s b).regs.read i
  x29 : ∀ b, (U b).regs.read 29#5 = b2 + BitVec.ofNat 64 80
  x31 : ∀ b, (U b).regs.read 31#5 = (s b).regs.read 31#5
  mem : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 160)) (s b).mem (U b).mem
  slot : ∀ b, XSlots (s b) b2 (U b).mem
  pc : ∀ b, (U b).pc = 0x1004f38#64
  x0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 30
  x1 : ∀ b, (U b).regs.read 1#5 = 0#64
  x2 : ∀ b, (U b).regs.read 2#5 = BitVec.ofNat 64 121
  x3 : ∀ b, (U b).regs.read 3#5 = 0x10002c6#64
  x4 : ∀ b, (U b).regs.read 4#5 = BitVec.ofNat 64 354
  x30 : ∀ b, (U b).regs.read 30#5 = 0x10049f8#64

end Q791.XOpenErr
end

section
-- module Solutions.Q853S.Q791.XOpenErr
/-!
# q791: `xopen_err_nonce`, the nonce-length error path of the XChaCha20 open method

The two runs execute the method's prologue and take the same branch on the public
`nonce_len ≠ 24` (`prologue`), call `ERR_put_error` (`reach_call` with `ErrOk.put`), and return
through the epilogue (`epilogue`) with `w0 = 0`. The verdict `glueOpenOk` is false for a nonce
that is not 24 bytes long (`xglueOpenOk_false`), so `p.ok = false` and the return value is
`boolInt p.ok`. A copy of `Q791.OpenErr.open_err_chacha` without the static function.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpenErr

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr

/-- The secrets at the call to `ERR_put_error`: the caller's, the flags, and the stack below the
method's entry `sp`. -/
noncomputable def secX (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i
  vlo := p.sec.vlo
  vhi := p.sec.vhi
  flags := True
  mem a := p.sec.mem a ∨ stackBelow p.stackLo top a

end Q791.XOpenErr
end

section
-- module Solutions.Q853S.Q791.XOpenPro1
/-!
# q791 XChaCha20 open, nonce length 24: from the method's entry to `bl CRYPTO_hchacha20`

```
0x1004950  sub  sp, sp, #0xa0
0x1004954  cmp  x4, #0x18
0x1004958  stp  x29, x30, [sp, #0x50]
0x100495c  add  x29, sp, #0x50
0x1004960  stp  x26, x25, [sp, #0x60]
0x1004964  stp  x24, x23, [sp, #0x70]
0x1004968  stp  x22, x21, [sp, #0x80]
0x100496c  stp  x20, x19, [sp, #0x90]
0x1004970  b.ne 0x10049dc                  (not taken: nonce_len = 24)
0x1004974  mov  x19, x0
0x1004978  ldp  x25, x24, [x29, #80]       (the AD span, stack arguments)
0x100497c  sub  x0, x29, #0x20
0x1004980  mov  x20, x1
0x1004984  add  x1, x19, #0x8
0x1004988  mov  x21, x2
0x100498c  mov  x2, x3
0x1004990  mov  x22, x6
0x1004994  mov  x23, x5
0x1004998  mov  x26, x3
0x100499c  bl   CRYPTO_hchacha20
```

All addresses relative to the static's frame base `b2`: the method's entry `sp` is `b2 + 256`,
its frame `[b2 + 96, b2 + 256)`, the saved registers at `b2 + 176 … b2 + 255` (`WSlots`), the
subkey buffer `[b2 + 144, b2 + 176)`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpen

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.SealAsm1 Q791.GOpen

/-- The wrapper's saved registers. -/
structure WSlots (s : State) (b2 : BitVec 64) (m : Memory) : Prop where
  o176 : m.read64 (b2 + BitVec.ofNat 64 176) = s.regs.read 29#5
  o184 : m.read64 (b2 + BitVec.ofNat 64 184) = s.regs.read 30#5
  o192 : m.read64 (b2 + BitVec.ofNat 64 192) = s.regs.read 26#5
  o200 : m.read64 (b2 + BitVec.ofNat 64 200) = s.regs.read 25#5
  o208 : m.read64 (b2 + BitVec.ofNat 64 208) = s.regs.read 24#5
  o216 : m.read64 (b2 + BitVec.ofNat 64 216) = s.regs.read 23#5
  o224 : m.read64 (b2 + BitVec.ofNat 64 224) = s.regs.read 22#5
  o232 : m.read64 (b2 + BitVec.ofNat 64 232) = s.regs.read 21#5
  o240 : m.read64 (b2 + BitVec.ofNat 64 240) = s.regs.read 20#5
  o248 : m.read64 (b2 + BitVec.ofNat 64 248) = s.regs.read 19#5

/-- At the call `bl CRYPTO_hchacha20` (0x1004a18 entered, return 0x10049a0). -/
structure AtH (s : Bool → State) (lo b2 : BitVec 64) (U : Bool → State) : Prop where
  good : Good U
  il : ∀ b, ImageLoaded (U b)
  sp : ∀ b, (U b).sp = b2 + BitVec.ofNat 64 96
  st : ∀ b, (U b).status = (s b).status
  dit : ∀ b, (U b).dit = (s b).dit
  tp : ∀ b, (U b).tpidrEl0 = (s b).tpidrEl0
  fpsr : ∀ b, (U b).fpsr = (s b).fpsr
  excl : ∀ b, (U b).exclFails = (s b).exclFails
  os : ∀ b, (U b).os = (s b).os
  vregs : ∀ b, (U b).vregs = (s b).vregs
  keep : ∀ b (i : BitVec 5), 3 ≤ i.toNat → i.toNat ≤ 18 → (U b).regs.read i = (s b).regs.read i
  x27 : ∀ b, (U b).regs.read 27#5 = (s b).regs.read 27#5
  x28 : ∀ b, (U b).regs.read 28#5 = (s b).regs.read 28#5
  x31 : ∀ b, (U b).regs.read 31#5 = (s b).regs.read 31#5
  x0 : ∀ b, (U b).regs.read 0#5 = b2 + BitVec.ofNat 64 144
  x1 : ∀ b, (U b).regs.read 1#5 = (s b).regs.read 0#5 + 0x008#64
  x2 : ∀ b, (U b).regs.read 2#5 = (s b).regs.read 3#5
  x19 : ∀ b, (U b).regs.read 19#5 = (s b).regs.read 0#5
  x20 : ∀ b, (U b).regs.read 20#5 = (s b).regs.read 1#5
  x21 : ∀ b, (U b).regs.read 21#5 = (s b).regs.read 2#5
  x22 : ∀ b, (U b).regs.read 22#5 = (s b).regs.read 6#5
  x23 : ∀ b, (U b).regs.read 23#5 = (s b).regs.read 5#5
  x24 : ∀ b, (U b).regs.read 24#5 = (s b).mem.read64 (b2 + BitVec.ofNat 64 264)
  x25 : ∀ b, (U b).regs.read 25#5 = (s b).mem.read64 (b2 + BitVec.ofNat 64 256)
  x26 : ∀ b, (U b).regs.read 26#5 = (s b).regs.read 3#5
  x29 : ∀ b, (U b).regs.read 29#5 = b2 + BitVec.ofNat 64 176
  x30 : ∀ b, (U b).regs.read 30#5 = 0x10049a0#64
  pc : ∀ b, (U b).pc = 0x1004a18#64
  mem : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 256)) (s b).mem (U b).mem
  slot : ∀ b, WSlots (s b) b2 (U b).mem

end Q791.XOpen
end

section
-- module Solutions.Q853S.Q791.XOpenPro2
/-!
# q791 XChaCha20 open, nonce length 24: the call `CRYPTO_hchacha20(b2 + 144, ctx + 8, nonce)`

`xhcall`: from `AtH` (both runs at the entry of `CRYPTO_hchacha20`, 0x1004a18, return 0x10049a0)
over the whole call in lockstep (`reach_call` with an `HChachaOk` contract, M10), to `AtV` at the
return: the subkey `hchacha20 key nonce[0..16)` in `[b2 + 144, b2 + 176)`, the wrapper's
callee-saved registers pinned to the method's public arguments, memory changed only in the stack
below the method's entry `sp`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpen

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.SealAsm1 Q791.GOpen Q791.XOpenErr Q791.OpenAsm1

/-- After `CRYPTO_hchacha20` (at its return 0x10049a0). -/
structure AtV (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (V : Bool → State) : Prop where
  good : Good V
  il : ∀ b, ImageLoaded (V b)
  pc : ∀ b, (V b).pc = 0x10049a0#64
  sp : ∀ b, (V b).sp = b2 + BitVec.ofNat 64 96
  tp : ∀ b, (V b).tpidrEl0 = (s b).tpidrEl0
  os : ∀ b, (V b).os = (s b).os
  x19 : ∀ b, (V b).regs.read 19#5 = p.q
  x20 : ∀ b, (V b).regs.read 20#5 = p.iovAt
  x21 : ∀ b, (V b).regs.read 21#5 = BitVec.ofNat 64 p.iov.length
  x22 : ∀ b, (V b).regs.read 22#5 = BitVec.ofNat 64 p.tag.2
  x23 : ∀ b, (V b).regs.read 23#5 = p.tag.1
  x24 : ∀ b, (V b).regs.read 24#5 = BitVec.ofNat 64 p.adv.length
  x25 : ∀ b, (V b).regs.read 25#5 = p.advAt
  x26 : ∀ b, (V b).regs.read 26#5 = p.nonce.1
  x27 : ∀ b, (V b).regs.read 27#5 = (s b).regs.read 27#5
  x28 : ∀ b, (V b).regs.read 28#5 = (s b).regs.read 28#5
  x29 : ∀ b, (V b).regs.read 29#5 = b2 + BitVec.ofNat 64 176
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((V b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  mem : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 256)) (s b).mem (V b).mem
  slot : ∀ b, WSlots (s b) b2 (V b).mem
  key : ∀ b, readBytes (V b).mem (b2 + BitVec.ofNat 64 144) 32 =
    ChachaPolyBoringssl.hchacha20 (readBytes (s b).mem (p.q + 8#64) 32) (readBytes (s b).mem p.nonce.1 16)
  low : LowEq (Secrets.afterCall p.sec (fun _ => False)
    (stackBelow p.stackLo (b2 + BitVec.ofNat 64 256))) (V false) (V true)

end Q791.XOpen
end

section
-- module Solutions.Q853S.Q791.XOpenPro3
/-!
# q791 XChaCha20 open, nonce length 24: from `CRYPTO_hchacha20`'s return to the static's entry

```
0x10049a0  ldr  x8, [x26, #0x10]          ; nonce[16..24)
0x10049a4  ldrb w9, [x19, #0x238]         ; the context's tag length
0x10049a8  sub  x0, x29, #0x20            ; the subkey (b2 + 144)
0x10049ac  add  x3, sp, #0x24             ; the 12-byte nonce (b2 + 132)
0x10049b0  mov  x1, x20;  mov x2, x21;  mov w4, #0xc;  mov x5, x23;  mov x6, x22
0x10049c4  str  wzr, [sp, #0x24]
0x10049c8  stur x8, [sp, #0x28]
0x10049cc  stp  x24, x9, [sp, #0x8]
0x10049d0  str  x25, [sp]
0x10049d4  bl   chacha20_poly1305_openv_detached   ; return 0x10049d8
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpen

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.SealAsm1 Q791.GOpen Q791.OpenAsm1

/-- At the static's entry 0x100429c, from the XChaCha20 open method. -/
structure AtT (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (T : Bool → State) : Prop where
  good : Good T
  il : ∀ b, ImageLoaded (T b)
  pc : ∀ b, (T b).pc = 0x100429c#64
  sp : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96
  tp : ∀ b, (T b).tpidrEl0 = (s b).tpidrEl0
  os : ∀ b, (T b).os = (s b).os
  x0 : ∀ b, (T b).regs.read 0#5 = b2 + BitVec.ofNat 64 144
  x1 : ∀ b, (T b).regs.read 1#5 = p.iovAt
  x2 : ∀ b, (T b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length
  x3 : ∀ b, (T b).regs.read 3#5 = b2 + BitVec.ofNat 64 132
  x4 : ∀ b, (T b).regs.read 4#5 = BitVec.ofNat 64 12
  x5 : ∀ b, (T b).regs.read 5#5 = p.tag.1
  x6 : ∀ b, (T b).regs.read 6#5 = BitVec.ofNat 64 p.tag.2
  x19 : ∀ b, (T b).regs.read 19#5 = p.q
  x20 : ∀ b, (T b).regs.read 20#5 = p.iovAt
  x21 : ∀ b, (T b).regs.read 21#5 = BitVec.ofNat 64 p.iov.length
  x22 : ∀ b, (T b).regs.read 22#5 = BitVec.ofNat 64 p.tag.2
  x23 : ∀ b, (T b).regs.read 23#5 = p.tag.1
  x24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 p.adv.length
  x25 : ∀ b, (T b).regs.read 25#5 = p.advAt
  x26 : ∀ b, (T b).regs.read 26#5 = p.nonce.1
  x27 : ∀ b, (T b).regs.read 27#5 = (s b).regs.read 27#5
  x28 : ∀ b, (T b).regs.read 28#5 = (s b).regs.read 28#5
  x29 : ∀ b, (T b).regs.read 29#5 = b2 + BitVec.ofNat 64 176
  x30 : ∀ b, (T b).regs.read 30#5 = 0x10049d8#64
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((T b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  a0 : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 96) = p.advAt
  a8 : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 104) = BitVec.ofNat 64 p.adv.length
  a16 : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 112) = BitVec.ofNat 64 p.tagLen
  mem : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 256)) (s b).mem (T b).mem
  slot : ∀ b, WSlots (s b) b2 (T b).mem
  key : ∀ b, readBytes (T b).mem (b2 + BitVec.ofNat 64 144) 32 =
    ChachaPolyBoringssl.hchacha20 (readBytes (s b).mem (p.q + 8#64) 32) (readBytes (s b).mem p.nonce.1 16)
  non : ∀ b, readBytes (T b).mem (b2 + BitVec.ofNat 64 132) 12 =
    List.replicate 4 0#8 ++ readBytes (s b).mem (p.nonce.1 + 0x10#64) 8
  low : LowEq (secT p (b2 + BitVec.ofNat 64 256)) (T false) (T true)

end Q791.XOpen
end

section
-- module Solutions.Q853S.Q791.XOpenEpi
/-!
# q791 XChaCha20 open: from the static's return (0x10049d8) to the method's return

```
0x10049d8  b    0x10049fc
0x10049fc  ldp  x20, x19, [sp, #0x90]
0x1004a00  ldp  x22, x21, [sp, #0x80]
0x1004a04  ldp  x24, x23, [sp, #0x70]
0x1004a08  ldp  x26, x25, [sp, #0x60]
0x1004a0c  ldp  x29, x30, [sp, #0x50]
0x1004a10  add  sp, sp, #0xa0
0x1004a14  ret
```

`xepi`: from any `StaticOut` (the static's return, with the wrapper's frame untouched) to the stop
obligations `Q791.OpenQ` of M14.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpen

open Q789 Q789.SealErr Q791.OpenErr Q791.GOpen Q791.OpenAsm1

/-- The registers after the epilogue's five `ldp`s. -/
noncomputable def epiRegs (r : RegFile) (t : State) : RegFile :=
  (((((((((r.write 20#5 (t.regs.read 20#5)).write 19#5 (t.regs.read 19#5)).write 22#5
    (t.regs.read 22#5)).write 21#5 (t.regs.read 21#5)).write 24#5 (t.regs.read 24#5)).write 23#5
    (t.regs.read 23#5)).write 26#5 (t.regs.read 26#5)).write 25#5 (t.regs.read 25#5)).write 29#5
    (t.regs.read 29#5)).write 30#5 (t.regs.read 30#5)

end Q791.XOpen
end

section
-- module Solutions.Q853S.Q791.GOpenCBase
/-!
# q791 generic `static_c`: the C fallback of the static, the invariant

A generic (wrapper-parametric) copy of `Q791.OpenC`'s `CG` and frame lemmas: the frame slots and
the wrapper's frame are `E`'s (`FSl`), the `v8`–`v15` low halves are `E`'s, the region of the
static's own stores is `AGA` (`GW ∧ ¬ InRange b2 fs`), the static's stack lies below `b2 + 96`.
The control-flow graph of the C path (from `Q791.OpenC`):

## The control-flow graph (0x10043fc-0x1004874)

```
10043fc  key:   v0 = 0; x8 = key; x22 = n_iov; x23 = iovAt; [sp+104] = key, [sp+112] = nonce;
                [sp+0x300..0x320) = 0; CRYPTO_chacha_20(sp+0x300, sp+0x300, 32, key, nonce, 0)
1004430         CRYPTO_poly1305_init(sp+0x80, sp+0x300)
100443c  AD:    cbz x20 -> 1004490 (x21 = 0); else for each AD chunk: update(in, len), x21 += len;
1004468         if x21 % 16: update(padding, 16 - x21 % 16)
1004488         cbnz x22 -> 1004498 else 10044c4;  1004490: x21 = 0; cbz x22 -> 10044c4
1004498  scan:  from the last iovec backwards, the last one with a nonzero length (x8 = -index);
                all lengths zero -> 10044c4
10044c4  empty: update(0, 0); CRYPTO_chacha_20(0, 0, 0, key, nonce, 1); x22 = 0; b 10047f8
10044f4  first: x22, x25 = out0, in0; [sp+96] = len0; x8 == 0 (only iovec 0 nonempty) -> 10047c0
1004504         [sp+56] = x24; x24 = 0; x9 = L; x26 = iovAt + 24; w23 = 1; b 1004530
100451c  after a 64-byte bounce: x23, x24 = [sp+64], [sp+72]; x22 = [sp+80]; x9 = x20; x26 = x19;
                cbz x20 -> 1004868
1004530  head:  x27 = [sp+96] (left in the current iovec); full blocks: update(x25, len & ~63),
                CRYPTO_chacha_20(x19, x25, len & ~63, key, nonce, w23); x28 = out + done
100458c         x27 = left % 64; cbz x27 -> 100465c (next iovec: -> 1004524)
1004598  gather: bytes of the current and following iovecs into the bounce buffer sp+0x300, the fill
                byte at [sp+832]; no more iovecs -> 1004720; the bounce filled (64) -> 100467c
100467c  bounce: update(sp+0x300, 64); CRYPTO_chacha_20(sp+0x2c0, sp+0x300, 64, ..., w23);
10046d8  scatter: memmove the 64 bytes back to the iovecs' outputs -> 100451c
1004720  last bounce (fill <= 64): update, chacha, scatter (1004770) -> 10047b8: x24 = [sp+56]
10047c0  single: x19 = 0; w23 = 1;  1004868: x19 = x24, x24 = [sp+56]
10047c8  final: update(x25, [sp+96]); CRYPTO_chacha_20(x22, x25, [sp+96], key, nonce, w23);
                x22 = total
10047f8  calc_tag_post(sp+0x80, sp+0x280, x22, x21)
100480c  CRYPTO_memcmp(sp+0x280, tag, tag_len): return 1, or ERR_put_error and return 0
1004874  abort (unreachable: the fill never exceeds 64, the scatter never runs out of iovecs)
```

`CG p s E b2 fs X`: `AGen` without `x24` (the multi-iovec loop uses it, then restores it from
`[sp+56]`), and the frame lemmas of `AHyp` for the whole 864-byte frame below the saved registers.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA )

/-- `AGen` without `x24`. -/
structure CG (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (X : Bool → State) :
    Prop where
  good : Good X
  il : ∀ b, ImageLoaded (X b)
  sp : ∀ b, (X b).sp = sp3 b2
  mem : ∀ b, Wrote (GW p (glueOpenShape p) (s b)) (s b).mem (X b).mem
  os : ∀ b, (X b).os = (s b).os
  tp : ∀ b, (X b).tpidrEl0 = (s b).tpidrEl0
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((X b).vregs.read i).extractLsb' 0 64 = ((E b).vregs.read i).extractLsb' 0 64
  fpsr : (X false).fpsr = (X true).fpsr
  excl : (X false).exclFails = (X true).exclFails
  x31 : ¬ p.sec.regs 31 → (X false).regs.read 31 = (X true).regs.read 31
  slot : ∀ b, FSl (E b) b2 fs p.tagLen (X b).mem
  x29 : ∀ b, (X b).regs.read 29#5 = b2 + BitVec.ofNat 64 0

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCCall
/-!
# q791 `open_c_chacha`: a `bl` to a leaf function, in lockstep

`leafC`: from a `CG` state at a `bl` (the arguments in place, the first `nregs` argument registers
equal in both runs), both runs return to the next instruction; memory changes only in the call's
outputs and the stack below `sp3`, permissions are kept, `x19`-`x29` are kept. The leaf contracts
are taken with every memory byte, every other register, the flags and the SIMD registers secret
(`callSec`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA )

/-- The public registers of a call with `n` public argument registers. -/
noncomputable def prN (n : Nat) (i : BitVec 5) : Prop := i.toNat < n ∨ i = 30#5

/-- The state entering a leaf at `entry` from a `bl` returning to `ret`. -/
noncomputable def blS (t : State) (ret entry : BitVec 64) : State :=
  { t with regs := t.regs.write 30#5 ret, pc := entry }

/-- What the caller sees after a leaf call. -/
structure After (sh : PlainShape) (lo sp3v : BitVec 64) (Y T : State) : Prop where
  regs : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → T.regs.read i = Y.regs.read i
  mem : ∀ a, ¬ PlainOut sh a → ¬ stackBelow lo sp3v a → T.mem.read8 a = Y.mem.read8 a
  perm : ∀ a, T.mem.perm a = Y.mem.perm a ∧ T.mem.vmMeta a = Y.mem.vmMeta a

end Q791.GOpenC

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.GOpen Q791.GOpenAsm1

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64}
variable {k : State → State} {Q : (Bool → State) → Prop}

/-- The common hypotheses of a `bl` at `pcv` (file offset `o`) to `entry`. -/
structure BL (pcv : BitVec 64) (o : Nat) (entry : BitVec 64) : Prop where
  dec : ∃ off, decode (word o) = some (.bl off) ∧ pcv + off = entry
  ha : pcv = BitVec.ofNat 64 (0x1001000 + o)
  ho : o + 4 ≤ 0xe000
  h4 : o % 4 = 0
  hm : ¬ InMain pcv
  ret : pcv + 4#64 ∈ returnSites entry
  ne0 : pcv ≠ 0x1005a50#64
  ne0' : pcv ≠ 0x1005cb0#64
  ne1 : entry ≠ pcv + 4#64

end

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCFacts
/-!
# q791 `open_c_chacha`: facts from the method's precondition about every iovec and AD chunk

`iv p j` is the `j`-th iovec, `pre p j` the total length of the iovecs before it. For each iovec:
its array words, its buffers' bounds, readability and writability; an output byte equals an
input byte only for the same iovec at the same offset (`oi_eq`, the in-place rule of `aead.h`).
Inputs without an in-place partner (the nonce, the AD chunks, the tag) are outside the method's
write set (`ins_ngw`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1

/-- The `j`-th iovec. -/
noncomputable def iv (p : ApiArgs) (j : Nat) : Iovec := p.iov.getD j (0#64, 0#64, 0)

/-- The `j`-th AD chunk. -/
noncomputable def av (p : ApiArgs) (j : Nat) : Buf := p.adv.getD j (0#64, 0)

/-- The lengths of the iovecs. -/
noncomputable def lens (p : ApiArgs) : List Nat := p.iov.map fun v => v.2.2

/-- The total length of the iovecs before the `j`-th. -/
noncomputable def pre (p : ApiArgs) (j : Nat) : Nat := ((lens p).take j).sum

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s0 : State}

theorem oins_len : (glueOpenShape p).ins.length = p.adv.length + p.iov.length + 2 := by
  simp [glueOpenShape]; omega

end

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCKey
/-!
# q791 generic `static_c`: the Poly1305 key and `CRYPTO_poly1305_init` (0x10043fc → 0x100443c)

`CC`: what the segments use of the method's precondition, with the Poly1305 representation
`PRep` of `exists_polyOk`. `keyC`: from 0x10043fc (`AtKO`), the 32 zero bytes at `sp + 0x300`
become `chacha20_encrypt(key, 0, nonce, 0^32)`, which is `poly1305_key_gen(key, nonce)`
(`keygen_eq`), and `CRYPTO_poly1305_init` makes the state at `sp + 0x80` represent that key and
the empty message (`K1`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA )

/-! ## RFC 8439: the Poly1305 key -/

/-! ## The context -/

/-- What the segments use of `StaticPre` (the method's precondition at `s`, the static's entry
`E`, the key and nonce pointers `K`, `N`). -/
structure CC (k : State → State) (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) : Prop where
  H : AHyp p s E b2 fs
  hH : HeapOk_v2 (kernelProgram k) HInv
  hA : ∀ b, ApiPre HInv EInv env p (glueOpenShape p) (s b)
  hGP : ∀ b, GluePre p (s b)
  h30 : ¬ p.sec.regs 30
  hreg7 : ∀ i : BitVec 5, i.toNat < 7 → ¬ p.sec.regs i
  hstkO : ∀ (b : Bool) a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a → env.others a
  hok : ∀ b, p.ok = true ↔ VerdictT p (s b).mem (E b).mem K N
  kn : ∀ b a, (InBuf (K, 32) a ∨ InBuf (N, 12) a) →
    (InRange (b2 + BitVec.ofNat 64 96) (fs - 96) a ∨ ¬ GW p (glueOpenShape p) (s b) a) ∧
      IsReadable (E b).mem a
  kb : K.toNat + 32 ≤ 2 ^ 48 ∧ N.toNat + 12 ≤ 2 ^ 48
  htag : p.tag.2 = p.tagLen
  hsmall : (p.iov.map fun v => v.2.2).sum < callLimit
  htl16 : p.tagLen ≤ 16
  hc : 1 < p.iov.length ∨ 1 < p.adv.length
  hP : PolyOk (kernelProgram k) PRep

/-- The key bytes of run `b` (at the static's entry). -/
noncomputable def ckey (E : Bool → State) (K : BitVec 64) (b : Bool) : Bytes := readBytes (E b).mem K 32
/-- The nonce bytes of run `b` (at the static's entry). -/
noncomputable def cnon (E : Bool → State) (N : BitVec 64) (b : Bool) : Bytes := readBytes (E b).mem N 12
/-- The Poly1305 key of run `b`. -/
noncomputable def pkey (E : Bool → State) (K N : BitVec 64) (b : Bool) : Bytes :=
  poly1305KeyGen (ckey E K b) (cnon E N b)

/-- The Poly1305 state's address, `sp + 0x80`. -/
noncomputable abbrev qst (b2 : BitVec 64) : BitVec 64 := sp3 b2 + BitVec.ofNat 64 128

/-- After `CRYPTO_poly1305_init` (0x100443c). -/
structure K1 (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64)
    (PRep : PolyRep) (X : Bool → State) : Prop where
  gen : CG p s E b2 fs X
  pc : ∀ b, (X b).pc = 0x100443c#64
  x19 : ∀ b, (X b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen
  o104 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 104) = K
  o112 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 112) = N
  o120 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (E b).mem (X b).mem
  rep : ∀ b, PRep (qst b2) (readBytes (X b).mem (qst b2) 512) (pkey E K N b) []

/-! ## The stores before the key stream -/

/-- `stp x8, x4, [sp, #104]; stp q0, q0, [sp, #768]` (q0 = 0). -/
noncomputable def kmem (b2 : BitVec 64) (m : Memory) (x y : BitVec 64) : Memory :=
  (((m.write64 (sp3 b2 + BitVec.ofNat 64 104) x).write64
    (sp3 b2 + BitVec.ofNat 64 104 + 8#64) y).write128 (sp3 b2 + BitVec.ofNat 64 768) 0#128).write128
    (sp3 b2 + BitVec.ofNat 64 768 + 16#64) 0#128

/-- The bytes `kmem` writes. -/
noncomputable def KA (b2 : BitVec 64) (a : BitVec 64) : Prop :=
  InRange (sp3 b2 + BitVec.ofNat 64 104) 16 a ∨ InRange (sp3 b2 + BitVec.ofNat 64 768) 32 a

/-- After the key stream (0x1004430): the 32 bytes at `sp + 0x300` are the Poly1305 key. -/
structure K0 (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64)
    (X : Bool → State) : Prop where
  gen : CG p s E b2 fs X
  pc : ∀ b, (X b).pc = 0x1004430#64
  x19 : ∀ b, (X b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen
  o104 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 104) = K
  o112 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 112) = N
  o120 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (E b).mem (X b).mem
  ks : ∀ b, readBytes (X b).mem (sp3 b2 + BitVec.ofNat 64 768) 32 = pkey E K N b

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCInv
/-!
# q791 `open_c_chacha`: the messages and the loop invariant

`adB`/`ctB`: the AD and the ciphertext of run `b` (entry memory), as `glueOpenOk` reads them.
`msgC p s b T`: the Poly1305 message after the AD, its padding and the first `T` ciphertext bytes.
`InOk p s T X`: every input byte at a global position `≥ T` still holds its entry value.
`LB`: what every state of the ciphertext loop keeps.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1

/-- The AD of run `b`. -/
noncomputable def adB (p : ApiArgs) (s : Bool → State) (b : Bool) : Bytes := (p.adv.map (bufBytes (s b).mem)).flatten

/-- The ciphertext of run `b`. -/
noncomputable def ctB (p : ApiArgs) (s : Bool → State) (b : Bool) : Bytes :=
  (p.iov.map fun v => bufBytes (s b).mem v.inBuf).flatten

/-- The AD's total length. -/
noncomputable def adLen (p : ApiArgs) : Nat := (p.adv.map fun v => v.2).sum

/-- The ciphertext's total length. -/
noncomputable def ctLen (p : ApiArgs) : Nat := (lens p).sum

/-- The Poly1305 message after the AD, its padding and `T` ciphertext bytes. -/
noncomputable def msgC (p : ApiArgs) (s : Bool → State) (b : Bool) (T : Nat) : Bytes :=
  adB p s b ++ pad16 (adB p s b) ++ (ctB p s b).take T

/-- Every input byte at a global position `≥ T` still holds its entry value. -/
noncomputable def InOk (p : ApiArgs) (s : Bool → State) (T : Nat) (X : Bool → State) : Prop :=
  ∀ b j i, j < p.iov.length → i < (iv p j).2.2 → T ≤ pre p j + i →
    (X b).mem.read8 ((iv p j).2.1 + BitVec.ofNat 64 i) = (s b).mem.read8 ((iv p j).2.1 + BitVec.ofNat 64 i)

/-! ## Lists -/

/-! ## The states -/

/-- What every state from the AD loop's end on keeps, `T` ciphertext bytes absorbed. -/
structure LB (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (T : Nat)
    (X : Bool → State) : Prop where
  gen : CG p s E b2 fs X
  o104 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 104) = K
  o112 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 112) = N
  o120 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  x21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (adLen p)
  inok : InOk p s T X
  rep : ∀ b, PRep (qst b2) (readBytes (X b).mem (qst b2) 512) (pkey E K N b) (msgC p s b T)

/-- At `calc_tag_post`'s call (0x10047f8): the whole ciphertext absorbed. -/
structure AtF (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  lb : LB p s E b2 fs K N PRep (ctLen p) X
  pc : ∀ b, (X b).pc = 0x10047f8#64
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 (ctLen p)
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

/-- No ciphertext (0x10044c4). -/
structure AtE (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  lb : LB p s E b2 fs K N PRep 0 X
  pc : ∀ b, (X b).pc = 0x10044c4#64
  zero : ctLen p = 0
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

/-- The scan for the last nonempty iovec (0x1004498). -/
structure AtS (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  lb : LB p s E b2 fs K N PRep 0 X
  pc : ∀ b, (X b).pc = 0x1004498#64
  n0 : p.iov.length ≠ 0
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

/-- `L` is the last nonempty iovec. -/
structure Last (p : ApiArgs) (L : Nat) : Prop where
  lt : L < p.iov.length
  ne : (iv p L).2.2 ≠ 0
  tail : ∀ j, L < j → j < p.iov.length → (iv p j).2.2 = 0

/-- The last nonempty iovec found (0x10044f4). -/
structure AtL (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s E b2 fs K N PRep 0 X
  pc : ∀ b, (X b).pc = 0x10044f4#64
  last : Last p L
  x8 : ∀ b, (X b).regs.read 8#5 = 0#64 - BitVec.ofNat 64 L
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

/-- The loop's head (0x1004530): iovec `c < L` at offset `o`, `pre c + o` a multiple of 64. -/
structure AtH (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L c o : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s E b2 fs K N PRep (pre p c + o) X
  pc : ∀ b, (X b).pc = 0x1004530#64
  last : Last p L
  cL : c < L
  o_le : o ≤ (iv p c).2.2
  m64 : (pre p c + o) % 64 = 0
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p c).2.1 + BitVec.ofNat 64 o
  x22 : ∀ b, (X b).regs.read 22#5 = (iv p c).1 + BitVec.ofNat 64 o
  o96 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 96) = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - c)
  x26 : ∀ b, (X b).regs.read 26#5 = p.iovAt + BitVec.ofNat 64 (24 * (c + 1))
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 (pre p c + o)
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen

/-- The last chunk (0x10047c8): the rest of iovec `c` ends the ciphertext. -/
structure AtZ (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (c o : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s E b2 fs K N PRep (pre p c + o) X
  pc : ∀ b, (X b).pc = 0x10047c8#64
  c_lt : c < p.iov.length
  o_le : o ≤ (iv p c).2.2
  ends : pre p (c + 1) = ctLen p
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p c).2.1 + BitVec.ofNat 64 o
  x22 : ∀ b, (X b).regs.read 22#5 = (iv p c).1 + BitVec.ofNat 64 o
  o96 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 96) = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x19 : ∀ b, (X b).regs.read 19#5 = BitVec.ofNat 64 (pre p c + o)
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCCmp
/-!
# q791 generic `static_c`: the tag comparison (0x100480c), for any computed tag

`cmpSegC`: `Q791.GOpenAsm1.acmpSeg` with the computed tag at `sp + 0x280` an arbitrary `tv b`
(`AtKC`, the generic `Q791.OpenC.AtKC`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA )

/-- After `calc_tag_post` (0x100480c), the computed tag `tv b` at `sp + 0x280`. -/
structure AtKC (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (tv : Bool → Bytes)
    (T : Bool → State) : Prop where
  gen : AGen p s E b2 fs T
  pc : ∀ b, (T b).pc = 0x100480c#64
  o120 : ∀ b, (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  tagv : ∀ b, readBytes (T b).mem (sp3 b2 + BitVec.ofNat 64 640) 16 = tv b
  tagk : ∀ b, readBytes (T b).mem p.tag.1 p.tagLen = readBytes (E b).mem p.tag.1 p.tagLen

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCTag
/-!
# q791 generic `static_c`: `calc_tag_post` (0x10047f8), `CRYPTO_memcmp` and the verdict

`tagSeg`: from `AtF` (the whole ciphertext absorbed), `calc_tag_post(sp+0x80, sp+0x280, ct_len,
ad_len)` (`CalcTag.calc_tag`) leaves RFC 8439's tag at `sp + 0x280` (`tail_eq`), then the shared
comparison (`cmpSegC`) and `Q791.GOpenAsm1.afinS`/`afinF` to the static's return. The
comparison's condition is `StaticPre.ok` (`VerdictT`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA )

/-! ## The message -/

/-- The length of `msgC`. -/
noncomputable def mlenC (p : ApiArgs) (T : Nat) : Nat :=
  adLen p + (if adLen p % 16 = 0 then 0 else 16 - adLen p % 16) + min T (ctLen p)

/-! ## Helpers -/

/-! ## The segment -/

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCStep
/-!
# q791 generic `static_c`: abstract one-instruction steps from a `CG` state

Each wrapper runs one instruction in lockstep and hands the continuation an opaque state `U` with
`CG`, its `pc`, the registers kept (`KR U S l`: every register outside `l`), the written values,
and memory and flags as before. Proofs chain these facts instead of normalizing state terms.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1

/-- Registers outside `l` unchanged from `S` to `U`. -/
noncomputable def KR (U S : Bool → State) (l : List (BitVec 5)) : Prop :=
  ∀ b j, j ∉ l → (U b).regs.read j = (S b).regs.read j

/-- The low word of a register, zero-extended. -/
noncomputable def w32 (x : BitVec 64) : BitVec 64 := (x.truncate 32).zeroExtend 64

/-! ## Small facts -/

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCAd
/-!
# q791 generic `static_c`: the AD loop and its padding (0x100443c-0x1004494)

`AdI j`: at the loop's head (0x1004448) with the first `j` AD chunks absorbed. `AdE`: after the
loop (0x1004468), the whole AD absorbed. `AdP`: after the padding (0x1004488).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA )

/-- The first `j` AD chunks of run `b`. -/
noncomputable def adPre (p : ApiArgs) (s : Bool → State) (b : Bool) (j : Nat) : Bytes :=
  ((p.adv.take j).map (bufBytes (s b).mem)).flatten

/-- The length of the first `j` AD chunks. -/
noncomputable def adPL (p : ApiArgs) (j : Nat) : Nat := ((p.adv.take j).map fun v => v.2).sum

/-- The loop's head (0x1004448): `j` chunks absorbed. -/
structure AdI (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (j : Nat)
    (X : Bool → State) : Prop where
  gen : CG p s E b2 fs X
  pc : ∀ b, (X b).pc = 0x1004448#64
  lt : j < p.adv.length
  x19 : ∀ b, (X b).regs.read 19#5 = p.advAt + BitVec.ofNat 64 (16 * j)
  x20 : ∀ b, (X b).regs.read 20#5 = p.advAt + BitVec.ofNat 64 (16 * p.adv.length)
  x21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (adPL p j)
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen
  o104 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 104) = K
  o112 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 112) = N
  o120 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (E b).mem (X b).mem
  rep : ∀ b, PRep (qst b2) (readBytes (X b).mem (qst b2) 512) (pkey E K N b) (adPre p s b j)

/-- After the loop (0x1004468): the whole AD absorbed. -/
structure AdE (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  gen : CG p s E b2 fs X
  pc : ∀ b, (X b).pc = 0x1004468#64
  x21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (adLen p)
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen
  o104 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 104) = K
  o112 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 112) = N
  o120 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (E b).mem (X b).mem
  rep : ∀ b, PRep (qst b2) (readBytes (X b).mem (qst b2) 512) (pkey E K N b) (adB p s b)

/-- After the padding (0x1004488). -/
structure AdP (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  gen : CG p s E b2 fs X
  pc : ∀ b, (X b).pc = 0x1004488#64
  x21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (adLen p)
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen
  o104 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 104) = K
  o112 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 112) = N
  o120 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1
  wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (E b).mem (X b).mem
  rep : ∀ b, PRep (qst b2) (readBytes (X b).mem (qst b2) 512) (pkey E K N b)
    (adB p s b ++ pad16 (adB p s b))

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCByte
/-!
# q791 generic `static_c`: byte loads and stores, and the other instructions of the gather/scatter

Exec lemmas for `ldrb`/`strb` (post-index, register offset, `sp` offset), the 32-bit `and`/`cmp`/
`add`, `csel`, `add .., lsr #6`, and abstract step wrappers for them in the style of `sW`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1

/-- A zero-extended byte as a 64-bit value. -/
noncomputable def zb (v : BitVec 8) : BitVec 64 := v.zeroExtend 64

end Q791.GOpenC

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1

/-- The flags of `cmp wn, #imm`. -/
noncomputable def cmpwPS (x : BitVec 64) (imm : BitVec 12) : PState :=
  (AddWithCarry32 (x.truncate 32) (~~~((imm.zeroExtend 64 : BitVec 64).truncate 32)) true).2

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCGath
/-!
# q791 generic `static_c`: the gather of a 64-byte block into the bounce buffer (0x1004598-0x1004658)

The head left `r = ℓ_c - o` bytes (`0 < r < 64`) of iovec `c` at the global position `T`
(a multiple of 64). The gather copies them, then whole iovecs, into the bounce buffer at
`sp + 768`, until 64 bytes are gathered (`B64`, the bounce of a full block) or the iovecs run out
(`LBE`, the last bounce). `GK`: what the whole gather keeps.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA )

/-- What the gather keeps: the head's iovec `c`, offset `o`, and its registers. -/
structure GK (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L c o T : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s E b2 fs K N PRep T X
  last : Last p L
  cL : c < L
  hT : T = pre p c + o
  m64 : T % 64 = 0
  o_lt : o < (iv p c).2.2
  r64 : (iv p c).2.2 - o < 64
  x14 : ∀ b, (X b).regs.read 14#5 = BitVec.ofNat 64 64
  x15 : ∀ b, (X b).regs.read 15#5 = sp3 b2 + BitVec.ofNat 64 768
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 T
  x26 : ∀ b, (X b).regs.read 26#5 = p.iovAt + BitVec.ofNat 64 (24 * (c + 1))
  x27 : ∀ b, (X b).regs.read 27#5 = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x28 : ∀ b, (X b).regs.read 28#5 = (iv p c).1 + BitVec.ofNat 64 o
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen
  o88 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 88) = BitVec.ofNat 64 (L - c)

/-- The bounce buffer holds the ciphertext `[T, T + f)`. -/
noncomputable def BufOk (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (T f : Nat) (X : Bool → State) : Prop :=
  ∀ b, (ctB p s b).take (T + f) = (ctB p s b).take T ++ readBytes (X b).mem (sp3 b2 + BitVec.ofNat 64 768) f

/-- The gather loop's head (0x10045b0): `f` bytes gathered, `n` to copy from iovec `j` at `i0`. -/
structure GL (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L c o T : Nat)
    (f j i0 n : Nat) (X : Bool → State) : Prop where
  gk : GK p s E b2 fs K N PRep L c o T X
  pc : ∀ b, (X b).pc = 0x10045b0#64
  cj : c ≤ j
  jL : j ≤ L
  hpos : T + f = pre p j + i0
  hfull : i0 + n = (iv p j).2.2
  hfn : f + n ≤ 64
  pos : 0 < f + n
  x17 : ∀ b, (X b).regs.read 17#5 = BitVec.ofNat 64 n
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 f
  x13 : ∀ b, (X b).regs.read 13#5 = BitVec.ofNat 64 f
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p j).2.1 + BitVec.ofNat 64 i0
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - j)
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 f
  buf : BufOk p s b2 T f X

/-- After copying iovec `j` (0x10045d8): `g` bytes gathered, `f` before it. -/
structure GJ (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L c o T : Nat)
    (f g j : Nat) (X : Bool → State) : Prop where
  gk : GK p s E b2 fs K N PRep L c o T X
  pc : ∀ b, (X b).pc = 0x10045d8#64
  cj : c ≤ j
  jL : j ≤ L
  hpos : T + g = pre p (j + 1)
  fg : f ≤ g
  g0 : 0 < g
  g64 : g ≤ 64
  x12 : ∀ b, (X b).regs.read 12#5 = BitVec.ofNat 64 f
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (g - f)
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - j)
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 f
  buf : BufOk p s b2 T g X

/-- A full block gathered (0x1004640): `g` bytes before iovec `m`, `64 - g` of it after. -/
structure G40 (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L c o T : Nat)
    (g m : Nat) (X : Bool → State) : Prop where
  gk : GK p s E b2 fs K N PRep L c o T X
  pc : ∀ b, (X b).pc = 0x1004640#64
  cm : c < m
  mL : m ≤ L
  hpos : T + g = pre p m
  g64 : g ≤ 64
  lt : 64 - g < (iv p m).2.2
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 g
  x11 : ∀ b, (X b).regs.read 11#5 = BitVec.ofNat 64 (64 - g)
  x10 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 ((iv p m).2.2 - (64 - g))
  x16 : ∀ b, (X b).regs.read 16#5 = (iv p m).1
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p m).2.1
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  buf : BufOk p s b2 T 64 X

/-- The bounce of a full block (0x100467c): the gather stopped at offset `e` of iovec `m`. -/
structure B64 (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L c o T : Nat)
    (m e : Nat) (X : Bool → State) : Prop where
  gk : GK p s E b2 fs K N PRep L c o T X
  pc : ∀ b, (X b).pc = 0x100467c#64
  cm : c < m
  mL : m ≤ L
  hpos : T + 64 = pre p m + e
  lt : e < (iv p m).2.2
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 64
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p m).2.1 + BitVec.ofNat 64 e
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p m).1 + BitVec.ofNat 64 e
  o96 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 96) = BitVec.ofNat 64 ((iv p m).2.2 - e)
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 64
  buf : BufOk p s b2 T 64 X

/-- The last bounce (0x1004720): the ciphertext ends `g` bytes after `T`. -/
structure LBE (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L c o T : Nat)
    (g : Nat) (X : Bool → State) : Prop where
  gk : GK p s E b2 fs K N PRep L c o T X
  pc : ∀ b, (X b).pc = 0x1004720#64
  hpos : T + g = ctLen p
  g0 : 0 < g
  g64 : g ≤ 64
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 g
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 g
  buf : BufOk p s b2 T g X

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCScan
/-!
# q791 generic `static_c`: the scan for the last nonempty iovec (0x1004498) and the empty path (0x10044c4)

`ScI c`: at the scan loop (0x10044ac) about to read the length of iovec `c`; every later iovec is
empty; `x8 = -c`, `x9 = 24 c + 16`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA )

/-- The scan loop's head (0x10044ac). -/
structure ScI (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (c : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s E b2 fs K N PRep 0 X
  pc : ∀ b, (X b).pc = 0x10044ac#64
  lt : c < p.iov.length
  tail : ∀ j, c < j → j < p.iov.length → (iv p j).2.2 = 0
  x8 : ∀ b, (X b).regs.read 8#5 = 0#64 - BitVec.ofNat 64 c
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (24 * c + 16)
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCScat
/-!
# q791 generic `static_c`: the scatter of a bounced block, and the return to the loop's head

`BK`: what the bounce of a full block keeps (the block absorbed: `LB (T + 64)`; the iovec `m` and
offset `e` where the gather stopped, saved in `x19`, `x20`, `x25`, `[sp, #80]`, `[sp, #96]`).
`SC`: the scatter loop (0x10046d8), at iovec `j` from offset `i`, `u` bytes of the block done.
`N24` (0x1004524): the next chunk is iovec `m` from offset `e`, to the head or the last chunk.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA )

/-- What the bounce of a full block keeps. -/
structure BK (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L c o T m e : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s E b2 fs K N PRep (T + 64) X
  last : Last p L
  cL : c < L
  hT : T = pre p c + o
  m64 : T % 64 = 0
  o_lt : o < (iv p c).2.2
  cm : c < m
  mL : m ≤ L
  hpos : T + 64 = pre p m + e
  e_lt : e < (iv p m).2.2
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p m).2.1 + BitVec.ofNat 64 e
  o64 : (X false).mem.read64 (sp3 b2 + BitVec.ofNat 64 64) =
    (X true).mem.read64 (sp3 b2 + BitVec.ofNat 64 64)
  o72 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 72) = BitVec.ofNat 64 (T + 64)
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p m).1 + BitVec.ofNat 64 e
  o96 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 96) = BitVec.ofNat 64 ((iv p m).2.2 - e)
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen

/-- The scatter loop (0x10046d8): iovec `j` from offset `i`; `x8 = a8` points at its output
pointer (the frame slot `[sp, #688]` for the head's iovec `c`). -/
structure SC (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L c o T m e : Nat)
    (j i u : Nat) (a8 : BitVec 64) (X : Bool → State) : Prop where
  bk : BK p s E b2 fs K N PRep L c o T m e X
  pc : ∀ b, (X b).pc = 0x10046d8#64
  cj : c ≤ j
  jm : j ≤ m
  hj : (j = c ∧ i = o ∧ a8 = sp3 b2 + BitVec.ofNat 64 688 ∧
      ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 688) = (iv p c).1 + BitVec.ofNat 64 o) ∨
    (c < j ∧ i = 0 ∧ a8 = p.iovAt + BitVec.ofNat 64 (24 * j))
  i_le : i ≤ (iv p j).2.2
  hu : T + u = pre p j + i
  u64 : u < 64
  x23 : ∀ b, (X b).regs.read 23#5 = BitVec.ofNat 64 (64 - u)
  x27 : ∀ b, (X b).regs.read 27#5 = BitVec.ofNat 64 ((iv p j).2.2 - i)
  x8 : ∀ b, (X b).regs.read 8#5 = a8
  x28 : ∀ b, (X b).regs.read 28#5 = sp3 b2 + BitVec.ofNat 64 (704 + u)
  x24 : ∀ b, (X b).regs.read 24#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)
  x26 : ∀ b, (X b).regs.read 26#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - j)

/-- The next chunk (0x1004524): iovec `m` from offset `e`. -/
structure N24 (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L m e : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s E b2 fs K N PRep (pre p m + e) X
  pc : ∀ b, (X b).pc = 0x1004524#64
  last : Last p L
  mL : m ≤ L
  e_le : e ≤ (iv p m).2.2
  m64 : (pre p m + e) % 64 = 0
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x22 : ∀ b, (X b).regs.read 22#5 = (iv p m).1 + BitVec.ofNat 64 e
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p m).2.1 + BitVec.ofNat 64 e
  o96 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 96) = BitVec.ofNat 64 ((iv p m).2.2 - e)
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 (pre p m + e)
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCLast
/-!
# q791 generic `static_c`: the last bounce (0x1004720-0x10047bc)

The ciphertext ends `g` bytes after the block start `T`: they are absorbed and decrypted into
`sp + 704`, then scattered (`S2`, 0x1004770) into the outputs, and the tag computation starts
(`AtF`, 0x10047f8).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA )

/-- The last scatter loop (0x1004770): iovec `j` from offset `i`, `u` of the `g` bytes done. -/
structure S2 (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L c o T g : Nat)
    (j i u : Nat) (a8 : BitVec 64) (X : Bool → State) : Prop where
  lb : LB p s E b2 fs K N PRep (ctLen p) X
  pc : ∀ b, (X b).pc = 0x1004770#64
  last : Last p L
  cj : c ≤ j
  jL : j ≤ L
  hj : (j = c ∧ i = o ∧ a8 = sp3 b2 + BitVec.ofNat 64 696 ∧
      ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 696) = (iv p c).1 + BitVec.ofNat 64 o) ∨
    (c < j ∧ i = 0 ∧ a8 = p.iovAt + BitVec.ofNat 64 (24 * j))
  i_le : i ≤ (iv p j).2.2
  hu : T + u = pre p j + i
  ug : u < g
  hg : T + g = ctLen p
  g64 : g ≤ 64
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 (g - u)
  x27 : ∀ b, (X b).regs.read 27#5 = BitVec.ofNat 64 ((iv p j).2.2 - i)
  x8 : ∀ b, (X b).regs.read 8#5 = a8
  x23 : ∀ b, (X b).regs.read 23#5 = sp3 b2 + BitVec.ofNat 64 (704 + u)
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)
  x26 : ∀ b, (X b).regs.read 26#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - j)
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 (ctLen p)
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GOpenCHeadA
/-!
# q791 generic `static_c`: the loop's head after the whole blocks (0x100458c)

`H8`: iovec `c` is consumed up to offset `o`, fewer than 64 bytes of it remain. Either none
remain and the next iovec is loaded (to `N24`), or the rest starts a gather (to `GL`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA )

/-- At 0x100458c: iovec `c` is consumed up to `o`, with fewer than 64 bytes left. -/
structure H8 (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L c o : Nat)
    (X : Bool → State) : Prop where
  lb : LB p s E b2 fs K N PRep (pre p c + o) X
  pc : ∀ b, (X b).pc = 0x100458c#64
  last : Last p L
  cL : c < L
  o_le : o ≤ (iv p c).2.2
  r64 : (iv p c).2.2 - o < 64
  m64 : (pre p c + o) % 64 = 0
  x27 : ∀ b, (X b).regs.read 27#5 = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x28 : ∀ b, (X b).regs.read 28#5 = (iv p c).1 + BitVec.ofNat 64 o
  x25 : ∀ b, (X b).regs.read 25#5 = (iv p c).2.1 + BitVec.ofNat 64 o
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 (pre p c + o)
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - c)
  x26 : ∀ b, (X b).regs.read 26#5 = p.iovAt + BitVec.ofNat 64 (24 * (c + 1))
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen
  o88 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 88) = BitVec.ofNat 64 (L - c)

end Q791.GOpenC
end

section
-- module Solutions.Q853S.Q791.GSealBase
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

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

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

end Q791.GSeal
end

section
-- module Solutions.Q853S.Q791.GSealErrPre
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

A copy of `Q789.SealErr.prologue`'s second half and of `Q789.SealErr.branches`, relative to the
static's entry pair `T` (the frame slots hold `T`'s registers).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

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

end Q791.GSeal
end

section
-- module Solutions.Q853S.Q791.GSealErrBr
/-!
# q791 generic seal: the static's first two checks (tag buffer, nonce length) to `ERR_put_error`

A copy of `Q789.SealErr.branches` from `GMid0` (relative to the static's entry `T`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-- At the call `bl ERR_put_error` (0x1004f38 entered, return 0x1003c24). -/
structure GAtPut (T : Bool → State) (lo b2 : BitVec 64) (tl : Nat) (reason line : Nat)
    (U : Bool → State) : Prop where
  fr : GFr T lo b2 tl U
  pc : ∀ b, (U b).pc = 0x1004f38#64
  x0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 30
  x1 : ∀ b, (U b).regs.read 1#5 = 0#64
  x2 : ∀ b, (U b).regs.read 2#5 = BitVec.ofNat 64 reason
  x3 : ∀ b, (U b).regs.read 3#5 = 0x10002c6#64
  x4 : ∀ b, (U b).regs.read 4#5 = BitVec.ofNat 64 line
  x30 : ∀ b, (U b).regs.read 30#5 = 0x1003c24#64

end Q791.GSeal
end

section
-- module Solutions.Q853S.Q791.GSealErrPost
/-!
# q791 generic seal: `ERR_put_error` and the static's epilogue, to `StaticOut`

```
0x1003c20  bl   ERR_put_error
0x1003c24  mov  w0, wzr
0x1003c28  mov  sp, x29
0x1003c2c  ldp  x20, x19 / x22, x21 / x24, x23 / x26, x25 / x28, x27 at sp + 80 .. 16
0x1003c40  ldp  x29, x30, [sp], #96
0x1003c44  ret
```

`gput_out`: from the call `bl ERR_put_error` on any of the static's error paths (`GAtPut`), the
put in lockstep (`reach_call` with `ErrOk.put`), the static's epilogue (`gepilogue`), and the
`StaticOut` at its return with verdict `false`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-- The static's return state's description, from the put's return state `P`. -/
structure GFin (T P V : Bool → State) : Prop where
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
  x0 : ∀ b, (V b).regs.read 0#5 = 0#64
  hi : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 → (V b).regs.read i = (T b).regs.read i

/-- The secrets at the call to `ERR_put_error` from the static: the caller's, `x5`–`x20`, the SIMD
registers except the low halves of `v8`–`v15`, the flags, and the stack below the method's entry
`sp`. -/
noncomputable def putSec (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i ∨ (5 ≤ i.toNat ∧ i.toNat ≤ 20)
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ stackBelow p.stackLo top a

end Q791.GSeal
end

section
-- module Solutions.Q853S.Q791.GSealAsm1Call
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

namespace Q791.GSeal.Asm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GSeal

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

end Q791.GSeal.Asm1
end

section
-- module Solutions.Q853S.Q791.GSealAsm1Key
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

namespace Q791.GSeal.Asm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GSeal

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

end Q791.GSeal.Asm1
end

section
-- module Solutions.Q853S.Q791.GSealAsm1Kern
/-!
# q791 generic seal, assembly-kernel path: the kernel call (0x10040e4 → 0x10041d4)

Generic copy of `SealAsm1.kcall`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GSeal

/-- After the kernel (0x10041d4). -/
structure GAtB (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (T : Bool → State) :
    Prop where
  gen : GGen p s Te b2 fs T
  pc : ∀ b, (T b).pc = 0x10041d4#64
  loc : ∀ b, Loc p b2 (T b).mem

end Q791.GSeal.Asm1
end

section
-- module Solutions.Q853S.Q791.GSealAsm1Mid
/-!
# q791 generic seal, assembly-kernel path: from the nonce copy to the kernel call
(0x1003ca4 → 0x10040e4)

Generic copy of `SealAsm1Mid` (`adSeg`, `midSeg`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GSeal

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

end Q791.GSeal.Asm1
end

section
-- module Solutions.Q853S.Q791.GSealAsm1Tail
/-!
# q791 generic seal, assembly-kernel path: the tag copy, `*out_tag_len`, the static's epilogue
(0x10041d4 → `ret` 0x1003c44)

Generic copy of `SealAsm1Tail` (`fin0`, `tailSeg`), and `gepilogue1`: `GSeal.gepilogue` from
0x1003c28 (no `mov w0, wzr`), keeping `x0`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GSeal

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

end Q791.GSeal.Asm1
end

section
-- module Solutions.Q853S.Q791.GSealAsm2Gen
/-!
# q791 generic seal, two iovecs (`gseal_asm2`): the invariant without `x25`, leaf calls

Generic copy of `SealAsm2.GenB` / `reach_leafB` / `chcall`, relative to the method's entry pair
`s` and the static's entry pair `Te` (`GGen` without its `x25` clause).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1

/-- `GGen` without the `x25` clause. -/
structure GGenB (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (X : Bool → State) :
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

end Q791.GSeal.Asm2
end

section
-- module Solutions.Q853S.Q791.GSealAsm2Key
/-!
# q791 generic seal, two iovecs: the key copy and the nonce `memmove`, keeping `x21`, `x27`

`GSeal.Asm1.gkeySeg`, whose continuation also learns `x21 = K` (the key) and `x27 = N` (the
nonce), which the two-iovec path passes to `CRYPTO_chacha_20`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1

/-- `GAtA` with the key and nonce registers. -/
structure GAtA2 (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64)
    (T : Bool → State) : Prop where
  a : GAtA p s Te b2 fs T
  x21 : ∀ b, (T b).regs.read 21#5 = K
  x27 : ∀ b, (T b).regs.read 27#5 = N

end Q791.GSeal.Asm2
end

section
-- module Solutions.Q853S.Q791.GSealAsm2Mid
/-!
# q791 generic seal, two iovecs (generic copy of `SealAsm2`): from 0x1003de0 to the kernel call, two iovecs

After the second iovec's encryption the static is back at 0x1003de0 (`AtE`), with the second
output's address and length at `sp + 672`, `sp + 680`. `ldp x0, x1, [x22]; ldr x2, [x22, #16]`
load the first iovec, `cbz x20` picks the AD chunk or zeros, and the kernel runs (`adSeg2`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1

/-- At 0x1003de0 after the second iovec's encryption. -/
structure GAtE (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (v1 : Iovec) (T : Bool → State) :
    Prop where
  gen : GGen p s Te b2 fs T
  pc : ∀ b, (T b).pc = 0x1003de0#64
  loc : ∀ b, Loc p b2 (T b).mem
  z656 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 656) 4
  o672 : ∀ b, (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 672) = v1.1
  o680 : ∀ b, (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 680) = BitVec.ofNat 64 v1.2.2
  pub : ∀ i, i < 16 → (T false).mem.read8 (sp3 b2 + BitVec.ofNat 64 672 + BitVec.ofNat 64 i)
      = (T true).mem.read8 (sp3 b2 + BitVec.ofNat 64 672 + BitVec.ofNat 64 i)
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (T b).regs.read 22#5 = p.iovAt

end Q791.GSeal.Asm2
end

section
-- module Solutions.Q853S.Q791.GSealAsm2Tail
/-!
# q791 generic seal, two iovecs (generic copy of `SealAsm2`): the second iovec's ciphertext words (0x10040bc → 0x1003de0)

`ldr x8, [x22, #24]` loads the second output pointer, `str x9, [sp, #0x2a8]`,
`str x8, [sp, #0x2a0]` store the length and pointer for the kernel, and `cbnz x24` (two iovecs)
goes back to 0x1003de0 (`AtE`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1

/-- At 0x10040bc, the second iovec's length in `x9`. -/
structure GAtK (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (v1 : Iovec) (T : Bool → State) :
    Prop where
  gen : GGen p s Te b2 fs T
  pc : ∀ b, (T b).pc = 0x10040bc#64
  loc : ∀ b, Loc p b2 (T b).mem
  z656 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 656) 4
  x9 : ∀ b, (T b).regs.read 9#5 = BitVec.ofNat 64 v1.2.2
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (T b).regs.read 22#5 = p.iovAt
  x24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 2

end Q791.GSeal.Asm2
end

section
-- module Solutions.Q853S.Q791.GSealAsm2Join
/-!
# q791 generic seal, two iovecs: the rest of the second iovec (0x1004090 → 0x10040bc)

At 0x1004090 the first `c` bytes of the second iovec are done (`c = 0`, or `min len1 (64 - r)`
after the XOR loop), `w5` holds the next block counter. `ldr x9, [x22, #40]; mov x25, x28;
subs x2, x9, x8; b.ls`: when `len1 > c`, `CRYPTO_chacha_20(out1 + c, in1 + c, len1 - c, key,
nonce, w5)` encrypts the rest and `ldr x9, [x22, #40]` reloads `len1`. Both reach 0x10040bc
(`AtK`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1

/-- At 0x1004090: `c` bytes of the second iovec done, the next block counter in `x5`. -/
structure GAtJ (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (c : Nat) (w5 : BitVec 64)
    (T : Bool → State) : Prop where
  gen : GGenB p s Te b2 fs T
  pc : ∀ b, (T b).pc = 0x1004090#64
  loc : ∀ b, Loc p b2 (T b).mem
  z656 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 656) 4
  x5 : ∀ b, (T b).regs.read 5#5 = w5
  x8 : ∀ b, (T b).regs.read 8#5 = BitVec.ofNat 64 c
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x21 : ∀ b, (T b).regs.read 21#5 = K
  x22 : ∀ b, (T b).regs.read 22#5 = p.iovAt
  x24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 2
  x27 : ∀ b, (T b).regs.read 27#5 = N
  x28 : ∀ b, (T b).regs.read 28#5 = BitVec.ofNat 64 p.tagLen

/-- What the second iovec's encryption needs of the second iovec, the key `K` and the nonce `N`
(the key and the nonce only off the stack below `sp3`: they may lie in the caller's frame). -/
structure GV1Ok (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64)
    (v1 : Iovec) : Prop where
  ci : GCBuf p b2 fs (v1.2.1, v1.2.2)
  co : GCBuf p b2 fs (v1.1, v1.2.2)
  rd : ∀ b a, InBuf (v1.2.1, v1.2.2) a → IsReadable (s b).mem a
  rw : ∀ b a, InBuf (v1.1, v1.2.2) a → IsRw (s b).mem a
  gw : ∀ b a, InBuf (v1.1, v1.2.2) a → GW p (glueSealShape p) (s b) a
  sd : SameOrDisjoint (v1.1, v1.2.2) (v1.2.1, v1.2.2)
  kc : K.toNat + 32 ≤ 2 ^ 64 ∧ ∀ a, InBuf (K, 32) a → ¬ stackBelow p.stackLo (sp3 b2) a
  kr : ∀ b a, InBuf (K, 32) a → IsReadable (s b).mem a
  nc : N.toNat + 12 ≤ 2 ^ 64 ∧ ∀ a, InBuf (N, 12) a → ¬ stackBelow p.stackLo (sp3 b2) a
  nr : ∀ b a, InBuf (N, 12) a → IsReadable (s b).mem a
  v24 : ∀ b, (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 24) = v1.1
  v32 : ∀ b, (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 32) = v1.2.1
  v40 : ∀ b, (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 40) = BitVec.ofNat 64 v1.2.2
  ivR : ∀ b i, i < 48 → IsReadable (s b).mem (p.iovAt + BitVec.ofNat 64 i) ∧
    ¬ GW p (glueSealShape p) (s b) (p.iovAt + BitVec.ofNat 64 i)

end Q791.GSeal.Asm2
end

section
-- module Solutions.Q853S.Q791.GSealAsm2Xor
/-!
# q791 generic seal, two iovecs (generic copy of `SealAsm2`): the partial block's keystream over the second iovec (0x1003cf8 → 0x1004090)

After `CRYPTO_chacha_20` wrote one keystream block at `sp + 0x70` (`AtC`): `mov x8, xzr;
sub x9, x26, x25; add x10, x24, x25`, the XOR loop (`xor_loop`) over the first
`min len1 (64 - r)` bytes of the second iovec, `ldr x24, [sp, #88]` (2 again),
`add w5, w23, #2` (the next block counter) and `b 0x1004090` (`AtJ`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1

/-- At 0x1003cf8, after the keystream block for the partial block (`r = len0 % 64 ≠ 0`). -/
structure GAtC (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (len0 r : Nat)
    (T : Bool → State) : Prop where
  gen : GGenB p s Te b2 fs T
  pc : ∀ b, (T b).pc = 0x1003cf8#64
  loc : ∀ b, Loc p b2 (T b).mem
  z656 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 656) 4
  o88 : ∀ b, (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 88) = BitVec.ofNat 64 2
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x21 : ∀ b, (T b).regs.read 21#5 = K
  x22 : ∀ b, (T b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (T b).regs.read 23#5 = BitVec.ofNat 64 len0 >>> 6
  x24 : ∀ b, (T b).regs.read 24#5 = sp3 b2 + BitVec.ofNat 64 112
  x25 : ∀ b, (T b).regs.read 25#5 = BitVec.ofNat 64 r
  x26 : ∀ b, (T b).regs.read 26#5 = BitVec.ofNat 64 64
  x27 : ∀ b, (T b).regs.read 27#5 = N
  x28 : ∀ b, (T b).regs.read 28#5 = BitVec.ofNat 64 p.tagLen

end Q791.GSeal.Asm2
end

section
-- module Solutions.Q853S.Q791.GSealAsm2Ks
/-!
# q791 generic seal, two iovecs (generic copy of `SealAsm2`): the keystream block for the partial block (0x1003cc8 → 0x1003cf8)

With `r = len0 % 64 ≠ 0` (`AtR`): `movi v0.2d, #0`, the arguments `x0 = x1 = sp + 0x70`,
`w2 = 64`, `x3 = key`, `x4 = nonce` (`w5` already the block counter), `str x24, [sp, #88]`,
`mov w26, #64`, `add x24, sp, #0x70`, two `stp q0, q0` zeroing `[sp + 0x70, sp + 0xb0)`, and
`bl CRYPTO_chacha_20` (`chcall`) writes one keystream block there (`AtC`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1

/-- At 0x1003cc8, `r = len0 % 64 ≠ 0`. -/
structure GAtR (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (len0 r : Nat)
    (T : Bool → State) : Prop where
  gen : GGenB p s Te b2 fs T
  pc : ∀ b, (T b).pc = 0x1003cc8#64
  loc : ∀ b, Loc p b2 (T b).mem
  z656 : ∀ b, Zero (T b).mem (sp3 b2 + BitVec.ofNat 64 656) 4
  x5 : ∀ b, (T b).regs.read 5#5 = addw (BitVec.ofNat 64 len0 >>> 6) 0x001#12
  x19 : ∀ b, (T b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x21 : ∀ b, (T b).regs.read 21#5 = K
  x22 : ∀ b, (T b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (T b).regs.read 23#5 = BitVec.ofNat 64 len0 >>> 6
  x24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 2
  x25 : ∀ b, (T b).regs.read 25#5 = BitVec.ofNat 64 r
  x27 : ∀ b, (T b).regs.read 27#5 = N
  x28 : ∀ b, (T b).regs.read 28#5 = BitVec.ofNat 64 p.tagLen

end Q791.GSeal.Asm2
end

section
-- module Solutions.Q853S.Q791.GSealCBranch
/-!
# q791 `gseal_c`: from the checks to the C fallback (0x1003d44)

`SealAsm2.branchK2` for the C fallback: the dispatch reaches 0x1003d44 by one of three edges:

* no iovec (`cbz x2` taken to 0x1003c48): `mov x23, x2; mov x22, x1; cmp x20, #2; stp x5, x3,
  [sp, #96]`, `b.cc` not taken (at least two AD chunks), `b` 0x1003d44;
* more than two iovecs: the length sum loop, `b.cc` taken to 0x1003c60, `mov x22, x1;
  mov x23, x2; cmp x2, #2; stp x5, x3, [sp, #96]`, `b.hi` taken;
* one or two iovecs and more than one AD chunk: as above, `b.hi` not taken, `cmp x20, #1`,
  `b.hi` taken.

`AtC`: the state at 0x1003d44, `AtKey` of the states with `pc` moved to 0x1003c7c (so
`SealAsm1.gen_key` applies).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2

/-- At 0x1003d44, described from the state `V` at `cmp x4, x25`. -/
structure AtC (p : ApiArgs) (b2 : BitVec 64) (V W : Bool → State) : Prop where
  pc : ∀ b, (W b).pc = 0x1003d44#64
  key : AtKey p b2 V (fun b => { W b with pc := 0x1003c7c#64 })

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.GSealCTag
/-!
# q791 `gseal_c`: the call of `calc_tag_post` (0x10041c0-0x10041d0)

`AtT`: the state at 0x10041c0, after the C fallback's encryption: `Gen`, `Loc`, `x19` the total
ciphertext length `clen`, `x21` the AD length `adlen` (the same in both runs), and the Poly1305
state at `sp3 + 0x70` holding a message of `mlen` bytes. `tagC`: `add x0, sp, #0x70;
add x1, sp, #0x270; mov x2, x19; mov x3, x21; bl calc_tag_post` and `CalcTag.calc_tag`, to
`AtB` at 0x10041d4 (`SealAsm1.tailSeg`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2 Q791.CalcTag

/-- The state at 0x10041c0. -/
structure AtT (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep)
    (clen adlen : BitVec 64) (mlen : Nat) (T : Bool → State) : Prop where
  gen : GGen p s Te b2 fs T
  pc : ∀ b, (T b).pc = 0x10041c0#64
  loc : ∀ b, Loc p b2 (T b).mem
  x19 : ∀ b, (T b).regs.read 19#5 = clen
  x21 : ∀ b, (T b).regs.read 21#5 = adlen
  poly : ∀ b, PolyHolds PRep (sp3 b2 + BitVec.ofNat 64 112) mlen (T b)

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.GSealCCall
/-!
# q791 `gseal_c`: a `bl` to a leaf function, in lockstep

`leafC`: from a `GenB` state at a `bl` (the arguments in place, the first `nregs` argument registers
equal in both runs), both runs return to the next instruction; memory changes only in the call's
outputs and the stack below `sp3`, permissions are kept, `x19`-`x29` are kept. The leaf contracts
are taken with every memory byte, every other register, the flags and the SIMD registers secret
(`callSec`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2

/-- The public registers of a call with `n` public argument registers. -/
noncomputable def prN (n : Nat) (i : BitVec 5) : Prop := i.toNat < n ∨ i = 30#5

/-- The state entering a leaf at `entry` from a `bl` returning to `ret`. -/
noncomputable def blS (t : State) (ret entry : BitVec 64) : State :=
  { t with regs := t.regs.write 30#5 ret, pc := entry }

/-- What the caller sees after a leaf call. -/
structure After (sh : PlainShape) (lo sp3v : BitVec 64) (Y T : State) : Prop where
  regs : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → T.regs.read i = Y.regs.read i
  mem : ∀ a, ¬ PlainOut sh a → ¬ stackBelow lo sp3v a → T.mem.read8 a = Y.mem.read8 a
  perm : ∀ a, T.mem.perm a = Y.mem.perm a ∧ T.mem.vmMeta a = Y.mem.vmMeta a

end Q791.GSealC

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2

section
variable {p : ApiArgs} {s Te : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64}
variable {k : State → State} {Q : (Bool → State) → Prop}

/-- The common hypotheses of a `bl` at `pcv` (file offset `o`) to `entry`. -/
structure BL (pcv : BitVec 64) (o : Nat) (entry : BitVec 64) : Prop where
  dec : ∃ off, decode (word o) = some (.bl off) ∧ pcv + off = entry
  ha : pcv = BitVec.ofNat 64 (0x1001000 + o)
  ho : o + 4 ≤ 0xe000
  h4 : o % 4 = 0
  hm : ¬ InMain pcv
  ret : pcv + 4#64 ∈ returnSites entry
  ne0 : pcv ≠ 0x1005660#64
  ne1 : entry ≠ pcv + 4#64

end

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.GSealCFacts
/-!
# q791 `gseal_c`: facts from the method's precondition about every iovec and AD chunk

`CS`: what the segments use of the method's precondition. For each iovec (`OpenC.iv p j`) and AD
chunk (`OpenC.av p j`): its array words (readable, as on entry), its buffers' bounds, readability
and writability; each iovec's output is its input or disjoint from it.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2
open Q791.OpenC (iv av lens pre ctLen adLen )

section
variable {p : ApiArgs}

theorem ins_len : (glueSealShape p).ins.length = p.adv.length + p.iov.length + 1 := by
  simp [glueSealShape]

end

/-- What the segments use of the method's precondition. -/
structure CS (k : State → State) (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) : Prop where
  H : GHyp p s b2 fs
  hk : KernelOk k
  hH : HeapOk_v2 (kernelProgram k) HInv
  hA : ∀ b, ApiPre HInv EInv env p (glueSealShape p) (s b)
  hGP : ∀ b, GluePre p (s b)
  kb : K.toNat + 32 ≤ 2 ^ 64
  nb : N.toNat + 12 ≤ 2 ^ 64
  kns : ∀ a, InBuf (K, 32) a → ¬ stackBelow p.stackLo (sp3 b2) a
  nns : ∀ a, InBuf (N, 12) a → ¬ stackBelow p.stackLo (sp3 b2) a
  krd : ∀ b a, InBuf (K, 32) a → IsReadable (s b).mem a
  nrd : ∀ b a, InBuf (N, 12) a → IsReadable (s b).mem a
  hsmall : (p.iov.map fun v => v.2.2).sum < callLimit
  hP : PolyOk (kernelProgram k) PRep

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.GSealCInv
/-!
# q791 `gseal_c`: what every state after the Poly1305 key keeps

`SB ml X`: `GenB`, the frame words `Loc` (`[96]`, `[104]`), the key pointer `[88]`, `x21` (the AD
length) the same in both runs, and the Poly1305 state at `sp3 + 112` holding a message of the public length `ml`.
`SL ml X`: `SB` with `tag_len` at `[32]` and the nonce pointer at `[64]` (the iovec loop).

`Keeps B X Y`: memory changed only in the buffer `B` and the stack below `sp3`; `Avoid b2 B lo hi`:
`B` misses the frame bytes `[lo, hi)`. The leaf calls from an `SB` state (`chaS`, `updS`, `mmS`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2
open Q791.OpenC (KR iv av lens pre ctLen adLen )

/-- The Poly1305 state's address, `sp + 0x70`. -/
noncomputable abbrev qs (b2 : BitVec 64) : BitVec 64 := sp3 b2 + BitVec.ofNat 64 112

/-- What every state from the Poly1305 key on keeps, `ml` message bytes absorbed. -/
structure SB (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml : Nat)
    (X : Bool → State) : Prop where
  gen : GGenB p s Te b2 fs X
  loc : ∀ b, Loc p b2 (X b).mem
  o88 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 88) = K
  x21 : (X false).regs.read 21#5 = (X true).regs.read 21#5
  poly : ∀ b, PolyHolds PRep (qs b2) ml (X b)

/-- `SB` with `tag_len` at `[32]` and the nonce pointer at `[64]`. -/
structure SL (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml : Nat)
    (X : Bool → State) : Prop where
  sb : SB p s Te b2 fs K N PRep ml X
  o32 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 32) = BitVec.ofNat 64 p.tagLen
  o64 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 64) = N

/-- Memory changed only in `B` and the stack below `sp3`. -/
noncomputable def Keeps (p : ApiArgs) (b2 : BitVec 64) (B : Buf) (X Y : Bool → State) : Prop :=
  ∀ b a, ¬ InBuf B a → ¬ stackBelow p.stackLo (sp3 b2) a → (Y b).mem.read8 a = (X b).mem.read8 a

/-- `B` misses the frame bytes `[lo, hi)`. -/
noncomputable def Avoid (b2 : BitVec 64) (B : Buf) (lo hi : Nat) : Prop :=
  ∀ o, lo ≤ o → o < hi → ¬ InBuf B (sp3 b2 + BitVec.ofNat 64 o)

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.GSealCKey
/-!
# q791 `gseal_c`: the Poly1305 key and `CRYPTO_poly1305_init` (0x1003d44 → 0x1003d7c)

`keyC`: from `AtM`, the key pointer goes to `[88]`, `x24` = nonce, the 32 bytes at `sp + 0x300`
are zeroed and run through ChaCha20, and `CRYPTO_poly1305_init(sp + 0x70, sp + 0x300)` makes the
state at `sp + 0x70` hold the empty message (`K1`). The key bytes are secret and not tracked.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2
open Q791.OpenC (KR )

/-- The state at 0x1003d44. -/
structure AtM (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (W : Bool → State) : Prop where
  gen : GGen p s Te b2 fs W
  pc : ∀ b, (W b).pc = 0x1003d44#64
  loc : ∀ b, Loc p b2 (W b).mem
  x0 : ∀ b, (W b).regs.read 0#5 = K
  x6 : ∀ b, (W b).regs.read 6#5 = N
  x19 : ∀ b, (W b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (W b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length

/-- After `CRYPTO_poly1305_init` (0x1003d7c). -/
structure K1 (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  gen : GGenB p s Te b2 fs X
  pc : ∀ b, (X b).pc = 0x1003d7c#64
  loc : ∀ b, Loc p b2 (X b).mem
  o88 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 88) = K
  poly : ∀ b, PolyHolds PRep (qs b2) 0 (X b)
  x19 : ∀ b, (X b).regs.read 19#5 = p.advAt
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length
  x22 : ∀ b, (X b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (X b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length
  x24 : ∀ b, (X b).regs.read 24#5 = N
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.GSealCAd
/-!
# q791 `gseal_c`: the AD loop and its padding (0x1003d7c → 0x1003e00 / 0x1003e2c)

`AdI j`: at the loop's head (0x1003d88) with the first `j` AD chunks absorbed (`adPL p j` bytes).
`AdE`: after the loop (0x1003da8). `AD2 ml pcv`: at the scan (0x1003e00, some iovec) or the
empty path (0x1003e2c), `x4` = nonce, `ml` bytes absorbed.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2
open Q791.OpenC (KR av adLen adPL )

/-- The AD loop's head (0x1003d88): `j` chunks absorbed. -/
structure AdI (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (j : Nat)
    (X : Bool → State) : Prop where
  sb : SB p s Te b2 fs K N PRep (adPL p j) X
  pc : ∀ b, (X b).pc = 0x1003d88#64
  lt : j < p.adv.length
  x19 : ∀ b, (X b).regs.read 19#5 = p.advAt + BitVec.ofNat 64 (16 * j)
  x20 : ∀ b, (X b).regs.read 20#5 = p.advAt + BitVec.ofNat 64 (16 * p.adv.length)
  x21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (adPL p j)
  x22 : ∀ b, (X b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (X b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length
  x24 : ∀ b, (X b).regs.read 24#5 = N
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

/-- After the AD loop (0x1003da8). -/
structure AdE (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep)
    (X : Bool → State) : Prop where
  sb : SB p s Te b2 fs K N PRep (adLen p) X
  pc : ∀ b, (X b).pc = 0x1003da8#64
  x21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (adLen p)
  x22 : ∀ b, (X b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (X b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length
  x24 : ∀ b, (X b).regs.read 24#5 = N
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

/-- After the AD (0x1003dc8 or at the scan / the empty path). -/
structure AD2 (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml : Nat)
    (pcv : BitVec 64) (X : Bool → State) : Prop where
  sb : SB p s Te b2 fs K N PRep ml X
  pc : ∀ b, (X b).pc = pcv
  x22 : ∀ b, (X b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (X b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length
  x24 : ∀ b, (X b).regs.read 24#5 = N
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

/-- `AD2` with `x4` = nonce. -/
structure AD3 (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml : Nat)
    (pcv : BitVec 64) (X : Bool → State) : Prop where
  ad : AD2 p s Te b2 fs K N PRep ml pcv X
  x4 : ∀ b, (X b).regs.read 4#5 = N

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.GSealCScan
/-!
# q791 `gseal_c`: the scan for the last nonempty iovec and the empty path

`scanSeg` (0x1003e00): from the last iovec backwards to the last nonempty one (`AtL L`, at
0x1003e5c), or, all lengths zero, to the empty path (0x1003e2c). `emptySeg`: the empty path,
`CRYPTO_chacha_20(0, 0, 0, key, nonce, 1)`, `update(st, 0, 0)`, `x19 = 0`, to `AtT`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2
open Q791.OpenC (KR iv Last )

/-- The last nonempty iovec found (0x1003e5c). -/
structure AtL (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml L : Nat)
    (X : Bool → State) : Prop where
  sb : SB p s Te b2 fs K N PRep ml X
  pc : ∀ b, (X b).pc = 0x1003e5c#64
  last : Last p L
  x8 : ∀ b, (X b).regs.read 8#5 = 0#64 - BitVec.ofNat 64 L
  x22 : ∀ b, (X b).regs.read 22#5 = p.iovAt
  x4 : ∀ b, (X b).regs.read 4#5 = N
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

/-- The scan loop's head (0x1003e14). -/
structure ScI (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml c : Nat)
    (X : Bool → State) : Prop where
  sb : SB p s Te b2 fs K N PRep ml X
  pc : ∀ b, (X b).pc = 0x1003e14#64
  lt : c < p.iov.length
  tail : ∀ j, c < j → j < p.iov.length → (iv p j).2.2 = 0
  x8 : ∀ b, (X b).regs.read 8#5 = 0#64 - BitVec.ofNat 64 c
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (24 * c + 16)
  x4 : ∀ b, (X b).regs.read 4#5 = N
  x22 : ∀ b, (X b).regs.read 22#5 = p.iovAt
  x23 : ∀ b, (X b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length
  x24 : ∀ b, (X b).regs.read 24#5 = N
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.GSealCFirst
/-!
# q791 `gseal_c`: the first iovec, the loop's dispatch and the last chunk

`AtH L c o` (0x1003ea0): the loop's head at iovec `c < L` (`L` the last nonempty iovec), offset `o`.
`NN L m e` (0x1003e90): the next chunk is iovec `m ≤ L` from offset `e`. `AtZ c o` (0x1004194): the
rest of iovec `c` from offset `o` is the last chunk, encrypted and absorbed directly (`finSeg`,
to `AtT`). `firstSeg`: from `AtL` (0x1003e5c) to `AtH L 0 0`, or to `AtZ 0 0` when `L = 0`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2
open Q791.OpenC (KR iv Last w32 )

/-- The loop's head (0x1003ea0): iovec `c < L` at offset `o`. -/
structure AtH (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L c o : Nat)
    (X : Bool → State) : Prop where
  sl : ∃ ml, SL p s Te b2 fs K N PRep ml X
  pc : ∀ b, (X b).pc = 0x1003ea0#64
  last : Last p L
  cL : c < L
  o_le : o ≤ (iv p c).2.2
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p c).2.1 + BitVec.ofNat 64 o
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p c).1 + BitVec.ofNat 64 o
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x25 : ∀ b, (X b).regs.read 25#5 = p.iovAt + BitVec.ofNat 64 (24 * (c + 1))
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - c)
  x4 : ∀ b, (X b).regs.read 4#5 = N
  x22 : (X false).regs.read 22#5 = (X true).regs.read 22#5
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5

/-- The next chunk (0x1003e90): iovec `m ≤ L` from offset `e`. -/
structure NN (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (L m e : Nat)
    (X : Bool → State) : Prop where
  sl : ∃ ml, SL p s Te b2 fs K N PRep ml X
  pc : ∀ b, (X b).pc = 0x1003e90#64
  last : Last p L
  mL : m ≤ L
  e_le : e ≤ (iv p m).2.2
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p m).2.1 + BitVec.ofNat 64 e
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p m).1 + BitVec.ofNat 64 e
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p m).2.2 - e)
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  x22 : (X false).regs.read 22#5 = (X true).regs.read 22#5
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5

/-- The last chunk (0x1004194): the rest of iovec `c` from offset `o`. -/
structure AtZ (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (c o : Nat)
    (X : Bool → State) : Prop where
  sb : ∃ ml, SB p s Te b2 fs K N PRep ml X
  pc : ∀ b, (X b).pc = 0x1004194#64
  c_lt : c < p.iov.length
  o_le : o ≤ (iv p c).2.2
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p c).2.1 + BitVec.ofNat 64 o
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p c).1 + BitVec.ofNat 64 o
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x4 : ∀ b, (X b).regs.read 4#5 = N
  x25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 p.tagLen
  x22 : (X false).regs.read 22#5 = (X true).regs.read 22#5
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.GSealCGath
/-!
# q791 `gseal_c`: the gather of a 64-byte block into the bounce buffer (0x1003f00-0x1003fc0)

The port of `OpenC`'s gather (0x1004598-0x1004658, shifted by `-0x698`, registers `x23..x27`
renamed `x22..x26`, the rest's slot `[96]` now `[56]`, the count's `[88]` now `[72]`). The head
left `r = ℓ_c - o` bytes (`0 < r < 64`) of iovec `c` at the position `T`. The gather copies them,
then whole iovecs, into the bounce buffer at `sp + 768`, until 64 bytes are gathered (`B64`) or the
iovecs run out (`LBE`). Only the lockstep and the footprints are tracked, not the bytes.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2
open Q791.OpenC (KR iv Last pre ctLen
  zb w32 )

/-- What the gather keeps: the head's iovec `c`, offset `o`, and its registers. -/
structure GK (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml L c o T : Nat)
    (X : Bool → State) : Prop where
  sl : SL p s Te b2 fs K N PRep ml X
  last : Last p L
  cL : c < L
  hT : T = pre p c + o
  o_lt : o < (iv p c).2.2
  r64 : (iv p c).2.2 - o < 64
  x14 : ∀ b, (X b).regs.read 14#5 = BitVec.ofNat 64 64
  x15 : ∀ b, (X b).regs.read 15#5 = sp3 b2 + BitVec.ofNat 64 768
  x25 : ∀ b, (X b).regs.read 25#5 = p.iovAt + BitVec.ofNat 64 (24 * (c + 1))
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x28 : ∀ b, (X b).regs.read 28#5 = (iv p c).1 + BitVec.ofNat 64 o
  x22 : (X false).regs.read 22#5 = (X true).regs.read 22#5
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  o72 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 72) = BitVec.ofNat 64 (L - c)

/-- The gather loop's head (0x1003f18): `f` bytes gathered, `n` to copy from iovec `j` at `i0`. -/
structure GL (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml L c o T : Nat)
    (f j i0 n : Nat) (X : Bool → State) : Prop where
  gk : GK p s Te b2 fs K N PRep ml L c o T X
  pc : ∀ b, (X b).pc = 0x1003f18#64
  cj : c ≤ j
  jL : j ≤ L
  hpos : T + f = pre p j + i0
  hfull : i0 + n = (iv p j).2.2
  hfn : f + n ≤ 64
  pos : 0 < f + n
  x17 : ∀ b, (X b).regs.read 17#5 = BitVec.ofNat 64 n
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 f
  x13 : ∀ b, (X b).regs.read 13#5 = BitVec.ofNat 64 f
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p j).2.1 + BitVec.ofNat 64 i0
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - j)
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 f

/-- After copying iovec `j` (0x1003f40): `g` bytes gathered, `f` before it. -/
structure GJ (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml L c o T : Nat)
    (f g j : Nat) (X : Bool → State) : Prop where
  gk : GK p s Te b2 fs K N PRep ml L c o T X
  pc : ∀ b, (X b).pc = 0x1003f40#64
  cj : c ≤ j
  jL : j ≤ L
  hpos : T + g = pre p (j + 1)
  fg : f ≤ g
  g0 : 0 < g
  g64 : g ≤ 64
  x12 : ∀ b, (X b).regs.read 12#5 = BitVec.ofNat 64 f
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (g - f)
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - j)
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 f

/-- A full block gathered (0x1003fa8): `g` bytes before iovec `m`, `64 - g` of it after. -/
structure G40 (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml L c o T : Nat)
    (g m : Nat) (X : Bool → State) : Prop where
  gk : GK p s Te b2 fs K N PRep ml L c o T X
  pc : ∀ b, (X b).pc = 0x1003fa8#64
  cm : c < m
  mL : m ≤ L
  hpos : T + g = pre p m
  g64 : g ≤ 64
  lt : 64 - g < (iv p m).2.2
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 g
  x11 : ∀ b, (X b).regs.read 11#5 = BitVec.ofNat 64 (64 - g)
  x10 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 ((iv p m).2.2 - (64 - g))
  x16 : ∀ b, (X b).regs.read 16#5 = (iv p m).1
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p m).2.1
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)

/-- The bounce of a full block (0x1003fe4): the gather stopped at offset `e` of iovec `m`. -/
structure B64 (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml L c o T : Nat)
    (m e : Nat) (X : Bool → State) : Prop where
  gk : GK p s Te b2 fs K N PRep ml L c o T X
  pc : ∀ b, (X b).pc = 0x1003fe4#64
  cm : c < m
  mL : m ≤ L
  hpos : T + 64 = pre p m + e
  lt : e < (iv p m).2.2
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 64
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p m).2.1 + BitVec.ofNat 64 e
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p m).1 + BitVec.ofNat 64 e
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 ((iv p m).2.2 - e)
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 64

/-- The last bounce (0x10040f0): the ciphertext ends `g` bytes after `T`. -/
structure LBE (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml L c o T : Nat)
    (g : Nat) (X : Bool → State) : Prop where
  gk : GK p s Te b2 fs K N PRep ml L c o T X
  pc : ∀ b, (X b).pc = 0x10040f0#64
  hpos : T + g = ctLen p
  g0 : 0 < g
  g64 : g ≤ 64
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 g
  b832 : ∀ b, (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 g

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.GSealCHead
/-!
# q791 `gseal_c`: the loop's head (0x1003ea0-0x1003f14)

`headBlocks`: from `AtH`, the whole 64-byte blocks of the rest of iovec `c` are encrypted in
place (`chaIov`) and absorbed (`updIov`), to `H8` (0x1003ef4) with fewer than 64 bytes left.
`h8Step`: none left, the next iovec (to `NN`); else the gather starts (to `GL`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2
open Q791.OpenC (KR iv Last pre ctLen
  zb w32 )

/-- At 0x1003ef4: iovec `c` is consumed up to `o`, with fewer than 64 bytes left. -/
structure H8 (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml L c o : Nat)
    (X : Bool → State) : Prop where
  sl : SL p s Te b2 fs K N PRep ml X
  pc : ∀ b, (X b).pc = 0x1003ef4#64
  last : Last p L
  cL : c < L
  o_le : o ≤ (iv p c).2.2
  r64 : (iv p c).2.2 - o < 64
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p c).2.2 - o)
  x28 : ∀ b, (X b).regs.read 28#5 = (iv p c).1 + BitVec.ofNat 64 o
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p c).2.1 + BitVec.ofNat 64 o
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - c)
  x25 : ∀ b, (X b).regs.read 25#5 = p.iovAt + BitVec.ofNat 64 (24 * (c + 1))
  x22 : (X false).regs.read 22#5 = (X true).regs.read 22#5
  x23 : (X false).regs.read 23#5 = (X true).regs.read 23#5
  o72 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 72) = BitVec.ofNat 64 (L - c)

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.GSealCScat
/-!
# q791 `gseal_c`: the scatter of a bounced block, and the return to the next chunk

The port of `OpenC`'s scatter (0x10046d8-0x100471c, shifted by `-0x694`; registers
`x23 x27 x22 x28 x24 x26` renamed `x22 x26 x28 x27 x23 x25`).
`BK`: what the bounce of a full block keeps (the iovec `m` and offset `e` where the gather
stopped, in `x19`, `x20`, `x24`, `[sp, #80]`, `[sp, #56]`; the counter and position saved at
`[sp, #40]`, equal in both runs). `SC`: the scatter loop (0x1004044), at iovec `j` from offset
`i`, `u` bytes of the block done. At the end (0x1003e88): `NN` for iovec `m` from `e`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2
open Q791.OpenC (KR iv Last pre ctLen
  zb w32 )

/-- What the bounce of a full block keeps. -/
structure BK (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml L c o T m e : Nat)
    (X : Bool → State) : Prop where
  sl : SL p s Te b2 fs K N PRep ml X
  last : Last p L
  cL : c < L
  hT : T = pre p c + o
  o_lt : o < (iv p c).2.2
  cm : c < m
  mL : m ≤ L
  hpos : T + 64 = pre p m + e
  e_lt : e < (iv p m).2.2
  x19 : ∀ b, (X b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (m + 1))
  x20 : ∀ b, (X b).regs.read 20#5 = BitVec.ofNat 64 (L - m)
  x24 : ∀ b, (X b).regs.read 24#5 = (iv p m).2.1 + BitVec.ofNat 64 e
  o40 : (X false).mem.read64 (sp3 b2 + BitVec.ofNat 64 40) =
    (X true).mem.read64 (sp3 b2 + BitVec.ofNat 64 40)
  o48 : (X false).mem.read64 (sp3 b2 + BitVec.ofNat 64 48) =
    (X true).mem.read64 (sp3 b2 + BitVec.ofNat 64 48)
  o80 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 80) = (iv p m).1 + BitVec.ofNat 64 e
  o56 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 ((iv p m).2.2 - e)

/-- The scatter loop (0x1004044): iovec `j` from offset `i`; `x8 = a8` points at its output
pointer (the frame slot `[sp, #688]` for the head's iovec `c`). -/
structure SC (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml L c o T m e : Nat)
    (j i u : Nat) (a8 : BitVec 64) (X : Bool → State) : Prop where
  bk : BK p s Te b2 fs K N PRep ml L c o T m e X
  pc : ∀ b, (X b).pc = 0x1004044#64
  cj : c ≤ j
  jm : j ≤ m
  hj : (j = c ∧ i = o ∧ a8 = sp3 b2 + BitVec.ofNat 64 688 ∧
      ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 688) = (iv p c).1 + BitVec.ofNat 64 o) ∨
    (c < j ∧ i = 0 ∧ a8 = p.iovAt + BitVec.ofNat 64 (24 * j))
  i_le : i ≤ (iv p j).2.2
  hu : T + u = pre p j + i
  u64 : u < 64
  x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 (64 - u)
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p j).2.2 - i)
  x8 : ∀ b, (X b).regs.read 8#5 = a8
  x27 : ∀ b, (X b).regs.read 27#5 = sp3 b2 + BitVec.ofNat 64 (704 + u)
  x23 : ∀ b, (X b).regs.read 23#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)
  x25 : ∀ b, (X b).regs.read 25#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 (L - j)

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.GSealCLast
/-!
# q791 `gseal_c`: the last bounce (0x10040f0-0x1004188)

The input ends `g` bytes after the block start `T`: they are encrypted into `sp + 704` and
absorbed, then scattered (`S2`, 0x1004144) into the outputs; `x25 = [sp, #32]` (`tag_len`) and
the tag computation starts (`AtT`, 0x10041c0) with `x19 = x23 + g`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2
open Q791.OpenC (KR iv Last pre ctLen zb w32 cmpwPS )

/-- The last scatter loop (0x1004144): iovec `j` from offset `i`, `u` of the `g` bytes done. -/
structure S2 (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (PRep : PolyRep) (ml L c o T g : Nat)
    (j i u : Nat) (a8 : BitVec 64) (X : Bool → State) : Prop where
  sl : SL p s Te b2 fs K N PRep ml X
  pc : ∀ b, (X b).pc = 0x1004144#64
  last : Last p L
  cj : c ≤ j
  jL : j ≤ L
  hj : (j = c ∧ i = o ∧ a8 = sp3 b2 + BitVec.ofNat 64 696 ∧
      ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 696) = (iv p c).1 + BitVec.ofNat 64 o) ∨
    (c < j ∧ i = 0 ∧ a8 = p.iovAt + BitVec.ofNat 64 (24 * j))
  i_le : i ≤ (iv p j).2.2
  hu : T + u = pre p j + i
  ug : u < g
  hg : T + g = ctLen p
  g64 : g ≤ 64
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 (g - u)
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 ((iv p j).2.2 - i)
  x8 : ∀ b, (X b).regs.read 8#5 = a8
  x22 : ∀ b, (X b).regs.read 22#5 = sp3 b2 + BitVec.ofNat 64 (704 + u)
  x20 : ∀ b, (X b).regs.read 20#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)
  x25 : ∀ b, (X b).regs.read 25#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1))
  x28 : ∀ b, (X b).regs.read 28#5 = BitVec.ofNat 64 (L - j)
  x19 : (X false).regs.read 19#5 = (X true).regs.read 19#5

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.XSealBP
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
static is entered in `Q791.GSeal.StaticPre … s T b2 272 (b2 + 144) (b2 + 132) 0x100490c 12`; the
XChaCha20 method is assembled from any static path by `Q791.XSeal.xseal_of_static`.

This file states the XChaCha20 precondition, the three error paths of this wave (proved in
`XSealErr.lean`) and, for the next wave, the static's three success paths as generic slices.
-/

open Arm64 ChachaPolyCt

namespace Q791

/-- The precondition of M13's `CtCallOut`, for the XChaCha20 method, at `s` (`Q789.SealPre` with
`.xchacha`). -/
noncomputable def XSealPre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : State) : Prop :=
  EnvOk s ∧ s.dit = true ∧ s.sp.toNat % 16 = 0 ∧
    s.regs.read 30 ∈ returnSites (glueSealAddr .xchacha) ∧
    (ApiPre HInv EInv env p (glueSealShape p) s ∧ p.ae = .xchacha ∧ GluePre p s)

end Q791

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
-- module Solutions.Q853S.Q791.XSealPro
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

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr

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

end Q791.XSeal
end

section
-- module Solutions.Q853S.Q791.XSealJoin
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
`xjoin` runs the epilogue and discharges `Q789.SealErrQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

/-- At the join 0x1004930, with verdict `ok` and the error queue's outcome `w`. -/
structure WOut (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (p : ApiArgs)
    (s : Bool → State) (b2 : BitVec 64) (ok : Bool) (w : Live × List (BitVec 32))
    (V : Bool → State) : Prop where
  good : Good V
  il : ∀ b, ImageLoaded (V b)
  pc : ∀ b, (V b).pc = 0x1004930#64
  sp : ∀ b, (V b).sp = b2 + BitVec.ofNat 64 96
  x0 : ∀ b, (V b).regs.read 0#5 = if ok then 1#64 else 0#64
  x28 : ∀ b, (V b).regs.read 28#5 = (s b).regs.read 28#5
  slot : ∀ b, XWSlots (s b) b2 (V b).mem
  rw : ∀ b (o : Nat), 176 ≤ o → o + 8 ≤ 272 → RwN (V b).mem (b2 + BitVec.ofNat 64 o) 8
  v8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((V b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64
  low : LowEq (outSec p (s false).sp) (V false) (V true)
  post : ∀ b (X : State), X.mem = (V b).mem → X.os = (V b).os → X.tpidrEl0 = (V b).tpidrEl0 →
    AbiReturn (s b) X →
    ApiPost HInv EInv env p (glueSealShape p) [] w (s b) X ∧ ObjKept p.q (s b) X ∧
      EnvKept (s b) X
  cell : ok = true → ∀ b, readLe (V b).mem p.cell 8 = p.tagLen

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

end Q791.XSeal
end

section
-- module Solutions.Q853S.Q791.XSealErrN
/-!
# q791 XChaCha20 seal, nonce-length error path (`xseal_err_nonce`)

From the prologue (`xprologue`) the two runs take `b.ne 0x1004910` on the public `nonce_len ≠ 24`,
set up `ERR_put_error(30, 0, 121, file, 244)`, call it at 0x1004928 (`reach_call` with
`ErrOk.put`), set `w0 = 0` at 0x100492c and reach the join 0x1004930 (`WOut`), from which `xjoin`
returns. The verdict `glueSealOk` is false for a nonce that is not 24 bytes long. A copy of
`Q791.XOpenErr.xopen_err_nonce` with the seal frame (176 bytes, `x27` saved) and the join.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

/-- At the call `bl ERR_put_error` (0x1004f38 entered, return 0x100492c). -/
structure XNPut (s : Bool → State) (lo b2 : BitVec 64) (U : Bool → State) : Prop where
  good : Good U
  il : ∀ b, ImageLoaded (U b)
  sp : ∀ b, (U b).sp = b2 + BitVec.ofNat 64 96
  st : ∀ b, (U b).status = (s b).status
  dit : ∀ b, (U b).dit = (s b).dit
  tp : ∀ b, (U b).tpidrEl0 = (s b).tpidrEl0
  fpsr : ∀ b, (U b).fpsr = (s b).fpsr
  excl : ∀ b, (U b).exclFails = (s b).exclFails
  os : ∀ b, (U b).os = (s b).os
  vregs : ∀ b, (U b).vregs = (s b).vregs
  keep : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i.toNat ≤ 28 → (U b).regs.read i = (s b).regs.read i
  x29 : ∀ b, (U b).regs.read 29#5 = b2 + BitVec.ofNat 64 176
  x31 : ∀ b, (U b).regs.read 31#5 = (s b).regs.read 31#5
  mem : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 272)) (s b).mem (U b).mem
  slot : ∀ b, XWSlots (s b) b2 (U b).mem
  pc : ∀ b, (U b).pc = 0x1004f38#64
  x0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 30
  x1 : ∀ b, (U b).regs.read 1#5 = 0#64
  x2 : ∀ b, (U b).regs.read 2#5 = BitVec.ofNat 64 121
  x3 : ∀ b, (U b).regs.read 3#5 = 0x10002c6#64
  x4 : ∀ b, (U b).regs.read 4#5 = BitVec.ofNat 64 244
  x30 : ∀ b, (U b).regs.read 30#5 = 0x100492c#64

/-- The secrets at the call to `ERR_put_error`: the caller's, the flags, and the stack below the
method's entry `sp`. -/
noncomputable def secN (p : ApiArgs) (top : BitVec 64) : Secrets where
  regs i := p.sec.regs i
  vlo := p.sec.vlo
  vhi := p.sec.vhi
  flags := True
  mem a := p.sec.mem a ∨ stackBelow p.stackLo top a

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

end Q791.XSeal
end

section
-- module Solutions.Q853S.Q791.XSealSet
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

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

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

end Q791.XSeal
end

section
-- module Solutions.Q853S.Q791.XSealHC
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

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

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

end Q791.XSeal
end

section
-- module Solutions.Q853S.Q791.XSealArgs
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

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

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

end Q791.XSeal
end


