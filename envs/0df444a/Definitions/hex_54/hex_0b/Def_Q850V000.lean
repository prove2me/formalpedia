-- Prove2me | Definitions.hex_54.hex_0b.Def_Q850V000
-- name    : Q850V000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T21:36:51.194466+00:00
-- url     : https://prove2.me/theorems/540bb1ac-269c-5944-b413-ecdeecc776c0
-- title:
--   Definitions bundle Q850V000
-- statement:
--   A definitions bundle of the split of the formal proof of `ChachaPolyCt.DrvTok.cmd_sealv_v3`, `ChachaPolyCt.DrvTok.cmd_openv_v3` and `ChachaPolyCt.DrvTok.cmd_openvd_v3`, carved for this platform from the Lean development *Machine-code proofs of the driver commands sealv, openv and openvd (DrvTok.cmd_sealv_v3, cmd_openv_v3, cmd_openvd_v3) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of the driver's do_vec code, its list parser, secret reads, EVP_AEAD vectored call, output writes and frees, on the arm64-semantics v0.80.0 model). The declarations and their proofs are that development's. It formalizes the milestones ChachaPolyCt.DrvTok.cmd_sealv_v3, ChachaPolyCt.DrvTok.cmd_openv_v3 and ChachaPolyCt.DrvTok.cmd_openvd_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 173 declarations of that development: 130 definitions, 41 inductive types or structures, 1 instance and 1 theorem. The definitions and types are `Q786.Apart`, `Q786.Clean`, `Q786.KeptImg`, `Q786.MainStop`, `Q786.NStop`, `Q786.Off`, `Q786.ROk`, `Q786.RwN`, `Q786.TokLike`, `Q786.TokPostM`, `Q786.blS`, `Q786.cmp64`, `Q786.ldVal`, `Q786.ldpS`, `Q786.pcS`, `Q786.stS`, `Q786.tailS`, `Q786.word`, `Q786.wrS`, `Q788.WInv`, `Q796.Dl`, `Q796.andwI`, `Q796.entB`, `Q796.errNext`, `Q796.firstOf`, `Q796.flagsWI`, `Q796.isDig`, `Q796.subwI`, `Q796.tb`, `Q796.zb8`, `Q804.New.AfterClosed`, `Q804.New.Prot`, `Q804.New.StoreOk`, `Q804.New.XI`, `Q804.New.addMem`, `Q804.New.fArgs`, `Q804.New.gr_args`, `Q804.New.gr_pub`, `Q804.New.mArgs`, `Q804.New.pub030` and 131 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Q810D.Base`, `Q810D.Q786.BlCall`, `Q810D.Q786.Common`, `Q810D.Q786.Entry`, `Q810D.Q786.Kept`, `Q810D.Q786.Mem`, `Q810D.Q786.NextTok`, `Q810D.Q786.Probe`, `Q810D.Q786.Probes2`, `Q810D.Q786.TExec`, `Q810D.Q786.Tail`, `Q810D.Q786.TailExec`, `Q810D.Q788.Inv`, `Q810D.Q796.ErrCall`, `Q810D.Q796.Parse0`, `Q810D.Q796.Parse1`, `Q810D.Q796.SfCall`, `Q810D.Q796.SfLoop`, `Q810D.Q796.TagFacts`, `Q810D.Q804.NewCall`, `Q810D.Q804.NewFree`, `Q810D.Q804.NewGrow`, `Q810D.Q804.NewSecRead`, `Q810D.Q804.NewX`, `SealBDefs`, `SealBMal`, `SealBQ2`, `SealBW1`, `SealBW2`, `SealRdCall`, `SealRdLoop`, `VecA12`, `VecA15`, `VecA18`, `VecA19`, `VecA2`, `VecA3`, `VecA6`, `VecA7`, `VecA8`, `VecA9`, `VecBase`, `VecDig`, `VecEpi`, `VecF0`, `VecF1a`, `VecF2`, `VecF2a`, `VecFDef`, `VecFrame`, `VecG2`, `VecLA`, `VecLB`, `VecLBlue`, `VecLD`, `VecLE`, `VecLF`, `VecLK`, `VecLL`, `VecLM`, `VecLO`, `VecO3`, `VecO4`, `VecPS`, `VecPro`, `VecPro2`, `VecR0`, `VecR0a`, `VecRDef`, `VecRDef2`, `VecS1`, `VecS10`, `VecS11`, `VecS17`, `VecS19`, `VecS26`, `VecS28`, `VecS3`, `VecS6`, `VecS7`, `VecS9`, `VecX4`, `VecX6`, `VecX7`, `VecX9`.
--
--   **Imports.** It imports the published bundles `Def_ChachaPolyCt_Driver`, `Def_ChachaPolyCt_DrvTok`, `Def_ChachaPolyCt_DrvTok_v2`, `Def_ChachaPolyCt_Heap_v2`, `Def_ChachaPolyCt_Leaf`, `Def_ChachaPolyCt_Sys` and `Def_ChachaPolyCt_Sys_v2`.
--
--   **Imported by** (directly, in this split): the statements `Q850.Vec.vec_rest_q850v`, `Q850.Vec.vr_frees_q850v`, `Q850.Vec.vr_list1_q850v`, `Q850.Vec.vr_list2_pf_q850v` and `Q850.Vec.vr_sec_pf2_q850v`; the proofs of `ChachaPolyCt.DrvTok.cmd_openv_v3`, `ChachaPolyCt.DrvTok.cmd_openvd_v3`, `ChachaPolyCt.DrvTok.cmd_sealv_v3`, `Q850.Vec.vec_rest_q850v`, `Q850.Vec.vr_frees_q850v`, `Q850.Vec.vr_list1_q850v`, `Q850.Vec.vr_list2_pf_q850v` and `Q850.Vec.vr_sec_pf2_q850v`.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of the driver's do_vec code, its list parser, secret reads, EVP_AEAD vectored call, output writes and frees, on the arm64-semantics v0.80.0 model), Machine-code proofs of the driver commands sealv, openv and openvd (DrvTok.cmd_sealv_v3, cmd_openv_v3, cmd_openvd_v3) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.DrvTok.cmd_sealv_v3, ChachaPolyCt.DrvTok.cmd_openv_v3 and ChachaPolyCt.DrvTok.cmd_openvd_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64; definitions carved from that development

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2

section
-- module Solutions.Q850V3.Q810D.Base
/-!
# q810: from the first-form command contracts (with one extra fact) to `TokGoal_v2`

`TokGoalX` is `TokGoal` plus: each running final state is at the loop head or has file
descriptor 0 as at the token's entry. With `TokEntry_v2` it gives `TokGoal_v2`: at the loop head
the interpreter's step succeeded, and `take?` succeeds only within standard input; elsewhere the
offset `p'.pos` is the entry's `p.pos`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q810D

/-- `TokGoal` with, for the shared result `w`: each running final state is at the loop head or
`w.pos = p.pos`. -/
noncomputable def TokGoalX (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s S' : Bool → State) : Prop :=
  ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
  ∃ w, LowEq (drvSecOut w (S' false)) (S' false) (S' true) ∧
    TokPost H E C env p w (s false) (S' false) ∧ TokPost H E C env p w (s true) (S' true) ∧
    ∀ b, (S' b).status = .Running → (S' b).pc = loopHead ∨ w.pos = p.pos ∨
      ∀ st, DrvRep C env p (s b) st →
        ∃ st' v, tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧ st'.pos = w.pos

/-- `Cmd` with the goal `TokGoalX`. -/
noncomputable def CmdX (k : State → State) (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (T : BitVec 64) (M : Prop) : Prop :=
  ∀ V : Bool → State, DAt p s (slot p) T V → M →
    TReach k (fun b => TokStop (s b)) V (TokGoalX H E C env p s)

end Q810D
end

section
-- module Solutions.Q850V3.Q810D.Q786.Common
/-!
# q786 (copied from q771): determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

set_option maxRecDepth 100000

namespace Q786

/-! ## Instruction fetch from `ImageLoaded` -/

/-- The instruction word at file offset `o` of the code segment. -/
noncomputable def word (o : Nat) : BitVec 32 :=
  scriptElfAt (o + 3) ++ scriptElfAt (o + 2) ++ scriptElfAt (o + 1) ++ scriptElfAt o

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Mem
/-!
# q786 (copied from q771): reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- `n` writable bytes at `a`. -/
noncomputable def RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

/-- `x` is not among the `n` bytes at `a`. -/
noncomputable def Off (x a : BitVec 64) (n : Nat) : Prop := n ≤ (x - a).toNat

/-- The `k` bytes at `x` are apart from the `n` bytes at `a`. -/
noncomputable def Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < k → Off (x + BitVec.ofNat 64 i) a n

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.TExec
/-!
# q786: lockstep execution of two runs to an arbitrary stop (the driver's token)

`TReach k St S Q`: the two states `S false`, `S true` run, each to the first state where its stop
`St b` holds, with constant-time equivalent effect traces, to states satisfying `Q`. This is
q771's `Reach` (calls, stop `NStop`) with the stop a parameter, so that `main`'s token code, which
stops at `TokStop` and runs inside `main`, can be executed the same way.

- `TReach.done`, `tstep` (one instruction, the same in both runs, same clean effects), `tstepA`
  (no effects of its own), `tstepLdr`, `tstepStr`;
- `treach_call`: an inner call under its `CtCallOut` contract (its `StaysNested` keeps its states
  off any stop whose running states are in `main`);
- `ctRun_of_treach`: the `CtRun` of the code from `entry` to `stop`, from `TReach` of every
  admissible pair.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

noncomputable def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

variable {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
  {Q : (Bool → State) → Prop}

/-- The value a load of width `w` writes to its register. -/
noncomputable def ldVal (w : Width) (x : BitVec 64) : BitVec 64 :=
  match w with
  | .W32 => (x.truncate 32).zeroExtend 64
  | .W64 => x

/-! ## Inner calls -/

/-- The stop of `StaysNested`. -/
noncomputable def NStop (t u : State) : Prop := CallStop t u ∨ t.sp.toNat < u.sp.toNat ∨ InMain u.pc

/-- A stop whose running states are in `main`, at or above `sp₀`. -/
noncomputable def MainStop (St : State → Prop) (sp₀ : BitVec 64) : Prop :=
  ∀ u, St u → u.status = .Running → InMain u.pc ∨ sp₀.toNat < u.sp.toNat

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Probe
/-!
# q786: one probe of `main`'s dispatch chain

`mov x0, x27; adrp x1, 0x1000000; add x1, x1, #lit; mov w2, #n; bl strncmp; cbz w0, target`:
both runs call `strncmp(tok, lit, n)` and branch the same way on its public result.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- A stop whose running states are at a loop head or at `main`'s epilogue (`TokStop`). -/
noncomputable def TokLike (St : Bool → State → Prop) : Prop :=
  ∀ b u, St b u → u.status = .Running → u.pc = loopHead ∨ u.pc = mainEpilogue

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.BlCall
/-! # q786: `bl strncmp` / `bl strcmp` from `main`, through the call to its return site -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- The state after `bl`: return address `r` in `x30`, `pc` at the callee. -/
noncomputable def blS (r tgt : BitVec 64) (s : State) : State := { s with regs := s.regs.write 30#5 r, pc := tgt }

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Entry
/-!
# q786: the token's entry and the dispatch invariant `DAt`

From an admissible entry pair (`TokEntry`) at the loop head: the stack facts every call needs,
`CallInv` at the start, and `DAt` (the dispatch invariant: `CallInv`, the `pc`, the callee-saved
registers as at entry except `x27`, which holds the token's address).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- A frame `R` the dispatch may write besides the scratch stack: off the command line. -/
noncomputable def ROk (p : DrvArgs) (R : BitVec 64 → Prop) : Prop :=
  ∀ a, R a → ¬ ArgvMem p a ∧ ¬ InImage a

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Tail
/-!
# q786: generic dispatch steps (`dstep`, `pstep`) and the frame slot `main` writes

`dstep`: one pure instruction writing a low register (`x0`–`x18`) in both runs, in terms of
`DAt`. `pstep`: one pure instruction changing only `pc`. `slot p`: the local at `sp + 0x70`
(`stur x24, [x29, #-0x30]`), the only memory the dispatch writes outside the calls.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- One register write and `pc` change. -/
noncomputable def wrS (d : BitVec 5) (v pc : BitVec 64) (s : State) : State := { s with regs := s.regs.write d v, pc := pc }

/-- A `pc` change. -/
noncomputable def pcS (pc : BitVec 64) (s : State) : State := { s with pc := pc }

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Probes2
/-!
# q786: the dispatch's last probes (`taglen:` with its `stur`, `query:`, `err`, `clear`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- The state after an 8-byte store. -/
noncomputable def stS (ea v pc : BitVec 64) (s : State) : State := { s with mem := s.mem.write64 ea v, pc := pc }

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Kept
/-!
# q786: the driver's state across a heap or queue call (`drvMem_gen`)

`drvMem_of_frame` generalised: the next parameter may change the live blocks, the credits and
the queue, and the frame is the one a heap or queue call gives (bytes kept in `others` outside
main's frame and scratch, in the image outside the allocator's, queue's and `errno`'s statics,
and in the live blocks the queue does not own).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- An image byte outside the allocator's, the queue's and `errno`'s statics. -/
noncomputable def KeptImg (a : BitVec 64) : Prop := InImage a ∧ ¬ HeapStatic a ∧ ¬ ErrStatic a ∧ ¬ InErrno a

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.TailExec
/-! # q786: exec lemmas for the next-token tail (`ldp`, `mov w0, wzr`, `cmp`, `b.ne`, `b`) -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- The flags of `cmp x, y`. -/
noncomputable def cmp64 (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

/-- The state after `ldp`. -/
noncomputable def ldpS (d1 d2 : BitVec 5) (v1 v2 pc : BitVec 64) (s : State) : State := { s with regs := (s.regs.write d1 v1).write d2 v2, pc := pc }

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.NextTok
/-!
# q786: the next-token tail at `0x1001c24`

`ldp x24, x8, [x29, #-0x30]; mov w0, wzr; add x24, x24, #1; cmp x24, x8; b.ne loop; b epilogue`.
`next_tail`: from a state at `0x1001c24` meeting `TokPost` without its loop-head clause
(`TokPostM`), with the interpreter's step, the token stops at the loop head (index `i + 1`) or,
after the last token, at `main`'s epilogue, and `Q810D.TokGoalX` holds.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- `TokPost` without its loop-head clause (for a running state). -/
noncomputable def TokPostM (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (env : HeapEnv) (p p' : DrvArgs) (s₀ s : State) : Prop :=
  DrvFrame env p s₀ s ∧
    p'.argv = p.argv ∧ p'.argp = p.argp ∧ p'.args = p.args ∧ p'.sp = p.sp ∧
    p'.stackLo = p.stackLo ∧ p'.R = p.R ∧ s.dit = s₀.dit ∧
    (p'.cap = p.cap ∨ (tableGrowReqs p ≠ [] ∧ p'.cap = if p.cap = 0 then 4 else 2 * p.cap)) ∧
    p.b + drvUsedPhys p ≤ p'.b + drvUsedPhys p' ∧
    p.n + drvUsedCount p ≤ p'.n + drvUsedCount p' ∧ p.t + drvUsedBytes p ≤ p'.t + drvUsedBytes p' ∧
    DrvMem H E env p' s

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The final state of the tail. -/
noncomputable def tailS (R : RegFile) (ps : PState) (pc : BitVec 64) (w : State) : State := { w with regs := R, pstate := ps, pc := pc }

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q788.Inv
/-!
# q788: `CallInv` for states off `main`'s stack pointer (the shadow `WInv`)

Inside a function `main` calls, the stack pointer is below `p.sp`, so `CallInv` (which fixes
`sp = p.sp`) does not hold. `WInv p s₀ R Y` asks `CallInv` of the shadow states `Y b` with `sp`
reset to `p.sp` and `pc` to `0`: all of `CallInv` except the stack pointer and `pc`, which are
tracked by hand.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

/-- The shadow invariant. -/
noncomputable def WInv (p : DrvArgs) (s₀ : Bool → State) (R : BitVec 64 → Prop) (Y : Bool → State) : Prop :=
  CallInv p s₀ (fun b => { Y b with sp := p.sp, pc := 0#64 }) R

end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q796.ErrCall
/-!
# q796: an error-queue call from `main` (`ERR_clear_error`, `ERR_get_error`)

`errArgs p`: the queue call's public parameter at the token's parameter `p` (the token's secrets,
its blocks, credits and queue). `errNext p N Q'`: the token's parameter after the call, with the
first-use blocks `N` (now nonempty by `FreshBlock`'s `0 < n`) added to the live blocks and the
queue's, the credits of a first use spent, and the queue `Q'`.

- `errPre_of`: the queue call's precondition from the driver's state and the token's credits;
- `drvBlocks_errNext`: `DrvBlocks` after the call (the first-use blocks are fresh and nonempty);
- `errPost_facts`: what the token's postcondition needs after the call (frame, credits, `DrvMem`
  at the next parameter, the interpreter view, `main`'s frame kept).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The first-use indicator of a queue call that allocated `N`. -/
noncomputable def firstOf (N : Live) : Nat := if N = [] then 0 else 1

/-- The token's parameter after a queue call. -/
noncomputable def errNext (p : DrvArgs) (N : Live) (Q' : List (BitVec 32)) : DrvArgs :=
  { p with
    L := p.L ++ N
    b := p.b - firstOf N * errFirstPhys
    n := p.n - firstOf N * errFirstCount
    t := p.t - firstOf N * errFirstBytes
    O := p.O ++ N
    Q := Q' }

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.Parse0
/-!
# q796: instruction lemmas for the driver's parsers (`slot_field`, `field`)
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

/-- `sub wd, wn, #imm`. -/
noncomputable def subwI (x : BitVec 64) (imm : BitVec 12) : BitVec 64 :=
  ((evalAddSub .W32 .SUB (((x.truncate 32).zeroExtend 64 : BitVec 64)) (imm.zeroExtend 64)).1.truncate 32).zeroExtend 64

/-- The flags of `cmp wn, #imm` / `cmn wn, #imm`. -/
noncomputable def flagsWI (op : AddSubOp) (x : BitVec 64) (imm : BitVec 12) : PState :=
  ((evalAddSub .W32 op (((x.truncate 32).zeroExtend 64 : BitVec 64)) (imm.zeroExtend 64)).2).getD default

/-- `and wd, wn, #mask`. -/
noncomputable def andwI (x mask : BitVec 64) : BitVec 64 :=
  ((((((x.truncate 32).zeroExtend 64 : BitVec 64) &&& mask).truncate 32).zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 64

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.Parse1
/-!
# q796: flags and byte facts for the parsers
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

/-- A byte zero-extended. -/
noncomputable abbrev zb8 (c : BitVec 8) : BitVec 64 := c.zeroExtend 64

noncomputable def isDig (c : BitVec 8) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

noncomputable instance instDecidableIsDig (c : BitVec 8) : Decidable (isDig c) := by unfold isDig; infer_instance

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.SfLoop
/-!
# q796: the digit loop of `slot_field` (`0x1003624`-`0x1003648`)

```
1003624 and   w14, w11, #0xf
1003628 sub   x11, x8, x14          ; x8 = 2^40 (MAXLEN)
100362c umulh x11, x11, x12         ; x12 = 0x199999999999999a: (2^40 - d) / 10
1003630 cmp   x9, x11
1003634 b.hi  1003608               ; overflow: return -1
1003638 madd  x9, x9, x13, x14      ; x13 = 10
100363c ldrb  w11, [x10, #1]!
1003640 sub   w14, w11, #0x30
1003644 cmp   w14, #0xa
1003648 b.lo  1003624
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- Byte `j` of the token and its terminating zero (zero past it). -/
noncomputable def tb (p : DrvArgs) (j : Nat) : BitVec 8 := (tokStr p ++ [0#8]).getD j 0#8

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.SfCall
/-!
# q796: `slot_field` (`0x10035e8`), its exits and its whole contract
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A delimiter after a number: the end of the token, `,` or `:`. -/
noncomputable abbrev Dl (c : BitVec 8) : Prop := c = 0#8 ∨ c = 0x2c#8 ∨ c = 0x3a#8

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.TagFacts
/-!
# q796: the slot table as `slot_field` reads it, from `DrvMem`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The state byte of slot `v` (`+9`): `0` free, `1` live, `2` zeroed. -/
noncomputable def entB (p : DrvArgs) (v : Nat) : BitVec 8 :=
  match p.slots[v]? with
  | some (some x) => if x.zeroed then 2#8 else 1#8
  | _ => 0#8

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewX
/-!
# q804 `new:`: lockstep execution with an arbitrary secret set (`XI`)

`CallInv` fixes the secrets to the token's (`drvSec p false`). Once `secret` has read a key into
a fresh heap block, that block is secret too, and `CallInv` no longer holds. `XI S U` is the part
of `CallInv` that execution needs, for any secret set `S`: both runs good, image loaded, in the
shared environment, low-equivalent for `S`. Memory and operating-system facts are tracked by hand.

- `xi_regs`, `xstepR`: an effect-free instruction (registers, `sp`, `pc`, flags);
- `xi_mem`: any memory update keeping permissions, the protected image bytes, and public bytes;
- `xi_store64`, `xi_store8`, `xi_store32`: stores;
- `xstepLdr`: a load.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The lockstep invariant for a secret set `S`. -/
structure XI (S : Secrets) (U : Bool → State) : Prop where
  good : Good U
  il : ∀ b, ImageLoaded (U b)
  envok : ∀ b, EnvOk (U b)
  low : LowEq S (U false) (U true)

/-- `S` holds every place a call may leave secret (`Secrets.afterCall`). -/
structure AfterClosed (S : Secrets) : Prop where
  regs : ∀ i : BitVec 5, i.toNat ≤ 18 → S.regs i
  vlo : ∀ i : BitVec 5, ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15) → S.vlo i
  vhi : ∀ i, S.vhi i
  flags : S.flags

/-- `S` with the memory `M` secret too. -/
noncomputable def addMem (S : Secrets) (M : BitVec 64 → Prop) : Secrets :=
  { S with mem := fun a => S.mem a ∨ M a }

/-! ## Registers -/

/-! ## Memory -/

/-- Image bytes no store of the driver touches: those not read-write, the GOT, `vmlock`. -/
noncomputable def Prot (m : Memory) (a : BitVec 64) : Prop :=
  ¬ IsRw m a ∨ InGot a ∨ InVmlock a

/-- The bytes `[ea, ea + n)` are read-write and off the GOT and `vmlock`. -/
noncomputable def StoreOk (m : Memory) (ea : BitVec 64) (n : Nat) : Prop :=
  RwN m ea n ∧ ∀ i, i < n → ¬ InGot (ea + BitVec.ofNat 64 i) ∧ ¬ InVmlock (ea + BitVec.ofNat 64 i)

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewCall
/-!
# q804 `new:`: crossing a `CtCall` contract under `XI`, and `OPENSSL_malloc`

`xcall` crosses any callee contract from a pair under `XI S` (the caller's secrets `S`), giving
the callee's postcondition and the low-equivalence for its output secrets. `xi_after` rebuilds
`XI` after the call. `xcall_malloc` is `OPENSSL_malloc` (`OsslOk.malloc`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- `S` with `x0` and `x30` public (an allocator call's input secrets). -/
noncomputable def pub030 (S : Secrets) : Secrets :=
  { S with regs := fun i => S.regs i ∧ ¬ (i = 0#5 ∨ i = 30#5) }

/-- The allocator arguments for secrets `S`. -/
noncomputable def mArgs (S : Secrets) (L : Live) (R b n t req : Nat) (lo : BitVec 64) : HeapArgs :=
  { sec := pub030 S, L := L, R := R, b := b, n := n, t := t, req := req, req2 := 0, idx := 0,
    stackLo := lo }

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecRead
/-!
# q804: one `read` of `secret`'s loop (`0x1003860`–`0x1003870`, then `read(0, u + d, n - d)`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- `S` with the argument registers `x0`–`x2` and `x30` public (a `read`/`write` call's input). -/
noncomputable def pubIo (S : Secrets) : Secrets :=
  { S with regs := fun i => S.regs i ∧ ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) }

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewGrow
/-!
# q804 `new:`: the table's growth (`0x1001afc`-`0x1001b24`), to `GAt`

```
1001afc lsl  x8, x24, #1            ; ubfm x8, x24, #63, #62
1001b00 cmp  x24, #0
1001b04 mov  w9, #4
1001b08 csel x23, x9, x8, eq        ; nc = cap ? 2 * cap : 4
1001b0c lsl  x1, x23, #4            ; 16 * nc
1001b10 bl   realloc
1001b14 cbz  x0, 0x1002974          ; dead (a fresh block is not null)
1001b18 adrp x8, 0x1011000
1001b1c str  x0, [x8, #8]           ; slots
1001b20 adrp x8, 0x1011000
1001b24 str  x23, [x8, #0x18]       ; cap
```
`realloc` is `HeapOk_v2.realloc` of the table block (capacity `≠ 0`) or `HeapOk_v2.realloc_null`
(capacity `0`, table `NULL`). The allocator contract is used for the program actually run, so
`grow_path'` takes `HeapOk_v2 (kernelProgram k) H`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-! ## Instructions -/

/-! ## `realloc` under `XI` -/

/-- `S` with `x0`, `x1` and `x30` public (`realloc`'s input secrets). -/
noncomputable def gr_pub (S : Secrets) : Secrets :=
  { S with regs := fun i => S.regs i ∧ ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 30#5) }

/-- The `realloc` arguments. -/
noncomputable def gr_args (S : Secrets) (L : Live) (R b n t req idx : Nat) (lo : BitVec 64) : HeapArgs :=
  { sec := gr_pub S, L := L, R := R, b := b, n := n, t := t, req := req, req2 := 0, idx := idx,
    stackLo := lo }

/-! ## Facts for the post-call part -/

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewFree
/-!
# q804 `new:`: `OPENSSL_free(u)` of an `OPENSSL_malloc` block under `XI` (`xcall_free`), and
`xcallOut` (a `CtCallOut` contract under `XI`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The `OPENSSL_free` arguments. -/
noncomputable def fArgs (S : Secrets) (L : Live) (R b n t req idx : Nat) (lo : BitVec 64) : HeapArgs :=
  { sec := pub030 S, L := L, R := R, b := b, n := n, t := t, req := req, req2 := 0, idx := idx,
    stackLo := lo }

end Q804.New
end

section
-- module Solutions.Q850V3.SealRdCall
/-!
# q850: a generic `read(0, buf, len)` call under `XI` (`rd_call`)

From any pair at `read`'s entry (`x0 = 0`, `x1 = buf`, `x2 = len`, return address `ra`, the same
`sp0` in both runs) to its return: the count `r = readCount`, the effect `RdEff` per run, and `XI`
with the bytes read secret. No frame of the caller is assumed: the stack below `sp0` and the buffer
are the call's only footprint. Reused by every inlined `secret` loop (`rd_loop`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- What `read(0, buf, ·)` returning `r` at offset `off` leaves, from the call `w` to the return `v`. -/
structure RdEff (lo sp0 buf : BitVec 64) (off r : Nat) (w v : State) : Prop where
  sp : v.sp = sp0
  keep : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → v.regs.read i = w.regs.read i
  vkeep : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (v.vregs.read i).extractLsb' 0 64 = (w.vregs.read i).extractLsb' 0 64
  x0 : v.regs.read 0#5 = BitVec.ofNat 64 r
  mf : MemFrame (fun a => InRange buf r a ∨ stackBelow lo sp0 a) w v
  pk : PermKept (fun _ => True) w v
  ek : EnvKept w v
  dit : v.dit = w.dit
  bytes : readBytes v.mem buf r = (w.os.fs.stdin.drop off).take r
  os : ∃ e, w.os.fs.fds 0#64 = some e ∧
    v.os = { w.os with fs := w.os.fs.setFd 0#64 (some { e with offset := off + r }) }

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealRdLoop
/-!
# q850: a generic inlined `read_all` loop (`rd_loop`), with explicit pc and registers

The loop `script.c`'s `secret` compiles to when inlined (`do_seal_open`, `do_scatter`,
`do_gather`, `do_vec`), at offset `o` (address `0x1001000 + o`), cursor `rC`, bytes left `rR`:

```
o+0x00 cbz  xR, o+0x28            ; all read
o+0x04 mov  w0, wzr
o+0x08 mov  x1, xC
o+0x0c mov  x2, xR
o+0x10 bl   read
o+0x14 cmp  x0, #0
o+0x18 add  xC, xC, x0
o+0x1c sub  xR, xR, x0
o+0x20 b.gt o
o+0x24 b    E                     ; short input: exit(2)
```

The caller's state is an abstract invariant `J d b w` (`d` bytes read), kept by register changes
outside `rC`, `rR` among `x19`–`x29`, and by `read`'s effect `RdEff`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The loop's head with `d` of `n` bytes read into `u`. -/
structure RLHead (o : Nat) (rC rR : BitVec 5) (u sp0 : BitVec 64) (n d : Nat)
    (J : Nat → Bool → State → Prop) (W : Bool → State) : Prop where
  pc : ∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + o)
  sp : ∀ b, (W b).sp = sp0
  xc : ∀ b, (W b).regs.read rC = u + BitVec.ofNat 64 d
  xr : ∀ b, (W b).regs.read rR = BitVec.ofNat 64 (n - d)
  j : ∀ b, J d b (W b)

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBMal
/-!
# q850: a GENERIC inlined `secret` block: `OPENSSL_malloc` then the read loop (`mrd`)

Every inlined `secret(n, room)` of `script.c` (`do_seal_open`, `main`'s `scatter:`/`gather:`,
`do_vec`) compiles to: the request computed into `x0`, `bl OPENSSL_malloc` (offset `obl`), a few
caller-specific instructions (`cbz x0` to `exit(3)`, moves of the pointer into the loop's cursor
register and of `n` into its remaining register, maybe a store of the pointer), then the read loop
`rd_loop` (`RLCode o rC rR …`).

`mal_call`: the call `bl OPENSSL_malloc` at offset `obl` under `XI`, to its return with `MalPost`.
`mrd`: `mal_call`, then the caller's glue `hglue` (from the return to the loop head with the
caller's loop invariant `J u` at `d = 0`), then `rd_loop`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- What `OPENSSL_malloc(req)` called from `t` (the state at the `bl`, offset `obl`) leaves at its
return `v`, per run: the block `(u - 8, req + 8)`. -/
structure MalPost (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) (env : HeapEnv)
    (L : Live) (R bb nn tt : Nat) (lo : BitVec 64) (req : Nat) (obl : Nat) (t : State)
    (u : BitVec 64) (v : State) : Prop where
  pc : v.pc = BitVec.ofNat 64 (0x1001000 + (obl + 4))
  sp : v.sp = t.sp
  x0 : v.regs.read 0#5 = u
  keep : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → v.regs.read i = t.regs.read i
  vkeep : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (v.vregs.read i).extractLsb' 0 64 = (t.vregs.read i).extractLsb' 0 64
  inv : HInv env (L ++ [(u - 8#64, req + 8)]) R (bb - mallocPhysCost (req + 8))
    (nn - mapCountCost (req + 8)) (tt - mapByteCost (req + 8)) v
  fresh : FreshBlock env.others L v.mem (u - 8#64) (req + 8)
  pre : readLe v.mem (u - 8#64) 8 = req
  mf : MemFrame (HeapCallFp env L lo t (fun _ => False)) t v
  pk : PermKept (fun a => env.others a ∨ InLive L a) t v
  ek : EnvKept t v
  dit : v.dit = t.dit
  os : v.os.brkStart = t.os.brkStart ∧ v.os.fs = t.os.fs ∧ v.os.trace = t.os.trace ∧
    v.os.sigActions = t.os.sigActions ∧ v.os.sigAltStack = t.os.sigAltStack ∧
    v.os.sigMask = t.os.sigMask ∧ v.os.sigPending = t.os.sigPending

/-- The code of the call: `bl OPENSSL_malloc` at offset `obl`. -/
structure MalCode (obl : Nat) (offm : BitVec 64) : Prop where
  dec : decode (word obl) = some (.bl offm)
  tgt : BitVec.ofNat 64 (0x1001000 + obl) + offm = osslMallocAddr
  ra : BitVec.ofNat 64 (0x1001000 + (obl + 4)) ∈ returnSites osslMallocAddr
  lo : 0x1950 ≤ obl
  hi : obl + 4 < 0x3000
  al : obl % 4 = 0

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBDefs
/-!
# q850 `seal:`/`open:`: the body's state (`BR`, `BAt`) from `PAt` (`0x1002c0c`) to the frees

`BR … y Lx O' Q' bb nn tt c w` (per run, relative to the run's `PAt` state `y` and token entry
`s0`): `do_seal_open`'s frame (`sp = fq p`, the saved registers, `mo` and `!ip` in the frame), the
allocator holding `p.L ++ Lx` with credits `bb nn tt`, the queue at `O' Q'`, the blocks `Lx` fresh,
memory changed since `y` only in `BFp` (allocator memory, its statics, the scratch stack, `errno`,
the queue's statics and blocks, the slot's context object `sq p si`), the contexts kept, standard
input `c` bytes on from `p.pos`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

/-- The slot `si`'s context object (`0` if none). -/
noncomputable def sq (p : DrvArgs) (si : Nat) : BitVec 64 :=
  match p.slots[si]? with
  | some (some y) => y.q
  | _ => 0#64

/-- What the body may change in memory (since `PAt`). -/
noncomputable def BFp (env : HeapEnv) (p : DrvArgs) (q : BitVec 64) (a : BitVec 64) : Prop :=
  (¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a) ∨ HeapStatic a ∨ DrvScratch p a ∨ InErrno a ∨
    ErrStatic a ∨ InLive p.O a ∨ CtxObj q a

/-- The block of `OPENSSL_malloc(max n 1)` at user pointer `u`. -/
noncomputable def blk (u : BitVec 64) (n : Nat) : BitVec 64 × Nat := (u - 8#64, max n 1 + 8)

/-- Credits of a list of blocks. -/
noncomputable def costP (A : Live) : Nat := (A.map fun e => mallocPhysCost e.2).sum
noncomputable def costC (A : Live) : Nat := (A.map fun e => mapCountCost e.2).sum
noncomputable def costB (A : Live) : Nat := (A.map fun e => mapByteCost e.2).sum

/-- The `n` bytes of run `y`'s standard input from `p.pos + off`. -/
noncomputable def seg (p : DrvArgs) (y : State) (off n : Nat) : Bytes := (y.os.fs.stdin.drop (p.pos + off)).take n

/-- A driver block at `u` (request `max m 1`) whose first bytes are `bs`. -/
structure BlkOk (w : State) (u : BitVec 64) (m : Nat) (bs : Bytes) : Prop where
  pre : readLe w.mem (u - 8#64) 8 = max m 1
  bytes : readBytes w.mem u bs.length = bs

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBQ2
/-!
# q850 `seal:`/`open:` (prover H): GENERIC `OPENSSL_free` of a body block on `BAt` (`bfree`)

`bfree`: from `BAt (addMem (drvSec p false) M)` at a `bl OPENSSL_free` (offset `obl`, `x0 = u`,
`Lx = A ++ [blk u m] ++ B`, the prefix `max m 1`) to the return with `BR` at `Lx = A ++ B`, the
secrets `M` minus the block, registers `x19`-`x29`, the frame and the other live blocks kept.
REUSABLE by any `OPENSSL_free` of a body block (also scatter/gather/do_vec).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- The code of the call: `bl OPENSSL_free` at offset `obl`. -/
structure FreeCode (obl : Nat) (offf : BitVec 64) : Prop where
  dec : decode (word obl) = some (.bl offf)
  tgt : BitVec.ofNat 64 (0x1001000 + obl) + offf = osslFreeAddr
  ra : BitVec.ofNat 64 (0x1001000 + obl + 4) ∈ returnSites osslFreeAddr
  lo : 0x1950 ≤ obl
  hi : obl + 4 < 0x3000
  al : obl % 4 = 0

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBW1
/-!
# q850 (prover G): a generic `write(1, buf, len)` call under `XI` (`wr_call`)

The analogue of `rd_call` (SealRdCall) for `IoOk.write`: from any pair at `write`'s entry
(`x0 = 1`, `x1 = buf`, `x2 = len`, return address `ra`, the same `sp0` in both runs) to its return:
`x0 = min len maxRwCount`, the effect `WrEff` per run (memory changed only below `sp0`, the OS state
changed only in its trace), and `XI S` (the bytes written may be secret).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- What `write(1, buf, len)` leaves, from the call `w` to the return `v`. -/
structure WrEff (lo sp0 : BitVec 64) (len : Nat) (w v : State) : Prop where
  sp : v.sp = sp0
  keep : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → v.regs.read i = w.regs.read i
  vkeep : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (v.vregs.read i).extractLsb' 0 64 = (w.vregs.read i).extractLsb' 0 64
  x0 : v.regs.read 0#5 = BitVec.ofNat 64 (min len maxRwCount)
  mf : MemFrame (stackBelow lo sp0) w v
  pk : ∀ a, v.mem.perm a = w.mem.perm a ∧ v.mem.vmMeta a = w.mem.vmMeta a
  ek : EnvKept w v
  dit : v.dit = w.dit
  tp : v.tpidrEl0 = w.tpidrEl0
  os : ∃ t, v.os = { w.os with trace := t }

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBW2
/-!
# q850 (prover G): a generic inlined `write_all` loop (`wr_loop`), with explicit pc and registers

The loop `script.c`'s `write_all` compiles to when inlined, at offset `o` (address
`0x1001000 + o`), cursor `rC`, bytes left `rR`, exit `cbz` offset `offZ`:

```
o+0x00 cbz  xR, offZ              ; all written
o+0x04 mov  w0, #1
o+0x08 mov  x1, xC
o+0x0c mov  x2, xR
o+0x10 bl   write
o+0x14 cmp  x0, #0
o+0x18 add  xC, xC, x0
o+0x1c sub  xR, xR, x0
o+0x20 b.gt o
```

`write` always transfers `min left maxRwCount > 0` bytes (`IoOk.write`), so the loop never leaves by
the fall-through after `b.gt` (exit(2)); it ends at `o + offZ` with all `n` bytes written. The
caller's state is an abstract invariant `J d b w` (`d` bytes written), kept by register changes
outside `rC`, `rR` among `x19`–`x29`, and by `write`'s effect `WrEff`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The loop's head with `d` of `n` bytes written from `u`. -/
structure WLHead (o : Nat) (rC rR : BitVec 5) (u sp0 : BitVec 64) (n d : Nat)
    (J : Nat → Bool → State → Prop) (W : Bool → State) : Prop where
  pc : ∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + o)
  sp : ∀ b, (W b).sp = sp0
  xc : ∀ b, (W b).regs.read rC = u + BitVec.ofNat 64 d
  xr : ∀ b, (W b).regs.read rR = BitVec.ofNat 64 (n - d)
  j : ∀ b, J d b (W b)

/-- The loop's instructions at `o`. -/
structure WLCode (o : Nat) (rC rR : BitVec 5) (offZ offbl : BitVec 64) : Prop where
  d0 : decode (word o) = some (.cbz .W64 false (.gpr rR) offZ)
  d1 : decode (word (o + 4)) = some (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
  d2 : decode (word (o + 8)) = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rC) .LSL 0)
  d3 : decode (word (o + 0xc)) = some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr rR) .LSL 0)
  d4 : decode (word (o + 0x10)) = some (.bl offbl)
  d5 : decode (word (o + 0x14)) = some (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false)
  d6 : decode (word (o + 0x18)) = some (.addSubShift .W64 .ADD (.gpr rC) (.gpr rC) (.gpr 0#5) .LSL 0)
  d7 : decode (word (o + 0x1c)) = some (.addSubShift .W64 .SUB (.gpr rR) (.gpr rR) (.gpr 0#5) .LSL 0)
  d8 : decode (word (o + 0x20)) = some (.bCond .GT 0xffffffffffffffe0#64)
  bl : BitVec.ofNat 64 (0x1001000 + (o + 0x10)) + offbl = writeAddr
  ra : BitVec.ofNat 64 (0x1001000 + (o + 0x14)) ∈ returnSites writeAddr
  rne : BitVec.ofNat 64 (0x1001000 + (o + 0x14)) ≠ writeAddr
  lo : 0x1950 ≤ o
  hi : o + 0x24 < 0x3000
  al : o % 4 = 0
  c31 : (rC == 31#5) = false
  r31 : (rR == 31#5) = false
  cr : rC ≠ rR
  c0 : rC ≠ 0#5 ∧ rC ≠ 1#5 ∧ rC ≠ 2#5 ∧ rC ≠ 30#5
  r0 : rR ≠ 0#5 ∧ rR ≠ 1#5 ∧ rR ≠ 2#5 ∧ rR ≠ 30#5
  cb : 19 ≤ rC.toNat ∧ rC.toNat ≤ 29
  rb : 19 ≤ rR.toNat ∧ rR.toNat ≤ 29

end Q850.Seal
end

section
-- module Solutions.Q850V3.VecBase
/-!
# q850 Task B (`sealv:`, `openv:`, `openvd:`): the interfaces of the `do_vec` proof

`main` enters the three commands at `0x1002130` (`sealv`, `w1 = 0`), `0x1002140` (`openv`,
`w1 = 1`) and `0x1002254` (`openvd`, `w1 = 2`); each stores the loop index in its slot, puts the
token's address in `x0`, the kind in `w1`, and calls `do_vec` (`bl` at `0x1002260`), which returns
to `0x1002264` (`b 0x1001bb0`: `cbnz w0` to the next-token tail `0x1001c24`, else the malformed
exit `0x1002948`).

* `VEntry`: the pair at `do_vec`'s first instruction (`0x1002e2c`).
* `VRet`: the pair back at `0x1002264`, with the token's public result `p'`: `w0 = 0` (malformed;
  standard input untouched, but the heap may differ: a `list` array was allocated and freed) or
  `w0 = 1` (the token done: every interpreter state steps on it to one the pair represents).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

/-- The dispatch's match for kind `0` (`sealv:`), `1` (`openv:`), `2` (`openvd:`). -/
noncomputable def VPre (p : DrvArgs) : Nat → Prop
  | 0 => Pre p 6 litSealv
  | 1 => Pre p 6 litOpenv
  | _ => Pre p 7 litOpenvd

/-- The command's first instruction in `main`. -/
noncomputable def vEntryPc : Nat → BitVec 64
  | 0 => 0x1002130#64
  | 1 => 0x1002140#64
  | _ => 0x1002254#64

/-- `do_vec`'s return address. -/
noncomputable def vRetAddr : BitVec 64 := 0x1002264#64

/-- The pair at `do_vec`'s entry (`0x1002e2c`): the dispatch's invariant there, the token's
address in `x0`, the kind in `x1`, the return address in `x30`, the loop index in its slot. -/
structure VEntry (p : DrvArgs) (s U : Bool → State) (kind : Nat) : Prop where
  dat : DAt p s (slot p) 0x1002e2c#64 U
  x0 : ∀ b, (U b).regs.read 0#5 = tokAddr p
  x1 : ∀ b, (U b).regs.read 1#5 = BitVec.ofNat 64 kind
  x30 : ∀ b, (U b).regs.read 30#5 = vRetAddr
  slotv : ∀ b, (U b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  kle : kind ≤ 2
  pre : VPre p kind

/-- The outcome of `do_vec` for the token's public result `p'`: `0` and nothing read, or `1` and
the interpreter's step. -/
noncomputable def VOut (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p p' : DrvArgs)
    (s W : Bool → State) : Prop :=
  ((∀ b, (W b).regs.read 0#5 = 0#64) ∧ p'.pos = p.pos) ∨
  ((∀ b, (W b).regs.read 0#5 = 1#64) ∧ p'.i = p.i + 1 ∧
    ∀ b st, DrvRep C env p (s b) st → ∃ st' v,
      tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧ DrvRep C env p' (W b) st')

/-- The pair back in `main` at `0x1002264` after `do_vec` returned. -/
structure VRet (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s W : Bool → State) (p' : DrvArgs) : Prop where
  good : Good W
  il : ∀ b, ImageLoaded (W b)
  pc : ∀ b, (W b).pc = vRetAddr
  cs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
    (W b).regs.read i = (s b).regs.read i
  slotv : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  argc : ∀ b, readLe (W b).mem (p.sp + 0x78#64) 8 = p.args.length + 1
  low : LowEq (drvSec p' false) (W false) (W true)
  post : ∀ b, TokPostM H E env p p' (s b) (W b)
  out : VOut C env p p' s W

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecFrame
/-!
# q850 Task B: `do_vec`'s frame (`sp = p.sp - 0xf0`) under `WInv`

`do_vec` saves `x29, x30` at `sp + 0x90`, `x28, x27` at `+0xa0`, `x26, x25` at `+0xb0`,
`x24, x23` at `+0xc0`, `x22, x21` at `+0xd0`, `x20, x19` at `+0xe0`; `x29 = sp + 0x90`.
Ports of q788's `scr_q`, `rwN_q`, `wstp` from a `0x30`-byte frame to `0xf0`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- What `do_vec` may change in memory before it allocates: the scratch stack and the slot. -/
noncomputable def slotS (p : DrvArgs) (a : BitVec 64) : Prop := slot p a ∨ DrvScratch p a

/-- `do_vec`'s stack pointer. -/
noncomputable def vq (p : DrvArgs) : BitVec 64 := p.sp - 0xf0#64

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecEpi
/-!
# q850 Task B: `do_vec`'s epilogue and its `return 0` exits

```
1002e78 mov  w0, wzr
1002e7c ldp  x20, x19, [sp, #0xe0]
1002e80 ldp  x22, x21, [sp, #0xd0]
1002e84 ldp  x24, x23, [sp, #0xc0]
1002e88 ldp  x26, x25, [sp, #0xb0]
1002e8c ldp  x28, x27, [sp, #0xa0]
1002e90 ldp  x29, x30, [sp, #0x90]
1002e94 add  sp, sp, #0xf0
1002e98 ret
```
`vec_epi`: the epilogue under `WInv` with the saved registers (`VSaved`) in the frame.
`vret_fail`: back in `main` with `w0 = 0` and memory changed only in the scratch stack and the
slot: `VRet` with `p' = p`. `vec_fail`: both, from `0x1002e78` or from `0x1002e7c` with `w0 = 0`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The registers `do_vec` saved in its frame: `main`'s at the token's entry `s`, the token's
address for `x27`, the return address for `x30`. -/
structure VSaved (p : DrvArgs) (s Y : Bool → State) : Prop where
  m90 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0x90) = (s b).regs.read 29#5
  m98 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0x98) = vRetAddr
  ma0 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0xa0) = (s b).regs.read 28#5
  ma8 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0xa8) = tokAddr p
  mb0 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0xb0) = (s b).regs.read 26#5
  mb8 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0xb8) = (s b).regs.read 25#5
  mc0 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0xc0) = (s b).regs.read 24#5
  mc8 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0xc8) = (s b).regs.read 23#5
  md0 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0xd0) = (s b).regs.read 22#5
  md8 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0xd8) = (s b).regs.read 21#5
  me0 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0xe0) = (s b).regs.read 20#5
  me8 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0xe8) = (s b).regs.read 19#5

/-- The restored registers. -/
noncomputable def epiRegs (s : State) (tok : BitVec 64) (r : RegFile) : RegFile :=
  let r1 := (r.write 20#5 (s.regs.read 20#5)).write 19#5 (s.regs.read 19#5)
  let r2 := (r1.write 22#5 (s.regs.read 22#5)).write 21#5 (s.regs.read 21#5)
  let r3 := (r2.write 24#5 (s.regs.read 24#5)).write 23#5 (s.regs.read 23#5)
  let r4 := (r3.write 26#5 (s.regs.read 26#5)).write 25#5 (s.regs.read 25#5)
  let r5 := (r4.write 28#5 (s.regs.read 28#5)).write 27#5 tok
  (r5.write 29#5 (s.regs.read 29#5)).write 30#5 vRetAddr

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecPro
/-!
# q850 Task B: `do_vec`'s prologue (`0x1002e2c`-`0x1002e64`)

```
1002e2c sub  sp, sp, #0xf0            1002e4c stp  x26, x25, [sp, #0xb0]
1002e30 mov  w8, #5                   1002e50 ldrb w10, [x9]           ; t[5] (t[6] for openvd)
1002e34 cmp  w1, #2                   1002e54 stp  x24, x23, [sp, #0xc0]
1002e38 stp  x29, x30, [sp, #0x90]    1002e58 stp  x22, x21, [sp, #0xd0]
1002e3c cinc x8, x8, cs               1002e5c cmp  w10, #':'
1002e40 stp  x28, x27, [sp, #0xa0]    1002e60 stp  x20, x19, [sp, #0xe0]
1002e44 add  x29, sp, #0x90           1002e64 b.ne 0x1002e78           ; return 0
1002e48 add  x9, x0, x8
```
`vec_pro`: to `0x1002e68` (the byte after the keyword is `:`) or `0x1002e78` (`return 0`), with
the saved registers in the frame (`VSaved`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The keyword's length: `sealv`/`openv` 5, `openvd` 6. -/
noncomputable def kwLen (kind : Nat) : Nat := if kind = 2 then 6 else 5

/-- A state of `do_vec` written flat over the entry state `U`. -/
noncomputable def vst (p : DrvArgs) (U : State) (R : RegFile) (pc : BitVec 64) (ps : PState) (m : Memory) : State :=
  { U with regs := R, sp := vq p, pc := pc, pstate := ps, mem := m }


/-! ## Flat states -/

/-- The frame after the prologue's six `stp` (registers `r` as at the entry). -/
noncomputable def proMem (p : DrvArgs) (m : Memory) (r : RegFile) : Memory :=
  (((((((((((m.write64 (vq p + BitVec.ofNat 64 0x90) (r.read 29#5)).write64 (vq p + BitVec.ofNat 64 0x98) (r.read 30#5)).write64
    (vq p + BitVec.ofNat 64 0xa0) (r.read 28#5)).write64 (vq p + BitVec.ofNat 64 0xa8) (r.read 27#5)).write64
    (vq p + BitVec.ofNat 64 0xb0) (r.read 26#5)).write64 (vq p + BitVec.ofNat 64 0xb8) (r.read 25#5)).write64
    (vq p + BitVec.ofNat 64 0xc0) (r.read 24#5)).write64 (vq p + BitVec.ofNat 64 0xc8) (r.read 23#5)).write64
    (vq p + BitVec.ofNat 64 0xd0) (r.read 22#5)).write64 (vq p + BitVec.ofNat 64 0xd8) (r.read 21#5)).write64
    (vq p + BitVec.ofNat 64 0xe0) (r.read 20#5)).write64 (vq p + BitVec.ofNat 64 0xe8) (r.read 19#5)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecPro2
/-!
# q850 Task B: `do_vec`'s prologue, the proof

`vstepR` (a register/flags instruction) and `vstpV` (an `stp` in the frame) on the flat states
`vst`; `vec_pro`: from `VEntry` to `VPro` at `0x1002e68` (the keyword's `:` checked).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The pair at `0x1002e68`: the frame set up, the keyword's `:` checked. -/
structure VPro (p : DrvArgs) (s Y : Bool → State) (kind : Nat) : Prop where
  w : WInv p s (slotS p) Y
  pc : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x1e68)
  sp : ∀ b, (Y b).sp = vq p
  sv : VSaved p s Y
  slotv : ∀ b, (Y b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  x0 : ∀ b, (Y b).regs.read 0#5 = tokAddr p
  x1 : ∀ b, (Y b).regs.read 1#5 = BitVec.ofNat 64 kind
  x8 : ∀ b, (Y b).regs.read 8#5 = BitVec.ofNat 64 (kwLen kind)
  x9 : ∀ b, (Y b).regs.read 9#5 = tokAddr p + BitVec.ofNat 64 (kwLen kind)
  x29 : ∀ b, (Y b).regs.read 29#5 = vq p + 0x90#64
  cs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 28 → i ≠ 27#5 →
    (Y b).regs.read i = (s b).regs.read i
  kle : kind ≤ 2
  pre : VPre p kind

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecFDef
/-!
# q850 Task B: the interface after `do_vec`'s fields (`VF`, at `0x10030d4`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

/-- The number of `:`-fields: `sealv` 3 (slot, nonce length, max tag), `openv` 2, `openvd` 3
(slot, nonce length, tag length). -/
noncomputable def nFields (kind : Nat) : Nat := if kind = 1 then 2 else 3

/-- The pair at `0x10030d4` (before `list(&cur, &adl, &nad)`): the fields `vs` parsed, the cursor
`[x29-16]` at the token's byte `j`, the list locals `[x29-24..-48]` zero, `[sp+68] = kind`. -/
structure VF (p : DrvArgs) (s Y : Bool → State) (kind : Nat) (vs : List Nat) (j : Nat) : Prop where
  w : WInv p s (slotS p) Y
  pc : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x20d4)
  sp : ∀ b, (Y b).sp = vq p
  sv : VSaved p s Y
  slotv : ∀ b, (Y b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  cur : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0x80) = tokAddr p + BitVec.ofNat 64 j
  z78 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0x78) = 0#64
  z70 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0x70) = 0#64
  z68 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0x68) = 0#64
  z60 : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 0x60) = 0#64
  kindm : ∀ b, (Y b).mem.read32 (vq p + BitVec.ofNat 64 68) = BitVec.ofNat 32 kind
  x29 : ∀ b, (Y b).regs.read 29#5 = vq p + 0x90#64
  x20 : ∀ b, (Y b).regs.read 20#5 = BitVec.ofNat 64 (vs.getD 0 0)
  x21 : ∀ b, (Y b).regs.read 21#5 = BitVec.ofNat 64 (vs.getD 1 0)
  x22 : ∀ b, (Y b).regs.read 22#5 = if kind = 0 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64
  x24 : ∀ b, (Y b).regs.read 24#5 = if kind = 2 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64
  x19 : ∀ b, (Y b).regs.read 19#5 = 0x1011000#64
  cs : ∀ b (i : BitVec 5), i = 23#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 28#5 →
    (Y b).regs.read i = (s b).regs.read i
  spec : fields (nFields kind) ((tokStr p).drop (kwLen kind)) = some (vs, (tokStr p).drop j)
  jle : j ≤ (tokStr p).length
  sok : vs.getD 0 0 < p.slots.length ∧ entB p (vs.getD 0 0) = 1#8
  kle : kind ≤ 2
  pre : VPre p kind

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecDig
/-!
# q850 Task B: the core of `do_vec`'s inlined digit loops

All four loops (`slot` at `0x1002eb8`, `nl` at `0x1002f6c`, `tl` at `0x1002ff8`, `mt` at
`0x1003078`) share six instructions, with registers `c` (the byte, then scratch), `dg` (the
digit), `K = 2^40`, `M = 0x199999999999999a`, `T = 10`, `A` (the value):
```
o      and   wdg, wc, #0xf
o+4    sub   xc, xK, xdg
o+8    umulh xc, xc, xM
o+12   cmp   xA, xc
o+16   b.hi  fail                  ; x * 10 + d > 2^40
o+20   madd  xA, xA, xT, xdg
```
`dcore`: on flat states `vst`, to `fail` (any registers, same memory) or to `o + 24` with
`A = x * 10 + d` and every register but `c`, `dg`, `A` unchanged.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {p : DrvArgs} {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- Not a stop's `pc`. -/
noncomputable def NLo (o : Nat) : Prop :=
  BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF0
/-!
# q850 Task B: helpers for `do_vec`'s fields on flat states

`vst_self` (a state as a flat state), `vsaved_frame` (the saved registers after frame stores
below `0x90`), `vstr` (a 64/32-bit store into the frame), `vstpz` (`stp xzr, xzr, [x29, #off]`),
`vldr` (a load of a value known in both runs), frame read/write algebra.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- Registers outside `x0`-`x18` equal in the two runs. -/
noncomputable abbrev Pub (R : Bool → RegFile) : Prop := ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (R false).read j = (R true).read j

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF1a
/-!
# q850 Task B: the slot field's checks (`0x1002ee4`-`0x1002f34`)

```
1ee4 cmp  w10, #0x3a     1f04 b.eq 0x1e78          1f20 adrp x19, 0x1011000
1ee8 b.hi 0x1e78         1f08 adrp x11, 0x1011000  1f24 ldr  x11, [x19, #8]
1eec mov  w8, #1         1f0c sub  x12, x9, #2     1f28 add  x11, x11, x20, lsl #4
1ef0 lsl  x11, x8, x10   1f10 ldr  x11, [x11, #16] 1f2c ldrb w11, [x11, #9]
1ef4 mov  x8, #1         1f14 stur x12, [x29, #-16] 1f30 cmp w11, #1
1ef8 movk x8, #0x1000, lsl #32  1f18 cmp x20, x11   1f34 b.ne 0x1e78
1efc movk x8, #0x400, lsl #48   1f1c b.cs 0x1e78
1f00 tst  x11, x8
```
`VS1`: the pair at `0x1002f38` after the slot field. `vf1a`: from the end of the slot's digits.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The pair at `0x1002f38`, after the slot field (`x` at the token's `j`, a delimiter). -/
structure VS1 (p : DrvArgs) (s Y : Bool → State) (kind : Nat) (j x : Nat)
    (R : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory) : Prop where
  w : WInv p s (slotS p) (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x1f38)) (ps b) (m b))
  pub : Pub R
  sv : VSaved p s (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x1f38)) (ps b) (m b))
  slotv : ∀ b, (m b).read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  x1 : ∀ b, (R b).read 1#5 = BitVec.ofNat 64 kind
  x8 : ∀ b, (R b).read 8#5 = 0x0400100000000001#64
  x9 : ∀ b, (R b).read 9#5 = tokAddr p + BitVec.ofNat 64 (j + 2)
  x10 : ∀ b, (R b).read 10#5 = zb8 (tb p j)
  x19 : ∀ b, (R b).read 19#5 = 0x1011000#64
  x20 : ∀ b, (R b).read 20#5 = BitVec.ofNat 64 x
  x29 : ∀ b, (R b).read 29#5 = vq p + 0x90#64
  cs : ∀ b (i : BitVec 5), i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 28#5 →
    (R b).read i = (s b).regs.read i
  spec : field maxLen ((tokStr p).drop (kwLen kind)) = some (x, (tokStr p).drop j)
  jle : j ≤ (tokStr p).length
  sok : x < p.slots.length ∧ entB p x = 1#8
  kle : kind ≤ 2
  pre : VPre p kind

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF2a
/-!
# q850 Task B: two generic blocks of `do_vec`'s fields `nl`, `tl`, `mt`

`vdelim` (at `0x1002f94`, `0x1003020`, `0x10030a0`; byte register `c`):
```
o      cmp  wc, #0x3a
o+4    mov  w0, wzr
o+8    b.hi 0x1002e7c
o+12   mov  w11, #1
o+16   lsl  xc, x11, xc
o+20   tst  xc, x8               ; x8 = the delimiter mask
o+24   b.eq 0x1002e7c
```
`vdig0` (at `0x1002f4c`, `0x1002fd8`, `0x1003058`; byte register `c`, accumulator `A`):
```
o      sub  w11, wc, #0x3a
o+4    cmn  w11, #0xa
o+8    b.lo 0x1002e78
o+12   mov  x12, #0x9999999999999999
o+16   mov  xA, xzr
o+20   mov  x11, #0x10000000000
o+24   eor  x12, x12, #0x8000000000000003
o+28   mov  w13, #10
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {p : DrvArgs} {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The registers after `vdelim`. -/
noncomputable def dlRegs (R : RegFile) (c : BitVec 5) (ch : BitVec 8) : RegFile :=
  ((R.write 0#5 0#64).write 11#5 1#64).write c (shift64 1#64 .LSL (zb8 ch).toNat)

/-- The registers after `vdig0`. -/
noncomputable def d0Regs (R : RegFile) (c A : BitVec 5) : RegFile :=
  ((((R.write 12#5 0x9999999999999999#64).write A 0#64).write 11#5 0x10000000000#64).write 12#5
    0x199999999999999a#64).write 13#5 10#64

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF2
/-!
# q850 Task B: the field `nl` (`0x1002f38`-`0x1002fb4`)

```
1f38 cmp  w10, #0x3a              1f48 ldurb w10, [x9, #-1]
1f3c stp  xzr, xzr, [x29, #-32]   1f4c vdig0 (c = x10, A = x21)
1f40 stp  xzr, xzr, [x29, #-48]   1f6c nl_loop
1f44 b.ne 0x1e78                  1f94 vdelim (c = x10)
                                  1fb0 sub  x10, x9, #1
                                  1fb4 stur x10, [x29, #-16]
```
`VS2`: the pair at `0x1002fb8` (`cbz w1`) after the fields slot and `nl`. `vf2`: from `VS1`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The pair at `0x1002fb8` after the fields slot and `nl` (`vs`), the cursor at the token's `j`. -/
structure VS2 (p : DrvArgs) (s Y : Bool → State) (kind : Nat) (j : Nat) (vs : List Nat)
    (R : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory) : Prop where
  w : WInv p s (slotS p) (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x1fb8)) (ps b) (m b))
  pub : Pub R
  sv : VSaved p s (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x1fb8)) (ps b) (m b))
  slotv : ∀ b, (m b).read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  cur : ∀ b, (m b).read64 (vq p + BitVec.ofNat 64 0x80) = tokAddr p + BitVec.ofNat 64 j
  z78 : ∀ b, (m b).read64 (vq p + BitVec.ofNat 64 0x78) = 0#64
  z70 : ∀ b, (m b).read64 (vq p + BitVec.ofNat 64 0x70) = 0#64
  z68 : ∀ b, (m b).read64 (vq p + BitVec.ofNat 64 0x68) = 0#64
  z60 : ∀ b, (m b).read64 (vq p + BitVec.ofNat 64 0x60) = 0#64
  x1 : ∀ b, (R b).read 1#5 = BitVec.ofNat 64 kind
  x8 : ∀ b, (R b).read 8#5 = 0x0400100000000001#64
  x9 : ∀ b, (R b).read 9#5 = tokAddr p + BitVec.ofNat 64 (j + 1)
  x10 : ∀ b, (R b).read 10#5 = tokAddr p + BitVec.ofNat 64 j
  x19 : ∀ b, (R b).read 19#5 = 0x1011000#64
  x20 : ∀ b, (R b).read 20#5 = BitVec.ofNat 64 (vs.getD 0 0)
  x21 : ∀ b, (R b).read 21#5 = BitVec.ofNat 64 (vs.getD 1 0)
  x29 : ∀ b, (R b).read 29#5 = vq p + 0x90#64
  cs : ∀ b (i : BitVec 5), i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 28#5 →
    (R b).read i = (s b).regs.read i
  spec : fields 2 ((tokStr p).drop (kwLen kind)) = some (vs, (tokStr p).drop j)
  dl : Dl (tb p j)
  jle : j ≤ (tokStr p).length
  sok : vs.getD 0 0 < p.slots.length ∧ entB p (vs.getD 0 0) = 1#8
  kle : kind ≤ 2
  pre : VPre p kind

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecRDef
/-!
# q850 Task B: the states of `do_vec`'s body after the fields (`0x10030d4` on)

* `VR … si s0 y Lx O' Q' bb nn tt c w` (per run, relative to the token's entry `s0` and the run's
  `VF` state `y`): `do_vec`'s frame (`sp = vq p`), the allocator holding `p.L ++ Lx` with credits
  `bb nn tt`, the queue at `O' Q'`, the blocks `Lx` fresh, memory changed since `y` only in
  `BFp` (as `do_seal_open`'s body: allocator memory and statics, the scratch stack, `errno`, the
  queue, the slot's context object), the contexts kept, standard input `c` bytes on from `p.pos`.
* `VAt`: `XI S`, the pc, `VR` for both runs, the saved registers, `main`'s loop-index slot, the
  kind's local, `x29`.
* `VRegs`: the callee-saved registers `do_vec` holds from `VF` to the in-place test.
* `lblk`, `LArr`: `list`'s array (libc `realloc`, capacity `lcap k`) and its contents.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

/-- The capacity `list`'s array reaches to hold `k` entries (`0`: no array). -/
noncomputable def lcap (k : Nat) : Nat := ((capsUpTo k).getLast?).getD 0

/-- `list`'s array block (`realloc`, `8 * lcap k` bytes at `a`); none for the empty list. -/
noncomputable def lblk (a : BitVec 64) (k : Nat) : Live := if k = 0 then [] else [(a, 8 * lcap k)]

/-- `list`'s array at `a` holds `xs` (64-bit entries). -/
noncomputable def LArr (m : Memory) (a : BitVec 64) (xs : List Nat) : Prop :=
  ∀ i (h : i < xs.length), m.read64 (a + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 xs[i]

/-- The token `do_vec` parses, by kind. -/
noncomputable def vtok (kind : Nat) (vs ads ios : List Nat) (ip : Bool) : Tok :=
  match kind with
  | 0 => .sealv (vs.getD 0 0) (vs.getD 1 0) (vs.getD 2 0) ads ios ip
  | 1 => .openv (vs.getD 0 0) (vs.getD 1 0) ads ios ip
  | _ => .openvd (vs.getD 0 0) (vs.getD 1 0) (vs.getD 2 0) ads ios ip

/-- The body's per-run state, relative to the token's entry `s0` and the run's `VF` state `y`. -/
structure VR (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (si : Nat)
    (s0 y : State) (Lx O' : Live) (Q' : List (BitVec 32)) (bb nn tt c : Nat) (w : State) : Prop where
  sp : w.sp = vq p
  inv : H env (p.L ++ Lx) p.R bb nn tt w
  einv : E env O' Q' w
  lx : ∀ e ∈ Lx, ∀ a, InRange e.1 e.2 a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a
  mf : MemFrame (Q850.Seal.BFp env p (Q850.Seal.sq p si)) y w
  pk : PermKept (fun a => env.others a ∨ InImage a ∨ InLive p.L a) y w
  ek : EnvKept y w
  ck : ∀ x ∈ p.ctxs, ∀ c, C env x.q c y → C env x.q c w
  stdin : w.os.fs.stdin = y.os.fs.stdin
  entries : w.os.fs.entries = y.os.fs.entries
  fds : ∀ fd, fd ≠ 0#64 → w.os.fs.fds fd = y.os.fs.fds fd
  fd0 : ∃ e, y.os.fs.fds 0#64 = some e ∧ w.os.fs.fds 0#64 = some { e with offset := p.pos + c }
  cle : p.pos + c ≤ y.os.fs.stdin.length
  osk : w.os.brkStart = y.os.brkStart ∧ w.os.sigActions = y.os.sigActions ∧
    w.os.sigAltStack = y.os.sigAltStack ∧ w.os.sigMask = y.os.sigMask ∧
    w.os.sigPending = y.os.sigPending

/-- The body's pair state at `pc` with secrets `S`. -/
structure VAt (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (si kind : Nat)
    (s Y : Bool → State) (S : Secrets) (pc : BitVec 64) (Lx O' : Live) (Q' : List (BitVec 32))
    (bb nn tt c : Nat) (W : Bool → State) : Prop where
  xi : XI S W
  pc : ∀ b, (W b).pc = pc
  r : ∀ b, VR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c (W b)
  sv : VSaved p s W
  slotv : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  kindm : ∀ b, (W b).mem.read32 (vq p + BitVec.ofNat 64 68) = BitVec.ofNat 32 kind
  x29 : ∀ b, (W b).regs.read 29#5 = vq p + 0x90#64

/-- The callee-saved registers from `VF` to the in-place test (`x22`: `mt` for `sealv`, `x24`: `tl`
for `openvd`). -/
structure VRegs (p : DrvArgs) (s : Bool → State) (kind : Nat) (vs : List Nat) (W : Bool → State) :
    Prop where
  x19 : ∀ b, (W b).regs.read 19#5 = 0x1011000#64
  x20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 (vs.getD 0 0)
  x21 : ∀ b, (W b).regs.read 21#5 = BitVec.ofNat 64 (vs.getD 1 0)
  x22 : ∀ b, (W b).regs.read 22#5 = if kind = 0 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64
  x24 : ∀ b, (W b).regs.read 24#5 = if kind = 2 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64
  cs : ∀ b (i : BitVec 5), i = 23#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 28#5 →
    (W b).regs.read i = (s b).regs.read i

/-- The hypotheses every phase of the body shares (`hret`: `main`'s side, from `VRet`). -/
structure VEnv (k : State → State) (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s Y : Bool → State) (kind : Nat) (vs : List Nat) (j : Nat) : Prop where
  hk : KernelOk k
  hH : HeapOk_v2 (kernelProgram k) H
  hE : ErrOk (kernelProgram k) H E
  hO : OsslOk (kernelProgram k) H
  hC : CtxOk (kernelProgram k) H E C
  he : TokEntry H E C env p s
  hsp : ∀ b, StdinPos p (s b)
  hF : VF p s Y kind vs j
  hret : ∀ (W : Bool → State) (p' : DrvArgs), VRet H E C env p s W p' →
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecRDef2
/-!
# q850 Task B: the phase states of `vec_rest`'s sub-blueprint (`VL`, `VT`, `VSec`, `VTg`, `VC`, `VE`)

See `VecRBlue` for the phases. The states from `VSec` on are first takes.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec
/-- The libc blocks of the two lists. -/
noncomputable def lsts (adl iol : BitVec 64) (ads ios : List Nat) : Live := lblk adl ads.length ++ lblk iol ios.length

/-- The pair while the lists are parsed (`ios = []`, `iol = 0` before the second): the cursor at the
token's byte `j'`, the list locals, the arrays. -/
structure VL (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s Y : Bool → State)
    (kind : Nat) (vs : List Nat) (pc : BitVec 64) (j' : Nat) (ads ios : List Nat) (adl iol : BitVec 64)
    (W : Bool → State) : Prop where
  va : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) pc (lsts adl iol ads ios) p.O p.Q
    (p.b - Q850.Seal.costP (lsts adl iol ads ios)) (p.n - Q850.Seal.costC (lsts adl iol ads ios))
    (p.t - Q850.Seal.costB (lsts adl iol ads ios)) 0 W
  rg : VRegs p s kind vs W
  cur : ∀ b, (W b).mem.read64 (vq p + BitVec.ofNat 64 0x80) = tokAddr p + BitVec.ofNat 64 j'
  m78 : ∀ b, (W b).mem.read64 (vq p + BitVec.ofNat 64 0x78) = adl
  m70 : ∀ b, (W b).mem.read64 (vq p + BitVec.ofNat 64 0x70) = BitVec.ofNat 64 ads.length
  m68 : ∀ b, (W b).mem.read64 (vq p + BitVec.ofNat 64 0x68) = iol
  m60 : ∀ b, (W b).mem.read64 (vq p + BitVec.ofNat 64 0x60) = BitVec.ofNat 64 ios.length
  arrA : ∀ b, LArr (W b).mem adl ads
  arrI : ∀ b, LArr (W b).mem iol ios
  a0 : ads = [] → adl = 0#64
  i0 : ios = [] → iol = 0#64
  jle : j' ≤ (tokStr p).length

/-- The pair at `0x1003150` (after the in-place test): `[sp+40] = slot`, `[sp+24] = x22`,
`[x29-60] = !ip`. -/
structure VT (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s Y : Bool → State)
    (kind : Nat) (vs : List Nat) (j' : Nat) (ads ios : List Nat) (adl iol : BitVec 64) (ip : Bool)
    (W : Bool → State) : Prop where
  vl : VL H E C env p s Y kind vs 0x1003150#64 j' ads ios adl iol W
  m28 : ∀ b, (W b).mem.read64 (vq p + BitVec.ofNat 64 0x28) = BitVec.ofNat 64 (vs.getD 0 0)
  m18 : ∀ b, (W b).mem.read64 (vq p + BitVec.ofNat 64 0x18) =
    if kind = 0 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64
  ipm : ∀ b, (W b).mem.read32 (vq p + BitVec.ofNat 64 0x54) = if ip then 0#32 else 1#32

/-- The user ranges `(u, n)` of the `OPENSSL_malloc` blocks of the body (`blk u n` each). -/
noncomputable def oBlks (U : List (BitVec 64 × Nat)) : Live := U.map fun e => Q850.Seal.blk e.1 e.2

/-- The secrets once the user ranges `U` hold standard input. -/
noncomputable def secU (p : DrvArgs) (U : List (BitVec 64 × Nat)) : Secrets :=
  addMem (drvSec p false) (fun a => ∃ e ∈ U, InRange e.1 e.2 a)

/-- The byte offsets of consecutive chunks `ns` from `off`. -/
noncomputable def offs (off : Nat) : List Nat → List Nat
  | [] => []
  | n :: ns => off :: offs (off + n) ns

/-- The body's public locals and iovec arrays (memory `m`): the list locals and arrays, the nonce
`nb`, the ad iovec array `aa` (entries `(abs[i], ads[i])`), the io iovec array `ia` (entries
`(obs[i], ibs[i], ios[i])` (CRYPTO_IOVEC: out, in, len)), `nl`, the slot, `x22`'s copy, `!ip`. -/
structure VLoc (p : DrvArgs) (kind : Nat) (vs ads ios : List Nat) (adl iol : BitVec 64) (ip : Bool)
    (nb aa ia : BitVec 64) (abs ibs obs : List (BitVec 64)) (m : Memory) : Prop where
  labs : abs.length = ads.length
  libs : ibs.length = ios.length
  lobs : obs.length = ios.length
  oip : ip = true → obs = ibs
  m78 : m.read64 (vq p + BitVec.ofNat 64 0x78) = adl
  m70 : m.read64 (vq p + BitVec.ofNat 64 0x70) = BitVec.ofNat 64 ads.length
  m68 : m.read64 (vq p + BitVec.ofNat 64 0x68) = iol
  m60 : m.read64 (vq p + BitVec.ofNat 64 0x60) = BitVec.ofNat 64 ios.length
  arrA : LArr m adl ads
  arrI : LArr m iol ios
  m38 : m.read64 (vq p + BitVec.ofNat 64 0x38) = nb
  m30 : m.read64 (vq p + BitVec.ofNat 64 0x30) = aa
  m48 : m.read64 (vq p + BitVec.ofNat 64 0x48) = ia
  m20 : m.read64 (vq p + BitVec.ofNat 64 0x20) = BitVec.ofNat 64 (vs.getD 1 0)
  m28 : m.read64 (vq p + BitVec.ofNat 64 0x28) = BitVec.ofNat 64 (vs.getD 0 0)
  m18 : m.read64 (vq p + BitVec.ofNat 64 0x18) =
    if kind = 0 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64
  ipm : m.read32 (vq p + BitVec.ofNat 64 0x54) = if ip then 0#32 else 1#32
  aEnt : ∀ i (h : i < ads.length),
    m.read64 (aa + BitVec.ofNat 64 (16 * i)) = abs[i]'(by omega) ∧
    m.read64 (aa + BitVec.ofNat 64 (16 * i + 8)) = BitVec.ofNat 64 ads[i]
  iEnt : ∀ i (h : i < ios.length),
    m.read64 (ia + BitVec.ofNat 64 (24 * i)) = obs[i]'(by omega) ∧
    m.read64 (ia + BitVec.ofNat 64 (24 * i + 8)) = ibs[i]'(by omega) ∧
    m.read64 (ia + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 ios[i]
  pre : ∀ e ∈ (nb, vs.getD 1 0) :: (aa, 16 * ads.length) :: abs.zip ads ++
      [(ia, 24 * ios.length)] ++ (ibs.zip ios ++ if ip then [] else obs.zip ios),
    readLe m (e.1 - 8#64) 8 = max e.2 1

/-- The user ranges of the body's `OPENSSL_malloc` blocks, in allocation order. -/
noncomputable def uSec (nl : Nat) (ads ios : List Nat) (ip : Bool) (nb aa ia : BitVec 64)
    (abs ibs obs : List (BitVec 64)) : List (BitVec 64 × Nat) :=
  [(nb, nl), (aa, 16 * ads.length)] ++ abs.zip ads ++ [(ia, 24 * ios.length)] ++
    ((ibs.zip obs).zip ios).flatMap fun e => (e.1.1, e.2) :: (if ip then [] else [(e.1.2, e.2)])

/-- The secret blocks hold their chunks of the run's standard input. -/
structure VIn (p : DrvArgs) (nl : Nat) (ads ios : List Nat) (nb : BitVec 64)
    (abs ibs : List (BitVec 64)) (s0 w : State) : Prop where
  kn : Q850.Seal.BlkOk w nb nl (Q850.Seal.seg p s0 0 nl)
  ka : ∀ i (h : i < ads.length) (h' : i < abs.length), Q850.Seal.BlkOk w abs[i] ads[i]
    (Q850.Seal.seg p s0 ((offs nl ads)[i]?.getD 0) ads[i])
  ki : ∀ i (h : i < ios.length) (h' : i < ibs.length), Q850.Seal.BlkOk w ibs[i] ios[i]
    (Q850.Seal.seg p s0 ((offs (nl + ads.sum) ios)[i]?.getD 0) ios[i])

/-- The pair after the secrets (`0x10032ec`); `U = uSec …`. -/
structure VSec (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s Y : Bool → State)
    (kind : Nat) (vs : List Nat) (ads ios : List Nat) (adl iol : BitVec 64) (ip : Bool)
    (nb aa ia : BitVec 64) (abs ibs obs : List (BitVec 64)) (W : Bool → State) : Prop where
  va : VAt H E C env p (vs.getD 0 0) kind s Y
    (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) 0x10032ec#64
    (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) p.O p.Q
    (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)))
    (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)))
    (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)))
    (vs.getD 1 0 + ads.sum + ios.sum) W
  loc : ∀ b, VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs (W b).mem
  inb : ∀ b, VIn p (vs.getD 1 0) ads ios nb abs ibs (s b) (W b)
  x19 : ∀ b, (W b).regs.read 19#5 = 0x1011000#64
  x24 : ∀ b, (W b).regs.read 24#5 = if kind = 2 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64
  x20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 ads.length
  x23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 ios.length

/-- The tag's user range (`xalloc(mt)`, `secret(tl)`, none for `openv`). -/
noncomputable def uTag (kind : Nat) (vs : List Nat) (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  if kind = 1 then [] else [(tb, vs.getD 2 0)]

/-- After the AEAD call (`0x10033f8`) and after the outputs (`0x100351c`): `r` the call's result,
`N` the queue's first use, `Q2` its contents; every body block's user range secret. -/
structure VC (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s Y : Bool → State)
    (kind : Nat) (vs : List Nat) (ads ios : List Nat) (adl iol : BitVec 64) (ip : Bool)
    (nb aa ia tb : BitVec 64) (abs ibs obs : List (BitVec 64)) (U : List (BitVec 64 × Nat))
    (N : Live) (Q2 : List (BitVec 32)) (pc : BitVec 64) (W : Bool → State) : Prop where
  hU : U = uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ uTag kind vs tb
  va : VAt H E C env p (vs.getD 0 0) kind s Y (secU p U) pc
    (lsts adl iol ads ios ++ oBlks U ++ N) (p.O ++ N) Q2
    (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks U) - firstOf N * errFirstPhys)
    (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks U) - firstOf N * errFirstCount)
    (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks U) - firstOf N * errFirstBytes)
    (vs.getD 1 0 + ads.sum + ios.sum + (if kind = 2 then vs.getD 2 0 else 0)) W
  nO : p.O ≠ [] → N = []
  loc : ∀ b, VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs (W b).mem
  x25 : ∀ b, (W b).regs.read 25#5 = tb
  x20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 ads.length
  x23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 ios.length
  kt : kind ≠ 1 → ∀ b, readLe (W b).mem (tb - 8#64) 8 = max (vs.getD 2 0) 1
  t0 : kind = 1 → tb = 0#64
  /-- Right after the call: the result cell `[x29-56]` (`out_tag_len` / `out_total_bytes`) is public. -/
  cl : pc = 0x10033f8#64 → ∀ b, (W b).mem.read64 (vq p + BitVec.ofNat 64 0x58) = (W false).mem.read64 (vq p + BitVec.ofNat 64 0x58)
  /-- Right after a successful `sealv`, `out_tag_len ≤ max_out_tag_len`. -/
  ctl : pc = 0x10033f8#64 → kind = 0 → ∀ b, ((W b).regs.read 0#5).setWidth 32 ≠ 0#32 →
    readLe (W b).mem (vq p + BitVec.ofNat 64 0x58) 8 ≤ vs.getD 2 0
  /-- The call's first-use blocks are nonempty. -/
  nne : ∀ e ∈ N, 0 < e.2

/-- The pair at `0x10035a0` (`mov w0, #1`): every body block freed. -/
structure VE (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s Y : Bool → State)
    (kind : Nat) (vs : List Nat) (ads ios : List Nat) (N : Live) (Q2 : List (BitVec 32))
    (W : Bool → State) : Prop where
  va : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) 0x10035a0#64 N (p.O ++ N) Q2
    (p.b - firstOf N * errFirstPhys) (p.n - firstOf N * errFirstCount)
    (p.t - firstOf N * errFirstBytes)
    (vs.getD 1 0 + ads.sum + ios.sum + (if kind = 2 then vs.getD 2 0 else 0)) W
  nO : p.O ≠ [] → N = []
  nne : ∀ e ∈ N, 0 < e.2


end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLBlue
/-!
# q850 Task B: the pieces of the two `list` parses (`vr_list1`, `vr_list2`, `vr_tail`)

* (`vr_enter` is proved as `vr_enter_pf` in VecR0.)
* `vastepR`: one register instruction under `VAt` (`x29` kept).
* (`vl_call` is proved as `vl_call_pf` in VecLR.)
* (`vr_free` is proved as `vr_free_pf` in VecLT, with `(hnl : NLo o)`.)
* (`vr_ret0` is proved as `vr_ret0_pf` in VecR0.)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

/-- The entries `list`'s loop stores after the `:` (each a `num` followed by `,`, `:` or the end). -/
noncomputable def lstoreRest : Nat → Bytes → Nat
  | 0, _ => 0
  | fuel + 1, s =>
    match num maxLen s with
    | none => 0
    | some (_, b :: bs) => if b = ascii ',' then lstoreRest fuel bs + 1 else 1
    | some (_, []) => 1

/-- The entries `list` stores (none for `:-`). -/
noncomputable def lstore : Bytes → Nat
  | b :: c :: cs => if b = ascii ':' ∧ c ≠ ascii '-' then lstoreRest (cs.length + 2) (c :: cs) else 0
  | _ => 0

/-- Credits for growing a list array to `m` entries. -/
noncomputable def LCred (p : DrvArgs) (m bb nn tt : Nat) : Prop :=
  reqsPhys (growReqs 8 m) ≤ bb ∧ reqsCount (growReqs 8 m) ≤ nn ∧ reqsBytes (growReqs 8 m) ≤ tt ∧
    ∀ r ∈ growReqs 8 m, r.size ≤ p.R

/-- What a call keeps: the callee-saved registers, `do_vec`'s frame (offsets below `0xf0`) outside
the offsets `X`, the blocks `Lx`. -/
structure LKeep (p : DrvArgs) (Lx : Live) (X : Nat → Prop) (W W' : Bool → State) : Prop where
  cs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (W' b).regs.read i = (W b).regs.read i
  fr : ∀ b (c : Nat), c < 0xf0 → ¬ X c →
    (W' b).mem.read8 (vq p + BitVec.ofNat 64 c) = (W b).mem.read8 (vq p + BitVec.ofNat 64 c)
  lx : ∀ b a, InLive Lx a → (W' b).mem.read8 a = (W b).mem.read8 a

/-- `list`'s three cells (frame offsets): the cursor `0x80`, `ca`, `cn`. -/
noncomputable def lcells (ca cn : Nat) (c : Nat) : Prop :=
  (0x80 ≤ c ∧ c < 0x88) ∨ (ca ≤ c ∧ c < ca + 8) ∨ (cn ≤ c ∧ c < cn + 8)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLA
/-!
# q850 Task B: flat states under `XI` for `list` (`0x10038d0`-`0x1003a78`)

`lst U R sp pc ps m` is a state over a base `U` with registers, `sp`, `pc`, flags and memory given.
Under `XI S` with every register `x0`-`x18` and the flags secret:
* `lstepP`: an effect-free (DIT-covered) instruction (registers, `sp`, flags, `pc`);
* `lldbW`: `ldrb` with write-back (the caller gives the executor's equation);
* `lstr64`: a 64-bit store of a value known in both runs;
* `lstp`: `stp xa, xc, [sp, #oo]` (values known in both runs);
* `lldp`: `ldp xa, xc, [sp, #oo]` (values known in both runs).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok Q804.New

namespace Q850.Vec

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A flat state over the base `U`. -/
noncomputable def lst (U : State) (R : RegFile) (sp pc : BitVec 64) (ps : PState) (m : Memory) : State :=
  { U with regs := R, sp := sp, pc := pc, pstate := ps, mem := m }

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLB
/-!
# q850 Task B: `LR`, the body's per-run state without `sp` (for `list`'s frame)

* `LR`: `VR` without the stack pointer; `lr_of_vr`, `vr_of_lr`.
* `lfv`: facts of the token's entry (live blocks, scratch, contexts, queue).
* `lr_mem` (GENERIC): `LR` survives a change of registers, `sp`, `pc`, flags, and of memory in
  the scratch stack or the body's blocks (permissions kept).
* `lr_call` (GENERIC): `LR` across an allocator call (`HeapCallPost` with a freed range inside
  the body's blocks, the allocator's invariant at the new blocks `Lx'`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

/-- `VR` without the stack pointer. -/
structure LR (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (si : Nat)
    (s0 y : State) (Lx O' : Live) (Q' : List (BitVec 32)) (bb nn tt c : Nat) (w : State) : Prop where
  inv : H env (p.L ++ Lx) p.R bb nn tt w
  einv : E env O' Q' w
  lx : ∀ e ∈ Lx, ∀ a, InRange e.1 e.2 a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a
  mf : MemFrame (Q850.Seal.BFp env p (Q850.Seal.sq p si)) y w
  pk : PermKept (fun a => env.others a ∨ InImage a ∨ InLive p.L a) y w
  ek : EnvKept y w
  ck : ∀ x ∈ p.ctxs, ∀ c, C env x.q c y → C env x.q c w
  stdin : w.os.fs.stdin = y.os.fs.stdin
  entries : w.os.fs.entries = y.os.fs.entries
  fds : ∀ fd, fd ≠ 0#64 → w.os.fs.fds fd = y.os.fs.fds fd
  fd0 : ∃ e, y.os.fs.fds 0#64 = some e ∧ w.os.fs.fds 0#64 = some { e with offset := p.pos + c }
  cle : p.pos + c ≤ y.os.fs.stdin.length
  osk : w.os.brkStart = y.os.brkStart ∧ w.os.sigActions = y.os.sigActions ∧
    w.os.sigAltStack = y.os.sigAltStack ∧ w.os.sigMask = y.os.sigMask ∧
    w.os.sigPending = y.os.sigPending

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLD
/-!
# q850 Task B: `list`'s frame, its protected bytes and its epilogue

`list` runs with `sp = spL p = vq p - 0x70` and saves `x29, x30, x28, …, x19` at `spL + 0x10 …`.
* `LSv`: the saved words (the caller's `x29`, the return address, `x28`…`x19`).
* `LP`: the bytes `list` must leave alone: `do_vec`'s frame outside the three cells, the body's
  blocks `Lx`, `main`'s loop-index slot; `lp_facts`.
* `lr_rw`: scratch bytes are read-write under `LR`.
* `lepi`: the epilogue `0x1003a4c`-`0x1003a68` back to the caller (`VAt` at `o + 4`, `LKeep`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

/-- `list`'s stack pointer. -/
noncomputable def spL (p : DrvArgs) : BitVec 64 := vq p - 0x70#64

/-- `list`'s saved words (memory `m`), saved from the caller's pair `W` at the `bl` at offset `o`. -/
structure LSv (p : DrvArgs) (o : Nat) (W : State) (m : Memory) : Prop where
  s10 : m.read64 (spL p + 0x10#64) = W.regs.read 29#5
  s18 : m.read64 (spL p + 0x10#64 + 8#64) = BitVec.ofNat 64 (0x1001000 + o + 4)
  s20 : m.read64 (spL p + 0x20#64) = W.regs.read 28#5
  s28 : m.read64 (spL p + 0x20#64 + 8#64) = W.regs.read 27#5
  s30 : m.read64 (spL p + 0x30#64) = W.regs.read 26#5
  s38 : m.read64 (spL p + 0x30#64 + 8#64) = W.regs.read 25#5
  s40 : m.read64 (spL p + 0x40#64) = W.regs.read 24#5
  s48 : m.read64 (spL p + 0x40#64 + 8#64) = W.regs.read 23#5
  s50 : m.read64 (spL p + 0x50#64) = W.regs.read 22#5
  s58 : m.read64 (spL p + 0x50#64 + 8#64) = W.regs.read 21#5
  s60 : m.read64 (spL p + 0x60#64) = W.regs.read 20#5
  s68 : m.read64 (spL p + 0x60#64 + 8#64) = W.regs.read 19#5

/-- The bytes `list` leaves alone. -/
noncomputable def LP (p : DrvArgs) (Lx : Live) (ca cn : Nat) (a : BitVec 64) : Prop :=
  (∃ c, c < 0xf0 ∧ ¬ lcells ca cn c ∧ a = vq p + BitVec.ofNat 64 c) ∨ InLive Lx a ∨ slot p a

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLE
/-!
# q850 Task B: `list`'s frame helpers and epilogue (`lepi`)

* `scr_spL`, `rw_spL`, `so_spL`, `spL_al`: `list`'s frame is scratch, read-write, aligned.
* `lepi`: `0x1003a4c`-`0x1003a68` (six `ldp`, `add sp, sp, #0x70`, `ret`) from a flat state with
  `LR`, the saved words `LSv` and the protected bytes `LP` as at the call, to `VAt` at the call's
  `o + 4` with `LKeep` and `x0` kept.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The restored registers. -/
noncomputable def lRegs (W : State) (o : Nat) (R : RegFile) : RegFile :=
  (((((((((((R.write 20#5 (W.regs.read 20#5)).write 19#5 (W.regs.read 19#5)).write 22#5
    (W.regs.read 22#5)).write 21#5 (W.regs.read 21#5)).write 24#5 (W.regs.read 24#5)).write 23#5
    (W.regs.read 23#5)).write 26#5 (W.regs.read 26#5)).write 25#5 (W.regs.read 25#5)).write 28#5
    (W.regs.read 28#5)).write 27#5 (W.regs.read 27#5)).write 29#5 (W.regs.read 29#5)).write 30#5
    (BitVec.ofNat 64 (0x1001000 + o + 4))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLF
/-!
# q850 Task B: helpers for `list`'s prologue

* `sq_ctx`: the slot's context object lies in the live blocks.
* `tok_memL`: the token's bytes under `LR` (the token is in `argv`, off the body's frame).
* `exec_ccmp`, `cset_colon_nul`: `ccmp w8, #0, #4, ne` and the `cset` after it.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The flags after `ccmp w8, #0, #4, ne`. -/
noncomputable def ccmpPS (ps : PState) (x : BitVec 64) : PState :=
  if ConditionHolds .NE ps then
    (match (evalAddSub .W32 .SUBS x 0#64 none).2 with
     | some q => q | none => ps)
  else PState.ofBits4 0x4#4

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLK
/-!
# q850 Task B: `list` after the `:` (`0x1003900`-`0x1003930`)

`lcol`: `mov x20, x8; ldrb w9, [x20, #1]!; cmp w9, #'-'; b.ne`:
* `-`: the cells get `0`, the cursor `jc + 2`, `0`; `w0 = 1` iff the next byte is `:` or the end;
  the epilogue; the caller's `hs` (empty list) or `hf`;
* otherwise: on to `0x1003934` (`x20 = tok + jc + 1`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- `csinc w0, wzr, wzr, ne`'s value. -/
noncomputable def cselv (ps : PState) : BitVec 64 := if ConditionHolds .NE ps then 0#64 else 1#64

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLL
/-!
# q850 Task B: `list`'s loop head invariant `LH` and the constants (`0x1003934`-`0x1003960`)

`LH … xs a i F R ps m`: at `0x1003964` with the entries `xs` stored in the array `a` (none: `a = 0`),
the cursor `x20 = tok + i`, the remaining fuel `F`; the allocator at `Lx ++ lblk a |xs|`.
`lconst`: from `lcol`'s continuation (not `-`) to `LH` with `xs = []`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

/-- `list`'s loop head. -/
structure LH (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s Y : Bool → State)
    (vs : List Nat) (o ca cn : Nat) (Lx : Live) (bb nn tt jc : Nat) (W U : Bool → State)
    (xs : List Nat) (a : BitVec 64) (i F : Nat) (R : Bool → RegFile) (ps : Bool → PState)
    (m : Bool → Memory) : Prop where
  xi : XI (drvSec p false)
    (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2964)) (ps b) (m b))
  lr : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (Lx ++ lblk a xs.length) p.O p.Q
    (bb - Q850.Seal.costP (lblk a xs.length)) (nn - Q850.Seal.costC (lblk a xs.length))
    (tt - Q850.Seal.costB (lblk a xs.length)) 0
    (lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2964)) (ps b) (m b))
  hk : ∀ b x, LP p Lx ca cn x → (m b).read8 x = (W b).mem.read8 x
  sv : ∀ b, LSv p o (W b) (m b)
  arr : ∀ b, LArr (m b) a xs
  a0 : xs = [] → a = 0#64
  r02 : ∀ b (r : BitVec 5), r.toNat ≤ 2 → (R b).read r = (W b).regs.read r
  x10 : ∀ b, (R b).read 10#5 = a
  x12 : ∀ b, (R b).read 12#5 = 1#64
  x13 : ∀ b, (R b).read 13#5 = 0x0400100000000001#64
  x14 : ∀ b, (R b).read 14#5 = 4#64
  x20 : ∀ b, (R b).read 20#5 = tokAddr p + BitVec.ofNat 64 i
  x21 : ∀ b, (R b).read 21#5 = BitVec.ofNat 64 (lcap xs.length)
  x22 : ∀ b, (R b).read 22#5 = BitVec.ofNat 64 xs.length
  x23 : ∀ b, (R b).read 23#5 = 0x10000000000#64
  x24 : ∀ b, (R b).read 24#5 = 0x199999999999999a#64
  x25 : ∀ b, (R b).read 25#5 = 10#64
  spec : list ((tokStr p).drop jc) = (listRest F ((tokStr p).drop i)).map (fun r => (xs ++ r.1, r.2))
  st : lstore ((tokStr p).drop jc) = xs.length + lstoreRest F ((tokStr p).drop i)
  fuel : (tokStr p).length + 1 ≤ F + i
  ile : i ≤ (tokStr p).length
  cred : LCred p (lstore ((tokStr p).drop jc)) bb nn tt

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLM
/-!
# q850 Task B: libc `free` under `XI`; `list`'s failure exit (`0x1003a40`-`0x1003a48`)

* `xfree`, `xfree_null` (GENERIC): libc `free(ptr)` of a live block / `free(NULL)` under `XI S`
  (as `Q804.New.gr_xrealloc`).
* `lblk_disj`, `lkeepC`, `lp_keepC`, `lsv_keepC`: what an allocator call from `list`'s frame keeps.
* `lfail`: `mov x0, x10; bl free; mov w0, wzr` and the epilogue, to the caller's failure
  continuation, the array's credits given back.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

section
variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The libc `free` arguments. -/
noncomputable def lfArgs (S : Secrets) (L : Live) (R b n t idx : Nat) (lo : BitVec 64) : HeapArgs :=
  { sec := pub030 S, L := L, R := R, b := b, n := n, t := t, req := 0, req2 := 0, idx := idx,
    stackLo := lo }

end

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLO
/-!
# q850 Task B: helpers for `list`'s array growth; the state `LS` at `0x1003a10`

* `exec_lsl3`, `rd64_eq`, `larr_move` (an array moved byte for byte), `lcap_bnd` (`lcap n < 2^48` from a
  live block), `lsv_congr'` (`LSv` needs only `[spL + 0x10, spL + 0x70)`).
* `LS`: the state at `0x1003a10` (`str x28, [x10, x22, lsl #3]`): the array `a` with room for
  `xs.length + 1` entries, `x28 = v` (the number), `x20 = tok + c`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

/-- `list`'s state at `0x1003a10`. -/
structure LS (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s Y : Bool → State)
    (vs : List Nat) (o ca cn : Nat) (Lx : Live) (bb nn tt : Nat) (W U : Bool → State)
    (xs : List Nat) (a : BitVec 64) (c v : Nat) (R : Bool → RegFile) (ps : Bool → PState)
    (m : Bool → Memory) : Prop where
  xi : XI (drvSec p false)
    (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a10)) (ps b) (m b))
  lr : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (Lx ++ lblk a (xs.length + 1)) p.O p.Q
    (bb - Q850.Seal.costP (lblk a (xs.length + 1))) (nn - Q850.Seal.costC (lblk a (xs.length + 1)))
    (tt - Q850.Seal.costB (lblk a (xs.length + 1))) 0
    (lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a10)) (ps b) (m b))
  hk : ∀ b x, LP p Lx ca cn x → (m b).read8 x = (W b).mem.read8 x
  sv : ∀ b, LSv p o (W b) (m b)
  arr : ∀ b, LArr (m b) a xs
  r02 : ∀ b (r : BitVec 5), r.toNat ≤ 2 → (R b).read r = (W b).regs.read r
  x10 : ∀ b, (R b).read 10#5 = a
  x12 : ∀ b, (R b).read 12#5 = 1#64
  x13 : ∀ b, (R b).read 13#5 = 0x0400100000000001#64
  x14 : ∀ b, (R b).read 14#5 = 4#64
  x20 : ∀ b, (R b).read 20#5 = tokAddr p + BitVec.ofNat 64 c
  x21 : ∀ b, (R b).read 21#5 = BitVec.ofNat 64 (lcap (xs.length + 1))
  x22 : ∀ b, (R b).read 22#5 = BitVec.ofNat 64 xs.length
  x23 : ∀ b, (R b).read 23#5 = 0x10000000000#64
  x24 : ∀ b, (R b).read 24#5 = 0x199999999999999a#64
  x25 : ∀ b, (R b).read 25#5 = 10#64
  x28 : ∀ b, (R b).read 28#5 = BitVec.ofNat 64 v

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecR0a
/-!
# q850 Task B: facts at any body state and `TokPostM` after the body (`vtpm`)

* `vsq`, `vsq_live`: the slot's public entry and its context object.
* `vfr` (as Seal's `bfr`): the frame since the token's entry, permissions, thread pointer, stdin.
* `vglob` (as Seal's `b_glob`): the driver's globals kept.
* `vnext`: the token's public result after the body (blocks `N` of the queue's first use, queue
  `Q2`, credits `bb nn tt`, index `i'`, `c` bytes of standard input read).
* `vtpm` (as Seal's `tpm_fin`): `TokPostM` at `vnext` from `LR` at `N`, `p.O ++ N`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The token's public result after the body. -/
noncomputable def vnext (p : DrvArgs) (N : Live) (Q2 : List (BitVec 32)) (bb nn tt c i' : Nat) : DrvArgs :=
  { p with L := p.L ++ N, b := bb, n := nn, t := tt, O := p.O ++ N, Q := Q2, i := i', pos := p.pos + c }

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecR0
/-!
# q850 Task B: `do_vec`'s epilogue under `VAt` (`vepi`) and `return 0` after the lists (`vr_ret0_pf`)

```
1002e7c ldp  x20, x19, [sp, #0xe0]
...
1002e90 ldp  x29, x30, [sp, #0x90]
1002e94 add  sp, sp, #0xf0
1002e98 ret
```
* `vepi`: from `VAt` at `0x1002e7c` to the flat pair at `vRetAddr` with `epiRegs`, `sp = p.sp`,
  memory unchanged, under `XI`.
* `vret_of`: `VRet` at that pair for `p' = vnext p N Q2 bb nn tt c i'`, given the outcome.
* `vr_ret0_pf`: `vr_ret0` (VecLBlue's statement).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The pair after the epilogue. -/
noncomputable def vEpiS (s W : Bool → State) (p : DrvArgs) (b : Bool) : State :=
  lst (W b) (epiRegs (s b) (tokAddr p) (W b).regs) p.sp vRetAddr (W b).pstate (W b).mem

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecPS
/-!
# q850 Task B: the specification side (`vparse_eq`, `vparse_pf`) and the lists' credits (`vl_cred_pf`)

* `vBody kind r`: `parseTok`'s branch for `sealv:`/`openv:`/`openvd:` followed by `r`; `parse_v`.
* `vparse_eq`: from `VF`'s fields, `parseTok p.tok` is the two lists and the in-place tail after
  the cursor `j`; `vparse_pf` (VecRBlue's `vparse`).
* `lstore_list` (`lstore` = the parsed list's length), `lstore_le` (at most the commas + 1),
  `tok_split` (the token's requests begin with the two lists' growth), `vl_cred_pf` (VecLBlue's
  `vl_cred`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

/-- `parseTok`'s branch for the vector commands after the keyword's `:`. -/
noncomputable def vBody : Nat → Bytes → Option Tok
  | 0, r => do
    let (vs, r) ← fields 3 (ascii ':' :: r)
    let (ads, r) ← list r
    let (ios, r) ← list r
    let ip ← inplaceTail r
    match vs with
    | [s, n, mt] => pure (.sealv s n mt ads ios ip)
    | _ => none
  | 1, r => do
    let (vs, r) ← fields 2 (ascii ':' :: r)
    let (ads, r) ← list r
    let (ios, r) ← list r
    let ip ← inplaceTail r
    match vs with
    | [s, n] => pure (.openv s n ads ios ip)
    | _ => none
  | _, r => do
    let (vs, r) ← fields 3 (ascii ':' :: r)
    let (ads, r) ← list r
    let (ios, r) ← list r
    let ip ← inplaceTail r
    match vs with
    | [s, n, tl] => pure (.openvd s n tl ads ios ip)
    | _ => none

/-- The keyword with its `:`. -/
noncomputable def vlit : Nat → Bytes
  | 0 => litSealv
  | 1 => litOpenv
  | _ => litOpenvd

/-- The vector body after the fields. -/
noncomputable def vRest (kind : Nat) (vs : List Nat) (r : Bytes) : Option Tok :=
  (list r).bind fun x => (list x.2).bind fun y => (inplaceTail y.2).map fun ip => vtok kind vs x.1 y.1 ip

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-! ## `lstore` -/

/-- The commas of a byte string. -/
noncomputable def commas (s : Bytes) : Nat := (s.filter (· = ascii ',')).length

/-! ## The lists' credits -/

/-- The vector tokens' requests after the two lists' growth. -/
noncomputable def vtail (n : Nat) (a i : List Nat) (ip : Bool) : List Req :=
  [oReq n, oReq (16 * a.length)] ++ a.map oReq ++ [oReq (24 * i.length)] ++
    i.flatMap (fun l => oReq l :: (if ip then [] else [oReq l]))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS1
/-!
# q850 Task B (vr_sec): `VAt` rebuilt from a later state, `VR` across `OPENSSL_malloc`

* `VFr p a`: the frame bytes `VAt` reads (`[vq, vq + 0xf0)` and `main`'s slot at `vq + 0x160`);
  `vfr_facts`: they are `others`, off the image, off `p.L`, at or above `vq`.
* `vat_of` (GENERIC): `VAt` at a later pair `V` from `VAt` at `U`, given `XI`, `pc`, `VR`, `x29`
  and the frame bytes `VFr` of `U`.
* `vr_mal` (GENERIC): `VR` across `OPENSSL_malloc` (`MalPost`), the block appended to `Lx`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The frame bytes `VAt` reads. -/
noncomputable def VFr (p : DrvArgs) (a : BitVec 64) : Prop :=
  ∃ c, (c < 0xf0 ∨ (0x160 ≤ c ∧ c < 0x168)) ∧ a = vq p + BitVec.ofNat 64 c

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS3
/-!
# q850 Task B (vr_sec): a generic read loop with any `cbz` target and no `b` after it (`vrd_loop`)

As `Q850.Seal.rd_loop`, but the head's `cbz xR` goes to `o + offZ` (the ad loop of `do_vec` jumps
back to its store block) and the short exit is the fall-through at `o + 0x24` itself.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Vec

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The loop's instructions at `o`. -/
structure VRLCode (o : Nat) (rC rR : BitVec 5) (offZ offbl : BitVec 64) : Prop where
  d0 : decode (word o) = some (.cbz .W64 false (.gpr rR) offZ)
  d1 : decode (word (o + 4)) = some (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
  d2 : decode (word (o + 8)) = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rC) .LSL 0)
  d3 : decode (word (o + 0xc)) = some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr rR) .LSL 0)
  d4 : decode (word (o + 0x10)) = some (.bl offbl)
  d5 : decode (word (o + 0x14)) = some (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false)
  d6 : decode (word (o + 0x18)) = some (.addSubShift .W64 .ADD (.gpr rC) (.gpr rC) (.gpr 0#5) .LSL 0)
  d7 : decode (word (o + 0x1c)) = some (.addSubShift .W64 .SUB (.gpr rR) (.gpr rR) (.gpr 0#5) .LSL 0)
  d8 : decode (word (o + 0x20)) = some (.bCond .GT 0xffffffffffffffe0#64)
  bl : BitVec.ofNat 64 (0x1001000 + (o + 0x10)) + offbl = readAddr
  ra : BitVec.ofNat 64 (0x1001000 + (o + 0x14)) ∈ returnSites readAddr
  rne : BitVec.ofNat 64 (0x1001000 + (o + 0x14)) ≠ readAddr
  lo : 0x1950 ≤ o
  hi : o + 0x24 < 0x3000
  al : o % 4 = 0
  c31 : (rC == 31#5) = false
  r31 : (rR == 31#5) = false
  cr : rC ≠ rR
  c0 : rC ≠ 0#5 ∧ rC ≠ 1#5 ∧ rC ≠ 2#5 ∧ rC ≠ 30#5
  r0 : rR ≠ 0#5 ∧ rR ≠ 1#5 ∧ rR ≠ 2#5 ∧ rR ≠ 30#5
  cb : 19 ≤ rC.toNat ∧ rC.toNat ≤ 29
  rb : 19 ≤ rR.toNat ∧ rR.toNat ≤ 29

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS6
/-!
# q850 Task B (vr_sec): step lemmas under `VAt` with any secrets, abstract continuations; credits

* `vR`: a register-only instruction.
* `vL`: a load of a value common to both runs (any register but `x29`).
* `vSf`: a 64-bit store into `do_vec`'s frame (`cc + 8 ≤ 0x90`, off the kind's local), any value,
  secrets containing the scratch stack.
* `vSh`: a 64-bit store of a common value into the body's blocks.
* `CR p A R`: the credits left for the requests `R` once the body's blocks are `A` (with the queue's
  first use); `cr_pop`: one `OPENSSL_malloc`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The credits left for the requests `R` once the body's blocks are `A`. -/
noncomputable def CR (p : DrvArgs) (A : Live) (R : List Req) : Prop :=
  errIfFirst p errFirstPhys + Q850.Seal.costP A + reqsPhys R ≤ p.b ∧
  errIfFirst p errFirstCount + Q850.Seal.costC A + reqsCount R ≤ p.n ∧
  errIfFirst p errFirstBytes + Q850.Seal.costB A + reqsBytes R ≤ p.t ∧
  ∀ r ∈ R, r.size ≤ p.R

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS7
/-!
# q850 Task B (vr_sec): the credits of the body (`vcr0`), helpers

* `vtagR kind vs ios`: the requests after the iovec buffers (the tag, or `openv`'s array copy).
* `vcr0`: at the in-place test, `CR` for all the body's requests after the lists.
* `VK p L0 a`: the bytes the secrets phase keeps: the lists' blocks and the frame cells
  `[0x18, 0x20)`, `[0x28, 0x30)`, `[0x54, 0x58)`, `[0x60, 0x80)`.
* `vspal`, `vspea`, `vfpea`: addressing off `sp` and `x29` in `do_vec`'s frame.
* `vat_smono`: `VAt` with more secrets.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The requests after the iovec buffers. -/
noncomputable def vtagR (kind : Nat) (vs ios : List Nat) : List Req :=
  if kind = 1 then (if 16 < ios.length then [oReq (24 * ios.length)] else []) else [oReq (vs.getD 2 0)]

/-- The bytes the secrets phase keeps. -/
noncomputable def VK (p : DrvArgs) (L0 : Live) (a : BitVec 64) : Prop :=
  InLive L0 a ∨ ∃ c, ((0x18 ≤ c ∧ c < 0x20) ∨ (0x28 ≤ c ∧ c < 0x30) ∨ (0x54 ≤ c ∧ c < 0x58) ∨
    (0x60 ≤ c ∧ c < 0x80)) ∧ a = vq p + BitVec.ofNat 64 c

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS9
/-!
# q850 Task B (vr_sec): the nonce, `0x1003150` to `0x1003194` (`vs_nonce`)

```
2150 cmp   x21, #1
2154 csinc x0, x21, xzr, hi        ; max(nl, 1)
2158 bl    OPENSSL_malloc
215c cbz   x0, 22e4                ; exit(3): excluded
2160 mov   x20, x0
2164 str   x0, [sp, #56]           ; nb
2168 str   x21, [sp, #32]          ; nl
216c … read loop (x20 cursor, x21 left, done -> 2194), short read -> 2190 b 221c (exit(2))
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The requests after the nonce. -/
noncomputable def vRA (kind : Nat) (vs ads ios : List Nat) (ip : Bool) : List Req :=
  oReq (16 * ads.length) :: (ads.map oReq ++ (oReq (24 * ios.length) ::
    (ios.flatMap (fun l => oReq l :: (if ip then [] else [oReq l])) ++ vtagR kind vs ios)))

/-- The bytes of the frame cell `[vq + cc, vq + cc + 8)`. -/
noncomputable def FC (p : DrvArgs) (cc : Nat) (a : BitVec 64) : Prop :=
  ∃ i, i < 8 ∧ a = vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 i

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS10
/-!
# q850 Task B (vr_sec): memory glue for the array loops

* `KX p Lx D m' m`: `m'` agrees with `m` on the body's blocks `Lx` and the frame (`VFr`), off `D`.
* `ir_off`: `InRange (u + k) l` in `toNat` terms (no wrap).
* `off_nir`, `kw64`: a 64-bit store keeps the bytes off its 8-byte range.
* `kx_rd`: a change confined to new blocks `L2` and the stack below `vq` keeps `Lx` and the frame.
* `bf_congr`: a block's size prefix and bytes from agreement on `blk u n`.
* `ldisj`: two halves of the body's blocks are disjoint.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- `m'` agrees with `m` on the blocks `Lx` and the frame, off `D`. -/
noncomputable def KX (p : DrvArgs) (Lx : Live) (D : BitVec 64 → Prop) (m' m : Memory) : Prop :=
  ∀ a, (InLive Lx a ∨ VFr p a) → ¬ D a → m'.read8 a = m.read8 a

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS11
/-!
# q850 Task B (vr_sec): the ad loop's state (`AH`) and its glue

* `uA nl nb aa ads abs`: the user ranges after `abs.length` ad entries: the nonce, the ad iovec array
  `aa` (`16 * |ads|` bytes), and the entry blocks `abs.zip ads`.
* `vRB`: the requests after the ad entries.
* `AH … abs pc W0 V`: the pair with `abs.length` ad entries read, at `pc`; `W0` is the pair right after
  `aa`'s allocation (the bytes the loop keeps are compared with it).
* `zip_snoc`, `uA_snoc`, `ah_keep` (an iteration's memory change confined to `aa`'s cell `i` keeps the
  facts about entries `< i`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The user ranges after `abs.length` ad entries. -/
noncomputable def uA (nl : Nat) (nb aa : BitVec 64) (ads : List Nat) (abs : List (BitVec 64)) : List (BitVec 64 × Nat) :=
  [(nb, nl), (aa, 16 * ads.length)] ++ abs.zip ads

/-- The requests after the ad entries. -/
noncomputable def vRB (kind : Nat) (vs ios : List Nat) (ip : Bool) : List Req :=
  oReq (24 * ios.length) :: (ios.flatMap (fun l => oReq l :: (if ip then [] else [oReq l])) ++ vtagR kind vs ios)

/-- The pair in the ad loop with `abs.length` entries read. -/
structure AH (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s Y : Bool → State)
    (kind : Nat) (vs : List Nat) (ads ios : List Nat) (adl iol : BitVec 64) (ip : Bool)
    (nb aa : BitVec 64) (abs : List (BitVec 64)) (pc : BitVec 64) (W0 V : Bool → State) : Prop where
  li : abs.length ≤ ads.length
  va : VAt H E C env p (vs.getD 0 0) kind s Y (secU p (uA (vs.getD 1 0) nb aa ads abs)) pc
    (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) p.O p.Q
    (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)))
    (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)))
    (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)))
    (vs.getD 1 0 + (ads.take abs.length).sum) V
  cr : CR p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs))
    ((ads.drop abs.length).map oReq ++ vRB kind vs ios ip)
  x19 : ∀ b, (V b).regs.read 19#5 = (W0 b).regs.read 19#5
  x24 : ∀ b, (V b).regs.read 24#5 = (W0 b).regs.read 24#5
  x20 : ∀ b, (V b).regs.read 20#5 = BitVec.ofNat 64 ads.length
  x27 : ∀ b, (V b).regs.read 27#5 = aa
  kx : ∀ b, KX p (lsts adl iol ads ios ++ oBlks [(nb, vs.getD 1 0), (aa, 16 * ads.length)])
    (InRange aa (16 * ads.length)) (V b).mem (W0 b).mem
  ub : ∀ e ∈ uA (vs.getD 1 0) nb aa ads abs,
    8 ≤ e.1.toNat ∧ e.1.toNat + e.2 ≤ 2 ^ 48 ∧ (e.1 - 8#64).toNat = e.1.toNat - 8
  pa : ∀ b e (h : e < abs.length) (h' : e < ads.length),
    readLe (V b).mem (abs[e] - 8#64) 8 = max ads[e] 1 ∧
    readBytes (V b).mem abs[e] ads[e] = Q850.Seal.seg p (s b) (vs.getD 1 0 + (ads.take e).sum) ads[e]
  ae : ∀ b e (h : e < abs.length) (h' : e < ads.length),
    (V b).mem.read64 (aa + BitVec.ofNat 64 (16 * e)) = abs[e] ∧
    (V b).mem.read64 (aa + BitVec.ofNat 64 (16 * e + 8)) = BitVec.ofNat 64 ads[e]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS17
/-!
# q850 Task B (vr_sec): the ad phase's setup (`va_setup`)

From the nonce's end `0x1003194`: `ldur x20, [x29, #-32]` (`|ads|`), `lsl x8, x20, #4`, `max (16 |ads|) 1`,
`OPENSSL_malloc` (`aa`), `cbz x0` (not taken), `mov x27, x0`, `cbz x20` → `AH … []` at `0x1003224`
(no ads); otherwise `ldur x21, [x29, #-24]` (`adl`), `mov x26, xzr`, `b` → `AH … []` at the loop head.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- What the ad loop needs to know of the pair right after `aa`'s allocation. -/
noncomputable def UF (p : DrvArgs) (s : Bool → State) (kind : Nat) (vs : List Nat) (ads : List Nat) (L0 : Live)
    (nb aa : BitVec 64) (W U : Bool → State) : Prop :=
  ∀ b, (U b).regs.read 19#5 = 0x1011000#64 ∧
    (U b).regs.read 24#5 = (if kind = 2 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64) ∧
    (U b).mem.read64 (vq p + BitVec.ofNat 64 0x38) = nb ∧
    (U b).mem.read64 (vq p + BitVec.ofNat 64 0x20) = BitVec.ofNat 64 (vs.getD 1 0) ∧
    readLe (U b).mem (nb - 8#64) 8 = max (vs.getD 1 0) 1 ∧
    readBytes (U b).mem nb (vs.getD 1 0) = Q850.Seal.seg p (s b) 0 (vs.getD 1 0) ∧
    readLe (U b).mem (aa - 8#64) 8 = max (16 * ads.length) 1 ∧
    (∀ a, VK p L0 a → (U b).mem.read8 a = (W b).mem.read8 a)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS19
/-!
# q850 Task B (vr_sec): the io loop's state (`IH`) and what an iteration keeps (`ih_keep`)

* `uIO ip ibs obs ios`: the io entries' user ranges (in-block, then out-block unless in place).
* `IH … abs ia ibs obs pc W0 V`: the pair in the io loop with `|ibs| = |obs|` entries done; `W0` is the pair
  right after `ia`'s allocation and `str x0, [sp, #72]`. The user ranges are `uSec …` (the final ones once
  `|ibs| = |ios|`). Cells: `[ia + 24e] = obs[e]` (out), `[ia + 24e + 8] = ibs[e]` (in), `[+16] = ios[e]`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The io entries' user ranges. -/
noncomputable def uIO (ip : Bool) (ibs obs : List (BitVec 64)) (ios : List Nat) : List (BitVec 64 × Nat) :=
  ((ibs.zip obs).zip ios).flatMap fun e => (e.1.1, e.2) :: (if ip then [] else [(e.1.2, e.2)])

/-- The requests of the io entries after the first `i`. -/
noncomputable def vRI (kind : Nat) (vs ios : List Nat) (ip : Bool) (i : Nat) : List Req :=
  (ios.drop i).flatMap (fun l => oReq l :: (if ip then [] else [oReq l])) ++ vtagR kind vs ios

/-- The pair in the io loop with `|ibs|` entries done. -/
structure IH (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s Y : Bool → State)
    (kind : Nat) (vs : List Nat) (ads ios : List Nat) (adl iol : BitVec 64) (ip : Bool)
    (nb aa ia : BitVec 64) (abs ibs obs : List (BitVec 64)) (pc : BitVec 64) (W0 V : Bool → State) : Prop where
  li : ibs.length ≤ ios.length
  lo : obs.length = ibs.length
  oi : ip = true → obs = ibs
  va : VAt H E C env p (vs.getD 0 0) kind s Y (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) pc
    (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) p.O p.Q
    (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)))
    (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)))
    (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)))
    (vs.getD 1 0 + ads.sum + (ios.take ibs.length).sum) V
  cr : CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
    (vRI kind vs ios ip ibs.length)
  x19 : ∀ b, (V b).regs.read 19#5 = (W0 b).regs.read 19#5
  x20 : ∀ b, (V b).regs.read 20#5 = (W0 b).regs.read 20#5
  x24 : ∀ b, (V b).regs.read 24#5 = (W0 b).regs.read 24#5
  x23 : ∀ b, (V b).regs.read 23#5 = BitVec.ofNat 64 ios.length
  kx : ∀ b, KX p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs ++ [(ia, 24 * ios.length)]))
    (InRange ia (24 * ios.length)) (V b).mem (W0 b).mem
  ub : ∀ e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs,
    8 ≤ e.1.toNat ∧ e.1.toNat + e.2 ≤ 2 ^ 48 ∧ (e.1 - 8#64).toNat = e.1.toNat - 8
  pi : ∀ b e (h : e < ibs.length) (h' : e < ios.length),
    readLe (V b).mem (ibs[e] - 8#64) 8 = max ios[e] 1 ∧
    readBytes (V b).mem ibs[e] ios[e] =
      Q850.Seal.seg p (s b) (vs.getD 1 0 + ads.sum + (ios.take e).sum) ios[e]
  po : ip = false → ∀ b e (h : e < obs.length) (h' : e < ios.length),
    readLe (V b).mem (obs[e] - 8#64) 8 = max ios[e] 1
  ie : ∀ b e (h : e < ibs.length) (h' : e < obs.length) (h'' : e < ios.length),
    (V b).mem.read64 (ia + BitVec.ofNat 64 (24 * e)) = obs[e] ∧
    (V b).mem.read64 (ia + BitVec.ofNat 64 (24 * e + 8)) = ibs[e] ∧
    (V b).mem.read64 (ia + BitVec.ofNat 64 (24 * e + 16)) = BitVec.ofNat 64 ios[e]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS26
/-!
# q850 Task B (vr_sec): the io phase's setup (`vi_setup`)

From `AH … abs` at `0x1003224` (`|abs| = |ads|`) to `IH … [] []` at `0x10032ec` (no ios) or at the loop
head `0x1003274`; the continuation also learns the pair `W0` after `ia`'s allocation and frame store.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- What the io loop's end needs to know of the pair `W0` after `ia`'s allocation, relative to `VA`. -/
noncomputable def WF (p : DrvArgs) (L : Live) (aa ia : BitVec 64) (m : Nat) (VA W0 : Bool → State) : Prop :=
  ∀ b, (∀ a, (InLive L a ∨ VFr p a) → ¬ FC p 0x30 a → ¬ FC p 0x48 a → (W0 b).mem.read8 a = (VA b).mem.read8 a) ∧
    (W0 b).mem.read64 (vq p + BitVec.ofNat 64 0x30) = aa ∧ (W0 b).mem.read64 (vq p + BitVec.ofNat 64 0x48) = ia ∧
    readLe (W0 b).mem (ia - 8#64) 8 = max (24 * m) 1 ∧
    (W0 b).regs.read 19#5 = (VA b).regs.read 19#5 ∧ (W0 b).regs.read 20#5 = (VA b).regs.read 20#5 ∧
    (W0 b).regs.read 24#5 = (VA b).regs.read 24#5

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS28
/-!
# q850 Task B (vr_sec): the keep facts at the secret phase's end

Byte keeps from the pair `V` at `0x10032ec` (`IH` with every entry) back to the earlier pairs `W0` (after
`ia`'s allocation), `VA` (after the ads), `U` (after `aa`'s allocation) and `W` (`VT`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The frame cells the body reads back (`VK`'s frame part). -/
noncomputable def VKc (c : Nat) : Prop := (0x18 ≤ c ∧ c < 0x20) ∨ (0x28 ≤ c ∧ c < 0x30) ∨ (0x54 ≤ c ∧ c < 0x58) ∨
  (0x60 ≤ c ∧ c < 0x80)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecG2
/-!
# q850 Task B (vr_tag): the refined tag state `VG`, `vr_sec_pf2` (with the remaining requests), the kind dispatch

```
22ec ldr  w8, [sp, #68]        ; kind
22f0 cbz  w8, 0x2340           ; sealv
22f4 cmp  w8, #2
22f8 b.ne 0x2394               ; openv
22fc ...                       ; openvd
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The pair before the AEAD call's arguments (refines `VTg`): `0x1003358` for `sealv` (the tag buffer in `x0`),
`0x1003398` otherwise (in `x25`; `0` for `openv`); the remaining requests; `x24 = mt` (`sealv`), `tl`
(`openvd`), `0` (`openv`). -/
structure VG (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s Y : Bool → State)
    (kind : Nat) (vs : List Nat) (ads ios : List Nat) (adl iol : BitVec 64) (ip : Bool)
    (nb aa ia tb : BitVec 64) (abs ibs obs : List (BitVec 64)) (W : Bool → State) : Prop where
  va : VAt H E C env p (vs.getD 0 0) kind s Y
    (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ if kind = 2 then uTag kind vs tb else []))
    (if kind = 0 then 0x1003358#64 else 0x1003398#64)
    (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ uTag kind vs tb)) p.O p.Q
    (p.b - Q850.Seal.costP (lsts adl iol ads ios ++
      oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ uTag kind vs tb)))
    (p.n - Q850.Seal.costC (lsts adl iol ads ios ++
      oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ uTag kind vs tb)))
    (p.t - Q850.Seal.costB (lsts adl iol ads ios ++
      oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ uTag kind vs tb)))
    (vs.getD 1 0 + ads.sum + ios.sum + (if kind = 2 then vs.getD 2 0 else 0)) W
  cr : CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ uTag kind vs tb))
    (if kind = 1 then vtagR kind vs ios else [])
  loc : ∀ b, VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs (W b).mem
  inb : ∀ b, VIn p (vs.getD 1 0) ads ios nb abs ibs (s b) (W b)
  x19 : ∀ b, (W b).regs.read 19#5 = 0x1011000#64
  x20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 ads.length
  x23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 ios.length
  x24 : ∀ b, (W b).regs.read 24#5 = if kind = 1 then 0#64 else BitVec.ofNat 64 (vs.getD 2 0)
  xt : ∀ b, (W b).regs.read (if kind = 0 then 0#5 else 25#5) = tb
  kt : kind ≠ 1 → ∀ b, readLe (W b).mem (tb - 8#64) 8 = max (vs.getD 2 0) 1
  kt2 : kind = 2 → ∀ b, Q850.Seal.BlkOk (W b) tb (vs.getD 2 0)
    (Q850.Seal.seg p (s b) (vs.getD 1 0 + ads.sum + ios.sum) (vs.getD 2 0))
  t0 : kind = 1 → tb = 0#64
  tub : kind ≠ 1 → 8 ≤ tb.toNat ∧ tb.toNat + vs.getD 2 0 ≤ 2 ^ 48 ∧ (tb - 8#64).toNat = tb.toNat - 8

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA2
/-!
# q850 Task B (vr_aead): `ldp`/`stp` in `do_vec`'s frame under `VAt`; the call's entry data

* `vLdp`: `ldp xd1, xd2, [sp, #cc]` of two values common to both runs.
* `vStp`: `stp xa, xc, [sp, #cc]` of two values common to both runs into the frame's cells.
* `vEntry kind`, `vRet kind`: the API function and the return address; `vArgs`: the argument
  list (as the shapes list them); `vMem`: the frame stores before the call (the result cell
  `[x29-56] := 0`, the stack arguments).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The API function of each kind. -/
noncomputable def vEntry (kind : Nat) : BitVec 64 :=
  if kind = 0 then ctxSealvAddr else if kind = 1 then ctxOpenvAddr else ctxOpenvDetachedAddr

/-- The return address of each kind's call. -/
noncomputable def vRet (kind : Nat) : BitVec 64 :=
  if kind = 0 then 0x1003390#64 else if kind = 1 then 0x10033d4#64 else 0x10033f8#64

/-- The call's arguments, as the shapes list them (`q`: the context, `ia`/`aa`: the iovec arrays,
`tb`: the tag, `nb`: the nonce, `cl`: the result cell). -/
noncomputable def vArgs (kind : Nat) (q ia tb cl nb aa : BitVec 64) (nio tg nl nad : Nat) : List (BitVec 64) :=
  if kind = 0 then [q, ia, len64 nio, tb, cl, len64 tg, nb, len64 nl, aa, len64 nad]
  else if kind = 1 then [q, ia, len64 nio, cl, nb, len64 nl, aa, len64 nad]
  else [q, ia, len64 nio, nb, len64 nl, tb, len64 tg, aa, len64 nad]

/-- The frame stores before the call: the result cell `[x29-56] := 0`, the stack arguments. -/
noncomputable def vMem (p : DrvArgs) (kind : Nat) (aa : BitVec 64) (nad : Nat) (m : Memory) : Memory :=
  if kind = 0 then
    ((m.write64 (vq p + BitVec.ofNat 64 0x58) 0#64).write64 (vq p + BitVec.ofNat 64 0) aa).write64
      (vq p + BitVec.ofNat 64 (0 + 8)) (len64 nad)
  else if kind = 1 then m.write64 (vq p + BitVec.ofNat 64 0x58) 0#64
  else (m.write64 (vq p + BitVec.ofNat 64 0x58) 0#64).write64 (vq p + BitVec.ofNat 64 0) (len64 nad)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA3
/-!
# q850 Task B (vr_aead): the call's entry `VCall`, and `sealv`'s arguments (`va_k0`)

```
2358 ldp  x7, x8, [sp, #32]     ; nl, slot
235c mov  x25, x0               ; tag
2360 ldr  x9, [x19, #8]         ; the slot table
2364 stur xzr, [x29, #-56]      ; out_tag_len = 0
2368 sub  x4, x29, #56
236c ldr  x1, [sp, #72]         ; ia
2370 mov  x2, x23               ; nio
2374 mov  x3, x25               ; tag
2378 lsl  x8, x8, #4
237c mov  x5, x24               ; mt
2380 ldr  x0, [x9, x8]          ; ctx
2384 ldp  x8, x6, [sp, #48]     ; aa, nonce
2388 stp  x8, x20, [sp]         ; stack arguments aa, nad
238c bl   EVP_AEAD_CTX_sealv
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The body's user ranges at the call. -/
noncomputable def vU (kind : Nat) (vs ads ios : List Nat) (ip : Bool) (nb aa ia tb : BitVec 64)
    (abs ibs obs : List (BitVec 64)) : List (BitVec 64 × Nat) :=
  uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ uTag kind vs tb

/-- The body's blocks at the call. -/
noncomputable def vLG (kind : Nat) (vs ads ios : List Nat) (adl iol : BitVec 64) (ip : Bool) (nb aa ia tb : BitVec 64)
    (abs ibs obs : List (BitVec 64)) : Live :=
  lsts adl iol ads ios ++ oBlks (vU kind vs ads ios ip nb aa ia tb abs ibs obs)

/-- The secrets at the call. -/
noncomputable def vSG (p : DrvArgs) (kind : Nat) (vs ads ios : List Nat) (ip : Bool) (nb aa ia tb : BitVec 64)
    (abs ibs obs : List (BitVec 64)) : Secrets :=
  secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ if kind = 2 then uTag kind vs tb else [])

/-- Standard input consumed at the call. -/
noncomputable def vcG (kind : Nat) (vs ads ios : List Nat) : Nat :=
  vs.getD 1 0 + ads.sum + ios.sum + (if kind = 2 then vs.getD 2 0 else 0)

/-- The callee's entry `T0` from `VG`'s pair `W`. -/
structure VCall (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s Y : Bool → State)
    (kind : Nat) (vs : List Nat) (ads ios : List Nat) (adl iol : BitVec 64) (ip : Bool)
    (nb aa ia tb : BitVec 64) (abs ibs obs : List (BitVec 64)) (W T0 : Bool → State) : Prop where
  va : VAt H E C env p (vs.getD 0 0) kind s Y (vSG p kind vs ads ios ip nb aa ia tb abs ibs obs) (vEntry kind)
    (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs) p.O p.Q
    (p.b - Q850.Seal.costP (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs))
    (p.n - Q850.Seal.costC (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs))
    (p.t - Q850.Seal.costB (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs)) (vcG kind vs ads ios) T0
  r30 : ∀ b, (T0 b).regs.read 30#5 = vRet kind
  args : ∀ b (i : Nat) (h : i < (vArgs kind (Q850.Seal.sq p (vs.getD 0 0)) ia tb (vq p + BitVec.ofNat 64 0x58) nb aa
      ios.length (vs.getD 2 0) (vs.getD 1 0) ads.length).length), i < 8 →
    (T0 b).regs.read (BitVec.ofNat 5 i) = (vArgs kind (Q850.Seal.sq p (vs.getD 0 0)) ia tb
      (vq p + BitVec.ofNat 64 0x58) nb aa ios.length (vs.getD 2 0) (vs.getD 1 0) ads.length)[i]
  cs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 25#5 → (T0 b).regs.read i = (W b).regs.read i
  x25 : ∀ b, (T0 b).regs.read 25#5 = tb
  mem : ∀ b, (T0 b).mem = vMem p kind aa ads.length (W b).mem

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA6
/-!
# q850 Task B (vr_aead): the body's user ranges are pairwise disjoint (`vU_pw`), in a canonical order

* `UD x y`: the user ranges `x`, `y` share no byte (symmetric).
* `vU_pw`: `vU …` is `UD`-pairwise (from the allocator's live blocks).
* `vLc …`: the canonical order (nonce, ad chunks, in-blocks, out-blocks unless in place, tag, then the two
  iovec arrays); `vU_perm`: `vU … ~ vLc …`; `vLc_pw`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- Two user ranges share no byte. -/
noncomputable def UD (x y : BitVec 64 × Nat) : Prop := ∀ a, InRange x.1 x.2 a → ¬ InRange y.1 y.2 a

/-- The out-blocks of the body (none in place). -/
noncomputable def vOB (ip : Bool) (obs : List (BitVec 64)) (ios : List Nat) : List (BitVec 64 × Nat) :=
  if ip then [] else obs.zip ios

/-- The body's user ranges in a canonical order. -/
noncomputable def vLc (kind : Nat) (vs ads ios : List Nat) (ip : Bool) (nb aa ia tb : BitVec 64)
    (abs ibs obs : List (BitVec 64)) : List (BitVec 64 × Nat) :=
  [(nb, vs.getD 1 0)] ++ (abs.zip ads ++ (ibs.zip ios ++ (vOB ip obs ios ++
    (uTag kind vs tb ++ [(aa, 16 * ads.length), (ia, 24 * ios.length)]))))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA7
/-!
# q850 Task B (vr_aead): aliasing of the vectored calls' buffers (list lemmas)

`ins = X ++ B ++ Z1`, `outs = O ++ Z2`:
* `alias_np` (not in place): `UD` across all of `ins ++ outs` gives every pair disjoint.
* `alias_ip` (in place, `O = B`): every pair disjoint except output `j` and input `|X| + j`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

noncomputable abbrev UB := BitVec 64 × Nat

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA8
/-!
# q850 Task B (vr_aead): the vectored call's parameter `vPP`, its secrets `vSecC`, and the body's buffers (`vbuf`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The stack-argument slots of each call. -/
noncomputable def vNst (kind : Nat) : Nat := if kind = 0 then 2 else if kind = 1 then 0 else 1

/-- The call's input secrets: `S` minus `x0`-`x7`, `x30`, the stack arguments, the cell and the two
argument arrays. -/
noncomputable def vSecC (S : Secrets) (q : BitVec 64) (nst : Nat) (aa ia : BitVec 64) (na ni : Nat) : Secrets :=
  { S with
    regs := fun i => S.regs i ∧ ¬ (i.toNat < 8 ∨ i = 30#5)
    mem := fun a => S.mem a ∧ ¬ InRange q (8 * nst) a ∧ ¬ InRange (q + BitVec.ofNat 64 0x58) 8 a ∧
      ¬ InRange aa (16 * na) a ∧ ¬ InRange ia (24 * ni) a }

/-- The vectored call's parameter. -/
noncomputable def vPP (p : DrvArgs) (kind : Nat) (vs ads ios : List Nat) (adl iol : BitVec 64) (ip : Bool)
    (nb aa ia tb : BitVec 64) (abs ibs obs : List (BitVec 64)) (y : SlotPub) : ApiArgs :=
  { sec := vSecC (vSG p kind vs ads ios ip nb aa ia tb abs ibs obs) (vq p) (vNst kind) aa ia
      ads.length ios.length,
    L := p.L ++ vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs, R := p.R,
    b := p.b - Q850.Seal.costP (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs),
    n := p.n - Q850.Seal.costC (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs),
    t := p.t - Q850.Seal.costB (vLG kind vs ads ios adl iol ip nb aa ia tb abs ibs obs),
    O := p.O, Q := p.Q, q := y.q, ae := y.aead, tagLen := y.tagLen, zeroed := y.zeroed,
    key := (0#64, 0), nonce := (nb, vs.getD 1 0), ad := (0#64, 0), inp := (0#64, 0), out := (0#64, 0),
    tag := (tb, vs.getD 2 0), extra := (0#64, 0), cell := vq p + BitVec.ofNat 64 0x58, cell2 := 0#64,
    iov := obs.zip (ibs.zip ios), adv := abs.zip ads, iovAt := ia, advAt := aa, k1 := 0, k2 := 0,
    ok := p.v.getD false, idx := 0, stackLo := p.stackLo }

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA9
/-!
# q850 Task B (vr_aead): the vectored call's buffers, membership and aliasing (`vpre_mem`, `vpre_alias`)

`vPre … = [nonce] ++ ads ++ ins ++ outs (unless in place) ++ tag`: `vLc = vPre ++ [ad array, iovec array]`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The body's buffers but the arrays. -/
noncomputable def vPre (kind : Nat) (vs ads ios : List Nat) (ip : Bool) (nb tb : BitVec 64)
    (abs ibs obs : List (BitVec 64)) : List (BitVec 64 × Nat) :=
  [(nb, vs.getD 1 0)] ++ abs.zip ads ++ ibs.zip ios ++ vOB ip obs ios ++ uTag kind vs tb

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA12
/-!
# q850 Task B (vr_aead): `ApiPre` and `ObjOk` of each kind's call at the callee's entry (`v_api`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The shape of each kind's call. -/
noncomputable def vShape (kind : Nat) (P : ApiArgs) : Shape :=
  if kind = 0 then sealvShape P else if kind = 1 then openvShape P else openvdShape P

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA15
/-!
# q850 Task B (vr_aead): the verdict of `openv`/`openvd` on the bytes read (`segs`, `openv_verdict`, `openvd_verdict`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New
namespace Q850.Vec

/-- Successive chunks of `sd` of sizes `ns` from `o`. -/
noncomputable def segs (sd : Bytes) : Nat → List Nat → List Bytes
  | _, [] => []
  | o, n :: ns => (sd.drop o).take n :: segs sd (o + n) ns

theorem segs_len (sd : Bytes) : ∀ (o : Nat) (ns : List Nat), (segs sd o ns).length = ns.length
  | _, [] => rfl
  | o, n :: ns => by simp [segs, segs_len sd (o + n) ns]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA18
/-!
# q850 Task B (vr_aead): `VLoc` and `VAt` across the call, which changes the result cell and (before it) the
stack arguments (`vloc_congr2`, `vat_of2`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The frame bytes but the stack arguments and the result cell. -/
noncomputable def VK2 (p : DrvArgs) (a : BitVec 64) : Prop :=
  VFr p a ∧ ¬ InRange (vq p) 0x10 a ∧ ¬ InRange (vq p + BitVec.ofNat 64 0x58) 8 a

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecA19
/-!
# q850 Task B (vr_aead): the bytes `VLoc` reads are off the call's outputs (`vout_off`), off the stores before it
(`vMem_k2`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The bytes `VLoc` reads. -/
noncomputable def VLB (kind : Nat) (vs ads ios : List Nat) (adl iol : BitVec 64) (ip : Bool) (nb aa ia tb : BitVec 64)
    (abs ibs obs : List (BitVec 64)) (a : BitVec 64) : Prop :=
  InLive (lsts adl iol ads ios) a ∨ InRange aa (16 * ads.length) a ∨ InRange ia (24 * ios.length) a ∨
    (∃ e ∈ vU kind vs ads ios ip nb aa ia tb abs ibs obs, InRange (e.1 - 8#64) 8 a)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX4
/-!
# q850 Task B (VecX4): the frees' state `VFS`, `vfs_of_vc`, **`vfs_free`** (one `OPENSSL_free`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The frees' state: the user ranges `U'` left; memory agrees with `W0` on the frame and the blocks left. -/
structure VFS (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s Y : Bool → State)
    (kind : Nat) (vs : List Nat) (ads ios : List Nat) (adl iol : BitVec 64) (N : Live) (Q2 : List (BitVec 32))
    (U' : List (BitVec 64 × Nat)) (pc : BitVec 64) (W0 W : Bool → State) : Prop where
  va : VAt H E C env p (vs.getD 0 0) kind s Y (secU p U') pc
    (lsts adl iol ads ios ++ oBlks U' ++ N) (p.O ++ N) Q2
    (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks U') - firstOf N * errFirstPhys)
    (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks U') - firstOf N * errFirstCount)
    (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks U') - firstOf N * errFirstBytes)
    (vs.getD 1 0 + ads.sum + ios.sum + (if kind = 2 then vs.getD 2 0 else 0)) W
  cp : Q850.Seal.costP (lsts adl iol ads ios ++ oBlks U') + firstOf N * errFirstPhys ≤ p.b
  cn : Q850.Seal.costC (lsts adl iol ads ios ++ oBlks U') + firstOf N * errFirstCount ≤ p.n
  ct : Q850.Seal.costB (lsts adl iol ads ios ++ oBlks U') + firstOf N * errFirstBytes ≤ p.t
  nO : p.O ≠ [] → N = []
  nne : ∀ e ∈ N, 0 < e.2
  km : ∀ b a, VFr p a ∨ InLive (lsts adl iol ads ios ++ oBlks U') a → (W b).mem.read8 a = (W0 b).mem.read8 a

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX6
/-!
# q850 Task B (VecX6): steps for the frees and the writes

* `fsub1`, `exec_subs1`, `fsub1_z`: `subs xd, xd, #1`.
* `exec_ldrPost`, **`vLp`**: `ldr xd, [xn], #off` under `VAt` (any secrets/queue), common address and value.
* `vfs_mem`: `VFS` at a new pc from `VAt` with memory unchanged.
* `vfs_fr64`, `vfs_u64`: reads of the frame and of a block left agree with `W0`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

noncomputable def fsub1 (x : BitVec 64) : PState := (AddWithCarry64 x (~~~1#64) true).2

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX7
/-!
# q850 Task B (VecX7): the io frees' loop (`0x1003538`-`0x1003558`), one iteration

* `uPre`, `ioF i` (the io blocks from entry `i`), `uSec_pre`, `ioF_succ`, `ioF_len`.
* `vio_mid` (`0x1003538`: `ldr x0, [x19], #24`, free the input block, `subs x23`, `b.eq`).
* `vio_head` (`0x1003548`: `ldur w8, [x29, #-0x3c]` (`!ip`), `cbz`, free the output block, `b`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

noncomputable def uPre (nl : Nat) (ads ios : List Nat) (nb aa ia : BitVec 64) (abs : List (BitVec 64)) :
    List (BitVec 64 × Nat) :=
  [(nb, nl), (aa, 16 * ads.length)] ++ abs.zip ads ++ [(ia, 24 * ios.length)]

noncomputable def ioF (ip : Bool) (ibs obs : List (BitVec 64)) (ios : List Nat) (i : Nat) : List (BitVec 64 × Nat) :=
  (((ibs.zip obs).zip ios).drop i).flatMap fun e => (e.1.1, e.2) :: (if ip then [] else [(e.1.2, e.2)])

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX9
/-!
# q850 Task B (VecX9): the ad frees' loop (`0x1003568`-`0x1003574`)

* `adF i`: nonce, ad array, ad chunks from `i`, io array; `adF_succ`, `adF_len`.
* `vad_loop`: from `0x1003568` with `i < |ads|` entries left (`ldr x0, [x19], #16`, free, `subs x20`, `b.ne`)
  to `0x1003578` with `adF |ads|`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

noncomputable def adF (nl : Nat) (ads ios : List Nat) (nb aa ia : BitVec 64) (abs : List (BitVec 64)) (i : Nat) :
    List (BitVec 64 × Nat) :=
  [(nb, nl), (aa, 16 * ads.length)] ++ (abs.zip ads).drop i ++ [(ia, 24 * ios.length)]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecO3
/-!
# q850 Task B (VecO3): `VLoc` across the outputs, which change only the stack below `vq` and the output
scratch `[vq + 0x88, vq + 0x90)` (`VK3`, `vloc_congr3`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The frame bytes but the output scratch `[vq + 0x88, vq + 0x90)` (the status byte / `write_u64` cell). -/
noncomputable def VK3 (p : DrvArgs) (a : BitVec 64) : Prop :=
  VFr p a ∧ ¬ InRange (vq p + BitVec.ofNat 64 0x88) 8 a

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecO4
/-!
# q850 Task B (VecO4): the outputs' pair state `VOS` (relative to the call's return `W0`) and `VC` back
at `0x100351c` (`vos_of_vc`, `vos_next`, `vc_of_vos`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The outputs' pair at `pc`: `VC`'s `VAt`, memory as at `W0` off the stack below `vq` and the output
scratch `[vq + 0x88, vq + 0x90)`, `x20`, `x23`, `x25` kept. -/
structure VOS (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s Y : Bool → State)
    (kind : Nat) (vs : List Nat) (ads ios : List Nat) (adl iol : BitVec 64) (N : Live) (Q2 : List (BitVec 32))
    (U : List (BitVec 64 × Nat)) (pc : BitVec 64) (W0 W : Bool → State) : Prop where
  va : VAt H E C env p (vs.getD 0 0) kind s Y (secU p U) pc
    (lsts adl iol ads ios ++ oBlks U ++ N) (p.O ++ N) Q2
    (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks U) - firstOf N * errFirstPhys)
    (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks U) - firstOf N * errFirstCount)
    (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks U) - firstOf N * errFirstBytes)
    (vs.getD 1 0 + ads.sum + ios.sum + (if kind = 2 then vs.getD 2 0 else 0)) W
  km : ∀ b a, ¬ stackBelow p.stackLo (vq p) a → ¬ InRange (vq p + BitVec.ofNat 64 0x88) 8 a →
    (W b).mem.read8 a = (W0 b).mem.read8 a
  x20 : ∀ b, (W b).regs.read 20#5 = (W0 b).regs.read 20#5
  x23 : ∀ b, (W b).regs.read 23#5 = (W0 b).regs.read 23#5
  x25 : ∀ b, (W b).regs.read 25#5 = (W0 b).regs.read 25#5

end Q850.Vec
end


