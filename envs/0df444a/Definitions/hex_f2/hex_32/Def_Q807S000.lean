-- Prove2me | Definitions.hex_f2.hex_32.Def_Q807S000
-- name    : Q807S000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T18:41:25.755062+00:00
-- url     : https://prove2.me/theorems/f232be94-0460-5552-95c7-87c0208bd506
-- title:
--   Definitions bundle Q807S000
-- statement:
--   A definitions bundle of the split of the formal proof of `ChachaPolyCt.startOk_and_exitOk`, carved for this platform from the Lean development *Machine-code proof of startup and exit (M5, startOk_and_exitOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model). The declarations and their proofs are that development's. It formalizes the milestone ChachaPolyCt.startOk_and_exitOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 80 declarations of that development: 63 definitions, 16 inductive types or structures and 1 theorem. The definitions and types are `Q770.A`, `Q770.AfterAux`, `Q770.Base`, `Q770.Bnds`, `Q770.Code`, `Q770.Dat`, `Q770.Entry`, `Q770.Env`, `Q770.F`, `Q770.Final`, `Q770.FinalState`, `Q770.Foot`, `Q770.Got`, `Q770.Hdr`, `Q770.Inv`, `Q770.J`, `Q770.Keep`, `Q770.Loaded`, `Q770.Low`, `Q770.Mz`, `Q770.NStop`, `Q770.NoVar`, `Q770.OK`, `Q770.Others`, `Q770.Others20`, `Q770.Out`, `Q770.P`, `Q770.Reach`, `Q770.Run`, `Q770.Runs`, `Q770.Saved`, `Q770.SingleStart`, `Q770.SpLe`, `Q770.St`, `Q770.Stk`, `Q770.Stop`, `Q770.Unt`, `Q770.Unt2`, `Q770.Wr`, `Q770.argP` and 39 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Q770.Common`, `Q770.ExitOk`, `Q770.Start1`, `Q770.Start10`, `Q770.Start11`, `Q770.Start12`, `Q770.Start14`, `Q770.Start15`, `Q770.Start16`, `Q770.Start2`, `Q770.Start3`, `Q770.Start4`, `Q770.Start5`, `Q770.Start6`, `Q770.Start7`, `Q770.Start8`, `Q770.Start9`, `Q770.StartBase`, `Q770.StartRel`, `Q770.SysStep`.
--
--   **Imports.** It imports the published bundle `Def_ChachaPolyCt_Sys`.
--
--   **Imported by** (directly, in this split): the statements `Q770.Inv.write64_q807s`, `Q770.exit_run_q807s`, `Q770.i_addi_q807s`, `Q770.i_adr_q807s`, `Q770.i_b_q807s`, `Q770.i_bcond_q807s`, `Q770.i_bl_q807s`, `Q770.i_cbz_f_q807s`, `Q770.i_cbz_q807s`, `Q770.i_cmp_q807s`, `Q770.i_ldp_post_q807s`, `Q770.i_ldp_q807s`, `Q770.i_ldr32_q807s`, `Q770.i_ldr_q807s`, `Q770.i_ldrb_q807s`, `Q770.i_logimm_q807s`, `Q770.i_mov32_q807s`, `Q770.i_mov_q807s`, `Q770.i_movsp_q807s`, `Q770.i_movz_q807s`, `Q770.i_nop_q807s`, `Q770.i_ret_q807s`, `Q770.i_sbfm_q807s`, `Q770.i_stp_pre_q807s`, `Q770.i_stp_q807s`, `Q770.i_str_q807s`, `Q770.i_tbz_f_q807s` and `Q770.startup_q807s`; the proofs of `ChachaPolyCt.startOk_and_exitOk`, `Q770.Inv.write64_q807s`, `Q770.exit_run_q807s`, `Q770.i_addi_q807s`, `Q770.i_adr_q807s`, `Q770.i_b_q807s`, `Q770.i_bcond_q807s`, `Q770.i_bl_q807s`, `Q770.i_cbz_f_q807s`, `Q770.i_cbz_q807s`, `Q770.i_cmp_q807s`, `Q770.i_ldp_post_q807s`, `Q770.i_ldp_q807s`, `Q770.i_ldr32_q807s`, `Q770.i_ldr_q807s`, `Q770.i_ldrb_q807s`, `Q770.i_logimm_q807s`, `Q770.i_mov32_q807s`, `Q770.i_mov_q807s`, `Q770.i_movsp_q807s`, `Q770.i_movz_q807s`, `Q770.i_nop_q807s`, `Q770.i_ret_q807s`, `Q770.i_sbfm_q807s`, `Q770.i_stp_pre_q807s`, `Q770.i_stp_q807s`, `Q770.i_str_q807s`, `Q770.i_tbz_f_q807s` and `Q770.startup_q807s`.
-- source:
--   the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proof of startup and exit (M5, startOk_and_exitOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.startOk_and_exitOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64; definitions carved from that development

import Std.Tactic.BVDecide
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys

section
-- module Solutions.Q807S.Q770.Common
/-!
# Shared lemmas for M3 and M5 (q770): determinism, runs, instruction fetch
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Instruction fetch from `ImageLoaded` -/

/-- The code segment as `m` holds it. Preserved by every write outside `[0x1001000, 0x100f000)`. -/
noncomputable def Code (m : Memory) : Prop :=
  ∀ i, i < 0xe000 → m.perm (0x1001000#64 + BitVec.ofNat 64 i) = some ⟨true, false, true⟩ ∧
    m.read8 (0x1001000#64 + BitVec.ofNat 64 i) = scriptElfAt i

/-- The instruction word at file offset `o` of the code segment. -/
noncomputable def word (o : Nat) : BitVec 32 :=
  scriptElfAt (o + 3) ++ scriptElfAt (o + 2) ++ scriptElfAt (o + 1) ++ scriptElfAt o

end Q770
end

section
-- module Solutions.Q807S.Q770.SysStep
/-!
# Symbolic execution lemmas for the system-call and exit paths (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory -/

/-- `m` differs from `m₀` only in bytes of `F`; permissions and metadata are those of `m₀`. -/
noncomputable def Inv (F : BitVec 64 → Prop) (m₀ m : Memory) : Prop :=
  (∀ a, m.perm a = m₀.perm a) ∧ (∀ a, m.vmMeta a = m₀.vmMeta a) ∧
  (∀ a, ¬ F a → m.read8 a = m₀.read8 a)

/-! ## 64-bit loads after stores -/

/-! ## States -/

noncomputable def mk (e : State) (r : BitVec 5 → BitVec 64) (sp pc : BitVec 64) (ps : PState) (m : Memory) :
    State :=
  { e with regs := ⟨r⟩, sp := sp, pc := pc, pstate := ps, mem := m }

noncomputable def upd (r : BitVec 5 → BitVec 64) (i : BitVec 5) (v : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun j => if j = i then v else r j

variable (k : State → State) (e : State)

/-- The stop of a nested run: the call's return, or a state above the entry stack pointer or in
`main` (`StaysNested`); the runs built here never meet the last two. -/
noncomputable def NStop (e u : State) : Prop := CallStop e u ∨ e.sp.toNat < u.sp.toNat ∨ InMain u.pc

/-- The run from `s`, stopping at the call's return (or at a non-nested state). -/
noncomputable abbrev Run (s s' : State) (tr : List Effect) : Prop :=
  RunTo (kernelProgram k) (NStop e) s s' tr

/-- The stack pointer `sp` is at or below the entry one (a structure, so that `assumption` finds it
without unfolding). -/
structure SpLe (e : State) (sp : BitVec 64) : Prop where
  le : sp.toNat ≤ e.sp.toNat

/-- The facts about the entry state every path uses. -/
structure Entry : Prop where
  run : e.status = .Running
  dit : e.dit = true
  ret : (e.regs.read 30).toNat < 0x100b000

/-! ## Instruction forms -/

end Q770
end

section
-- module Solutions.Q807S.Q770.ExitOk
/-!
# M5: `exit` on the driver binary (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Q770

/-! ## More instruction forms -/

/-! ## Flags, extensions and little-endian reads -/

/-! ## The path -/

noncomputable def exitTrace (sp0 code : BitVec 64) : List Effect :=
    .pc 0x100b1b8#64 :: [.memWrite (sp0 + 0xffffffffffffffe0#64) 8, .memWrite (sp0 + 0xffffffffffffffe8#64) 8] ++
    (.pc 0x100b1bc#64 :: [] ++
    (.pc 0x100b1c0#64 :: [.memWrite (sp0 + 0xfffffffffffffff0#64) 8] ++
    (.pc 0x100b1c4#64 :: [] ++
    (.pc 0x100b1c8#64 :: [] ++
    (.pc 0x100b178#64 :: [] ++
    (.pc 0x100b1cc#64 :: [] ++
    (.pc 0x100b17c#64 :: [.memWrite (sp0 + 0xffffffffffffffc0#64) 8, .memWrite (sp0 + 0xffffffffffffffc8#64) 8] ++
    (.pc 0x100b180#64 :: [] ++
    (.pc 0x100b184#64 :: [.memWrite (sp0 + 0xffffffffffffffd0#64) 8, .memWrite (sp0 + 0xffffffffffffffd8#64) 8] ++
    (.pc 0x100b188#64 :: [] ++
    (.pc 0x100b18c#64 :: [] ++
    (.pc 0x100b190#64 :: [.memRead 0x100fe68#64 8] ++
    (.pc 0x100b194#64 :: [.memRead 0x100fe70#64 8] ++
    (.pc 0x100b198#64 :: [] ++
    (.pc 0x100b19c#64 :: [] ++
    (.pc 0x100b1ac#64 :: [.memRead (sp0 + 0xffffffffffffffd0#64) 8, .memRead (sp0 + 0xffffffffffffffd8#64) 8] ++
    (.pc 0x100b1b0#64 :: [.memRead (sp0 + 0xffffffffffffffc0#64) 8, .memRead (sp0 + 0xffffffffffffffc8#64) 8] ++
    (.pc 0x100b1b4#64 :: [] ++
    (.pc 0x100ee00#64 :: [.memWrite (sp0 + 0xffffffffffffffd0#64) 8, .memWrite (sp0 + 0xffffffffffffffd8#64) 8] ++
    (.pc 0x100ee04#64 :: [] ++
    (.pc 0x100ee08#64 :: [.memRead (sp0 + 0xffffffffffffffd0#64) 8, .memRead (sp0 + 0xffffffffffffffd8#64) 8] ++
    (.pc 0x100ee0c#64 :: [] ++
    (.pc 0x100b1d0#64 :: [] ++
    (.pc 0x100d4c4#64 :: [.memWrite (sp0 + 0xffffffffffffffc0#64) 8, .memWrite (sp0 + 0xffffffffffffffc8#64) 8] ++
    (.pc 0x100d4c8#64 :: [] ++
    (.pc 0x100d4cc#64 :: [.memWrite (sp0 + 0xffffffffffffffd0#64) 8] ++
    (.pc 0x100d4d0#64 :: [] ++
    (.pc 0x100d648#64 :: [.memWrite (sp0 + 0xffffffffffffffb0#64) 8, .memWrite (sp0 + 0xffffffffffffffb8#64) 8] ++
    (.pc 0x100d64c#64 :: [] ++
    (.pc 0x100d650#64 :: [] ++
    (.pc 0x100d654#64 :: [] ++
    (.pc 0x100d658#64 :: [] ++
    (.pc 0x100daa0#64 :: [] ++
    (.pc 0x100daa4#64 :: [] ++
    (.pc 0x100daa8#64 :: [] ++
    (.pc 0x100daac#64 :: [] ++
    (.pc 0x100dab0#64 :: [.memRead 0x1010f7b#64 1] ++
    (.pc 0x100dab4#64 :: [] ++
    (.pc 0x100dab8#64 :: [] ++
    (.pc 0x100db38#64 :: [] ++
    (.pc 0x100d65c#64 :: [.memRead (sp0 + 0xffffffffffffffb0#64) 8, .memRead (sp0 + 0xffffffffffffffb8#64) 8] ++
    (.pc 0x100d660#64 :: [] ++
    (.pc 0x100d664#64 :: [] ++
    (.pc 0x100d668#64 :: [] ++
    (.pc 0x100d4d4#64 :: [.memRead 0x10115c8#64 8] ++
    (.pc 0x100d4d8#64 :: [] ++
    (.pc 0x100d4dc#64 :: [] ++
    (.pc 0x100d4ec#64 :: [] ++
    (.pc 0x100d4f0#64 :: [.memRead 0x10115c0#64 8] ++
    (.pc 0x100d4f4#64 :: [] ++
    (.pc 0x100d440#64 :: [] ++
    (.pc 0x100d4c0#64 :: [] ++
    (.pc 0x100d4f8#64 :: [] ++
    (.pc 0x100d4fc#64 :: [.memRead 0x10115b8#64 8] ++
    (.pc 0x100d500#64 :: [] ++
    (.pc 0x100d440#64 :: [] ++
    (.pc 0x100d4c0#64 :: [] ++
    (.pc 0x100d504#64 :: [] ++
    (.pc 0x100d508#64 :: [.memRead (sp0 + 0xffffffffffffffd0#64) 8] ++
    (.pc 0x100d50c#64 :: [.memRead (sp0 + 0xffffffffffffffc0#64) 8, .memRead (sp0 + 0xffffffffffffffc8#64) 8] ++
    (.pc 0x100d510#64 :: [.memRead 0x1010f60#64 8] ++
    (.pc 0x100d514#64 :: [] ++
    (.pc 0x100d440#64 :: [] ++
    (.pc 0x100d444#64 :: [.memWrite (sp0 + 0xffffffffffffffc0#64) 8, .memWrite (sp0 + 0xffffffffffffffc8#64) 8] ++
    (.pc 0x100d448#64 :: [] ++
    (.pc 0x100d44c#64 :: [.memWrite (sp0 + 0xffffffffffffffd0#64) 8] ++
    (.pc 0x100d450#64 :: [] ++
    (.pc 0x100d454#64 :: [.memRead 0x1010f04#64 4] ++
    (.pc 0x100d458#64 :: [] ++
    (.pc 0x100d45c#64 :: [.memRead 0x1010ea0#64 8] ++
    (.pc 0x100d460#64 :: [.memRead 0x1010eb0#64 8] ++
    (.pc 0x100d464#64 :: [] ++
    (.pc 0x100d468#64 :: [] ++
    (.pc 0x100d480#64 :: [.memRead 0x1010e80#64 8, .memRead 0x1010e88#64 8] ++
    (.pc 0x100d484#64 :: [] ++
    (.pc 0x100d488#64 :: [] ++
    (.pc 0x100d4b4#64 :: [.memRead (sp0 + 0xffffffffffffffd0#64) 8] ++
    (.pc 0x100d4b8#64 :: [.memRead (sp0 + 0xffffffffffffffc0#64) 8, .memRead (sp0 + 0xffffffffffffffc8#64) 8] ++
    (.pc 0x100d4bc#64 :: [] ++
    (.pc 0x100b1d4#64 :: [] ++
    (.pc 0x100b1d8#64 :: [] ++
    (.pc 0x100b1dc#64 :: [] ++
    (.pc 0x100b1e0#64 :: [] ++
    (.pc 0x100b1e4#64 :: [] ++
    ([.pc 0x100b1e8#64, .svcObs 94#64 [code], .syscall (.exit code)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- `rf` agrees with `r0` on the callee-saved registers other than `x19`, `x20`, `x29`, `x30`. -/
noncomputable def Others20 (rf r0 : BitVec 5 → BitVec 64) : Prop :=
  ∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 19 → i ≠ 29 → i ≠ 30 → i ≠ 20 → rf i = r0 i

/-! ## The contract -/

end Q770
end

section
-- module Solutions.Q807S.Q770.StartBase
/-!
# Framework for `StartOk` (q770)

`StartOk` is relational, but the two start states differ only in the contents of standard input,
which startup never touches. Here:

* `Runs k s t`: a run from `s` to `t` that is the same for every operating-system state
  `o` (so for every standard input), with a fixed trace free of `.varTime`;
* `Runs.step`, `Runs.setTid`: single instruction steps (the latter the only system call of startup);
* `startOk_of_single`: `StartOk` follows from `SingleStart`, a statement about ONE run.
-/

open Arm64 Arm64.Process ChachaPolyCt

namespace Q770

noncomputable abbrev St := Arm64.State

/-- Replace the operating-system state. -/
noncomputable def setOs (o : LinuxOsState) (s : St) : St := { s with os := o }

/-- The stop predicate of startup. -/
noncomputable def Stop (s : St) : Prop := (s.status = .Running ∧ s.pc = mainAddr) ∨ Terminated s

noncomputable def NoVar (tr : List Effect) : Prop := ∀ e ∈ tr, e ≠ .varTime

/-- A run from `s` to `t` for every operating-system state: it prefixes any run of `t`. -/
noncomputable def Runs (k : St → St) (s t : St) : Prop :=
  ∃ tr, NoVar tr ∧ ∀ (o : LinuxOsState) (u : St) (tr' : List Effect),
    RunTo (kernelProgram k) Stop (setOs o t) u tr' →
    RunTo (kernelProgram k) Stop (setOs o s) u (tr ++ tr')

end Q770
end

section
-- module Solutions.Q807S.Q770.StartRel
/-!
# `StartOk` reduces to a statement about one run (q770)
-/

open Arm64 Arm64.Process ChachaPolyCt

namespace Q770

noncomputable def setStdin (x : Bytes) (o : LinuxOsState) : LinuxOsState := { o with fs := { o.fs with stdin := x } }

/-- The statement about one run of startup that remains after the relational part. -/
noncomputable def SingleStart (k : St → St) : Prop :=
  ∀ (i : ProcessInputs) (s : St), ctPre i → scriptImg.loadState i = .ok s →
    ∃ t, Runs k s t ∧ t.os = s.os ∧ Stop t ∧ ImageLoaded t ∧ MainEntry (ctPub i) s t

end Q770
end

section
-- module Solutions.Q807S.Q770.Start1
/-!
# Startup (q770): symbolic-execution framework

`sx`: one instruction of a `Runs`; `ex_*`: the effect of each instruction form on `mk`.
`A n` is the address `n`.
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Instructions that commute with the operating-system state and are not variable-time -/

noncomputable def okI : Instr → Bool
  | .moveWide .. | .addSubImm .. | .adr .. | .logicalImm .. | .b .. | .bl .. | .bCond ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .condCompareImm .. | .condSelect ..
  | .ldr .. | .str .. | .ldp .. | .stp .. | .strSimd .. | .stpSimd .. | .simdInsDup ..
  | .dcZva .. | .ret .. | .cbz .. | .tbz .. | .blr .. | .br .. | .nop | .sysReg .. => true
  | _ => false

/-! ## Addresses -/

noncomputable def A (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

/-! ## The program counter -/

noncomputable def P (o : Nat) : BitVec 64 := BitVec.ofNat 64 (0x1001000 + o)

/-! ## One step -/

/-! ## Instruction forms -/

section Forms

variable {e : St} {r : BitVec 5 → BitVec 64} {sp pc npc : BitVec 64} {ps : PState} {m : Memory}

/-- The 32-bit view of a value. -/
noncomputable def w32 (x : BitVec 64) : BitVec 64 := (x.setWidth 32).setWidth 64

/-- The flags of `cmp x, y`. -/
noncomputable def cmpF (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

noncomputable def cmpF32 (x y : BitVec 64) : PState := ((evalAddSub .W32 .SUBS x y none).2).getD PState.zero

/-! Logical and arithmetic, register -/

/-! System registers -/

/-! Loads and stores -/

end Forms

/-! ## Flags of a comparison -/

end Q770
end

section
-- module Solutions.Q807S.Q770.Start2
/-!
# Startup (q770): memory

`Base B T m0`: what startup needs of the loaded memory `m0` (stack `[B, T)`, startup frames in
`[B, B+4096)`). `OK B m0 m`: `m` differs from `m0` only in the startup footprint.
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-- The bytes startup writes. -/
noncomputable def Foot (B a : Nat) : Prop :=
  (B ≤ a ∧ a < B + 4096) ∨ (0x1010f68 ≤ a ∧ a < 0x1010f6c) ∨ (0x1010f78 ≤ a ∧ a < 0x1011000) ∨
  (0x1011080 ≤ a ∧ a < 0x1011218)

noncomputable def F (B : Nat) : BitVec 64 → Prop := fun a => Foot B a.toNat

noncomputable def OK (B : Nat) (m0 m : Memory) : Prop := Inv (F B) m0 m

structure Base (B T : Nat) (m0 : Memory) : Prop where
  lo : 2 ^ 38 ≤ B
  fr : B + 4096 ≤ T
  hi : T ≤ 2 ^ 48
  rw : ∀ a, (0x100f000 ≤ a ∧ a < 0x1012000) ∨ (B ≤ a ∧ a < T) → IsRw m0 (A a)
  ro : ∀ a, 0x1000000 ≤ a → a < 0x1001000 →
    IsReadable m0 (A a) ∧ m0.read8 (A a) = scriptElfAt (a - 0x1000000)
  code : Code m0

variable {B T : Nat} {m0 m : Memory}

/-- The side condition of a write. -/
noncomputable def Wr (B a n : Nat) : Prop :=
  (B ≤ a ∧ a + n ≤ B + 4096) ∨ (0x1010f68 ≤ a ∧ a + n ≤ 0x1010f6c) ∨
  (0x1010f78 ≤ a ∧ a + n ≤ 0x1011000) ∨ (0x1011080 ≤ a ∧ a + n ≤ 0x1011218)

/-! ## Reads after writes -/

/-- `m'` agrees with `m` outside `[lo, lo + n)`. -/
noncomputable def Out (lo n : Nat) (m m' : Memory) : Prop :=
  ∀ a, a < 2 ^ 64 → a < lo ∨ lo + n ≤ a → m'.read8 (A a) = m.read8 (A a)

/-! The forms the simplifier uses. -/

/-! ## Reads of the loaded memory preserved by `OK` -/

end Q770
end

section
-- module Solutions.Q807S.Q770.Start3
/-!
# Startup (q770): the loaded state
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Strings on the initial stack -/

noncomputable def strBytes (l : List (List (BitVec 8))) : List (BitVec 8) := l.flatMap fun s => s ++ [0#8]

noncomputable def strLen (l : List (List (BitVec 8))) : Nat := (l.map fun s => s.length + 1).sum

/-- Address of the `j`-th string of a block starting at `b`. -/
noncomputable def strAddr (b : Nat) (l : List (List (BitVec 8))) (j : Nat) : Nat := b + strLen (l.take j)

noncomputable def strAddrs : Nat → List (List (BitVec 8)) → List Nat
  | _, [] => []
  | b, s :: l => b :: strAddrs (b + (s.length + 1)) l

theorem length_strAddrs (b : Nat) (l : List (List (BitVec 8))) :
    (strAddrs b l).length = l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons s l ih => simp [strAddrs, ih]

/-! ## The layout -/

variable (i : ProcessInputs)

noncomputable def top : Nat := i.init.stackTop.toNat

noncomputable def upperRaw : Nat := 8 + strLen i.argv + strLen i.envp + (i.execfn.length + 1) + 8

/-- The base of the strings area (the `AT_RANDOM` bytes). -/
noncomputable def infoB : Nat := top i - (16 + alignUp16 (upperRaw i))

noncomputable def platA : Nat := infoB i + 16 + (alignUp16 (upperRaw i) - upperRaw i)

noncomputable def argvB : Nat := platA i + 8

noncomputable def envpB : Nat := argvB i + strLen i.argv

noncomputable def execA : Nat := envpB i + strLen i.envp

noncomputable def auxPairs : List (Nat × Nat) :=
  [(3, 0x1000040), (4, 56), (5, 8), (6, 4096), (7, 0), (8, 0), (9, 0x10016c0),
   (11, i.init.auxv.uid.toNat), (12, i.init.auxv.euid.toNat), (13, i.init.auxv.gid.toNat),
   (14, i.init.auxv.egid.toNat), (15, platA i), (16, i.init.auxv.hwcap.toNat), (17, 100),
   (23, i.init.auxv.secure.toNat), (25, infoB i), (26, i.init.auxv.hwcap2.toNat), (31, execA i)] ++
  i.init.auxv.extra.map (fun p => (p.1.toNat, p.2.toNat))

noncomputable def headW : List Nat :=
  [i.argv.length] ++ strAddrs (argvB i) i.argv ++ [0] ++ strAddrs (envpB i) i.envp ++ [0]

noncomputable def auxW : List Nat := (auxPairs i ++ [(0, 0)]).flatMap fun (p : Nat × Nat) => [p.1, p.2]

noncomputable def rawW : List Nat := headW i ++ auxW i

noncomputable def words : List Nat := if (rawW i).length % 2 == 0 then rawW i else rawW i ++ [0]

noncomputable def sp0 : Nat := infoB i - 8 * (words i).length

noncomputable def tableB : List (BitVec 8) := (words i).flatMap fun w => Obj.bytesLE 8 (A w)

noncomputable def infoBytesL : List (BitVec 8) :=
  i.init.auxv.randomBytes ++ List.replicate (alignUp16 (upperRaw i) - upperRaw i) 0#8 ++
  [0x61#8, 0x61#8, 0x72#8, 0x63#8, 0x68#8, 0x36#8, 0x34#8, 0x00#8] ++ strBytes i.argv ++
  strBytes i.envp ++ (i.execfn ++ [0#8]) ++ List.replicate 8 0#8

noncomputable def stackBytes : List (BitVec 8) := tableB i ++ infoBytesL i

noncomputable def stackReg : Snapshot.Region := { start := A (sp0 i), perm := Perm.rw, bytes := stackBytes i }

noncomputable def botS : Nat := top i - i.init.stackSize

noncomputable def loadMem : Memory :=
  (⟨Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i])⟩ : Memory).mapZero (A (botS i))
    i.init.stackSize

noncomputable def loaded : St :=
  { regs := RegFile.empty, vregs := VRegFile.empty, sp := A (sp0 i), pc := scriptImg.entry,
    pstate := PState.zero, mem := loadMem i, tpidrEl0 := 0#64, exclFails := i.init.exclFails,
    status := .Running,
    os := { brkStart := scriptImg.brkStart, brk := scriptImg.brkStart,
            physMemAvail := i.init.physMemAvail, fs := initFsState i, trace := [],
            sigMask := 0#64, sigPending := 0#64 } }

/-! ## What `ctPre` gives -/

structure Bnds (i : ProcessInputs) : Prop where
  topLe : top i ≤ 2 ^ 48
  botGe : 2 ^ 38 ≤ botS i
  size : i.init.stackSize ≤ 2 ^ 27
  sizeLe : i.init.stackSize ≤ top i
  low : botS i + 2 ^ 20 + 2 ^ 15 ≤ sp0 i
  le : sp0 i + 64 ≤ infoB i
  info : infoB i + 16 + alignUp16 (upperRaw i) = top i
  al : sp0 i % 16 = 0
  rnd : i.init.auxv.randomBytes.length = 16

/-! ## `loadState` -/


end Q770
end

section
-- module Solutions.Q807S.Q770.Start4
/-!
# Startup (q770): the loaded memory
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

variable (i : ProcessInputs)

noncomputable def sg (st : Nat) (perm : Perm) (bytes : List (BitVec 8)) (na : Nat) : Snapshot.Region :=
  { start := A st, perm := perm, bytes := bytes, nonAnonLen := na }

/-! ## The loaded memory, region by region -/

variable {i}

/-- The initial byte of the data segments. -/
noncomputable def dataB (a : Nat) : BitVec 8 :=
  if a < 0x1010000 then
    (if a - 0x100f000 < 0xe78 then scriptElfAt (0xd000 + (a - 0x100f000)) else 0#8)
  else (if a - 0x1010000 < 0xf78 then scriptElfAt (0xd000 + (a - 0x1010000)) else 0#8)

/-- The base of the startup frames. -/
noncomputable def bs (i : ProcessInputs) : Nat := sp0 i - 4096

end Q770
end

section
-- module Solutions.Q807S.Q770.Start5
/-!
# Startup (q770): reachability, the system call, the initial stack and data
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-- Some state satisfying `Q` is reached. -/
noncomputable def Reach (k : St → St) (s : St) (Q : St → Prop) : Prop := ∃ t, Runs k s t ∧ Q t

/-! ## Reading words from bytes -/

/-! ## The initial stack -/

/-! ## The initial data -/

end Q770
end

section
-- module Solutions.Q807S.Q770.Start6
/-!
# Startup (q770), stage 1: `_start`, `__libc_start_main` up to `bl __init_libc`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory that differs from the loaded one only in the startup frames -/

structure Stk (B : Nat) (m0 m : Memory) : Prop where
  ok : OK B m0 m
  out : Out B 4096 m0 m

/-! ## Stage 1 -/

end Q770
end

section
-- module Solutions.Q807S.Q770.Start7
/-!
# Startup (q770): `memset(aux, 0, 304)`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Address arithmetic -/

/-! ## SIMD stores of zero -/

/-! ## Zeroed intervals -/

/-- `m` is `m1` with `[X, hi)` zeroed, nothing else outside `[X, X + 304)` changed. -/
structure Mz (B : Nat) (m0 m1 : Memory) (X hi : Nat) (m : Memory) : Prop where
  le : hi ≤ X + 304
  stk : Stk B m0 m
  out : Out X 304 m1 m
  zero : ∀ c, X ≤ c → c < hi → m.read8 (A c) = 0#8

/-! ## The `dc zva` loop -/

/-! ## `memset` -/

end Q770
end

section
-- module Solutions.Q807S.Q770.Start8
/-!
# Startup (q770): `__init_libc` up to the end of the `auxv` scan
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Bytes startup leaves as loaded -/

/-- The addresses `__init_libc` does not write. -/
noncomputable def Unt (B a : Nat) : Prop :=
  ¬ (B ≤ a ∧ a < B + 4096) ∧ ¬ (0x1010f80 ≤ a ∧ a < 0x1010f88) ∧
  ¬ (0x1010fa8 ≤ a ∧ a < 0x1010fb0) ∧ ¬ (0x1010fe8 ≤ a ∧ a < 0x1011000) ∧
  ¬ (0x1011080 ≤ a ∧ a < 0x1011088) ∧ ¬ (0x1011208 ≤ a ∧ a < 0x1011218)

noncomputable def Keep (P : Nat → Prop) (m0 m : Memory) : Prop :=
  ∀ a, a < 2 ^ 64 → P a → m.read8 (A a) = m0.read8 (A a)

/-! ## The `envp` scan -/

/-! ## The `auxv` scan -/

/-- `aux[]` after scanning `l`, starting from `f`. -/
noncomputable def auxF (f : Nat → Nat) : List (Nat × Nat) → Nat → Nat
  | [] => f
  | (t, v) :: l => auxF (fun j => if j = t then v else f j) l

/-! ## From `__init_libc`'s entry to the end of the `auxv` scan -/

/-- The frame of `__init_libc` that its epilogue restores from. -/
structure Saved (C S n : Nat) (m : Memory) : Prop where
  lr : m.read64 (A (C + 8)) = P 0x9ddc
  x19 : m.read64 (A (C + 16)) = A (S + 8)
  x20 : m.read64 (A (C + 24)) = A n
  x21 : m.read64 (A (C + 32)) = P 0x704

structure AfterAux (B C S n a0 : Nat) (m0 : Memory) (AV : Nat) (F : Nat → Nat) (m : Memory) :
    Prop where
  ok : OK B m0 m
  keep : Keep (Unt B) m0 m
  saved : Saved C S n m
  auxv : m.read64 (A 0x1010f80) = A AV
  aux : ∀ j, j < 38 → m.read64 (A (C + 96 + 8 * j)) = A (F j)

end Q770
end

section
-- module Solutions.Q807S.Q770.Start9
/-!
# Startup (q770): `libc` fields and `__progname`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-- The words `__init_libc`'s `libc` part reads from the loaded GOT. -/
structure Got (m0 : Memory) : Prop where
  environ : m0.read64 (A 0x100fe40) = A 0x1011080
  progFull : m0.read64 (A 0x100fe48) = A 0x1011210
  prog : m0.read64 (A 0x100fe50) = A 0x1011208

end Q770
end

section
-- module Solutions.Q807S.Q770.Start10
/-!
# Startup (q770): `static_init_tls`, `__copy_tls`, `__init_tp`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## The invariant during TLS set-up -/

/-- The addresses startup does not write. -/
noncomputable def Unt2 (B a : Nat) : Prop :=
  Unt B a ∧ ¬ (0x1010f68 ≤ a ∧ a < 0x1010f6c) ∧ ¬ (0x1010f78 ≤ a ∧ a < 0x1010f79) ∧
  ¬ (0x1010f90 ≤ a ∧ a < 0x1010fa8) ∧ ¬ (0x1011088 ≤ a ∧ a < 0x10110b8) ∧
  ¬ (0x1011100 ≤ a ∧ a < 0x1011108) ∧ ¬ (0x1011120 ≤ a ∧ a < 0x1011128) ∧
  ¬ (0x1011148 ≤ a ∧ a < 0x1011150) ∧ ¬ (0x1011160 ≤ a ∧ a < 0x1011168) ∧
  ¬ (0x10111f0 ≤ a ∧ a < 0x1011208)

structure J (B C : Nat) (m0 m1 m : Memory) : Prop where
  ok : OK B m0 m
  keep : Keep (Unt2 B) m0 m
  up : ∀ a, (C ≤ a ∨ a = 0x1010f80 ∨ a = 0x1010fa8) → a + 8 ≤ 2 ^ 64 →
    m.read64 (A a) = m1.read64 (A a)

/-- A write range that leaves the preserved words alone. -/
noncomputable def Low (C lo n : Nat) : Prop :=
  lo + n ≤ C ∧ (lo + n ≤ 0x1010f80 ∨ 0x1010f88 ≤ lo) ∧ (lo + n ≤ 0x1010fa8 ∨ 0x1010fb0 ≤ lo)

/-! ## The program-header loop -/

/-- What `static_init_tls` reads from the image. -/
structure Hdr (m0 : Memory) : Prop where
  t0 : m0.read32 (A 0x1000040) = 6#32
  t1 : m0.read32 (A 0x1000078) = 1#32
  t2 : m0.read32 (A 0x10000b0) = 1#32
  t3 : m0.read32 (A 0x10000e8) = 1#32
  t4 : m0.read32 (A 0x1000120) = 1#32
  t5 : m0.read32 (A 0x1000158) = 0x6474e552#32
  t6 : m0.read32 (A 0x1000190) = 0x6474e550#32
  t7 : m0.read32 (A 0x10001c8) = 0x6474e551#32
  v0 : m0.read64 (A 0x1000050) = A 0x1000040
  s7 : m0.read64 (A 0x10001f0) = A 0x1000000

/-! ## `__init_tp` -/

end Q770
end

section
-- module Solutions.Q807S.Q770.Start11
/-!
# Startup (q770): `static_init_tls`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-- What `static_init_tls` reads from the loaded data. -/
structure Dat (m0 : Memory) : Prop where
  dyn : m0.read64 (A 0x100fe10) = A 0
  stk : m0.read32 (A 0x1010f68) = 0x20000#32
  head : m0.read64 (A 0x1010f88) = A 0
  cnt : m0.read64 (A 0x1010fa0) = A 0
  tls1 : m0.read64 (A 0x10111e0) = A 0
  tls3 : m0.read64 (A 0x10111f0) = A 0
  tls4 : m0.read64 (A 0x10111f8) = A 0

end Q770
end

section
-- module Solutions.Q807S.Q770.Start12
/-!
# Startup (q770): from `_start` to `main`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-- Everything startup reads from the loaded memory outside the stack. -/
structure Loaded (m0 : Memory) : Prop where
  g18 : m0.canRead (A 0x100fe18) 8 = true
  g20 : m0.canRead (A 0x100fe20) 8 = true
  g28 : m0.read64 (A 0x100fe28) = P 0x704
  g58 : m0.read64 (A 0x100fe58) = A 0x1000000
  g60 : m0.read64 (A 0x100fe60) = A 0x1000000
  got : Got m0
  dat : Dat m0
  hdr : Hdr m0

/-- The memory at `main`'s entry. -/
structure Final (B S AV : Nat) (m0 m : Memory) : Prop where
  ok : OK B m0 m
  keep : Keep (Unt2 B) m0 m
  stack : ∀ a, S ≤ a → a + 8 ≤ 2 ^ 64 → m.read64 (A a) = m0.read64 (A a)
  auxv : m.read64 (A 0x1010f80) = A AV
  page : m.read64 (A 0x1010fa8) = A 4096

end Q770
end

section
-- module Solutions.Q807S.Q770.Start14
/-!
# Startup (q770): `MainEntry` at the end of the run
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-- Little-endian value of initialized data. -/
noncomputable def datV : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => (dataB a).toNat + 256 * datV n (a + 1)

/-- What is known about the final memory. -/
structure Env (i : ProcessInputs) (m : Memory) : Prop where
  hb : Bnds i
  final : Final (bs i) (sp0 i) (sp0 i + 8 * (headW i).length) (loadMem i) m

/-! ## `argv` -/

section

variable {i : ProcessInputs} {m : Memory}

/-- The pointer `argv[j]`. -/
noncomputable def argP (i : ProcessInputs) (j : Nat) : Nat := strAddr (argvB i) i.argv j

end

/-! ## The `auxv` pairs -/

end Q770
end

section
-- module Solutions.Q807S.Q770.Start15
/-!
# Startup (q770): assembly of `SingleStart`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## The loaded state satisfies `ImageLoaded` -/

/-! ## The `auxv` values -/

/-! ## `MainEntry` -/

section

variable {i : ProcessInputs} {m : Memory}

/-- The final state. -/
structure FinalState (i : ProcessInputs) (t : St) : Prop where
  running : t.status = .Running
  pc : t.pc = P 0x704
  sp : t.sp = A (sp0 i - 48)
  tp : t.tpidrEl0 = A 0x1011150
  x0 : t.regs.read 0 = A i.argv.length
  x1 : t.regs.read 1 = A (sp0 i + 8)
  x30 : t.regs.read 30 = P 0x9dac
  os : t.os = (loaded i).os
  excl : t.exclFails = (loaded i).exclFails
  env : Env i t.mem

end

end Q770
end

section
-- module Solutions.Q807S.Q770.Start16
/-!
# Startup (q770): the layout and `singleStart`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

section

variable {i : ProcessInputs} {t : St}

/-! ## Each region as an interval of addresses -/

/-! ## Layout -/

/-- The memory other code owns at `main`. -/
noncomputable def Others (i : ProcessInputs) (t : St) (a : BitVec 64) : Prop :=
  MainStack t a ∨ MainArgvMem t i.argv a

/-! ## `MainEntry` -/

end

/-! ## `singleStart` -/

end Q770
end


