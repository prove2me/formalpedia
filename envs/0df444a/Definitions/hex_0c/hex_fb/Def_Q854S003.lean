-- Prove2me | Definitions.hex_0c.hex_fb.Def_Q854S003
-- name    : Q854S003
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T18:45:11.901873+00:00
-- url     : https://prove2.me/theorems/0cfb9453-40f3-5444-b25c-6e60c9732b5d
-- title:
--   Definitions bundle Q854S003
-- statement:
--   A definitions bundle of the split of the formal proof of `ChachaPolyCt.startOk_and_exitOk_v2`, carved for this platform from the Lean development *Machine-code proof of startup and exit (startOk_and_exitOk_v2) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model). The declarations and their proofs are that development's. It formalizes the milestone ChachaPolyCt.startOk_and_exitOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 8 declarations of that development: 7 definitions and 1 theorem. The definitions and types are `Q770.mk`, `Q770.okI`, `Q770.setStdin`, `Q770.sg`, `Q770.upd`, `Q770.w32`, `Q770.word`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Q770.Common`, `Q770.Start1`, `Q770.Start3`, `Q770.Start4`, `Q770.StartRel`, `Q770.SysStep`.
--
--   **Imports.** It imports the published bundles `Def_Arm64v080Ct_Lib`, `Def_ChachaPolyCt_Calls`, `Def_ChachaPolyCt_Heap_v2`, `Def_ChachaPolyCt_Sys` and `Def_ChachaPolyCt_Sys_v2`; the bundle `Q854S000` of this split.
--
--   **Imported by** (directly, in this split): the statements `Q770.exit_run_q854s`, `Q770.i_addi_q854s`, `Q770.i_adr_q854s`, `Q770.i_b_q854s`, `Q770.i_bcond_q854s`, `Q770.i_bl_q854s`, `Q770.i_cbz_f_q854s`, `Q770.i_cbz_q854s`, `Q770.i_cmp_q854s`, `Q770.i_ldp_post_q854s`, `Q770.i_ldp_q854s`, `Q770.i_ldr32_q854s`, `Q770.i_ldr_q854s`, `Q770.i_ldrb_q854s`, `Q770.i_logimm_q854s`, `Q770.i_mov32_q854s`, `Q770.i_mov_q854s`, `Q770.i_movsp_q854s`, `Q770.i_movz_q854s`, `Q770.i_nop_q854s`, `Q770.i_ret_q854s`, `Q770.i_sbfm_q854s`, `Q770.i_stp_pre_q854s`, `Q770.i_stp_q854s`, `Q770.i_str_q854s`, `Q770.i_tbz_f_q854s` and `Q770.startup_q854s`; the proofs of `ChachaPolyCt.startOk_and_exitOk_v2`, `Q770.exit_run_q854s`, `Q770.i_addi_q854s`, `Q770.i_adr_q854s`, `Q770.i_b_q854s`, `Q770.i_bcond_q854s`, `Q770.i_bl_q854s`, `Q770.i_cbz_f_q854s`, `Q770.i_cbz_q854s`, `Q770.i_cmp_q854s`, `Q770.i_ldp_post_q854s`, `Q770.i_ldp_q854s`, `Q770.i_ldr32_q854s`, `Q770.i_ldr_q854s`, `Q770.i_ldrb_q854s`, `Q770.i_logimm_q854s`, `Q770.i_mov32_q854s`, `Q770.i_mov_q854s`, `Q770.i_movsp_q854s`, `Q770.i_movz_q854s`, `Q770.i_nop_q854s`, `Q770.i_ret_q854s`, `Q770.i_sbfm_q854s`, `Q770.i_stp_pre_q854s`, `Q770.i_stp_q854s`, `Q770.i_str_q854s`, `Q770.i_tbz_f_q854s` and `Q770.startup_q854s`.
-- source:
--   the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proof of startup and exit (startOk_and_exitOk_v2) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; ported: q807's startup/exit development, ported to the heap-repair (_v2) statements and the published instance layer; after the milestone ChachaPolyCt.startOk_and_exitOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64; definitions carved from that development

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2
import Definitions.hex_c8.hex_25.Def_Q854S000

section
-- module Solutions.Q854S.Q770.Common
/-!
# Shared lemmas for M3 and M5 (q770): determinism, runs, instruction fetch
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Instruction fetch from `ImageLoaded` -/

/-- The instruction word at file offset `o` of the code segment. -/
noncomputable abbrev word (o : Nat) : BitVec 32 := Arm64Ct.codeWord scriptElfAt o

end Q770
end

section
-- module Solutions.Q854S.Q770.StartRel
/-!
# `StartOk_v2` reduces to a statement about one run (q770)
-/

open Arm64 Arm64.Process ChachaPolyCt

namespace Q770

noncomputable def setStdin (x : Bytes) (o : LinuxOsState) : LinuxOsState := { o with fs := { o.fs with stdin := x } }

end Q770
end

section
-- module Solutions.Q854S.Q770.SysStep
/-!
# Symbolic execution lemmas for the system-call and exit paths (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory -/

/-! ## 64-bit loads after stores -/

/-! ## States -/

noncomputable def mk (e : State) (r : BitVec 5 → BitVec 64) (sp pc : BitVec 64) (ps : PState) (m : Memory) :
    State :=
  { e with regs := ⟨r⟩, sp := sp, pc := pc, pstate := ps, mem := m }

noncomputable def upd (r : BitVec 5 → BitVec 64) (i : BitVec 5) (v : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun j => if j = i then v else r j

/-! ## Instruction forms -/

end Q770
end

section
-- module Solutions.Q854S.Q770.Start1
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

/-! ## The program counter -/

/-! ## One step -/

/-! ## Instruction forms -/

section Forms

variable {e : St} {r : BitVec 5 → BitVec 64} {sp pc npc : BitVec 64} {ps : PState} {m : Memory}

/-- The 32-bit view of a value. -/
noncomputable def w32 (x : BitVec 64) : BitVec 64 := (x.setWidth 32).setWidth 64

/-! Logical and arithmetic, register -/

/-! System registers -/

/-! Loads and stores -/

end Forms

/-! ## Flags of a comparison -/

end Q770
end

section
-- module Solutions.Q854S.Q770.Start3
/-!
# Startup (q770): the loaded state
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Strings on the initial stack -/

theorem length_strAddrs (b : Nat) (l : List (List (BitVec 8))) :
    (strAddrs b l).length = l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons s l ih => simp [strAddrs, ih]

/-! ## The layout -/

/-! ## What `ctPre` gives -/

/-! ## `loadState` -/


end Q770
end

section
-- module Solutions.Q854S.Q770.Start4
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

end Q770
end


