-- Prove2me | Definitions.hex_b5.hex_43.Def_Q854S001
-- name    : Q854S001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T18:47:12.430061+00:00
-- url     : https://prove2.me/theorems/b543c99f-207e-5677-b5de-c060a33003f9
-- title:
--   Definitions bundle Q854S001
-- statement:
--   A definitions bundle of the split of the formal proof of `ChachaPolyCt.startOk_and_exitOk_v2`, carved for this platform from the Lean development *Machine-code proof of startup and exit (startOk_and_exitOk_v2) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model). The declarations and their proofs are that development's. It formalizes the milestone ChachaPolyCt.startOk_and_exitOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 9 declarations of that development: 8 definitions and 1 inductive type or structure. The definitions and types are `Q770.SpLe`, `Q770.Wr`, `Q770.argP`, `Q770.auxF`, `Q770.cmpF`, `Q770.cmpF32`, `Q770.datV`, `Q770.dataB`, `Q770.strAddr`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Q770.Start1`, `Q770.Start14`, `Q770.Start2`, `Q770.Start3`, `Q770.Start4`, `Q770.Start8`, `Q770.SysStep`.
--
--   **Imports.** It imports the published bundles `Def_Arm64v080Ct_Lib`, `Def_ChachaPolyCt_Calls`, `Def_ChachaPolyCt_Heap_v2`, `Def_ChachaPolyCt_Sys` and `Def_ChachaPolyCt_Sys_v2`; the bundle `Q854S000` of this split.
--
--   **Imported by** (directly, in this split): the statements `Q770.i_addi_q854s`, `Q770.i_adr_q854s`, `Q770.i_b_q854s`, `Q770.i_bcond_q854s`, `Q770.i_bl_q854s`, `Q770.i_cbz_f_q854s`, `Q770.i_cbz_q854s`, `Q770.i_cmp_q854s`, `Q770.i_ldp_post_q854s`, `Q770.i_ldp_q854s`, `Q770.i_ldr32_q854s`, `Q770.i_ldr_q854s`, `Q770.i_ldrb_q854s`, `Q770.i_logimm_q854s`, `Q770.i_mov32_q854s`, `Q770.i_mov_q854s`, `Q770.i_movsp_q854s`, `Q770.i_movz_q854s`, `Q770.i_nop_q854s`, `Q770.i_ret_q854s`, `Q770.i_sbfm_q854s`, `Q770.i_stp_pre_q854s`, `Q770.i_stp_q854s`, `Q770.i_str_q854s`, `Q770.i_tbz_f_q854s` and `Q770.startup_q854s`; the proofs of `ChachaPolyCt.startOk_and_exitOk_v2`, `Q770.exit_run_q854s`, `Q770.i_addi_q854s`, `Q770.i_adr_q854s`, `Q770.i_b_q854s`, `Q770.i_bcond_q854s`, `Q770.i_bl_q854s`, `Q770.i_cbz_f_q854s`, `Q770.i_cbz_q854s`, `Q770.i_cmp_q854s`, `Q770.i_ldp_post_q854s`, `Q770.i_ldp_q854s`, `Q770.i_ldr32_q854s`, `Q770.i_ldr_q854s`, `Q770.i_ldrb_q854s`, `Q770.i_logimm_q854s`, `Q770.i_mov32_q854s`, `Q770.i_mov_q854s`, `Q770.i_movsp_q854s`, `Q770.i_movz_q854s`, `Q770.i_nop_q854s`, `Q770.i_ret_q854s`, `Q770.i_sbfm_q854s`, `Q770.i_stp_pre_q854s`, `Q770.i_stp_q854s`, `Q770.i_str_q854s`, `Q770.i_tbz_f_q854s` and `Q770.startup_q854s`.
-- source:
--   the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proof of startup and exit (startOk_and_exitOk_v2) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; ported: q807's startup/exit development, ported to the heap-repair (_v2) statements and the published instance layer; after the milestone ChachaPolyCt.startOk_and_exitOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64; definitions carved from that development

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2
import Definitions.hex_c8.hex_25.Def_Q854S000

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

variable (k : State → State) (e : State)

/-- The stack pointer `sp` is at or below the entry one (a structure, so that `assumption` finds it
without unfolding). -/
structure SpLe (e : State) (sp : BitVec 64) : Prop where
  le : sp.toNat ≤ e.sp.toNat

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

/-! ## Addresses -/

/-! ## The program counter -/

/-! ## One step -/

/-! ## Instruction forms -/

section Forms

variable {e : St} {r : BitVec 5 → BitVec 64} {sp pc npc : BitVec 64} {ps : PState} {m : Memory}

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
-- module Solutions.Q854S.Q770.Start2
/-!
# Startup (q770): memory

`Base B T m0`: what startup needs of the loaded memory `m0` (stack `[B, T)`, startup frames in
`[B, B+4096)`). `OK B m0 m`: `m` differs from `m0` only in the startup footprint.
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

variable {B T : Nat} {m0 m : Memory}

/-- The side condition of a write. -/
noncomputable def Wr (B a n : Nat) : Prop :=
  (B ≤ a ∧ a + n ≤ B + 4096) ∨ (0x1010f68 ≤ a ∧ a + n ≤ 0x1010f6c) ∨
  (0x1010f78 ≤ a ∧ a + n ≤ 0x1011000) ∨ (0x1011080 ≤ a ∧ a + n ≤ 0x1011218)

/-! ## Reads after writes -/

/-! The forms the simplifier uses. -/

/-! ## Reads of the loaded memory preserved by `OK` -/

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

/-- Address of the `j`-th string of a block starting at `b`. -/
noncomputable def strAddr (b : Nat) (l : List (List (BitVec 8))) (j : Nat) : Nat := b + strLen (l.take j)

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

/-! ## The loaded memory, region by region -/

variable {i}

/-- The initial byte of the data segments. -/
noncomputable def dataB (a : Nat) : BitVec 8 :=
  if a < 0x1010000 then
    (if a - 0x100f000 < 0xe78 then scriptElfAt (0xd000 + (a - 0x100f000)) else 0#8)
  else (if a - 0x1010000 < 0xf78 then scriptElfAt (0xd000 + (a - 0x1010000)) else 0#8)

end Q770
end

section
-- module Solutions.Q854S.Q770.Start8
/-!
# Startup (q770): `__init_libc` up to the end of the `auxv` scan
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Bytes startup leaves as loaded -/

/-! ## The `envp` scan -/

/-! ## The `auxv` scan -/

/-- `aux[]` after scanning `l`, starting from `f`. -/
noncomputable def auxF (f : Nat → Nat) : List (Nat × Nat) → Nat → Nat
  | [] => f
  | (t, v) :: l => auxF (fun j => if j = t then v else f j) l

/-! ## From `__init_libc`'s entry to the end of the `auxv` scan -/

end Q770
end

section
-- module Solutions.Q854S.Q770.Start14
/-!
# Startup (q770): `MainEntry_v2` at the end of the run
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-- Little-endian value of initialized data. -/
noncomputable def datV : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => (dataB a).toNat + 256 * datV n (a + 1)

/-! ## `argv` -/

section

variable {i : ProcessInputs} {m : Memory}

/-- The pointer `argv[j]`. -/
noncomputable def argP (i : ProcessInputs) (j : Nat) : Nat := strAddr (argvB i) i.argv j

end

/-! ## The `auxv` pairs -/

end Q770
end


