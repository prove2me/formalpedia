-- Prove2me | Definitions.hex_ca.hex_f1.Def_Q809L000
-- name    : Q809L000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:53.654886+00:00
-- url     : https://prove2.me/theorems/caf12083-b493-506b-8863-27b45382d273
-- title:
--   Definitions bundle Q809L000
-- statement:
--   A definitions bundle of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The declarations and their proofs are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 323 declarations of that development: 232 definitions, 71 inductive types or structures and 20 theorems. The definitions and types are `Q772.Apart`, `Q772.Clean`, `Q772.Code`, `Q772.Good`, `Q772.InSet`, `Q772.Keep`, `Q772.NStop`, `Q772.Off`, `Q772.Poly.AB`, `Q772.Poly.BlkMem`, `Q772.Poly.CallIn`, `Q772.Poly.CallOut`, `Q772.Poly.Copied`, `Q772.Poly.CopyPre`, `Q772.Poly.Ctx`, `Q772.Poly.Entry`, `Q772.Poly.FS`, `Q772.Poly.FU`, `Q772.Poly.FinIn`, `Q772.Poly.FinOut`, `Q772.Poly.Final`, `Q772.Poly.Foot`, `Q772.Poly.HB`, `Q772.Poly.HS`, `Q772.Poly.Head`, `Q772.Poly.L5`, `Q772.Poly.Live`, `Q772.Poly.LoopInv`, `Q772.Poly.LoopOut`, `Q772.Poly.MemRep`, `Q772.Poly.MemsetOut`, `Q772.Poly.MemsetPre`, `Q772.Poly.Mid`, `Q772.Poly.Msg`, `Q772.Poly.MulIn`, `Q772.Poly.MulOut`, `Q772.Poly.Out`, `Q772.Poly.PartIn`, `Q772.Poly.PartOut`, `Q772.Poly.RB` and 263 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Q772.Alu`, `Q772.ChachaRound`, `Q772.Common`, `Q772.CopyAlu`, `Q772.Exec`, `Q772.HChacha`, `Q772.Mem`, `Q772.PolyAcc`, `Q772.PolyArithI`, `Q772.PolyArithM`, `Q772.PolyBlkCall`, `Q772.PolyBlocks`, `Q772.PolyClose`, `Q772.PolyCopy`, `Q772.PolyFin`, `Q772.PolyFinM`, `Q772.PolyFinS`, `Q772.PolyFinT`, `Q772.PolyMemW`, `Q772.PolyMemset`, `Q772.PolyMul`, `Q772.PolyPart`, `Q772.PolyRep`, `Q772.PolySem`, `Q772.PolyStep`, `Q772.PolyUpd`, `Q772.PolyUpd2`, `Q772.PolyUpd3`, `Q772.PolyUpdC`, `Q772.StrBase`, `Q772.Wrote`, `Q783.ChNohwBase`, `Q783.ChNohwEpi`, `Q783.ChNohwPro`, `Q783.ChNohwRound`, `Q783.ChNohwSpec`, `Q783.ChNohwTail`, `Q783.ChWrapCall`, `Q783.ChWrapExec`, `Q783.ChWrapInv`, `Q783.ChWrapSteps`, `Q783.ChWrapTr`, `Q794N.BLoop`, `Q794N.Body256`, `Q794N.Body512`, `Q794N.Epi5`, `Q794N.Exit512`, `Q794N.FinA0`, `Q794N.FinB512`, `Q794N.FinC512`, `Q794N.FinD512`, `Q794N.FullA`, `Q794N.FullB`, `Q794N.FullC`, `Q794N.Head256`, `Q794N.Head512`, `Q794N.Inv512`, `Q794N.Mix`, `Q794N.MixOp`, `Q794N.Out`, `Q794N.Pro`, `Q794N.Ret2`, `Q794N.Round256`, `Q794N.Round512`, `Q794N.Set512`, `Q794N.Setup`, `Q794N.Stk5`, `Q794N.Tail256`, `Q794N.Thread`, `Q794N.VMem`, `Q794N.Vec`.
--
--   **Imports.** It imports the published bundles `Def_ChachaPolyBoringssl_XChacha`, `Def_ChachaPolyCt_Ctx`, `Def_ChachaPolyCt_Leaf` and `Def_Poly1305Boringssl_Rfc8439`.
--
--   **Imported by** (directly, in this split): the statements `Q772.Poly.ap_q809l`, `Q772.Poly.at_add_q809l`, `Q772.Poly.cmpf_c_q809l`, `Q772.Poly.code_wrote_q809l`, `Q772.Poly.ex_bcond_q809l`, `Q772.Poly.ex_cmpi_q809l`, `Q772.Poly.ex_ret_q809l`, `Q772.Poly.f_adc64_q809l`, `Q772.Poly.f_add32lsr_q809l`, `Q772.Poly.f_add64_q809l`, `Q772.Poly.f_addi32_q809l`, `Q772.Poly.f_adds32_q809l`, `Q772.Poly.f_and32_q809l`, `Q772.Poly.f_lsr32_q809l`, `Q772.Poly.f_orr32w_q809l`, `Q772.Poly.f_orri32_q809l`, `Q772.Poly.f_sbfm31_q809l`, `Q772.Poly.f_subi32_q809l`, `Q772.Poly.f_ubfm32_q809l`, `Q772.Poly.finTail_q809l`, `Q772.Poly.fin_words_q809l`, `Q772.Poly.finish_ct_q809l`, `Q772.Poly.inR_inv_q809l`, `Q772.Poly.inR_q809l`, `Q772.Poly.kblk_q809l`, `Q772.Poly.kldpPost_q809l`, `Q772.Poly.kldpW_q809l`, `Q772.Poly.kldpX_sp_q809l`, `Q772.Poly.kldrW_q809l`, `Q772.Poly.kpure_q809l`, `Q772.Poly.kstpW_q809l`, `Q772.Poly.kstr_q809l`, `Q772.Poly.lo32_zx_q809l`, `Q772.Poly.mk1_q809l`, `Q772.Poly.mk26_q809l`, `Q772.Poly.mk5_q809l`, `Q772.Poly.mkfc_q809l`, `Q772.Poly.mulSeg_q809l`, `Q772.Poly.r64_q809l`, `Q772.Poly.s_add32_q809l`, `Q772.Poly.s_addlsr_q809l`, `Q772.Poly.s_andi32_q809l`, `Q772.Reach.done_q809l`, `Q772.Wrote.refl_q809l`, `Q772.Wrote.rwN_q809l`, `Q772.Wrote.trans_q809l`, `Q772.Wrote.w32_q809l`, `Q772.Wrote.w64_q809l`, `Q772.am_off_q809l`, `Q772.am_un_q809l`, `Q772.canRead_rw_q809l`, `Q772.canWrite_rw_q809l`, `Q772.clean_nil_q809l`, `Q772.clean_read2_q809l`, `Q772.clean_read_q809l`, `Q772.clean_write2_q809l`, `Q772.clean_write_q809l`, `Q772.code_of_loaded_q809l`, `Q772.code_write32_q809l`, `Q772.code_write64_q809l`, `Q772.evalAddrMode_st_q809l`, `Q772.read32_write32_apart_q809l`, `Q772.read32_write64_apart_q809l`, `Q772.read64_write32_apart_q809l`, `Q772.read64_write64_apart_q809l`, `Q772.read8_write32_off_q809l`, `Q772.read8_write64_off_q809l`, `Q772.rwN_write32_q809l`, `Q772.rwN_write64_q809l`, `Q772.x_bcond_q809l`, `Q772.x_mov_q809l`, `Q772.x_tst_q809l`, `Q783.ChN.Cx.frw_q809l`, `Q783.ChN.canRead_rwN_q809l`, `Q783.ChN.ex_addsp_q809l`, `Q783.ChN.loop_q809l`, `Q783.ChN.tail_q809l`, `Q783.Ctx.facts_q809l`, `Q783.Reach2.seg_q809l`, `Q783.Reach2.step_q809l`, `Q783.Wrote.readable_q809l`, `Q783.al_sp_q809l`, `Q783.am_sp_off_q809l`, `Q783.am_sp_un_q809l`, `Q783.apart_sp_q809l`, `Q783.at7c_of_q809l`, `Q783.c7_ok_q809l`, `Q783.ex_ldp32_q809l`, `Q783.ex_ldr_q809l`, `Q783.ex_stp32_q809l`, `Q783.ex_stp64_q809l`, `Q783.ex_str_q809l`, `Q783.fk_ra_q809l`, `Q783.frame_stack_q809l`, `Q783.off_sp_q809l`, `Q783.pro_ok_q809l`, `Q783.wA_q809l`, `Q783.wS_q809l`, `Q783.x_addFromSp_q809l`, `Q794N.Cx.zx8_q809l`, `Q794N.RaOutN.at_q809l`, `Q794N.RaOutN.seg_q809l`, `Q794N.dec_mi_q809l`, `Q794N.epi5_q809l`, `Q794N.ex_addsi_q809l`, `Q794N.exb_q809l`, `Q794N.exit512_q809l`, `Q794N.foldl_mi_q809l`, `Q794N.gal_q809l`, `Q794N.grw_q809l`, `Q794N.gw128_q809l`, `Q794N.inp_ns_q809l`, `Q794N.kldpD_q809l`, `Q794N.kmi_q809l`, `Q794N.kstpQ_q809l`, `Q794N.lb_ar_q809l`, `Q794N.lb_rb_q809l`, `Q794N.lb_rd64_q809l`, `Q794N.loop256_q809l`, `Q794N.mid512_q809l`, `Q794N.out_ns_q809l`, `Q794N.path512_q809l`, `Q794N.reach_zx8_q809l`, `Q794N.rows_sub1_q809l`, `Q794N.rv_r_q809l`, `Q794N.setVr_vf_q809l`, `Q794N.setup512_q809l`, `Q794N.sh_of_q809l`, `Q794N.shv_r_q809l`, `Q794N.subs3_ok_q809l`, `Q794N.subs3_s_q809l`, `Q794N.subs3_v_q809l`, `Q794N.ushr2_ok_q809l`, `Q794N.ushr2_s_q809l`, `Q794N.ushr2_v_q809l`, `Q794N.vshr_four_q809l`, `Q794N.zero6_ok_q809l`, `Q794N.zero6_s_q809l` and `Q794N.zx8_read_q809l`; the proofs of `ChachaPolyCt.chachaOk`, `ChachaPolyCt.exists_polyOk`, `Q772.Poly.ap_q809l`, `Q772.Poly.at_add_q809l`, `Q772.Poly.cmpf_c_q809l`, `Q772.Poly.code_wrote_q809l`, `Q772.Poly.ex_bcond_q809l`, `Q772.Poly.ex_cmpi_q809l`, `Q772.Poly.ex_ret_q809l`, `Q772.Poly.f_adc64_q809l`, `Q772.Poly.f_add32lsr_q809l`, `Q772.Poly.f_add64_q809l`, `Q772.Poly.f_addi32_q809l`, `Q772.Poly.f_adds32_q809l`, `Q772.Poly.f_and32_q809l`, `Q772.Poly.f_lsr32_q809l`, `Q772.Poly.f_orr32w_q809l`, `Q772.Poly.f_orri32_q809l`, `Q772.Poly.f_sbfm31_q809l`, `Q772.Poly.f_subi32_q809l`, `Q772.Poly.f_ubfm32_q809l`, `Q772.Poly.finTail_q809l`, `Q772.Poly.fin_words_q809l`, `Q772.Poly.finish_ct_q809l`, `Q772.Poly.inR_inv_q809l`, `Q772.Poly.inR_q809l`, `Q772.Poly.kblk_q809l`, `Q772.Poly.kldpPost_q809l`, `Q772.Poly.kldpW_q809l`, `Q772.Poly.kldpX_sp_q809l`, `Q772.Poly.kldrW_q809l`, `Q772.Poly.kpure_q809l`, `Q772.Poly.kstpW_q809l`, `Q772.Poly.kstr_q809l`, `Q772.Poly.lo32_zx_q809l`, `Q772.Poly.mk1_q809l`, `Q772.Poly.mk26_q809l`, `Q772.Poly.mk5_q809l`, `Q772.Poly.mkfc_q809l`, `Q772.Poly.mulSeg_q809l`, `Q772.Poly.r64_q809l`, `Q772.Poly.s_add32_q809l`, `Q772.Poly.s_addlsr_q809l`, `Q772.Poly.s_andi32_q809l`, `Q772.Reach.done_q809l`, `Q772.Wrote.refl_q809l`, `Q772.Wrote.rwN_q809l`, `Q772.Wrote.trans_q809l`, `Q772.Wrote.w32_q809l`, `Q772.Wrote.w64_q809l`, `Q772.am_off_q809l`, `Q772.am_un_q809l`, `Q772.canRead_rw_q809l`, `Q772.canWrite_rw_q809l`, `Q772.clean_nil_q809l`, `Q772.clean_read2_q809l`, `Q772.clean_read_q809l`, `Q772.clean_write2_q809l`, `Q772.clean_write_q809l`, `Q772.code_of_loaded_q809l`, `Q772.code_write32_q809l`, `Q772.code_write64_q809l`, `Q772.evalAddrMode_st_q809l`, `Q772.read32_write32_apart_q809l`, `Q772.read32_write64_apart_q809l`, `Q772.read64_write32_apart_q809l`, `Q772.read64_write64_apart_q809l`, `Q772.read8_write32_off_q809l`, `Q772.read8_write64_off_q809l`, `Q772.rwN_write32_q809l`, `Q772.rwN_write64_q809l`, `Q772.x_bcond_q809l`, `Q772.x_mov_q809l`, `Q772.x_tst_q809l`, `Q783.ChN.Cx.frw_q809l`, `Q783.ChN.canRead_rwN_q809l`, `Q783.ChN.enc_len_q809l`, `Q783.ChN.ex_addsp_q809l`, `Q783.ChN.loop_q809l`, `Q783.ChN.tail_q809l`, `Q783.Ctx.facts_q809l`, `Q783.Reach2.seg_q809l`, `Q783.Reach2.step_q809l`, `Q783.Wrote.readable_q809l`, `Q783.al_sp_q809l`, `Q783.am_sp_off_q809l`, `Q783.am_sp_un_q809l`, `Q783.apart_sp_q809l`, `Q783.at7c_of_q809l`, `Q783.c7_ok_q809l`, `Q783.ex_ldp32_q809l`, `Q783.ex_ldr_q809l`, `Q783.ex_stp32_q809l`, `Q783.ex_stp64_q809l`, `Q783.ex_str_q809l`, `Q783.fk_ra_q809l`, `Q783.frame_stack_q809l`, `Q783.off_sp_q809l`, `Q783.pro_ok_q809l`, `Q783.wA_q809l`, `Q783.wS_q809l`, `Q783.x_addFromSp_q809l`, `Q794N.Cx.zx8_q809l`, `Q794N.RaOutN.at_q809l`, `Q794N.RaOutN.seg_q809l`, `Q794N.dec_mi_q809l`, `Q794N.epi5_q809l`, `Q794N.ex_addsi_q809l`, `Q794N.exb_q809l`, `Q794N.exit512_q809l`, `Q794N.foldl_mi_q809l`, `Q794N.gal_q809l`, `Q794N.grw_q809l`, `Q794N.gw128_q809l`, `Q794N.inp_ns_q809l`, `Q794N.kldpD_q809l`, `Q794N.kmi_q809l`, `Q794N.kstpQ_q809l`, `Q794N.lb_ar_q809l`, `Q794N.lb_rb_q809l`, `Q794N.lb_rd64_q809l`, `Q794N.loop256_q809l`, `Q794N.mid512_q809l`, `Q794N.out_ns_q809l`, `Q794N.path512_q809l`, `Q794N.rd_d8_q809l`, `Q794N.reach_zx8_q809l`, `Q794N.rows_sub1_q809l`, `Q794N.rv_r_q809l`, `Q794N.setVr_vf_q809l`, `Q794N.setup512_q809l`, `Q794N.sh_of_q809l`, `Q794N.shv_r_q809l`, `Q794N.subs3_ok_q809l`, `Q794N.subs3_s_q809l`, `Q794N.subs3_v_q809l`, `Q794N.ushr2_ok_q809l`, `Q794N.ushr2_s_q809l`, `Q794N.ushr2_v_q809l`, `Q794N.vshr_four_q809l`, `Q794N.zero6_ok_q809l`, `Q794N.zero6_s_q809l` and `Q794N.zx8_read_q809l`.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64; definitions carved from that development

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439

section
-- module Solutions.Q809L.Q772.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

/-- The code segment as `m` holds it. -/
noncomputable def Code (m : Memory) : Prop :=
  ∀ i, i < 0xe000 → m.perm (0x1001000#64 + BitVec.ofNat 64 i) = some ⟨true, false, true⟩ ∧
    m.read8 (0x1001000#64 + BitVec.ofNat 64 i) = scriptElfAt i

/-- The instruction word at file offset `o` of the code segment. -/
noncomputable def word (o : Nat) : BitVec 32 :=
  scriptElfAt (o + 3) ++ scriptElfAt (o + 2) ++ scriptElfAt (o + 1) ++ scriptElfAt o

end Q772
end

section
-- module Solutions.Q809L.Q772.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

/-! ## `frame` and `bound` -/


/-- `n` writable bytes at `a`. -/
noncomputable def RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

/-- `x` is not among the `n` bytes at `a`. -/
noncomputable def Off (x a : BitVec 64) (n : Nat) : Prop := n ≤ (x - a).toNat

/-- The `k` bytes at `x` are apart from the `n` bytes at `a`. -/
noncomputable def Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < k → Off (x + BitVec.ofNat 64 i) a n

end Q772
end

section
-- module Solutions.Q809L.Q772.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

noncomputable def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

noncomputable def Good (S : Bool → State) : Prop :=
  ∀ b, Code (S b).mem ∧ (S b).status = .Running ∧ (S b).dit = true

/-- `StaysNested`'s stop: a return, a stack pointer above the entry one, or a pc in `main`. -/
noncomputable def NStop (t u : State) : Prop := CallStop t u ∨ t.sp.toNat < u.sp.toNat ∨ InMain u.pc

/-- A run to the call's stop that is also a run to `NStop`. -/
noncomputable def Runs (k : State → State) (t s s' : State) (tr : List Effect) : Prop :=
  RunTo (kernelProgram k) (CallStop t) s s' tr ∧ RunTo (kernelProgram k) (NStop t) s s' tr

/-- Given that the current stack pointers are at most the entry ones, both runs reach `Q`. -/
noncomputable def Reach (k : State → State) (s₀ S : Bool → State) (Q : (Bool → State) → Prop) : Prop :=
  (∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat) →
  ∃ tr S', (∀ b, Runs k (s₀ b) (S b) (S' b) tr) ∧ Clean tr ∧ Q S'

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

/-- The value a load of width `w` writes to its register. -/
noncomputable def ldVal (w : Width) (x : BitVec 64) : BitVec 64 :=
  match w with
  | .W32 => (x.truncate 32).zeroExtend 64
  | .W64 => x

end Q772
end

section
-- module Solutions.Q809L.Q772.Alu
/-!
# q772: straight-line 32-bit ALU blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

noncomputable def view (rf : RegFile) (j : BitVec 5) : BitVec 32 := (rf.read j).truncate 32

noncomputable def upd (f : BitVec 5 → BitVec 32) (d : BitVec 5) (v : BitVec 32) (j : BitVec 5) : BitVec 32 :=
  if j = d then v else f j

/-- The shapes handled: 32-bit `add`, `eor`, and `ror` (`extr` with equal sources). -/
noncomputable def wok : Instr → Bool
  | .addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0 => d != 31#5 && n != 31#5 && m != 31#5
  | .logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0 => d != 31#5 && n != 31#5 && m != 31#5
  | .extr .W32 (.gpr d) (.gpr n) (.gpr m) lsb => d != 31#5 && n != 31#5 && n == m && decide (0 < lsb ∧ lsb < 32)
  | .moveWide .W32 .MOVZ (.gpr d) _ _ => d != 31#5
  | .moveWide .W32 .MOVK (.gpr d) _ _ => d != 31#5
  | _ => false

noncomputable def alu (i : Instr) (f : BitVec 5 → BitVec 32) : BitVec 5 → BitVec 32 :=
  match i with
  | .addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0 => upd f d (f n + f m)
  | .logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0 => upd f d (f n ^^^ f m)
  | .extr .W32 (.gpr d) (.gpr n) _ lsb => upd f d ((f n).rotateLeft (32 - lsb))
  | .moveWide .W32 .MOVZ (.gpr d) imm hw => upd f d (((imm.zeroExtend 64) <<< hw).truncate 32)
  | .moveWide .W32 .MOVK (.gpr d) imm hw => upd f d
      ((((f d).zeroExtend 64 &&& ~~~(0xffff#64 <<< hw)) ||| ((imm.zeroExtend 64) <<< hw)).truncate 32)
  | _ => f

/-- The register file after `i`: only the destination `d` is written, with the zero-extension of
its new 32-bit value. -/
noncomputable def wd : Instr → BitVec 5
  | .addSubShift _ _ (.gpr d) _ _ _ _ => d
  | .logicalShift _ _ (.gpr d) _ _ _ _ => d
  | .extr _ (.gpr d) _ _ _ => d
  | .moveWide _ _ (.gpr d) _ _ => d
  | _ => 0#5

/-- Run a block. -/
noncomputable def blk (is : List Instr) (s : State) : State := is.foldl (fun s i => execInstPure i s) s

/-- What a block of `wok` instructions keeps. -/
structure Keep (is : List Instr) (E T : State) : Prop where
  mem : T.mem = E.mem
  sp : T.sp = E.sp
  vregs : T.vregs = E.vregs
  status : T.status = E.status
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  excl : T.exclFails = E.exclFails
  os : T.os = E.os
  pstate : T.pstate = E.pstate
  pc : T.pc = E.pc + BitVec.ofNat 64 (4 * is.length)
  view : view T.regs = is.foldl (fun f i => alu i f) (view E.regs)
  other : ∀ j, (∀ i ∈ is, wd i ≠ j) → T.regs.read j = E.regs.read j

end Q772
end

section
-- module Solutions.Q809L.Q772.ChachaRound
/-!
# ChaCha20_ctr32_nohw: the scalar double round (0x1009064 .. 0x10091e0) is `innerBlock`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Q772

noncomputable def nbody : List Instr := [
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) 16,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 20,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) 24,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 25,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) 16,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 20,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) 24,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 25]

/-- The sixteen state words of the scalar block: `w5 w6 w7 w8 | w9 .. w12 | w13 .. w16 | w17 w19 w20 w21`. -/
noncomputable def nvec (f : BitVec 5 → BitVec 32) : List (BitVec 32) :=
  [f 5#5, f 6#5, f 7#5, f 8#5, f 9#5, f 10#5, f 11#5, f 12#5, f 13#5, f 14#5, f 15#5, f 16#5, f 17#5, f 19#5, f 20#5, f 21#5]

end Q772
end

section
-- module Solutions.Q809L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772


noncomputable def InSet (A : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → A (a + BitVec.ofNat 64 i)


/-- `m'` is `m` with some writable bytes of `A` overwritten. -/
structure Wrote (A : BitVec 64 → Prop) (m m' : Memory) : Prop where
  perm : ∀ x, m'.perm x = m.perm x
  vm : ∀ x, m'.vmMeta x = m.vmMeta x
  rd : ∀ x, ¬ A x → m'.read8 x = m.read8 x


end Q772
end

section
-- module Solutions.Q809L.Q772.HChacha
/-!
# q772: `CRYPTO_hchacha20` (M10)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Blocks that never touch `x8` -/

/-! ## The carry of `cmp x8, #18` -/

/-! ## Reading a word of bytes -/

noncomputable def iter (n : Nat) (st : List (BitVec 32)) : List (BitVec 32) :=
  (List.range n).foldl (fun st _ => innerBlock st) st

end Q772
end

section
-- module Solutions.Q809L.Q772.StrBase
/-!
# q772: stepping on explicit states, for musl's string functions
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

/-- The state `E` with the registers, vector registers, memory, `pc` and flags given. -/
noncomputable def st (E : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64) (ps : PState) : State :=
  { E with regs := R, vregs := V, mem := M, pc := pc, pstate := ps }

variable {R R' : Bool → RegFile} {V V' : Bool → VRegFile} {M M' : Bool → Memory}
  {pc pc' : BitVec 64} {ps ps' : Bool → PState}

/-! ## Loads and stores -/

noncomputable def wbR (R : RegFile) : Option (BitVec 5 × BitVec 64) → RegFile
  | none => R
  | some (n, v) => R.write n v

noncomputable def wbO : Option (BitVec 5 × BitVec 64) → Option (Reg × BitVec 64)
  | none => none
  | some (n, v) => some (.gpr n, v)

/-! ## Address modes -/

variable {e : State} {Rr : RegFile} {Vv : VRegFile} {Mm : Memory} {p : BitVec 64} {q : PState}

/-! ## Reading permissions -/

/-! ## Flags and arithmetic -/

noncomputable def cmp64 (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

/-! ## Memory written -/

end Q772
end

section
-- module Solutions.Q809L.Q772.CopyAlu
/-!
# q772: more register instructions
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}
  {d n m : BitVec 5}

noncomputable def tstPS (x : BitVec 64) : PState := { n := x.msb, z := x == 0#64, c := false, v := false }

/-! ## Alignment arithmetic -/

end Q772
end

section
-- module Solutions.Q809L.Q772.PolyArithI
/-! # q772 Poly1305: the five masked limbs of `init` are the clamped `r` (copied from q679) -/

namespace Q772.Poly

open Poly1305Boringssl

/-- The limbs `init` computes from the key words `k0..k3`. -/
noncomputable def iR0 (k0 : Nat) : Nat := k0 % 2 ^ 26
noncomputable def iR1 (k0 k1 : Nat) : Nat := ((k0 / 2 ^ 26 + k1 * 2 ^ 6) % 2 ^ 26) &&& 0xffffff03
noncomputable def iR2 (k1 k2 : Nat) : Nat := ((k1 / 2 ^ 20 + k2 * 2 ^ 12) % 2 ^ 26) &&& 0xffffc0ff
noncomputable def iR3 (k2 k3 : Nat) : Nat := ((k2 / 2 ^ 14 + k3 * 2 ^ 18) % 2 ^ 26) &&& 0xfff03fff
noncomputable def iR4 (k3 : Nat) : Nat := k3 / 2 ^ 8 % 2 ^ 20

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyStep
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The parts of the machine state the Poly1305 code changes (besides the program counter). -/
structure Vw where
  r : BitVec 5 → BitVec 64
  sp : BitVec 64
  ps : PState
  m : Memory
  v : BitVec 5 → BitVec 128

noncomputable def mk (E : State) (V : Vw) (pc : BitVec 64) : State :=
  { E with regs := ⟨V.r⟩, sp := V.sp, pc := pc, pstate := V.ps, mem := V.m, vregs := ⟨V.v⟩ }

noncomputable def setR (V : Vw) (d : BitVec 5) (x : BitVec 64) : Vw :=
  ⟨fun i => if i = d then x else V.r i, V.sp, V.ps, V.m, V.v⟩
noncomputable def setM (V : Vw) (m : Memory) : Vw := ⟨V.r, V.sp, V.ps, m, V.v⟩
noncomputable def setVr (V : Vw) (d : BitVec 5) (x : BitVec 128) : Vw :=
  ⟨V.r, V.sp, V.ps, V.m, fun i => if i = d then x else V.v i⟩

noncomputable def ofState (s : State) : Vw := ⟨s.regs.regs, s.sp, s.pstate, s.mem, s.vregs.regs⟩

noncomputable def set (r : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun i => if i = d then x else r i

/-- The facts about the fixed part of the two states that every step needs. -/
structure Run (E : Bool → State) (s₀ : Bool → State) : Prop where
  status : ∀ b, (E b).status = .Running
  dit : ∀ b, (E b).dit = true

/-! ## Register instructions

Each is stated as a new value of one register. -/

noncomputable def lo32 (x : BitVec 64) : BitVec 32 := x.truncate 32
noncomputable def zx (x : BitVec 32) : BitVec 64 := x.zeroExtend 64

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

@[simp] theorem setR_r (V : Vw) (d x) : (setR V d x).r = set V.r d x := rfl
@[simp] theorem setR_m (V : Vw) (d x) : (setR V d x).m = V.m := rfl
@[simp] theorem setR_v (V : Vw) (d x) : (setR V d x).v = V.v := rfl
@[simp] theorem setR_sp (V : Vw) (d x) : (setR V d x).sp = V.sp := rfl
@[simp] theorem setM_r (V : Vw) (m) : (setM V m).r = V.r := rfl
@[simp] theorem setM_m (V : Vw) (m) : (setM V m).m = m := rfl
@[simp] theorem setM_v (V : Vw) (m) : (setM V m).v = V.v := rfl
@[simp] theorem setM_sp (V : Vw) (m) : (setM V m).sp = V.sp := rfl
@[simp] theorem setVr_r (V : Vw) (d x) : (setVr V d x).r = V.r := rfl
@[simp] theorem setVr_m (V : Vw) (d x) : (setVr V d x).m = V.m := rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyClose
/-!
# q772 Poly1305: the closing step shared by the three contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

/-- The state `T` the call returns in, from the entry state `E`: only registers `x0`–`x18` (and
whatever the epilogue restores), the flags, caller-saved vector registers and the bytes `A`
changed. -/
structure Ret (A : BitVec 64 → Prop) (E T : State) : Prop where
  pc : T.pc = E.regs.read 30
  regs : ∀ i : BitVec 5, 18 < i.toNat → T.regs.read i = E.regs.read i
  sp : T.sp = E.sp
  vregs : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → T.vregs.read i = E.vregs.read i
  status : T.status = E.status
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  excl : T.exclFails = E.exclFails
  os : T.os = E.os
  mem : Wrote A E.mem T.mem

noncomputable def Foot (sh : PlainShape) (stackLo sp : BitVec 64) (a : BitVec 64) : Prop :=
  PlainOut sh a ∨ stackBelow stackLo sp a

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyRep
/-!
# q772 Poly1305: the representation predicate

The layout of BoringSSL's `poly1305_state_st` at the first 64-byte-aligned address of the 512-byte
buffer: limbs `r` (bytes 0–19), `s = 5r` (20–35), `h` (36–55), `buf` (56–71), `buf_used` (72–79)
and the last 16 key bytes (80–95). (The same predicate as the earlier `Poly1305BoringsslV2.Rep`.)
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

namespace Q772.Poly

noncomputable def u32At (bs : List (BitVec 8)) (off : Nat) : Nat := leBytesToNum ((bs.drop off).take 4)
noncomputable def rLimb (st : List (BitVec 8)) (i : Nat) : Nat := u32At st (4 * i)
noncomputable def sLimb (st : List (BitVec 8)) (i : Nat) : Nat := u32At st (16 + 4 * i)
noncomputable def hLimb (st : List (BitVec 8)) (i : Nat) : Nat := u32At st (36 + 4 * i)
noncomputable def limbVal (f : Nat → Nat) : Nat :=
  f 0 + 2 ^ 26 * f 1 + 2 ^ 52 * f 2 + 2 ^ 78 * f 3 + 2 ^ 104 * f 4

noncomputable def StateOk (st : List (BitVec 8)) : Prop :=
  st.length = 56 ∧
  rLimb st 0 ≤ 0x3ffffff ∧ rLimb st 1 ≤ 0x3ffff03 ∧ rLimb st 2 ≤ 0x3ffc0ff ∧
  rLimb st 3 ≤ 0x3f03fff ∧ rLimb st 4 ≤ 0x00fffff ∧
  (∀ i, 1 ≤ i → i ≤ 4 → sLimb st i = 5 * rLimb st i) ∧
  hLimb st 0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 ∧ (∀ i, 1 ≤ i → i ≤ 4 → hLimb st i < 2 ^ 26)

/-- The offset of the 64-byte-aligned struct in the buffer at `a`. -/
noncomputable def off (a : BitVec 64) : Nat := (64 - a.toNat % 64) % 64

noncomputable def Rep : BitVec 64 → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Prop :=
  fun a st key m =>
    let S := st.drop (off a)
    let R := clamp (leBytesToNum (key.take 16))
    let k := m.length / 16 * 16
    st.length = 512 ∧ key.length = 32 ∧
      StateOk (S.take 56) ∧
      limbVal (rLimb S) = R ∧
      leBytesToNum ((S.drop 72).take 8) = m.length % 16 ∧
      (S.drop 56).take (m.length % 16) = m.drop k ∧
      (S.drop 80).take 16 = key.drop 16 ∧
      limbVal (hLimb S) % p1305 = accumulate R 0 (m.take k) % p1305

/-! ## Slices of memory -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyMemW
/-!
# q772 Poly1305: reads over writes at offsets from one base, and word values
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

/-- `B + c`. -/
noncomputable def at_ (B : BitVec 64) (c : Nat) : BitVec 64 := B + BitVec.ofNat 64 c

/-! ## Word values -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyArithM
/-! # q772 Poly1305: the multiply-and-reduce arithmetic (copied from `Poly1305BoringsslV2.Arith`) -/

namespace Q772.Poly

open Poly1305Boringssl

section
variable (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 s1 s2 s3 s4 : Nat)

noncomputable def dd0 : Nat := r0 * a0 + s4 * a1 + s3 * a2 + s2 * a3 + s1 * a4
noncomputable def dd1 : Nat := r0 * a1 + s4 * a2 + s3 * a3 + s2 * a4 + r1 * a0
noncomputable def dd2 : Nat := r0 * a2 + s4 * a3 + s3 * a4 + r1 * a1 + r2 * a0
noncomputable def dd3 : Nat := r0 * a3 + s4 * a4 + r1 * a2 + r2 * a1 + r3 * a0
noncomputable def dd4 : Nat := r0 * a4 + r1 * a3 + r2 * a2 + r3 * a1 + r4 * a0

noncomputable def tt1 : Nat := dd1 a0 a1 a2 a3 a4 r0 r1 s2 s3 s4 + dd0 a0 a1 a2 a3 a4 r0 s1 s2 s3 s4 / 2 ^ 26
noncomputable def tt2 : Nat := dd2 a0 a1 a2 a3 a4 r0 r1 r2 s3 s4 + tt1 a0 a1 a2 a3 a4 r0 r1 s1 s2 s3 s4 / 2 ^ 26
noncomputable def tt3 : Nat := dd3 a0 a1 a2 a3 a4 r0 r1 r2 r3 s4 + tt2 a0 a1 a2 a3 a4 r0 r1 r2 s1 s2 s3 s4 / 2 ^ 26
noncomputable def tt4 : Nat := dd4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 + tt3 a0 a1 a2 a3 a4 r0 r1 r2 r3 s1 s2 s3 s4 / 2 ^ 26

/-- The new limb 0: `5 * carry + (dd0 mod 2^26)`. -/
noncomputable def oh0 : Nat := 5 * (tt4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 s1 s2 s3 s4 / 2 ^ 26) +
  dd0 a0 a1 a2 a3 a4 r0 s1 s2 s3 s4 % 2 ^ 26

end

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolySem
/-!
# q772 Poly1305: straight-line runs of register instructions

`sem i V` is what the semantics itself does to the registers, `sp` and flags for a register
instruction `i`; `kblk` runs a whole list of them in one step.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

noncomputable def isPure : Instr → Bool
  | .addSubImm _ _ rd _ _ _ => decide (rd ≠ .sp)
  | .addSubShift _ _ rd _ _ _ _ => decide (rd ≠ .sp)
  | .addSubExt _ _ rd _ _ _ _ => decide (rd ≠ .sp)
  | .addSubCarry _ _ rd _ _ => decide (rd ≠ .sp)
  | .logicalImm _ _ rd _ _ => decide (rd ≠ .sp)
  | .logicalShift _ _ rd _ _ _ _ => decide (rd ≠ .sp)
  | .moveWide _ _ rd _ _ => decide (rd ≠ .sp)
  | .bitfield _ _ rd _ _ _ => decide (rd ≠ .sp)
  | .condSelect _ _ rd _ _ _ => decide (rd ≠ .sp)
  | .dataProc3 _ _ rd _ _ _ => decide (rd ≠ .sp)
  | _ => false

noncomputable def sem (i : Instr) (V : Vw) : Vw := ofState (execInstPure i (mk default V 0#64))

noncomputable def blk (is : List Instr) (V : Vw) : Vw := is.foldl (fun V i => sem i V) V

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyMul
/-!
# q772 Poly1305: the multiply-and-reduce segment `0x1006410 … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register values -/

/-- The value of a `w` register, zero-extended. -/
noncomputable def z32 (x : BitVec 64) : BitVec 64 := zx (lo32 x)

/-! ## Loads -/

/-! ## The segment -/

noncomputable def mA : List Instr := [
  .dataProc3 .W64 .UMADDL (.gpr 13#5) (.gpr 15#5) (.gpr 8#5) .xzr,
  .addSubImm .W64 .SUBS .xzr (.gpr 2#5) 15#12 false,
  .dataProc3 .W64 .UMADDL (.gpr 17#5) (.gpr 15#5) (.gpr 9#5) .xzr,
  .dataProc3 .W64 .UMADDL (.gpr 13#5) (.gpr 16#5) (.gpr 9#5) (.gpr 13#5),
  .dataProc3 .W64 .UMADDL (.gpr 17#5) (.gpr 16#5) (.gpr 10#5) (.gpr 17#5),
  .dataProc3 .W64 .UMADDL (.gpr 13#5) (.gpr 0#5) (.gpr 10#5) (.gpr 13#5),
  .dataProc3 .W64 .UMADDL (.gpr 17#5) (.gpr 0#5) (.gpr 11#5) (.gpr 17#5),
  .dataProc3 .W64 .UMADDL (.gpr 13#5) (.gpr 1#5) (.gpr 11#5) (.gpr 13#5),
  .dataProc3 .W64 .UMADDL (.gpr 17#5) (.gpr 1#5) (.gpr 12#5) (.gpr 17#5)]

noncomputable def mB : List Instr := [
  .dataProc3 .W64 .UMADDL (.gpr 18#5) (.gpr 15#5) (.gpr 10#5) .xzr,
  .dataProc3 .W64 .UMADDL (.gpr 13#5) (.gpr 3#5) (.gpr 12#5) (.gpr 13#5),
  .dataProc3 .W64 .UMADDL (.gpr 17#5) (.gpr 14#5) (.gpr 8#5) (.gpr 17#5),
  .dataProc3 .W64 .UMADDL (.gpr 18#5) (.gpr 16#5) (.gpr 11#5) (.gpr 18#5),
  .dataProc3 .W64 .UMADDL (.gpr 18#5) (.gpr 0#5) (.gpr 12#5) (.gpr 18#5),
  .addSubShift .W64 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 13#5) .LSR 26,
  .dataProc3 .W64 .UMADDL (.gpr 18#5) (.gpr 14#5) (.gpr 9#5) (.gpr 18#5),
  .logicalImm .W32 .AND (.gpr 13#5) (.gpr 13#5) 0x03ffffff03ffffff#64,
  .dataProc3 .W64 .UMADDL (.gpr 3#5) (.gpr 15#5) (.gpr 11#5) .xzr,
  .dataProc3 .W64 .UMADDL (.gpr 18#5) (.gpr 1#5) (.gpr 8#5) (.gpr 18#5),
  .bitfield .W64 .UBFM (.gpr 5#5) (.gpr 17#5) 26 63,
  .dataProc3 .W64 .UMADDL (.gpr 15#5) (.gpr 15#5) (.gpr 12#5) .xzr]

noncomputable def mC : List Instr := [
  .dataProc3 .W64 .UMADDL (.gpr 12#5) (.gpr 16#5) (.gpr 12#5) (.gpr 3#5),
  .addSubExt .W64 .ADD (.gpr 16#5) (.gpr 18#5) (.gpr 5#5) .UXTW 0,
  .dataProc3 .W64 .UMADDL (.gpr 12#5) (.gpr 14#5) (.gpr 10#5) (.gpr 12#5),
  .dataProc3 .W64 .UMADDL (.gpr 12#5) (.gpr 1#5) (.gpr 9#5) (.gpr 12#5),
  .bitfield .W64 .UBFM (.gpr 18#5) (.gpr 16#5) 26 63,
  .dataProc3 .W64 .UMADDL (.gpr 12#5) (.gpr 0#5) (.gpr 8#5) (.gpr 12#5),
  .dataProc3 .W64 .UMADDL (.gpr 11#5) (.gpr 14#5) (.gpr 11#5) (.gpr 15#5),
  .dataProc3 .W64 .UMADDL (.gpr 10#5) (.gpr 1#5) (.gpr 10#5) (.gpr 11#5),
  .addSubExt .W64 .ADD (.gpr 11#5) (.gpr 12#5) (.gpr 18#5) .UXTW 0,
  .dataProc3 .W64 .UMADDL (.gpr 9#5) (.gpr 0#5) (.gpr 9#5) (.gpr 10#5),
  .logicalImm .W32 .AND (.gpr 10#5) (.gpr 16#5) 0x03ffffff03ffffff#64,
  .dataProc3 .W64 .UMADDL (.gpr 8#5) (.gpr 4#5) (.gpr 8#5) (.gpr 9#5),
  .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 11#5) 26 63,
  .logicalImm .W32 .AND (.gpr 11#5) (.gpr 11#5) 0x03ffffff03ffffff#64]

noncomputable def mD : List Instr := [
  .addSubExt .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .UXTW 0,
  .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 8#5) 26 63,
  .logicalImm .W32 .AND (.gpr 12#5) (.gpr 8#5) 0x03ffffff03ffffff#64]

noncomputable def mF : List Instr := [
  .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 9#5) (.gpr 9#5) .LSL 2,
  .logicalImm .W32 .AND (.gpr 9#5) (.gpr 17#5) 0x03ffffff03ffffff#64,
  .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 13#5) .LSL 0]

/-- What the segment needs: `r` and `s = 5r` in the struct at `B`, `h + block` in `w8…w12`. -/
structure MulIn (V : Vw) (B : BitVec 64) (r0 r1 r2 r3 r4 a0 a1 a2 a3 a4 : Nat) : Prop where
  x20 : V.r 20#5 = B
  h8 : V.r 8#5 = BitVec.ofNat 64 a0
  h9 : V.r 9#5 = BitVec.ofNat 64 a1
  h10 : V.r 10#5 = BitVec.ofNat 64 a2
  h11 : V.r 11#5 = BitVec.ofNat 64 a3
  h12 : V.r 12#5 = BitVec.ofNat 64 a4
  m0 : V.m.read32 (at_ B 0) = BitVec.ofNat 32 r0
  m4 : V.m.read32 (at_ B 4) = BitVec.ofNat 32 r1
  m8 : V.m.read32 (at_ B 8) = BitVec.ofNat 32 r2
  m12 : V.m.read32 (at_ B 12) = BitVec.ofNat 32 r3
  m16 : V.m.read32 (at_ B 16) = BitVec.ofNat 32 r4
  m20 : V.m.read32 (at_ B 20) = BitVec.ofNat 32 (5 * r1)
  m24 : V.m.read32 (at_ B 24) = BitVec.ofNat 32 (5 * r2)
  m28 : V.m.read32 (at_ B 28) = BitVec.ofNat 32 (5 * r3)
  m32 : V.m.read32 (at_ B 32) = BitVec.ofNat 32 (5 * r4)
  rw : RwN V.m (at_ B 0) 56
  code : Code V.m
  br0 : r0 ≤ 0x3ffffff
  br1 : r1 ≤ 0x3ffff03
  br2 : r2 ≤ 0x3ffc0ff
  br3 : r3 ≤ 0x3f03fff
  br4 : r4 ≤ 0x00fffff
  ba0 : a0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 + 2 ^ 26
  ba1 : a1 < 2 ^ 27
  ba2 : a2 < 2 ^ 27
  ba3 : a3 < 2 ^ 27
  ba4 : a4 < 2 ^ 26 + 2 ^ 25

/-- The memory after the segment: the new limbs `h0…h4` at `B + 36`. -/
noncomputable def putH (m : Memory) (B : BitVec 64) (h0 h1 h2 h3 h4 : Nat) : Memory :=
  ((((m.write32 (at_ B 44) (BitVec.ofNat 32 h2)).write32 (at_ B 48) (BitVec.ofNat 32 h3)).write32
    (at_ B 52) (BitVec.ofNat 32 h4)).write32 (at_ B 36) (BitVec.ofNat 32 h0)).write32 (at_ B 40)
    (BitVec.ofNat 32 h1)

structure MulOut (V W : Vw) (B : BitVec 64) (h0 h1 h2 h3 h4 : Nat) : Prop where
  h8 : W.r 8#5 = BitVec.ofNat 64 h0
  h9 : W.r 9#5 = BitVec.ofNat 64 h1
  h10 : W.r 10#5 = BitVec.ofNat 64 h2
  h11 : W.r 11#5 = BitVec.ofNat 64 h3
  h12 : W.r 12#5 = BitVec.ofNat 64 h4
  keep : ∀ j : BitVec 5, 19 ≤ j.toNat ∨ j = 2#5 → W.r j = V.r j
  sp : W.sp = V.sp
  v : W.v = V.v
  ps : W.ps = (AddWithCarry64 (V.r 2#5) (~~~(15#64)) true).2
  m : W.m = putH V.m B h0 h1 h2 h3 h4

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyBlocks
/-!
# q772 Poly1305: the full-block loop `0x10063bc … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Limb arithmetic -/

structure L5 where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat

/-- `r` limbs are clamped. -/
structure RB (r : L5) : Prop where
  b0 : r.l0 ≤ 0x3ffffff
  b1 : r.l1 ≤ 0x3ffff03
  b2 : r.l2 ≤ 0x3ffc0ff
  b3 : r.l3 ≤ 0x3f03fff
  b4 : r.l4 ≤ 0x00fffff

/-- `h` limbs between blocks. -/
structure HB (h : L5) : Prop where
  b0 : h.l0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27
  b1 : h.l1 < 2 ^ 26
  b2 : h.l2 < 2 ^ 26
  b3 : h.l3 < 2 ^ 26
  b4 : h.l4 < 2 ^ 26

/-- `h` plus a block of four words and the `2^128` bit. -/
noncomputable def addT (h : L5) (t0 t1 t2 t3 : Nat) : L5 :=
  ⟨h.l0 + t0 % 2 ^ 26, h.l1 + (t0 / 2 ^ 26 + 2 ^ 6 * t1) % 2 ^ 26,
    h.l2 + (t1 / 2 ^ 20 + 2 ^ 12 * t2) % 2 ^ 26, h.l3 + (t2 / 2 ^ 14 + 2 ^ 18 * t3) % 2 ^ 26,
    h.l4 + t3 / 2 ^ 8 + 2 ^ 24⟩

noncomputable def mulL (r a : L5) : L5 :=
  ⟨oh0 a.l0 a.l1 a.l2 a.l3 a.l4 r.l0 r.l1 r.l2 r.l3 r.l4 (5 * r.l1) (5 * r.l2) (5 * r.l3) (5 * r.l4),
    tt1 a.l0 a.l1 a.l2 a.l3 a.l4 r.l0 r.l1 (5 * r.l1) (5 * r.l2) (5 * r.l3) (5 * r.l4) % 2 ^ 26,
    tt2 a.l0 a.l1 a.l2 a.l3 a.l4 r.l0 r.l1 r.l2 (5 * r.l1) (5 * r.l2) (5 * r.l3) (5 * r.l4) % 2 ^ 26,
    tt3 a.l0 a.l1 a.l2 a.l3 a.l4 r.l0 r.l1 r.l2 r.l3 (5 * r.l1) (5 * r.l2) (5 * r.l3) (5 * r.l4)
      % 2 ^ 26,
    tt4 a.l0 a.l1 a.l2 a.l3 a.l4 r.l0 r.l1 r.l2 r.l3 r.l4 (5 * r.l1) (5 * r.l2) (5 * r.l3) (5 * r.l4)
      % 2 ^ 26⟩

/-- Word `j` of block `i` of the message at `p`. -/
noncomputable def word4 (m : Memory) (p : BitVec 64) (i j : Nat) : Nat := (m.read32 (at_ p (16 * i + 4 * j))).toNat

noncomputable def iter (r : L5) (m : Memory) (p : BitVec 64) (h : L5) : Nat → L5
  | 0 => h
  | n + 1 =>
    let g := iter r m p h n
    mulL r (addT g (word4 m p n 0) (word4 m p n 1) (word4 m p n 2) (word4 m p n 3))

structure AB (a : L5) : Prop where
  b0 : a.l0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 + 2 ^ 26
  b1 : a.l1 < 2 ^ 27
  b2 : a.l2 < 2 ^ 27
  b3 : a.l3 < 2 ^ 27
  b4 : a.l4 < 2 ^ 26 + 2 ^ 25

/-! ## Instructions -/

/-! ## Memory -/

/-! ## The loop -/

/-- The struct memory: `r`, `5r` at `B`. -/
structure BlkMem (m : Memory) (B : BitVec 64) (r : L5) : Prop where
  bnd : B.toNat + 96 < 2 ^ 64
  rw : RwN m (at_ B 0) 56
  code : Code m
  rb : RB r
  m0 : m.read32 (at_ B 0) = BitVec.ofNat 32 r.l0
  m4 : m.read32 (at_ B 4) = BitVec.ofNat 32 r.l1
  m8 : m.read32 (at_ B 8) = BitVec.ofNat 32 r.l2
  m12 : m.read32 (at_ B 12) = BitVec.ofNat 32 r.l3
  m16 : m.read32 (at_ B 16) = BitVec.ofNat 32 r.l4
  m20 : m.read32 (at_ B 20) = BitVec.ofNat 32 (5 * r.l1)
  m24 : m.read32 (at_ B 24) = BitVec.ofNat 32 (5 * r.l2)
  m28 : m.read32 (at_ B 28) = BitVec.ofNat 32 (5 * r.l3)
  m32 : m.read32 (at_ B 32) = BitVec.ofNat 32 (5 * r.l4)

noncomputable abbrev HS (B : BitVec 64) : BitVec 64 → Prop := InRange (at_ B 36) 20

structure LoopInv (V : Vw) (B p : BitVec 64) (len : Nat) (h : L5) (m0 : Memory) : Prop where
  x19 : V.r 19#5 = p
  x2 : V.r 2#5 = BitVec.ofNat 64 len
  x20 : V.r 20#5 = B
  h8 : V.r 8#5 = BitVec.ofNat 64 h.l0
  h9 : V.r 9#5 = BitVec.ofNat 64 h.l1
  h10 : V.r 10#5 = BitVec.ofNat 64 h.l2
  h11 : V.r 11#5 = BitVec.ofNat 64 h.l3
  h12 : V.r 12#5 = BitVec.ofNat 64 h.l4
  wr : Wrote (HS B) m0 V.m

structure LoopOut (V W : Vw) (B p : BitVec 64) (h : L5) (m0 : Memory) : Prop where
  x19 : W.r 19#5 = p
  x2 : W.r 2#5 = 0#64
  keep : ∀ j : BitVec 5, 20 ≤ j.toNat → W.r j = V.r j
  sp : W.sp = V.sp
  v : W.v = V.v
  wr : Wrote (HS B) m0 W.m
  m36 : W.m.read32 (at_ B 36) = BitVec.ofNat 32 h.l0
  m40 : W.m.read32 (at_ B 40) = BitVec.ofNat 32 h.l1
  m44 : W.m.read32 (at_ B 44) = BitVec.ofNat 32 h.l2
  m48 : W.m.read32 (at_ B 48) = BitVec.ofNat 32 h.l3
  m52 : W.m.read32 (at_ B 52) = BitVec.ofNat 32 h.l4

/-- The message: readable, and away from the `h` slots. -/
structure Msg (m : Memory) (B p : BitVec 64) (len : Nat) : Prop where
  rd : ∀ j, j < len → IsReadable m (at_ p j)
  apart : ∀ j, j < len → ¬ HS B (at_ p j)

noncomputable def mE : List Instr := [
  .addSubImm .W64 .ADD (.gpr 19#5) (.gpr 19#5) 0x010#12 false,
  .addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x010#12 false,
  .logicalShift .W64 .ORR (.gpr 17#5) (.gpr 13#5) (.gpr 14#5) .LSL 32,
  .logicalImm .W32 .AND (.gpr 13#5) (.gpr 13#5) 0x03ffffff03ffffff#64,
  .logicalShift .W64 .ORR (.gpr 14#5) (.gpr 14#5) (.gpr 15#5) .LSL 32,
  .logicalShift .W64 .ORR (.gpr 15#5) (.gpr 15#5) (.gpr 16#5) .LSL 32,
  .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 13#5) .LSL 0,
  .bitfield .W64 .UBFM (.gpr 17#5) (.gpr 17#5) 26 51,
  .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 16#5) .LSR 8,
  .bitfield .W64 .UBFM (.gpr 13#5) (.gpr 14#5) 20 45,
  .bitfield .W64 .UBFM (.gpr 14#5) (.gpr 15#5) 14 39,
  .addSubShift .W32 .ADD (.gpr 9#5) (.gpr 17#5) (.gpr 9#5) .LSL 0,
  .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 13#5) (.gpr 10#5) .LSL 0,
  .moveWide .W32 .MOVZ (.gpr 13#5) 0x0100#16 16,
  .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 11#5) (.gpr 14#5) .LSL 0,
  .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 13#5) .LSL 0]

structure StepOut (V W : Vw) (B p : BitVec 64) (len : Nat) (h : L5) (m0 : Memory) : Prop where
  inv : LoopInv W B (at_ p 16) len h m0
  keep : ∀ j : BitVec 5, 20 ≤ j.toNat → W.r j = V.r j
  sp : W.sp = V.sp
  v : W.v = V.v
  m36 : W.m.read32 (at_ B 36) = BitVec.ofNat 32 h.l0
  m40 : W.m.read32 (at_ B 40) = BitVec.ofNat 32 h.l1
  m44 : W.m.read32 (at_ B 44) = BitVec.ofNat 32 h.l2
  m48 : W.m.read32 (at_ B 48) = BitVec.ofNat 32 h.l3
  m52 : W.m.read32 (at_ B 52) = BitVec.ofNat 32 h.l4

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyAcc
/-!
# q772 Poly1305: the block loop computes RFC 8439's `accumulate` (mod `2^130 - 5`)

Byte/word lemmas are copied from `Poly1305BoringsslV2.Bytes` (an older semantics).
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

namespace Q772.Poly

/-- `Σ_{j < n} g j * 256^j`. -/
noncomputable def bsum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bsum g n + g n * 256 ^ n

/-! ## RFC 8439's loop -/

noncomputable def lv (a : L5) : Nat :=
  a.l0 + 2 ^ 26 * a.l1 + 2 ^ 52 * a.l2 + 2 ^ 78 * a.l3 + 2 ^ 104 * a.l4

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyBlkCall
/-!
# q772 Poly1305: a call of the internal `poly1305_update` (`0x1006390`) on whole blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

noncomputable def setSp (V : Vw) (x : BitVec 64) : Vw := ⟨V.r, x, V.ps, V.m, V.v⟩

@[simp] theorem setSp_r (V : Vw) (x : BitVec 64) : (setSp V x).r = V.r := rfl
@[simp] theorem setSp_sp (V : Vw) (x : BitVec 64) : (setSp V x).sp = x := rfl
@[simp] theorem setSp_m (V : Vw) (x : BitVec 64) : (setSp V x).m = V.m := rfl
@[simp] theorem setSp_v (V : Vw) (x : BitVec 64) : (setSp V x).v = V.v := rfl

/-- The `0x30` bytes of stack the call uses, below `S`. -/
noncomputable abbrev Stk (S : BitVec 64) : BitVec 64 → Prop := InRange (S - 0x30#64) 48

structure CallIn (V : Vw) (B p : BitVec 64) (n : Nat) (h : L5) (r : L5) : Prop where
  x0 : V.r 0#5 = B
  x1 : V.r 1#5 = p
  x2 : V.r 2#5 = BitVec.ofNat 64 (16 * (n + 1))
  al : (V.sp &&& 0b1111#64) = 0#64
  lo : 0x30 ≤ V.sp.toNat
  stk : RwN V.m (V.sp - 0x30#64) 48
  bm : BlkMem V.m B r
  sB : ∀ i, i < 96 → ¬ Stk V.sp (at_ B i)
  sp_msg : ∀ i, i < 16 * (n + 1) → ¬ Stk V.sp (at_ p i)
  msg : Msg V.m B p (16 * (n + 1))
  m36 : V.m.read32 (at_ B 36) = BitVec.ofNat 32 h.l0
  m40 : V.m.read32 (at_ B 40) = BitVec.ofNat 32 h.l1
  m44 : V.m.read32 (at_ B 44) = BitVec.ofNat 32 h.l2
  m48 : V.m.read32 (at_ B 48) = BitVec.ofNat 32 h.l3
  m52 : V.m.read32 (at_ B 52) = BitVec.ofNat 32 h.l4
  hb : HB h

structure CallOut (V W : Vw) (B : BitVec 64) (h : L5) : Prop where
  keep : ∀ j : BitVec 5, 19 ≤ j.toNat → W.r j = V.r j
  sp : W.sp = V.sp
  v : W.v = V.v
  wr : Wrote (fun x => HS B x ∨ Stk V.sp x) V.m W.m
  m36 : W.m.read32 (at_ B 36) = BitVec.ofNat 32 h.l0
  m40 : W.m.read32 (at_ B 40) = BitVec.ofNat 32 h.l1
  m44 : W.m.read32 (at_ B 44) = BitVec.ofNat 32 h.l2
  m48 : W.m.read32 (at_ B 48) = BitVec.ofNat 32 h.l3
  m52 : W.m.read32 (at_ B 52) = BitVec.ofNat 32 h.l4

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyCopy
/-!
# q772 Poly1305: the two byte-copy loops of `CRYPTO_poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

noncomputable def setPs (V : Vw) (x : PState) : Vw := ⟨V.r, V.sp, x, V.m, V.v⟩

@[simp] theorem setPs_r (V : Vw) (x : PState) : (setPs V x).r = V.r := rfl
@[simp] theorem setPs_sp (V : Vw) (x : PState) : (setPs V x).sp = V.sp := rfl
@[simp] theorem setPs_m (V : Vw) (x : PState) : (setPs V x).m = V.m := rfl
@[simp] theorem setPs_v (V : Vw) (x : PState) : (setPs V x).v = V.v := rfl
@[simp] theorem setPs_ps (V : Vw) (x : PState) : (setPs V x).ps = x := rfl

/-- The flags of `cmp a, b`. -/
noncomputable def cmpf (a b : BitVec 64) : PState := (AddWithCarry64 a (~~~b) true).2

/-! ## Copies into the buffer -/

/-- `i` of the bytes at `src` have been copied to offset `u` of the buffer. -/
structure Copied (m0 m : Memory) (B src : BitVec 64) (u i : Nat) : Prop where
  wr : Wrote (InRange (at_ B (56 + u)) i) m0 m
  rd : ∀ j, j < i → m.read8 (at_ B (56 + u + j)) = m0.read8 (at_ src j)

structure CopyPre (m0 : Memory) (B src : BitVec 64) (u c : Nat) : Prop where
  bnd : B.toNat + 96 < 2 ^ 64
  fit : u + c ≤ 16
  rw : RwN m0 (at_ B 0) 96
  rd : ∀ j, j < c → IsReadable m0 (at_ src j)
  dis : ∀ j, j < c → ¬ InRange (at_ B 0) 96 (at_ src j)

/-! ## Loop 2: `ldrb w10, [x20, x8]; strb w10, [x9, x8]` -/

structure Tail (V W : Vw) (m : Memory) : Prop where
  keep : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 10#5 → W.r j = V.r j
  sp : W.sp = V.sp
  v : W.v = V.v
  m : W.m = m

/-! ## Loop 1: through `x10`, with `buf_used` reloaded each time -/

structure Head (V W : Vw) (m : Memory) : Prop where
  keep : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → W.r j = V.r j
  sp : W.sp = V.sp
  v : W.v = V.v
  m : W.m = m

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyMemset
/-!
# q772 Poly1305: `memset(D, 0, L)` for `1 ≤ L ≤ 14`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

noncomputable def zeroW (sz : MemWidth) (m : Memory) (a : BitVec 64) : Memory := m.writeSized sz a 0#64

structure MemsetOut (V W : Vw) (D : BitVec 64) (L : Nat) : Prop where
  keep : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 4#5 → W.r j = V.r j
  sp : W.sp = V.sp
  v : ∀ i : BitVec 5, i ≠ 0#5 → W.v i = V.v i
  wr : Wrote (InRange D L) V.m W.m
  zero : ∀ j, j < L → W.m.read8 (at_ D j) = 0#8

structure MemsetPre (V : Vw) (D ret : BitVec 64) (L : Nat) : Prop where
  x0 : V.r 0#5 = D
  x1 : V.r 1#5 = 0#64
  x2 : V.r 2#5 = BitVec.ofNat 64 L
  x30 : V.r 30#5 = ret
  rw : RwN V.m D 16
  code : Code V.m
  bnd : D.toNat + 16 < 2 ^ 64

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyUpd
/-!
# q772 Poly1305: execution of `CRYPTO_poly1305_update` (`0x100629c`), on memory
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- What the call may write: `h`, the buffer, `buf_used`; and 96 bytes of stack. -/
noncomputable abbrev FU (B S : BitVec 64) : BitVec 64 → Prop :=
  fun a => InRange (at_ B 36) 44 a ∨ InRange (S - 96#64) 96 a

structure Ctx (m0 : Memory) (B x S : BitVec 64) (n : Nat) (r : L5) : Prop where
  bm : BlkMem m0 B r
  rw : RwN m0 (at_ B 0) 96
  stk : RwN m0 (S - 96#64) 96
  xrd : ∀ j, j < n → IsReadable m0 (at_ x j)
  xB : ∀ j, j < n → ¬ InRange (at_ B 0) 96 (at_ x j)
  xS : ∀ j, j < n → ¬ InRange (S - 96#64) 96 (at_ x j)
  sB : ∀ j, j < 96 → ¬ InRange (S - 96#64) 96 (at_ B j)
  al : (S &&& 0b1111#64) = 0#64
  lo : 96 ≤ S.toNat
  nlt : n < 2 ^ 64

/-- The caller's registers saved by the prologue, at `T = S - 48`. -/
structure Saved (m : Memory) (T : BitVec 64) (g : BitVec 5 → BitVec 64) : Prop where
  s29 : m.read64 (at_ T 0) = g 29#5
  s30 : m.read64 (at_ T 8) = g 30#5
  s22 : m.read64 (at_ T 16) = g 22#5
  s21 : m.read64 (at_ T 24) = g 21#5
  s20 : m.read64 (at_ T 32) = g 20#5
  s19 : m.read64 (at_ T 40) = g 19#5

section
variable {E : Bool → State} (hR : Run E s₀) (B x S : BitVec 64) (n : Nat) (r : Bool → L5)
  (m0 : Bool → Memory) (hC : ∀ b, Ctx (m0 b) B x S n (r b)) (V0 : Bool → Vw)
  (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
  (hSS : ∀ b, S.toNat ≤ (s₀ b).sp.toNat)
include hR hC hra hSS

/-- The frame while the call runs: stack pointer, vector registers, untouched registers, the saved
registers. -/
structure Live (V : Vw) (b : Bool) : Prop where
  sp : V.sp = S - 48#64
  v : V.v = (V0 b).v
  hi : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat ≠ 29 → j.toNat ≠ 30 → V.r j = (V0 b).r j
  wr : Wrote (FU B S) (m0 b) V.m
  saved : Saved V.m (S - 48#64) (V0 b).r

structure Final (V : Vw) (b : Bool) : Prop where
  keep : ∀ j : BitVec 5, 19 ≤ j.toNat → V.r j = (V0 b).r j
  sp : V.sp = S
  v : V.v = (V0 b).v

end

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyUpd2
/-!
# q772 Poly1305: the second half of `update`, from `0x1006338`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} (hR : Run E s₀) (B x S : BitVec 64) (n : Nat) (r : Bool → L5)
  (m0 : Bool → Memory) (hC : ∀ b, Ctx (m0 b) B x S n (r b)) (V0 : Bool → Vw)
  (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
  (ret : BitVec 64) (h30 : ∀ b, (V0 b).r 30#5 = ret) (hSS : ∀ b, S.toNat ≤ (s₀ b).sp.toNat)
include hR hC hra h30 hSS

/-- What the second half does to memory, from `m`. -/
structure Out (b : Bool) (m' : Memory) (h : L5) (u : Nat) (buf : Nat → BitVec 8) : Prop where
  wr : Wrote (FU B S) (m0 b) m'
  m36 : m'.read32 (at_ B 36) = BitVec.ofNat 32 h.l0
  m40 : m'.read32 (at_ B 40) = BitVec.ofNat 32 h.l1
  m44 : m'.read32 (at_ B 44) = BitVec.ofNat 32 h.l2
  m48 : m'.read32 (at_ B 48) = BitVec.ofNat 32 h.l3
  m52 : m'.read32 (at_ B 52) = BitVec.ofNat 32 h.l4
  used : m'.read64 (at_ B 72) = BitVec.ofNat 64 u
  buf : ∀ j, j < u → m'.read8 (at_ B (56 + j)) = buf j

/-- Before the second half: `h`, `buf_used` and the buffer. -/
structure Mid (V : Vw) (b : Bool) (off len : Nat) (h : L5) (u : Nat) (buf : Nat → BitVec 8) : Prop
    extends Live B S m0 V0 V b where
  x19 : V.r 19#5 = BitVec.ofNat 64 len
  x20 : V.r 20#5 = at_ x off
  x21 : V.r 21#5 = B
  out : Out B S m0 b V.m h u buf

end

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyPart
/-!
# q772 Poly1305: the partial-block call of `poly1305_update` (from `finish`)
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

noncomputable def addT0 (h : L5) (t0 t1 t2 t3 : Nat) : L5 :=
  ⟨h.l0 + t0 % 2 ^ 26, h.l1 + (t0 / 2 ^ 26 + 2 ^ 6 * t1) % 2 ^ 26,
    h.l2 + (t1 / 2 ^ 20 + 2 ^ 12 * t2) % 2 ^ 26, h.l3 + (t2 / 2 ^ 14 + 2 ^ 18 * t3) % 2 ^ 26,
    h.l4 + t3 / 2 ^ 8⟩

structure PartIn (V : Vw) (B S ret : BitVec 64) (used : Nat) (r h : L5) : Prop where
  u1 : 1 ≤ used
  u2 : used ≤ 15
  x0 : V.r 0#5 = B
  x1 : V.r 1#5 = at_ B 56
  x2 : V.r 2#5 = BitVec.ofNat 64 used
  x30 : V.r 30#5 = ret
  sp : V.sp = S
  al : (S &&& 0b1111#64) = 0#64
  lo : 0x30 ≤ S.toNat
  stk : RwN V.m (S - 0x30#64) 48
  bm : BlkMem V.m B r
  rwB : RwN V.m (at_ B 0) 96
  sB : ∀ i, i < 96 → ¬ Stk S (at_ B i)
  m36 : V.m.read32 (at_ B 36) = BitVec.ofNat 32 h.l0
  m40 : V.m.read32 (at_ B 40) = BitVec.ofNat 32 h.l1
  m44 : V.m.read32 (at_ B 44) = BitVec.ofNat 32 h.l2
  m48 : V.m.read32 (at_ B 48) = BitVec.ofNat 32 h.l3
  m52 : V.m.read32 (at_ B 52) = BitVec.ofNat 32 h.l4
  hb : HB h

structure PartOut (V W : Vw) (B S : BitVec 64) (used : Nat) (r h h' : L5) : Prop where
  keep : ∀ j : BitVec 5, 19 ≤ j.toNat → W.r j = V.r j
  sp : W.sp = S
  v : ∀ i : BitVec 5, i ≠ 0#5 → W.v i = V.v i
  wr : Wrote (fun x => HS B x ∨ Stk S x) V.m W.m
  m36 : W.m.read32 (at_ B 36) = BitVec.ofNat 32 h'.l0
  m40 : W.m.read32 (at_ B 40) = BitVec.ofNat 32 h'.l1
  m44 : W.m.read32 (at_ B 44) = BitVec.ofNat 32 h'.l2
  m48 : W.m.read32 (at_ B 48) = BitVec.ofNat 32 h'.l3
  m52 : W.m.read32 (at_ B 52) = BitVec.ofNat 32 h'.l4
  hb : HB h'
  val : lv h' % p1305
    = lv r * (lv h + leBytesToNum (ChachaPolyCt.readBytes V.m (at_ B 56) used ++ [1#8])) % p1305

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyFinM
/-!
# q772 Poly1305: the final reduction of `finish`, on 32-bit registers
-/

open Arm64 ChachaPolyCt

namespace Q772.Poly

noncomputable abbrev m26 : BitVec 32 := 0x03ffffff#32

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyFinS
/-!
# q772 Poly1305: `sem` lemmas for the instructions of the final reduction
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

@[simp] theorem setR_ps (V : Vw) (d : BitVec 5) (x : BitVec 64) : (setR V d x).ps = V.ps := rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyFinT
/-!
# q772 Poly1305: executing the final reduction of `finish`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

structure TailIn (V : Vw) (B X T ret g19 g20 g29 : BitVec 64) (h : L5) (k0 k1 k2 k3 : BitVec 32) :
    Prop where
  x19 : V.r 19#5 = X
  x20 : V.r 20#5 = B
  sp : V.sp = T
  al : (T &&& 0b1111#64) = 0#64
  code : Code V.m
  rwB : RwN V.m (at_ B 0) 96
  rwX : RwN V.m (at_ X 0) 16
  rwT : RwN V.m (at_ T 0) 32
  m36 : V.m.read32 (at_ B 36) = BitVec.ofNat 32 h.l0
  m40 : V.m.read32 (at_ B 40) = BitVec.ofNat 32 h.l1
  m44 : V.m.read32 (at_ B 44) = BitVec.ofNat 32 h.l2
  m48 : V.m.read32 (at_ B 48) = BitVec.ofNat 32 h.l3
  m52 : V.m.read32 (at_ B 52) = BitVec.ofNat 32 h.l4
  m80 : V.m.read32 (at_ B 80) = k0
  m84 : V.m.read32 (at_ B 84) = k1
  m88 : V.m.read32 (at_ B 88) = k2
  m92 : V.m.read32 (at_ B 92) = k3
  hb : HB h
  s29 : V.m.read64 (at_ T 0) = g29
  s30 : V.m.read64 (at_ T 8) = ret
  s20 : V.m.read64 (at_ T 16) = g20
  s19 : V.m.read64 (at_ T 24) = g19
  bb : B.toNat + 96 < 2 ^ 64
  xx : X.toNat + 16 ≤ 2 ^ 64
  tt : T.toNat + 32 ≤ 2 ^ 64
  xT : ∀ i, i < 16 → ¬ InRange T 32 (at_ X i)
  xB : ∀ i, i < 16 → ¬ InRange (at_ B 0) 96 (at_ X i)
  bT : ∀ i, i < 96 → ¬ InRange T 32 (at_ B i)

/-- The 128-bit number whose bytes are the tag. -/
noncomputable def tagNum (h : L5) (k0 k1 k2 k3 : BitVec 32) : Nat :=
  lv h % (2 ^ 130 - 5) + (k0.toNat + 2 ^ 32 * k1.toNat + 2 ^ 64 * k2.toNat + 2 ^ 96 * k3.toNat)

structure TailOut (V W : Vw) (B X T ret g19 g20 g29 : BitVec 64) (N : Nat) : Prop where
  x19 : W.r 19#5 = g19
  x20 : W.r 20#5 = g20
  x29 : W.r 29#5 = g29
  x30 : W.r 30#5 = ret
  keep : ∀ j : BitVec 5, 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → W.r j = V.r j
  sp : W.sp = T + 32#64
  v : W.v = V.v
  wr : Wrote (fun x => InRange (at_ B 36) 20 x ∨ InRange X 16 x) V.m W.m
  w0 : W.m.read32 (at_ X 0) = BitVec.ofNat 32 (N % 2 ^ 32)
  w1 : W.m.read32 (at_ X 4) = BitVec.ofNat 32 (N / 2 ^ 32 % 2 ^ 32)
  w2 : W.m.read32 (at_ X 8) = BitVec.ofNat 32 (N / 2 ^ 64 % 2 ^ 32)
  w3 : W.m.read32 (at_ X 12) = BitVec.ofNat 32 (N / 2 ^ 96 % 2 ^ 32)

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyUpd3
/-!
# q772 Poly1305: all of `CRYPTO_poly1305_update`, on memory
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The call: `x0 = q`, `x1 = x`, `x2 = n`. -/
structure Entry (V : Vw) (q x S : BitVec 64) (n u : Nat) (h : L5) : Prop where
  x0 : V.r 0#5 = q
  x1 : V.r 1#5 = x
  x2 : V.r 2#5 = BitVec.ofNat 64 n
  sp : V.sp = S
  ult : u < 16
  hb : HB h
  m36 : V.m.read32 (at_ (at_ q (off q)) 36) = BitVec.ofNat 32 h.l0
  m40 : V.m.read32 (at_ (at_ q (off q)) 40) = BitVec.ofNat 32 h.l1
  m44 : V.m.read32 (at_ (at_ q (off q)) 44) = BitVec.ofNat 32 h.l2
  m48 : V.m.read32 (at_ (at_ q (off q)) 48) = BitVec.ofNat 32 h.l3
  m52 : V.m.read32 (at_ (at_ q (off q)) 52) = BitVec.ofNat 32 h.l4
  used : V.m.read64 (at_ (at_ q (off q)) 72) = BitVec.ofNat 64 u

/-- The bytes not yet absorbed, followed by the input. -/
noncomputable def stream (m : Memory) (B x : BitVec 64) (u n : Nat) : List (BitVec 8) :=
  ChachaPolyCt.readBytes m (at_ B 56) u ++ ChachaPolyCt.readBytes m x n

/-- What `update` does to the struct. -/
noncomputable def Upd (B x S : BitVec 64) (n u : Nat) (r : L5) (h : L5) (m0 m' : Memory) : Prop :=
  ∃ h' : L5, HB h' ∧
    Wrote (FU B S) m0 m' ∧
    m'.read32 (at_ B 36) = BitVec.ofNat 32 h'.l0 ∧ m'.read32 (at_ B 40) = BitVec.ofNat 32 h'.l1 ∧
    m'.read32 (at_ B 44) = BitVec.ofNat 32 h'.l2 ∧ m'.read32 (at_ B 48) = BitVec.ofNat 32 h'.l3 ∧
    m'.read32 (at_ B 52) = BitVec.ofNat 32 h'.l4 ∧
    m'.read64 (at_ B 72) = BitVec.ofNat 64 ((u + n) % 16) ∧
    ChachaPolyCt.readBytes m' (at_ B 56) ((u + n) % 16)
      = (stream m0 B x u n).drop ((u + n) / 16 * 16) ∧
    lv h' % p1305
      = accumulate (lv r) (lv h) ((stream m0 B x u n).take ((u + n) / 16 * 16)) % p1305

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyUpdC
/-!
# q772 Poly1305: the contract of `CRYPTO_poly1305_update` for `Rep`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

/-- The `r` and `h` limbs in memory. -/
noncomputable def rOf (m : Memory) (B : BitVec 64) : L5 :=
  ⟨(m.read32 (at_ B 0)).toNat, (m.read32 (at_ B 4)).toNat, (m.read32 (at_ B 8)).toNat,
    (m.read32 (at_ B 12)).toNat, (m.read32 (at_ B 16)).toNat⟩

noncomputable def hOf (m : Memory) (B : BitVec 64) : L5 :=
  ⟨(m.read32 (at_ B 36)).toNat, (m.read32 (at_ B 40)).toNat, (m.read32 (at_ B 44)).toNat,
    (m.read32 (at_ B 48)).toNat, (m.read32 (at_ B 52)).toNat⟩

/-- What `Rep` says about the memory. -/
structure MemRep (m : Memory) (q : BitVec 64) (key msg : List (BitVec 8)) : Prop where
  klen : key.length = 32
  br : RB (rOf m (at_ q (off q)))
  s1 : (m.read32 (at_ (at_ q (off q)) 20)).toNat = 5 * (rOf m (at_ q (off q))).l1
  s2 : (m.read32 (at_ (at_ q (off q)) 24)).toNat = 5 * (rOf m (at_ q (off q))).l2
  s3 : (m.read32 (at_ (at_ q (off q)) 28)).toNat = 5 * (rOf m (at_ q (off q))).l3
  s4 : (m.read32 (at_ (at_ q (off q)) 32)).toNat = 5 * (rOf m (at_ q (off q))).l4
  hb : HB (hOf m (at_ q (off q)))
  rv : lv (rOf m (at_ q (off q))) = clamp (leBytesToNum (key.take 16))
  used : (m.read64 (at_ (at_ q (off q)) 72)).toNat = msg.length % 16
  buf : ChachaPolyCt.readBytes m (at_ (at_ q (off q)) 56) (msg.length % 16)
    = msg.drop (msg.length / 16 * 16)
  tail : ChachaPolyCt.readBytes m (at_ (at_ q (off q)) 80) 16 = key.drop 16
  acc : lv (hOf m (at_ q (off q))) % p1305
    = accumulate (clamp (leBytesToNum (key.take 16))) 0 (msg.take (msg.length / 16 * 16)) % p1305

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyFin
/-!
# q772 Poly1305: `CRYPTO_poly1305_finish`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

structure FinIn (V : Vw) (B X S ret : BitVec 64) (q : BitVec 64) (u : Nat) (r h : L5) : Prop where
  x0 : V.r 0#5 = q
  qB : q + BitVec.ofNat 64 (off q) = B
  x1 : V.r 1#5 = X
  x30 : V.r 30#5 = ret
  sp : V.sp = S
  al : (S &&& 0b1111#64) = 0#64
  lo : 80 ≤ S.toNat
  ult : u < 16
  used : V.m.read64 (at_ B 72) = BitVec.ofNat 64 u
  bm : BlkMem V.m B r
  rwB : RwN V.m (at_ B 0) 96
  rwX : RwN V.m (at_ X 0) 16
  stk : RwN V.m (S - 80#64) 80
  xx : X.toNat + 16 ≤ 2 ^ 64
  xS : ∀ i, i < 16 → ¬ InRange (S - 80#64) 80 (at_ X i)
  bS : ∀ i, i < 96 → ¬ InRange (S - 80#64) 80 (at_ B i)
  xB : ∀ i, i < 16 → ¬ InRange (at_ B 0) 96 (at_ X i)
  m36 : V.m.read32 (at_ B 36) = BitVec.ofNat 32 h.l0
  m40 : V.m.read32 (at_ B 40) = BitVec.ofNat 32 h.l1
  m44 : V.m.read32 (at_ B 44) = BitVec.ofNat 32 h.l2
  m48 : V.m.read32 (at_ B 48) = BitVec.ofNat 32 h.l3
  m52 : V.m.read32 (at_ B 52) = BitVec.ofNat 32 h.l4
  hb : HB h

noncomputable abbrev FS (B X S : BitVec 64) : BitVec 64 → Prop :=
  fun x => InRange (at_ B 36) 20 x ∨ InRange X 16 x ∨ InRange (S - 80#64) 80 x

/-- The accumulator after the buffered bytes. -/
noncomputable def lastH (m : Memory) (B : BitVec 64) (u : Nat) (r h h' : L5) : Prop :=
  lv h' % p1305 = (if u = 0 then lv h
    else lv r * (lv h + leBytesToNum (ChachaPolyCt.readBytes m (at_ B 56) u ++ [1#8]))) % p1305

structure FinOut (V W : Vw) (B X S : BitVec 64) (N : Nat) : Prop where
  keep : ∀ j : BitVec 5, 19 ≤ j.toNat → W.r j = V.r j
  sp : W.sp = S
  v : ∀ i : BitVec 5, i ≠ 0#5 → W.v i = V.v i
  wr : Wrote (FS B X S) V.m W.m
  w0 : W.m.read32 (at_ X 0) = BitVec.ofNat 32 (N % 2 ^ 32)
  w1 : W.m.read32 (at_ X 4) = BitVec.ofNat 32 (N / 2 ^ 32 % 2 ^ 32)
  w2 : W.m.read32 (at_ X 8) = BitVec.ofNat 32 (N / 2 ^ 64 % 2 ^ 32)
  w3 : W.m.read32 (at_ X 12) = BitVec.ofNat 32 (N / 2 ^ 96 % 2 ^ 32)

end Q772.Poly
end

section
-- module Solutions.Q809L.Q783.ChNohwBase
/-!
# q783 `ChaCha20_ctr32_nohw`: instruction steps in the `Vw`/`mk` style
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only instructions as data -/

/-- The register-only instruction shapes of the function. -/
inductive Op where
  | movw (d m : BitVec 5)
  | lsr32 (d n : BitVec 5)
  | movz (d : BitVec 5) (imm : BitVec 16)
  | addi (d n : BitVec 5) (imm : BitVec 12)
  | subi (d n : BitVec 5) (imm : BitVec 12)
  | add32 (d n m : BitVec 5)
  | addLsr (d n m : BitVec 5)
  | addLsl (d n m : BitVec 5)
  | add64 (d n m : BitVec 5)
  | eor64 (d n m : BitVec 5)
  | eor32 (d n m : BitVec 5)
  | neg (d m : BitVec 5)
  | addSp (d m : BitVec 5)
  | nop

noncomputable def Op.instr : Op → Instr
  | .movw d m => .logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0
  | .lsr32 d n => .bitfield .W64 .UBFM (.gpr d) (.gpr n) 32 63
  | .movz d imm => .moveWide .W64 .MOVZ (.gpr d) imm 0
  | .addi d n imm => .addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false
  | .subi d n imm => .addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false
  | .add32 d n m => .addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0
  | .addLsr d n m => .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSR 32
  | .addLsl d n m => .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 32
  | .add64 d n m => .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0
  | .eor64 d n m => .logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0
  | .eor32 d n m => .logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0
  | .neg d m => .addSubShift .W64 .SUB (.gpr d) .xzr (.gpr m) .LSL 0
  | .addSp d m => .addSubExt .W64 .ADD (.gpr d) .sp (.gpr m) .UXTX 0
  | .nop => .nop

noncomputable def Op.f : Op → Vw → Vw
  | .movw d m, V => setR V d (zx (lo32 (V.r m)))
  | .lsr32 d n, V => setR V d (V.r n >>> 32)
  | .movz d imm, V => setR V d (imm.zeroExtend 64)
  | .addi d n imm, V => setR V d (V.r n + imm.zeroExtend 64)
  | .subi d n imm, V => setR V d (V.r n - imm.zeroExtend 64)
  | .add32 d n m, V => setR V d (zx (lo32 (V.r n) + lo32 (V.r m)))
  | .addLsr d n m, V => setR V d (V.r n + (V.r m >>> 32))
  | .addLsl d n m, V => setR V d (V.r n + (V.r m <<< 32))
  | .add64 d n m, V => setR V d (V.r n + V.r m)
  | .eor64 d n m, V => setR V d (V.r n ^^^ V.r m)
  | .eor32 d n m, V => setR V d (zx (lo32 (V.r n) ^^^ lo32 (V.r m)))
  | .neg d m, V => setR V d (0#64 - V.r m)
  | .addSp d m, V => setR V d (V.sp + V.r m)
  | .nop, V => V

noncomputable def Op.ok : Op → Bool
  | .movw d m => d != 31#5 && m != 31#5
  | .lsr32 d n => d != 31#5 && n != 31#5
  | .movz d _ => d != 31#5
  | .addi d n _ => d != 31#5 && n != 31#5
  | .subi d n _ => d != 31#5 && n != 31#5
  | .add32 d n m => d != 31#5 && n != 31#5 && m != 31#5
  | .addLsr d n m => d != 31#5 && n != 31#5 && m != 31#5
  | .addLsl d n m => d != 31#5 && n != 31#5 && m != 31#5
  | .add64 d n m => d != 31#5 && n != 31#5 && m != 31#5
  | .eor64 d n m => d != 31#5 && n != 31#5 && m != 31#5
  | .eor32 d n m => d != 31#5 && n != 31#5 && m != 31#5
  | .neg d m => d != 31#5 && m != 31#5
  | .addSp d m => d != 31#5 && m != 31#5
  | .nop => true

/-! ## Memory instructions -/

/-! ## Other register and control instructions -/

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwRound
/-!
# q783 `ChaCha20_ctr32_nohw`: the ten double rounds (`0x1009060 .. 0x10091e4`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The return address is none of the function's instructions. -/
noncomputable def RaOut (s₀ : Bool → State) : Prop :=
  ∀ pc : BitVec 64, 0x1008fe0 ≤ pc.toNat → pc.toNat < 0x1009360 → ∀ b, pc ≠ (s₀ b).regs.read 30

/-- The registers of the sixteen state words. -/
noncomputable def wregs : List (BitVec 5) := [5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5,
  17#5, 19#5, 20#5, 21#5]

noncomputable def nv (r : BitVec 5 → BitVec 64) : List (BitVec 32) := nvec (fun j => lo32 (r j))

/-- After `c` double rounds from `V`. -/
structure RDone (V : Vw) (c : Nat) (T : Vw) : Prop where
  x4 : T.r 4#5 = 0#64
  vec : nv T.r = Q772.iter c (nv V.r)
  zx : ∀ j ∈ wregs, T.r j = zx (lo32 (T.r j))
  oth : ∀ j, j ∉ wregs → j ≠ 4#5 → T.r j = V.r j
  sp : T.sp = V.sp
  m : T.m = V.m
  ps : T.ps = V.ps
  v : T.v = V.v

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwSpec
/-!
# q783 `ChaCha20_ctr32_nohw`: words, bytes and the RFC 8439 encryption
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

/-- Two words as a doubleword, `a` in the low half. -/
noncomputable def pk (a b : BitVec 32) : BitVec 64 := b ++ a

noncomputable def le4 (w : BitVec 32) : List (BitVec 8) := (List.range 4).map fun i => w.extractLsb' (8 * i) 8

/-! ## The encryption, one block at a time -/

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwEpi
/-!
# q783 `ChaCha20_ctr32_nohw`: the context, the frame and the two epilogues
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

/-- The facts about the two entry states the code relies on: `F` is the lowest byte of the
160-byte frame (`F + 160` the entry `sp`), the buffers. -/
structure Cx (E : Bool → State) (F lo out inp : BitVec 64) (n : Nat) : Prop where
  hR : Run E E
  ra : RaOut E
  r30 : ∀ b, (E b).regs.read 30#5 = (E false).regs.read 30#5
  sp : ∀ b, (E b).sp = F + 160#64
  fal : (F &&& 0b1111#64) = 0#64
  fsz : F.toNat + 160 < 2 ^ 64
  stk : ∀ c, c < 160 → stackBelow lo (F + 160#64) (F + BitVec.ofNat 64 c)
  srw : ∀ b a, stackBelow lo (F + 160#64) a → IsRw (E b).mem a
  code : ∀ b, Code (E b).mem
  on : out.toNat + n ≤ 2 ^ 64
  inn : inp.toNat + n ≤ 2 ^ 64
  hn : n < 2 ^ 64
  rwo : ∀ b a, InBuf (out, n) a → IsRw (E b).mem a
  rdi : ∀ b a, InBuf (inp, n) a → IsReadable (E b).mem a
  nso : ∀ a, InBuf (out, n) a → ¬ stackBelow lo (F + 160#64) a
  nsi : ∀ a, InBuf (inp, n) a → ¬ stackBelow lo (F + 160#64) a
  sod : SameOrDisjoint (out, n) (inp, n)

/-- The bytes the call may write. -/
noncomputable def Ar (F lo out : BitVec 64) (n : Nat) (a : BitVec 64) : Prop :=
  InBuf (out, n) a ∨ stackBelow lo (F + 160#64) a

/-- The saved registers: `x29, x30, x19, ..., x28` at `F + 64 + 8q`. -/
noncomputable def sav (E : State) (q : Nat) : BitVec 64 :=
  if q = 0 then E.regs.read 29#5 else if q = 1 then E.regs.read 30#5
  else E.regs.read (BitVec.ofNat 5 (17 + q))

/-- The frame as the code keeps it. -/
structure Frm (E : State) (F lo out : BitVec 64) (n : Nat) (V : Vw) : Prop where
  x29 : V.r 29#5 = F + 64#64
  sp : V.sp = F
  sv : ∀ q, q < 12 → V.m.read64 (F + BitVec.ofNat 64 (64 + 8 * q)) = sav E q
  r31 : V.r 31#5 = E.regs.read 31#5
  v : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat ≤ 15 → V.v j = E.vregs.read j
  w : Wrote (Ar F lo out n) E.mem V.m

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- The epilogue (at `0x100929c` and at `0x1009330`). -/
noncomputable def epiL : List Instr := [
  .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0x10#64),
  .addSubImm .W64 .ADD .sp .sp 0x40#12 false,
  .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset (.gpr 29#5) 0x20#64),
  .ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset (.gpr 29#5) 0x30#64),
  .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset (.gpr 29#5) 0x40#64),
  .ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset (.gpr 29#5) 0x50#64),
  .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x60#64),
  .ret (.gpr 30#5)]

end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwTail
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: the loop invariants and the tail (`0x10092c4`)

Both are stated on register and stack contents only (`LH`, `TL`), so the NEON function, which
branches to `0x1009018` (at `0x100ab34`) and to `0x10092c4` (at `0x10098d0`), can reuse them.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}


/-- Doubleword `q` of a list of state words: words `2q` (low half) and `2q+1`. -/
noncomputable def sw (S : List (BitVec 32)) (q : Nat) : BitVec 64 := pk (S.getD (2 * q) 0) (S.getD (2 * q + 1) 0)

/-- The registers holding the input state: `x22, ..., x28, x30`. -/
noncomputable def sreg : List (BitVec 5) := [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 30#5]

/-- The register pairs holding the keystream before the final merges. -/
noncomputable def kra : List (BitVec 5) := [5#5, 7#5, 9#5, 11#5, 13#5, 15#5, 17#5, 20#5]
noncomputable def krb : List (BitVec 5) := [6#5, 8#5, 10#5, 12#5, 14#5, 16#5, 19#5, 21#5]

/-- The keystream words of block counter `c`. -/
noncomputable def ks (key nonce : List (BitVec 8)) (c : BitVec 32) : List (BitVec 32) :=
  List.zipWith (· + ·) (Q772.iter 10 (initState key c nonce)) (initState key c nonce)

/-- What the block loop and the tail share: the frame, the buffers, the bytes done so far. -/
structure Sh (E : State) (F lo out inp : BitVec 64) (n : Nat) (key nonce P : List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V : Vw) : Prop where
  frm : Frm E F lo out n V
  x0 : V.r 0#5 = out + BitVec.ofNat 64 (64 * i)
  x1 : V.r 1#5 = inp + BitVec.ofNat 64 (64 * i)
  lt : 64 * i < n
  plen : P.length = n
  nw : ctr.toNat + (n + 63) / 64 ≤ 2 ^ 32
  outm : readBytes V.m out (64 * i) = (chacha20Encrypt key ctr nonce P).take (64 * i)
  inm : readBytes V.m (inp + BitVec.ofNat 64 (64 * i)) (n - 64 * i) = P.drop (64 * i)

/-- At the block-loop head `0x1009018`, before block `i`: `x2` the bytes left, `x22..x28, x30`
the input state of block `i`. -/
structure LH (E : State) (F lo out inp : BitVec 64) (n : Nat) (key nonce P : List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V : Vw) : Prop where
  sh : Sh E F lo out inp n key nonce P ctr i V
  x2 : V.r 2#5 = BitVec.ofNat 64 (n - 64 * i)
  st : ∀ q (h : q < 8), V.r (sreg[q]'(by simp [sreg]; omega)) = sw (initState key (ctr + BitVec.ofNat 32 i) nonce) q

/-- At the tail `0x10092c4`, block `i` the last and partial (`n - 64 i < 64` bytes): `x2` the bytes
left, the register pairs `kra q, krb q` holding the keystream doubleword `q` as
`x_a + (x_b << 32)`. -/
structure TL (E : State) (F lo out inp : BitVec 64) (n : Nat) (key nonce P : List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V : Vw) : Prop where
  sh : Sh E F lo out inp n key nonce P ctr i V
  x2 : V.r 2#5 = BitVec.ofNat 64 (n - 64 * i)
  last : n - 64 * i < 64
  ks : ∀ q (h : q < 8), V.r (kra[q]'(by simp [kra]; omega)) + (V.r (krb[q]'(by simp [krb]; omega)) <<< 32)
    = sw (ks key nonce (ctr + BitVec.ofNat 32 i)) q


/-- The block-loop setup (`0x1009018 .. 0x1009058`). -/
noncomputable def setupL : List Op := [.movw 5#5 22#5, .lsr32 6#5 22#5, .movw 7#5 23#5, .lsr32 8#5 23#5,
  .movw 9#5 24#5, .lsr32 10#5 24#5, .movw 11#5 25#5, .lsr32 12#5 25#5, .movw 13#5 26#5,
  .lsr32 14#5 26#5, .movw 15#5 27#5, .lsr32 16#5 27#5, .movw 17#5 28#5, .lsr32 19#5 28#5,
  .movw 20#5 30#5, .lsr32 21#5 30#5, .movz 4#5 0x000a#16]

/-- The final additions (`0x10091e8 .. 0x1009224`). -/
noncomputable def seg2L : List Op := [.add32 5#5 5#5 22#5, .addLsr 6#5 6#5 22#5, .add32 7#5 7#5 23#5,
  .addLsr 8#5 8#5 23#5, .add32 9#5 9#5 24#5, .addLsr 10#5 10#5 24#5, .add32 11#5 11#5 25#5,
  .addLsr 12#5 12#5 25#5, .add32 13#5 13#5 26#5, .addLsr 14#5 14#5 26#5, .add32 15#5 15#5 27#5,
  .addLsr 16#5 16#5 27#5, .add32 17#5 17#5 28#5, .addLsr 19#5 19#5 28#5, .add32 20#5 20#5 30#5,
  .addLsr 21#5 21#5 30#5]

/-- The goal at the end of the call. -/
noncomputable def Fin (E : Bool → State) (F lo out : BitVec 64) (n : Nat) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (T : Bool → State) : Prop :=
  ∀ b, Ret (Ar F lo out n) (E b) (T b) ∧ readBytes (T b).mem out n = chacha20Encrypt (key b) ctr (nonce b) (P b)

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- The eight doubleword addresses of a 64-byte block, in the form the code reaches them. -/
noncomputable def adr (A : BitVec 64) (j : Nat) : BitVec 64 :=
  match j with
  | 0 => A | 1 => A + 8#64 | 2 => A + BitVec.ofNat 64 16 | 3 => A + BitVec.ofNat 64 16 + 8#64
  | 4 => A + BitVec.ofNat 64 32 | 5 => A + BitVec.ofNat 64 32 + 8#64 | 6 => A + BitVec.ofNat 64 48
  | _ => A + BitVec.ofNat 64 48 + 8#64

/-- The memory after the first `k` stores of a full block. -/
noncomputable def wpre (m : Memory) (O : BitVec 64) (D : Nat → BitVec 64) : Nat → Memory
  | 0 => m
  | k + 1 => (wpre m O D k).write64 (adr O k) (D k)

/-- The memory after the eight stores of a full block. -/
noncomputable def wblk (m : Memory) (O : BitVec 64) (D : Nat → BitVec 64) : Memory :=
  (((((((m.write64 (adr O 0) (D 0)).write64 (adr O 1) (D 1)).write64 (adr O 2) (D 2)).write64 (adr O 3) (D 3)).write64
    (adr O 4) (D 4)).write64 (adr O 5) (D 5)).write64 (adr O 6) (D 6)).write64 (adr O 7) (D 7)

/-- The memory after `j` bytes of the tail's byte loop: output byte `O + j'` gets input byte
`I + j'` xor keystream byte `K + j'`. -/
noncomputable def tm (m0 : Memory) (O I K : BitVec 64) : Nat → Memory
  | 0 => m0
  | j + 1 => (tm m0 O I K j).write8 (O + BitVec.ofNat 64 j)
      ((tm m0 O I K j).read8 (I + BitVec.ofNat 64 j) ^^^ (tm m0 O I K j).read8 (K + BitVec.ofNat 64 j))


end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwPro
/-!
# q783 `ChaCha20_ctr32_nohw`: the prologue (`0x1008fe0 .. 0x1009014`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

noncomputable def sigL : List (BitVec 8) := (List.range 16).map fun i => scriptElfAt (0x440 + i)

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChWrapExec
/-!
# q783: lockstep execution across calls (two traces related by `ctTraceEquiv`)

`Reach2 k s₀ S Q`: as q772's `Reach`, but the two runs may have different traces, related by
`ctTraceEquiv`. A segment of code inside the caller's frame is executed with q772's `Reach`
against a *fake* stop state `fk S tpc` (the start state with `x30 := tpc`), which stops at the
segment's end `tpc` (`Reach2.seg`); a callee is crossed with its `CtCallOut` (`Reach2.call`).
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

/-- `RunTo` without the condition on the last state. -/
inductive Path (prog : Program) (stop : State → Prop) : State → State → List Effect → Prop where
  | refl (s : State) : Path prog stop s s []
  | step {s₁ s₂ s₃ : State} {tr : List Effect}
      (hcont : ¬ stop s₁) (hstep : Step prog s₁ s₂) (hrest : Path prog stop s₂ s₃ tr) :
      Path prog stop s₁ s₃ (stepEffects prog s₁ s₂ ++ tr)

/-- Lockstep execution of two runs, with traces related by `ctTraceEquiv`. -/
noncomputable def Reach2 (k : State → State) (s₀ S : Bool → State) (Q : (Bool → State) → Prop) : Prop :=
  (∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat) →
  ∃ (tr : Bool → List Effect) (S' : Bool → State), (∀ b, Runs k (s₀ b) (S b) (S' b) (tr b)) ∧
    ctTraceEquiv (tr false) (tr true) ∧ Q S'

variable {k : State → State} {s₀ S T : Bool → State} {Q : (Bool → State) → Prop}

/-- The fake stop state of a segment ending at `tpc`. -/
noncomputable def fk (S : Bool → State) (tpc : BitVec 64) : Bool → State :=
  fun b => { S b with regs := (S b).regs.write 30 tpc }

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapInv
/-!
# q783: the invariant of `CRYPTO_chacha_20`'s frame between instructions and calls

`sp0` is the entry stack pointer, the frame is `[sp0 - 0x70, sp0)`: the key copy at `sp0 - 0x70`
(32 bytes), the counter block at `sp0 - 0x50` (16 bytes: the counter word, then the nonce copy at
`sp0 - 0x4c`), the saved registers at `sp0 - 0x40` (x29, x30, x24, x23, x22, x21, x20, x19).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

/-- Registers above `x24` other than `x29`, `x30` unchanged. -/
noncomputable def HiKeep (r r' : RegFile) : Prop :=
  ∀ i : BitVec 5, 24 < i.toNat → i.toNat ≠ 29 → i.toNat ≠ 30 → r'.read i = r.read i

variable (p : PlainArgs ChArgs) (sp0 : BitVec 64)

/-- The secrets in the frame: as after the call, and also the registers up to `x24`, `x29`,
`x30` (which the frame restores from its save slots). -/
noncomputable def Sloop : Secrets where
  regs i := i.toNat ≤ 24 ∨ i.toNat = 29 ∨ i.toNat = 30 ∨ p.sec.regs i
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ InBuf (p.arg.out, p.arg.n) a ∨ stackBelow p.stackLo sp0 a

/-- The secrets a callee is entered with: `Sloop` with the argument registers and `x30` public. -/
noncomputable def calleeSec : Secrets :=
  { Sloop p sp0 with regs := fun i => (Sloop p sp0).regs i ∧ 5 ≤ i.toNat ∧ i.toNat ≠ 30 }

/-- What the call may write. -/
noncomputable def Foot (a : BitVec 64) : Prop := InBuf (p.arg.out, p.arg.n) a ∨ stackBelow p.stackLo sp0 a

/-- The save slots hold the entry registers. -/
noncomputable def SaveOk (E : State) (m : Memory) : Prop :=
  m.read64 (sp0 - 0x40#64) = E.regs.read 29 ∧ m.read64 (sp0 - 0x38#64) = E.regs.read 30 ∧
  m.read64 (sp0 - 0x30#64) = E.regs.read 24 ∧ m.read64 (sp0 - 0x28#64) = E.regs.read 23 ∧
  m.read64 (sp0 - 0x20#64) = E.regs.read 22 ∧ m.read64 (sp0 - 0x18#64) = E.regs.read 21 ∧
  m.read64 (sp0 - 0x10#64) = E.regs.read 20 ∧ m.read64 (sp0 - 0x8#64) = E.regs.read 19

/-- The ChaCha20 output of the first `off` input bytes. -/
noncomputable def outSoFar (E : State) (off : Nat) : Bytes :=
  chacha20Encrypt (readBytes E.mem p.arg.key 32) p.arg.ctr (readBytes E.mem p.arg.nonce 12)
    (readBytes E.mem p.arg.inp off)

/-- What holds of the entry states. -/
structure Ctx (E : Bool → State) (ra : BitVec 64) : Prop where
  run : ∀ b, (E b).status = .Running
  dit : ∀ b, (E b).dit = true
  img : ∀ b, ImageLoaded (E b)
  pc : ∀ b, (E b).pc = chacha20Addr
  sp : ∀ b, (E b).sp = sp0
  hra : ∀ b, (E b).regs.read 30 = ra
  ras : ra ∈ returnSites chacha20Addr
  pre : ∀ b, PlainPre p.sec p.stackLo (chShape p) (E b)
  ctr : ∀ b, ((E b).regs.read 5).setWidth 32 = p.arg.ctr
  sod : SameOrDisjoint (p.arg.out, p.arg.n) (p.arg.inp, p.arg.n)
  low : LowEq p.sec (E false) (E true)
  al : sp0.toNat % 16 = 0
  env : ∀ b, EnvOk (E b)

/-- The invariant at a cut point inside the frame, `off` bytes done, the key read from `keyp`. -/
structure Inv (E X : Bool → State) (keyp : BitVec 64) (off : Nat) : Prop where
  run : ∀ b, (X b).status = .Running
  dit : ∀ b, (X b).dit = true
  sp : ∀ b, (X b).sp = sp0 - 0x70#64
  wr : ∀ b, Wrote (Foot p sp0) (E b).mem (X b).mem
  os : ∀ b, (X b).os = (E b).os
  tp : ∀ b, (X b).tpidrEl0 = (E b).tpidrEl0
  hi : ∀ b (i : BitVec 5), 24 < i.toNat → i.toNat < 29 → (X b).regs.read i = (E b).regs.read i
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((X b).vregs.read i).extractLsb' 0 64 = ((E b).vregs.read i).extractLsb' 0 64
  save : ∀ b, SaveOk sp0 (E b) (X b).mem
  r29 : ∀ b, (X b).regs.read 29 = sp0 - 0x40#64
  r19 : ∀ b, (X b).regs.read 19 = keyp
  nc : ∀ b, readBytes (X b).mem (sp0 - 0x4c#64) 12 = readBytes (E b).mem p.arg.nonce 12
  key : ∀ b, BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
    readBytes (X b).mem keyp 32 = readBytes (E b).mem p.arg.key 32
  inp : ∀ b, readBytes (X b).mem (p.arg.inp + BitVec.ofNat 64 off) (p.arg.n - off) =
    readBytes (E b).mem (p.arg.inp + BitVec.ofNat 64 off) (p.arg.n - off)
  outp : ∀ b, BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
    readBytes (X b).mem p.arg.out off = outSoFar p (E b) off
  keyp : keyp = p.arg.key ∨ keyp = sp0 - 0x70#64
  low : LowEq (Sloop p sp0) (X false) (X true)
  off : off ≤ p.arg.n

/-- Facts of the entry states, unpacked. -/
structure Facts (E : Bool → State) : Prop where
  hn : p.arg.n < 2 ^ 64
  outB : p.arg.out.toNat + p.arg.n ≤ 2 ^ 64
  inpB : p.arg.inp.toNat + p.arg.n ≤ 2 ^ 64
  keyB : p.arg.key.toNat + 32 ≤ 2 ^ 64
  lo : p.stackLo.toNat + 2048 ≤ sp0.toNat
  nsOut : ∀ a, InBuf (p.arg.out, p.arg.n) a → ¬ stackBelow p.stackLo sp0 a
  nsInp : ∀ a, InBuf (p.arg.inp, p.arg.n) a → ¬ stackBelow p.stackLo sp0 a
  nsKey : ∀ a, InBuf (p.arg.key, 32) a → ¬ stackBelow p.stackLo sp0 a
  rdInp : ∀ b a, InBuf (p.arg.inp, p.arg.n) a → IsReadable (E b).mem a
  rdKey : ∀ b a, InBuf (p.arg.key, 32) a → IsReadable (E b).mem a
  rdNonce : ∀ b a, InBuf (p.arg.nonce, 12) a → IsReadable (E b).mem a
  rwOut : ∀ b a, InBuf (p.arg.out, p.arg.n) a → IsRw (E b).mem a
  gotOut : ∀ a, InBuf (p.arg.out, p.arg.n) a → ¬ FrozenStatic a
  stk : ∀ b a, stackBelow p.stackLo sp0 a → IsRw (E b).mem a ∧ ¬ InImage a
  sp48 : sp0.toNat ≤ 2 ^ 48
  x0 : ∀ b, (E b).regs.read 0 = p.arg.out
  x1 : ∀ b, (E b).regs.read 1 = p.arg.inp
  x2 : ∀ b, (E b).regs.read 2 = len64 p.arg.n
  x3 : ∀ b, (E b).regs.read 3 = p.arg.key
  x4 : ∀ b, (E b).regs.read 4 = p.arg.nonce
  sec : ∀ i : BitVec 5, i.toNat < 6 → ¬ p.sec.regs i
  sec30 : ¬ p.sec.regs 30

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapCall
/-!
# q783: one chunk, a call of `ChaCha20_ctr32_nohw` or `ChaCha20_ctr32_neon`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

/-- Frame bytes other than the counter word are kept. -/
noncomputable def FrameKept (sp0 : BitVec 64) (m m' : Memory) : Prop :=
  ∀ a : BitVec 64, sp0.toNat - 0x70 ≤ a.toNat → a.toNat < sp0.toNat →
    ¬ (sp0.toNat - 0x50 ≤ a.toNat ∧ a.toNat < sp0.toNat - 0x4c) → m'.read8 a = m.read8 a

/-- The callee's public arguments for a chunk. -/
noncomputable def cq (p : PlainArgs ChArgs) (sp0 keyp : BitVec 64) (off c : Nat) (cw : BitVec 32) :
    PlainArgs ChArgs :=
  ⟨calleeSec p sp0, p.stackLo,
    ⟨p.arg.out + BitVec.ofNat 64 off, p.arg.inp + BitVec.ofNat 64 off, c, keyp, sp0 - 0x50#64, cw⟩⟩

/-- The callee's contract (`ctr32Nohw` with `X n := 0 < n`, `ctr32Neon` with `X n := 192 ≤ n`). -/
noncomputable def CalleeOk (k : State → State) (entry : BitVec 64) (X : Nat → Prop) : Prop :=
  PlainCall (kernelProgram k) entry ctrShape
    (fun p s => X p.arg.n ∧ p.arg.ctr.toNat + (p.arg.n + 63) / 64 ≤ 2 ^ 32 ∧
      readLe s.mem p.arg.nonce 4 = p.arg.ctr.toNat ∧
      SameOrDisjoint (p.arg.out, p.arg.n) (p.arg.inp, p.arg.n))
    (fun p s₀ => plainSecOut p.sec p.stackLo (ctrShape p) (fun _ => False) s₀)
    (fun p s₀ s => BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
      BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 16) →
      readBytes s.mem p.arg.out p.arg.n = chOut p.arg (p.arg.nonce + 4#64) s₀)

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapSteps
/-!
# q783: instruction steps on explicit states `st (X b) R V M pc ps` against a stop `Fk`
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {Fk X : Bool → State} {Q : (Bool → State) → Prop}

/-- The two explicit states (vector registers of the base). -/
noncomputable abbrev tw (X : Bool → State) (R : Bool → RegFile) (M : Bool → Memory) (pc : BitVec 64)
    (ps : Bool → PState) : Bool → State :=
  fun b => st (X b) (R b) (X b).vregs (M b) pc (ps b)

/-! ## Execution of memory instructions on explicit states -/

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapTr
/-!
# q783: the frame invariant across the caller's own instructions
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E X : Bool → State}

/-- The counter word. -/
noncomputable def CW (sp0 : BitVec 64) (a : BitVec 64) : Prop := InRange (sp0 - 0x50#64) 4 a

/-- What the whole call establishes. -/
noncomputable def Qfin (p : PlainArgs ChArgs) (E : Bool → State) (T : Bool → State) : Prop :=
  (∀ b, ImageLoaded (T b)) ∧
  LowEq (plainSecOut p.sec p.stackLo (chShape p) (fun _ => False) (E false)) (T false) (T true) ∧
  ∀ b, (T b).dit = (E b).dit ∧ PlainPost p.stackLo (chShape p) (E b) (T b) ∧
    (BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
      BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 12) →
      readBytes (T b).mem p.arg.out p.arg.n = chOut p.arg p.arg.nonce (E b))

/-- The loop head `0x1004cf0`. -/
structure Head (p : PlainArgs ChArgs) (sp0 : BitVec 64) (E X : Bool → State) (keyp : BitVec 64)
    (off : Nat) : Prop where
  inv : Inv p sp0 E X keyp off
  pc : ∀ b, (X b).pc = 0x1004cf0#64
  x20 : ∀ b, (X b).regs.read 20 = p.arg.out + BitVec.ofNat 64 off
  x21 : ∀ b, (X b).regs.read 21 = p.arg.inp + BitVec.ofNat 64 off
  x23 : ∀ b, (X b).regs.read 23 = 0x4000000000#64
  x24 : ∀ b, (X b).regs.read 24 = BitVec.ofNat 64 (p.arg.n - off)
  cw : ∀ b, readLe (X b).mem (sp0 - 0x50#64) 4 = 0
  cnt : p.arg.ctr + BitVec.ofNat 32 (off / 64) = 0#32
  al : off % 64 = 0
  lt : off < p.arg.n

/-- The epilogue `0x1004d1c`, all bytes done. -/
structure AtExit (p : PlainArgs ChArgs) (sp0 : BitVec 64) (E X : Bool → State) (keyp : BitVec 64) :
    Prop where
  inv : Inv p sp0 E X keyp p.arg.n
  pc : ∀ b, (X b).pc = 0x1004d1c#64

/-- After the prologue, `0x1004c7c`. -/
structure At7c (p : PlainArgs ChArgs) (sp0 : BitVec 64) (E X : Bool → State) (keyp : BitVec 64) :
    Prop where
  inv : Inv p sp0 E X keyp 0
  pc : ∀ b, (X b).pc = 0x1004c7c#64
  x20 : ∀ b, (X b).regs.read 20 = p.arg.out
  x21 : ∀ b, (X b).regs.read 21 = p.arg.inp
  x22 : ∀ b, (X b).regs.read 22 = len64 p.arg.n
  cw : ∀ b, readLe (X b).mem (sp0 - 0x50#64) 4 = p.arg.ctr.toNat
  x5 : ∀ b, ((X b).regs.read 5).setWidth 32 = p.arg.ctr


end Q783
end

section
-- module Solutions.Q809L.Q794N.Vec
/-!
# q794n: 128-bit vector registers as four 32-bit lanes

`ln x j` is lane `j` of `x`, `P4 a b c d` the vector with lanes `a b c d`. The vector operations of
`ChaCha20_ctr32_neon` / `ChaCha20_512_neon` in lane form, and their `execInstPure` equations on the
`Vw`/`mk` view.
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

/-- Lane `j` (bits `32 j .. 32 j + 31`). -/
noncomputable def ln (x : BitVec 128) (j : Nat) : BitVec 32 := x.extractLsb' (32 * j) 32

/-- The vector with lanes `a, b, c, d` (lane 0 lowest). -/
noncomputable def P4 (a b c d : BitVec 32) : BitVec 128 := d ++ c ++ b ++ a

noncomputable def ze (a : BitVec 32) : BitVec 128 := a.zeroExtend 128

/-! ## Lane extraction from the semantics' masks and shifts -/

/-! ## The lane-wise operations -/

noncomputable def vadd (x y : BitVec 128) : BitVec 128 :=
  P4 (ln x 0 + ln y 0) (ln x 1 + ln y 1) (ln x 2 + ln y 2) (ln x 3 + ln y 3)
noncomputable def vsub (x y : BitVec 128) : BitVec 128 :=
  P4 (ln x 0 - ln y 0) (ln x 1 - ln y 1) (ln x 2 - ln y 2) (ln x 3 - ln y 3)
noncomputable def vshr (x : BitVec 128) (k : Nat) : BitVec 128 :=
  P4 (ln x 0 >>> k) (ln x 1 >>> k) (ln x 2 >>> k) (ln x 3 >>> k)
noncomputable def vshl (x : BitVec 128) (k : Nat) : BitVec 128 :=
  P4 (ln x 0 <<< k) (ln x 1 <<< k) (ln x 2 <<< k) (ln x 3 <<< k)
noncomputable def sliL (u v : BitVec 32) (k : Nat) : BitVec 32 := (u &&& ~~~(BitVec.allOnes 32 <<< k)) ||| v <<< k
noncomputable def vsli (d x : BitVec 128) (k : Nat) : BitVec 128 :=
  P4 (sliL (ln d 0) (ln x 0) k) (sliL (ln d 1) (ln x 1) k) (sliL (ln d 2) (ln x 2) k) (sliL (ln d 3) (ln x 3) k)
noncomputable def vrot (x : BitVec 128) (k : Nat) : BitVec 128 :=
  P4 ((ln x 0).rotateLeft k) ((ln x 1).rotateLeft k) ((ln x 2).rotateLeft k) ((ln x 3).rotateLeft k)
/-- `ext x, x, x, #4j`: lane `i` takes lane `i + j` (mod 4). -/
noncomputable def vext (x : BitVec 128) (j : Nat) : BitVec 128 :=
  P4 (ln x (j % 4)) (ln x ((j + 1) % 4)) (ln x ((j + 2) % 4)) (ln x ((j + 3) % 4))

/-! ## `execInstPure` in lane form -/

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Mix
/-!
# q794n: straight-line blocks mixing 32-bit scalar ALU and NEON lane instructions

`vop` reads a vector instruction as a `VOp`; `mf` is the effect of a mixed instruction on the
`Vw` view; `kmix` steps through a block of them.
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The vector instruction shapes used. -/
inductive VOp where
  | add (d n m : BitVec 5)
  | sub (d n m : BitVec 5)
  | eor (d n m : BitVec 5)
  | mov (d n : BitVec 5)
  | rev (d n : BitVec 5)
  | shr (d n : BitVec 5) (k : Nat)
  | shl (d n : BitVec 5) (k : Nat)
  | sli (d n : BitVec 5) (k : Nat)
  | ext (d n : BitVec 5) (j : Nat)
  deriving DecidableEq, Repr

noncomputable def vupd (f : BitVec 5 → BitVec 128) (d : BitVec 5) (x : BitVec 128) : BitVec 5 → BitVec 128 :=
  fun j => if j = d then x else f j

noncomputable def VOp.f : VOp → (BitVec 5 → BitVec 128) → (BitVec 5 → BitVec 128)
  | .add d n m, v => vupd v d (vadd (v n) (v m))
  | .sub d n m, v => vupd v d (vsub (v n) (v m))
  | .eor d n m, v => vupd v d (v n ^^^ v m)
  | .mov d n, v => vupd v d (v n)
  | .rev d n, v => vupd v d (vrot (v n) 16)
  | .shr d n k, v => vupd v d (vshr (v n) k)
  | .shl d n k, v => vupd v d (vshl (v n) k)
  | .sli d n k, v => vupd v d (vsli (v d) (v n) k)
  | .ext d n j, v => vupd v d (vext (v n) j)

noncomputable def VOp.d : VOp → BitVec 5
  | .add d .. | .sub d .. | .eor d .. | .mov d .. | .rev d .. | .shr d .. | .shl d .. | .sli d ..
  | .ext d .. => d

/-- The registers read. -/
noncomputable def VOp.src : VOp → List (BitVec 5)
  | .add _ n m | .sub _ n m | .eor _ n m => [n, m]
  | .mov _ n | .rev _ n | .shr _ n _ | .shl _ n _ | .ext _ n _ => [n]
  | .sli d n _ => [d, n]

noncomputable def shrAmt (immh : BitVec 4) (immb : BitVec 3) : Option Nat :=
  if immh == 4#4 && immb == 7#3 then some 25
  else if immh == 5#4 && immb == 0#3 then some 24
  else if immh == 5#4 && immb == 4#3 then some 20
  else if immh == 7#4 && immb == 6#3 then some 2
  else none

noncomputable def sliAmt (immh : BitVec 4) (immb : BitVec 3) : Option Nat :=
  if immh == 4#4 && immb == 7#3 then some 7
  else if immh == 5#4 && immb == 0#3 then some 8
  else if immh == 5#4 && immb == 4#3 then some 12
  else none

noncomputable def shlAmt (immh : BitVec 4) (immb : BitVec 3) : Option Nat :=
  if immh == 4#4 && immb == 1#3 then some 1
  else if immh == 4#4 && immb == 2#3 then some 2
  else none

noncomputable def extAmt (imm : BitVec 4) : Option Nat :=
  if imm == 4#4 then some 1 else if imm == 8#4 then some 2 else if imm == 0xc#4 then some 3 else none

noncomputable def vop : Instr → Option VOp
  | .simdThreeSame q u size rm opc rn rd =>
    if q && !u && size == 2#2 && opc == 0x10#5 then some (.add rd rn rm)
    else if q && u && size == 2#2 && opc == 0x10#5 then some (.sub rd rn rm)
    else if q && u && size == 0#2 && opc == 3#5 then some (.eor rd rn rm)
    else if q && !u && size == 2#2 && opc == 3#5 && rn == rm then some (.mov rd rn)
    else none
  | .simdTwoRegMisc q u size opc rn rd =>
    if q && u && size == 1#2 && opc == 0#5 then some (.rev rd rn) else none
  | .simdImmShift q u immh immb opc rn rd =>
    if q && u && opc == 0#5 then (shrAmt immh immb).map (.shr rd rn ·)
    else if q && u && opc == 0x0a#5 then (sliAmt immh immb).map (.sli rd rn ·)
    else if q && !u && opc == 0x0a#5 then (shlAmt immh immb).map (.shl rd rn ·)
    else none
  | .simdExt q rn imm rm rd =>
    if q && rn == rm then (extAmt imm).map (.ext rd rn ·) else none
  | _ => none

/-! ## Mixed instructions -/

/-- The effect of a mixed instruction on the view. -/
noncomputable def mf (i : Instr) (V : Vw) : Vw :=
  match vop i with
  | some o => ⟨V.r, V.sp, V.ps, V.m, o.f V.v⟩
  | none => if wok i then setR V (wd i) (zx (alu i (fun j => lo32 (V.r j)) (wd i))) else V

noncomputable def baseNil : Instr → Bool
  | .logicalShift .. | .addSubShift .. | .extr .. | .moveWide .. | .simdThreeSame .. | .simdExt .. => true
  | .simdImmShift _ _ immh _ opc _ _ => !simdImmShiftIsFp immh opc
  | .simdTwoRegMisc _ _ size opc _ _ => !simdTwoRegMiscIsFp size opc
  | _ => false

/-- What `kmix` accepts. -/
noncomputable def mok (i : Instr) : Bool := ((vop i).isSome || wok i) && isDitCovered i && baseNil i

noncomputable def vrun (l : List VOp) (v : BitVec 5 → BitVec 128) : BitVec 5 → BitVec 128 :=
  l.foldl (fun v o => o.f v) v

noncomputable def rstep (r : BitVec 5 → BitVec 64) (i : Instr) : BitVec 5 → BitVec 64 :=
  set r (wd i) (zx (alu i (fun j => lo32 (r j)) (wd i)))

noncomputable def sfilt (l : List Instr) : List Instr := l.filter (fun i => (vop i).isNone && wok i)

/-! ## Stepping through a mixed block -/

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Thread
/-!
# q794n: one NEON thread of four row vectors computes ChaCha double rounds

A thread holds the rows `A B C D` of a ChaCha state (lane `j` of row `r` is word `4 r + j`) and a
scratch register `T`. `half` is the column (or diagonal) round on all four lanes at once; the `ext`s
between rotate the rows so that the second `half` works on the diagonals.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

/-! ## Lanes of the vector operations -/

/-! ## The thread template -/

/-- One column (or diagonal) round of a thread. -/
noncomputable def half (a b c d t : BitVec 5) : List VOp :=
  [.add a a b, .eor d d a, .rev d d, .add c c d, .eor t b c, .shr b t 20, .sli b t 12,
   .add a a b, .eor t d a, .shr d t 24, .sli d t 8, .add c c d, .eor t b c, .shr b t 25, .sli b t 7]

/-- A double round of a thread. -/
noncomputable def dround (a b c d t : BitVec 5) : List VOp :=
  half a b c d t ++ [.ext c c 2, .ext d d 3, .ext b b 1] ++ half a b c d t ++
    [.ext c c 2, .ext d d 1, .ext b b 3]

/-- Five distinct registers. -/
structure Dist (a b c d t : BitVec 5) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  a_t : a ≠ t
  bc : b ≠ c
  bd : b ≠ d
  bt : b ≠ t
  cd : c ≠ d
  ct : c ≠ t
  dt : d ≠ t

/-- Lane `j` of the four rows after a quarter round on every lane. -/
noncomputable def qrl (A B C D : BitVec 128) (j : Nat) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  quarterRound (ln A j) (ln B j) (ln C j) (ln D j)

noncomputable def qA (A B C D : BitVec 128) : BitVec 128 :=
  P4 (qrl A B C D 0).1 (qrl A B C D 1).1 (qrl A B C D 2).1 (qrl A B C D 3).1
noncomputable def qB (A B C D : BitVec 128) : BitVec 128 :=
  P4 (qrl A B C D 0).2.1 (qrl A B C D 1).2.1 (qrl A B C D 2).2.1 (qrl A B C D 3).2.1
noncomputable def qC (A B C D : BitVec 128) : BitVec 128 :=
  P4 (qrl A B C D 0).2.2.1 (qrl A B C D 1).2.2.1 (qrl A B C D 2).2.2.1 (qrl A B C D 3).2.2.1
noncomputable def qD (A B C D : BitVec 128) : BitVec 128 :=
  P4 (qrl A B C D 0).2.2.2 (qrl A B C D 1).2.2.2 (qrl A B C D 2).2.2.2 (qrl A B C D 3).2.2.2

/-- The sixteen words of a thread. -/
noncomputable def rows (A B C D : BitVec 128) : List (BitVec 32) :=
  [ln A 0, ln A 1, ln A 2, ln A 3, ln B 0, ln B 1, ln B 2, ln B 3,
   ln C 0, ln C 1, ln C 2, ln C 3, ln D 0, ln D 1, ln D 2, ln D 3]

/-- The double round on the rows, as the code leaves them. -/
noncomputable def drA (A B C D : BitVec 128) : BitVec 128 :=
  qA (qA A B C D) (vext (qB A B C D) 1) (vext (qC A B C D) 2) (vext (qD A B C D) 3)
noncomputable def drB (A B C D : BitVec 128) : BitVec 128 :=
  vext (qB (qA A B C D) (vext (qB A B C D) 1) (vext (qC A B C D) 2) (vext (qD A B C D) 3)) 3
noncomputable def drC (A B C D : BitVec 128) : BitVec 128 :=
  vext (qC (qA A B C D) (vext (qB A B C D) 1) (vext (qC A B C D) 2) (vext (qD A B C D) 3)) 2
noncomputable def drD (A B C D : BitVec 128) : BitVec 128 :=
  vext (qD (qA A B C D) (vext (qB A B C D) 1) (vext (qC A B C D) 2) (vext (qD A B C D) 3)) 1

/-! ## Projecting a block onto the registers of one thread -/

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Body256
/-!
# q794n: the 256-byte loop body (`0x100943c .. 0x1009768`): one scalar and three NEON double rounds
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000

namespace Q794N

noncomputable def body256 : List Instr := [
  Instr.simdThreeSame true false 0x2#2 0x01#5 0x10#5 0x00#5 0x00#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x05#5) (Reg.gpr 0x05#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x04#5 0x04#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x06#5) (Reg.gpr 0x06#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x10#5 0x10#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x08#5) (Reg.gpr 0x08#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x07#5 0x07#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x05#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x13#5 0x13#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x06#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x03#5 0x03#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x07#5 0x07#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x08#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x13#5 0x13#5,
  Instr.extr (.W32) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 16,
  Instr.simdThreeSame true false 0x2#2 0x03#5 0x10#5 0x02#5 0x02#5,
  Instr.extr (.W32) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 16,
  Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x06#5 0x06#5,
  Instr.extr (.W32) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) 16,
  Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x12#5 0x12#5,
  Instr.extr (.W32) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) 16,
  Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x01#5 0x14#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x11#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x05#5 0x15#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x11#5 0x16#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x14#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x14#5 0x01#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x15#5 0x05#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x16#5 0x11#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x14#5 0x01#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x15#5 0x05#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x16#5 0x11#5,
  Instr.extr (.W32) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x01#5 0x10#5 0x00#5 0x00#5,
  Instr.extr (.W32) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x04#5 0x04#5,
  Instr.extr (.W32) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x10#5 0x10#5,
  Instr.extr (.W32) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 20,
  Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x14#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x05#5) (Reg.gpr 0x05#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x07#5 0x15#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x06#5) (Reg.gpr 0x06#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x13#5 0x16#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x14#5 0x03#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x08#5) (Reg.gpr 0x08#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x15#5 0x07#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x05#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x16#5 0x13#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x06#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x14#5 0x03#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x15#5 0x07#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x08#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x16#5 0x13#5,
  Instr.extr (.W32) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 24,
  Instr.simdThreeSame true false 0x2#2 0x03#5 0x10#5 0x02#5 0x02#5,
  Instr.extr (.W32) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 24,
  Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x06#5 0x06#5,
  Instr.extr (.W32) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) 24,
  Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x12#5 0x12#5,
  Instr.extr (.W32) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) 24,
  Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x01#5 0x14#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x11#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x05#5 0x15#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x11#5 0x16#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x14#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x01#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x15#5 0x05#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x16#5 0x11#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x01#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x15#5 0x05#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x16#5 0x11#5,
  Instr.extr (.W32) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 25,
  Instr.simdExt true 0x02#5 0x8#4 0x02#5 0x02#5,
  Instr.extr (.W32) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 25,
  Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x06#5,
  Instr.extr (.W32) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 25,
  Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x12#5,
  Instr.extr (.W32) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 25,
  Instr.simdExt true 0x03#5 0xc#4 0x03#5 0x03#5,
  Instr.simdExt true 0x07#5 0xc#4 0x07#5 0x07#5,
  Instr.simdExt true 0x13#5 0xc#4 0x13#5 0x13#5,
  Instr.simdExt true 0x01#5 0x4#4 0x01#5 0x01#5,
  Instr.simdExt true 0x05#5 0x4#4 0x05#5 0x05#5,
  Instr.simdExt true 0x11#5 0x4#4 0x11#5 0x11#5,
  Instr.simdThreeSame true false 0x2#2 0x01#5 0x10#5 0x00#5 0x00#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x05#5) (Reg.gpr 0x05#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x04#5 0x04#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x06#5) (Reg.gpr 0x06#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x10#5 0x10#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x08#5) (Reg.gpr 0x08#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x07#5 0x07#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x05#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x13#5 0x13#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x06#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x03#5 0x03#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x07#5 0x07#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x08#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x13#5 0x13#5,
  Instr.extr (.W32) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) 16,
  Instr.simdThreeSame true false 0x2#2 0x03#5 0x10#5 0x02#5 0x02#5,
  Instr.extr (.W32) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 16,
  Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x06#5 0x06#5,
  Instr.extr (.W32) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 16,
  Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x12#5 0x12#5,
  Instr.extr (.W32) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) 16,
  Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x01#5 0x14#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x05#5 0x15#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x11#5 0x16#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x14#5 0x01#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x14#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x15#5 0x05#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x16#5 0x11#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x14#5 0x01#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x15#5 0x05#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x16#5 0x11#5,
  Instr.extr (.W32) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x01#5 0x10#5 0x00#5 0x00#5,
  Instr.extr (.W32) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x04#5 0x04#5,
  Instr.extr (.W32) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x10#5 0x10#5,
  Instr.extr (.W32) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 20,
  Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x14#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x05#5) (Reg.gpr 0x05#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x07#5 0x15#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x06#5) (Reg.gpr 0x06#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x13#5 0x16#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x14#5 0x03#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x08#5) (Reg.gpr 0x08#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x15#5 0x07#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x05#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x16#5 0x13#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x06#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x14#5 0x03#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x15#5 0x07#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x08#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x16#5 0x13#5,
  Instr.extr (.W32) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) 24,
  Instr.simdThreeSame true false 0x2#2 0x03#5 0x10#5 0x02#5 0x02#5,
  Instr.extr (.W32) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 24,
  Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x06#5 0x06#5,
  Instr.extr (.W32) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 24,
  Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x12#5 0x12#5,
  Instr.extr (.W32) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) 24,
  Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x01#5 0x14#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x05#5 0x15#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x11#5 0x16#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x14#5 0x01#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x14#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x15#5 0x05#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x16#5 0x11#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x14#5 0x01#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x15#5 0x05#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x16#5 0x11#5,
  Instr.extr (.W32) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 25,
  Instr.simdExt true 0x02#5 0x8#4 0x02#5 0x02#5,
  Instr.extr (.W32) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 25,
  Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x06#5,
  Instr.extr (.W32) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 25,
  Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x12#5,
  Instr.extr (.W32) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 25,
  Instr.simdExt true 0x03#5 0x4#4 0x03#5 0x03#5,
  Instr.simdExt true 0x07#5 0x4#4 0x07#5 0x07#5,
  Instr.simdExt true 0x13#5 0x4#4 0x13#5 0x13#5,
  Instr.simdExt true 0x01#5 0xc#4 0x01#5 0x01#5,
  Instr.simdExt true 0x05#5 0xc#4 0x05#5 0x05#5,
  Instr.simdExt true 0x11#5 0xc#4 0x11#5 0x11#5]


noncomputable def R1 : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 20#5]
noncomputable def R2 : List (BitVec 5) := [4#5, 5#5, 6#5, 7#5, 21#5]
noncomputable def R3 : List (BitVec 5) := [16#5, 17#5, 18#5, 19#5, 22#5]

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Round256
/-!
# q794n: the ten double rounds of the 256-byte loop (`0x1009438 .. 0x100976c`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The return address is none of the function's instructions. -/
noncomputable def RaOutN (s₀ : Bool → State) : Prop :=
  ∀ pc : BitVec 64, 0x1009360 ≤ pc.toNat → pc.toNat < 0x100ab58 → ∀ b, pc ≠ (s₀ b).regs.read 30

noncomputable def th (v : BitVec 5 → BitVec 128) (a : Nat) : List (BitVec 32) :=
  rows (v (BitVec.ofNat 5 a)) (v (BitVec.ofNat 5 (a + 1))) (v (BitVec.ofNat 5 (a + 2)))
    (v (BitVec.ofNat 5 (a + 3)))

/-- After `c` double rounds of the 256-byte loop from `V`. -/
structure RDoneV (V : Vw) (c : Nat) (T : Vw) : Prop where
  x4 : T.r 4#5 = 0#64
  vec : nv T.r = Q772.iter c (nv V.r)
  zx : ∀ j ∈ wregs, T.r j = zx (lo32 (T.r j))
  oth : ∀ j, j ∉ wregs → j ≠ 4#5 → T.r j = V.r j
  sp : T.sp = V.sp
  m : T.m = V.m
  ps : T.ps = V.ps
  t1 : th T.v 0 = Q772.iter c (th V.v 0)
  t2 : th T.v 4 = Q772.iter c (th V.v 4)
  t3 : th T.v 16 = Q772.iter c (th V.v 16)
  voth : ∀ j, j ∉ R1 ++ R2 ++ R3 → T.v j = V.v j

end Q794N
end

section
-- module Solutions.Q809L.Q794N.MixOp
/-!
# q794n: straight-line blocks of register-only scalar instructions (`Op`) and vector instructions
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- A scalar `Op` or a vector instruction. -/
inductive MI where
  | s (o : Op)
  | v (i : Instr)

noncomputable def MI.instr : MI → Instr
  | .s o => o.instr
  | .v i => i

noncomputable def MI.f : MI → Vw → Vw
  | .s o, V => o.f V
  | .v i, V => match vop i with
    | some o => ⟨V.r, V.sp, V.ps, V.m, o.f V.v⟩
    | none => V

noncomputable def MI.ok : MI → Bool
  | .s o => o.ok
  | .v i => (vop i).isSome && isDitCovered i && baseNil i

noncomputable def MI.sops : List MI → List Op
  | [] => []
  | .s o :: l => o :: MI.sops l
  | .v _ :: l => MI.sops l

noncomputable def MI.vops : List MI → List VOp
  | [] => []
  | .s _ :: l => MI.vops l
  | .v i :: l => match vop i with
    | some o => o :: MI.vops l
    | none => MI.vops l

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Head256
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the 256-byte loop from its head `0x10093c0` to the branch `0x10097e0`

The setup of the scalar block and the three NEON blocks, the ten double rounds, the final additions.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

noncomputable def setup256 : List MI := [
  .s (.movw 5#5 22#5),
  .s (.lsr32 6#5 22#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x00#5),
  .s (.movw 7#5 23#5),
  .s (.lsr32 8#5 23#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x04#5),
  .s (.movw 9#5 24#5),
  .s (.lsr32 10#5 24#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x10#5),
  .s (.movw 11#5 25#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x01#5),
  .s (.lsr32 12#5 25#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x05#5),
  .s (.movw 13#5 26#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x11#5),
  .s (.lsr32 14#5 26#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1b#5 0x03#5 0x1b#5 0x03#5),
  .s (.movw 15#5 27#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x07#5),
  .s (.lsr32 16#5 27#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x13#5),
  .s (.movw 17#5 28#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x03#5 0x1a#5 0x02#5),
  .s (.lsr32 19#5 28#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x03#5 0x1a#5 0x06#5),
  .s (.movw 20#5 30#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x03#5 0x1a#5 0x12#5),
  .s (.lsr32 21#5 30#5),
  .s (.movz 4#5 0x000a#16)]

noncomputable def fin256 : List MI := [
  .s (.add32 5#5 5#5 22#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x00#5 0x00#5),
  .s (.addLsr 6#5 6#5 22#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x04#5 0x04#5),
  .s (.add32 7#5 7#5 23#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x10#5 0x10#5),
  .s (.addLsr 8#5 8#5 23#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x10#5 0x02#5 0x02#5),
  .s (.add32 9#5 9#5 24#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x10#5 0x06#5 0x06#5),
  .s (.addLsr 10#5 10#5 24#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x10#5 0x12#5 0x12#5),
  .s (.add32 11#5 11#5 25#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1b#5 0x10#5 0x03#5 0x03#5),
  .s (.addLsr 12#5 12#5 25#5),
  .s (.add32 13#5 13#5 26#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x07#5 0x07#5),
  .s (.addLsr 14#5 14#5 26#5),
  .s (.add32 15#5 15#5 27#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x13#5 0x13#5),
  .s (.addLsr 16#5 16#5 27#5),
  .s (.add32 17#5 17#5 28#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x01#5 0x01#5),
  .s (.addLsr 19#5 19#5 28#5),
  .s (.add32 20#5 20#5 30#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x05#5 0x05#5),
  .s (.addLsr 21#5 21#5 30#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x11#5 0x11#5)]

/-- At the 256-byte loop head `0x10093c0`, before blocks `i .. i+3`. -/
structure LH256 (E : State) (F lo out inp : BitVec 64) (n : Nat) (key nonce P : List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V : Vw) : Prop where
  sh : Sh E F lo out inp n key nonce P ctr i V
  x2 : V.r 2#5 = BitVec.ofNat 64 (n - 64 * i)
  st : ∀ q (h : q < 8), V.r (sreg[q]'(by simp [sreg]; omega)) = sw (initState key (ctr + BitVec.ofNat 32 i) nonce) q
  r1 : rows (V.v 24#5) (V.v 25#5) (V.v 26#5) (V.v 27#5) = initState key (ctr + BitVec.ofNat 32 (i + 1)) nonce
  r2 : rows (V.v 24#5) (V.v 25#5) (V.v 26#5) (V.v 28#5) = initState key (ctr + BitVec.ofNat 32 (i + 2)) nonce
  r3 : rows (V.v 24#5) (V.v 25#5) (V.v 26#5) (V.v 29#5) = initState key (ctr + BitVec.ofNat 32 (i + 3)) nonce
  one : V.v 31#5 = P4 4#32 0#32 0#32 0#32

/-- At the branch `0x10097e0` after the final additions. -/
structure AH (E : State) (F lo out inp : BitVec 64) (n : Nat) (key nonce P : List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V : Vw) : Prop where
  sh : Sh E F lo out inp n key nonce P ctr i V
  x2 : V.r 2#5 = BitVec.ofNat 64 (n - 64 * i) - (0x100#12).zeroExtend 64
  ps : V.ps = cmpf (BitVec.ofNat 64 (n - 64 * i)) ((0x100#12).zeroExtend 64)
  kq : ∀ q (h : q < 8), V.r (kra[q]'(by simp [kra]; omega)) + (V.r (krb[q]'(by simp [krb]; omega)) <<< 32)
    = sw (ks key nonce (ctr + BitVec.ofNat 32 i)) q
  st : ∀ q (h : q < 8), V.r (sreg[q]'(by simp [sreg]; omega)) = sw (initState key (ctr + BitVec.ofNat 32 i) nonce) q
  k1 : th V.v 0 = ks key nonce (ctr + BitVec.ofNat 32 (i + 1))
  k2 : th V.v 4 = ks key nonce (ctr + BitVec.ofNat 32 (i + 2))
  k3 : th V.v 16 = ks key nonce (ctr + BitVec.ofNat 32 (i + 3))
  r1 : rows (V.v 24#5) (V.v 25#5) (V.v 26#5) (V.v 27#5) = initState key (ctr + BitVec.ofNat 32 (i + 1)) nonce
  r2 : rows (V.v 24#5) (V.v 25#5) (V.v 26#5) (V.v 28#5) = initState key (ctr + BitVec.ofNat 32 (i + 2)) nonce
  r3 : rows (V.v 24#5) (V.v 25#5) (V.v 26#5) (V.v 29#5) = initState key (ctr + BitVec.ofNat 32 (i + 3)) nonce
  one : V.v 31#5 = P4 4#32 0#32 0#32 0#32

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Out
/-!
# q794n: the bytes of a NEON block (`st1` of four keystream-xor-input vectors) as a `wblk`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

/-- The eight doublewords of four vectors. -/
noncomputable def dv (A B C D : BitVec 128) (j : Nat) : BitVec 64 :=
  match j with
  | 0 => A.extractLsb' 0 64 | 1 => A.extractLsb' 64 64
  | 2 => B.extractLsb' 0 64 | 3 => B.extractLsb' 64 64
  | 4 => C.extractLsb' 0 64 | 5 => C.extractLsb' 64 64
  | 6 => D.extractLsb' 0 64 | _ => D.extractLsb' 64 64

/-! ## Input bytes read before earlier output bytes are written -/

end Q794N
end

section
-- module Solutions.Q809L.Q794N.VMem
/-!
# q794n: `ld1`/`st1` (multiple structures, `.4s`/`.16b`, 128-bit registers) on the `Vw` view
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The vector registers after `ld1 {vt, ..., vt+k-1}, [ea]`. -/
noncomputable def ldv (m : Memory) : Nat → BitVec 5 → BitVec 64 → (BitVec 5 → BitVec 128) → (BitVec 5 → BitVec 128)
  | 0, _, _, v => v
  | k + 1, vt, ea, v => ldv m k (vt + 1#5) (ea + BitVec.ofNat 64 16) (vupd v vt (m.read128 ea))

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FullA
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the 256-byte output, part A (`0x10097e0 .. 0x1009848`)

The branch on the bytes left, the scalar block's keystream xor input (into `kra`), and the first
NEON block's keystream xor input (into `v0..v3`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

noncomputable def eorA : List MI := [
  .s (.eor64 5#5 5#5 6#5),
  .s (.eor64 7#5 7#5 8#5),
  .s (.eor64 9#5 9#5 10#5),
  .s (.eor64 11#5 11#5 12#5),
  .s (.eor64 13#5 13#5 14#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x00#5 0x00#5),
  .s (.eor64 15#5 15#5 16#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x01#5 0x01#5),
  .s (.eor64 17#5 17#5 19#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x02#5 0x02#5),
  .s (.eor64 20#5 20#5 21#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x03#5 0x03#5)]

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- After part A. -/
structure SA (key nonce : List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (V W : Vw) : Prop where
  m : W.m = V.m
  sp : W.sp = V.sp
  ps : W.ps = V.ps
  d : ∀ q (h : q < 8), W.r (kra[q]'(by simp [kra]; omega)) =
    sw (ks key nonce (ctr + BitVec.ofNat 32 i)) q ^^^ V.m.read64 (adr (inp + BitVec.ofNat 64 (64 * i)) q)
  x1 : W.r 1#5 = inp + BitVec.ofNat 64 (64 * (i + 2))
  oth : ∀ j : BitVec 5, j ∈ [0#5, 2#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5] → W.r j = V.r j
  v1 : ∀ q, q < 8 → dv (W.v 0#5) (W.v 1#5) (W.v 2#5) (W.v 3#5) q =
    sw (ks key nonce (ctr + BitVec.ofNat 32 (i + 1))) q ^^^ V.m.read64 (adr (inp + BitVec.ofNat 64 (64 * (i + 1))) q)
  vo : ∀ j : BitVec 5, j ∉ [0#5, 1#5, 2#5, 3#5, 20#5, 21#5, 22#5, 23#5] → W.v j = V.v j

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FullB
/-!
# q794n: the 256-byte output, part B (`0x100984c .. 0x1009870`)

The second NEON block's input load, the scalar block's stores, the counter steps.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

/-- The doublewords of block `i`: keystream xor input. -/
noncomputable def dI (key nonce : List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (m : Memory) (inp : BitVec 64) (q : Nat) :
    BitVec 64 :=
  sw (ks key nonce (ctr + BitVec.ofNat 32 i)) q ^^^ m.read64 (adr (inp + BitVec.ofNat 64 (64 * i)) q)

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- After part B (at `0x1009874`). -/
structure SB (key nonce : List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (V U : Vw) : Prop where
  m : U.m = wblk V.m (out + BitVec.ofNat 64 (64 * i)) (dI key nonce ctr i V.m inp)
  sp : U.sp = V.sp
  ps : U.ps = V.ps
  x0 : U.r 0#5 = out + BitVec.ofNat 64 (64 * (i + 1))
  x1 : U.r 1#5 = inp + BitVec.ofNat 64 (64 * (i + 3))
  x28 : U.r 28#5 = V.r 28#5 + (0x004#12).zeroExtend 64
  oth : ∀ j : BitVec 5, j ∈ [2#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 29#5, 30#5, 31#5] → U.r j = V.r j
  v1 : ∀ q, q < 8 → dv (U.v 0#5) (U.v 1#5) (U.v 2#5) (U.v 3#5) q =
    sw (ks key nonce (ctr + BitVec.ofNat 32 (i + 1))) q ^^^ V.m.read64 (adr (inp + BitVec.ofNat 64 (64 * (i + 1))) q)
  v20 : ∀ q, q < 8 → dv (U.v 20#5) (U.v 21#5) (U.v 22#5) (U.v 23#5) q =
    V.m.read64 (adr (inp + BitVec.ofNat 64 (64 * (i + 2))) q)
  vA : ∀ j : BitVec 5, j ∈ [27#5, 28#5, 29#5] → U.v j = vadd (V.v j) (V.v 31#5)
  vo : ∀ j : BitVec 5, j ∉ [0#5, 1#5, 2#5, 3#5, 20#5, 21#5, 22#5, 23#5, 27#5, 28#5, 29#5] → U.v j = V.v j

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FullC
/-!
# q794n: the 256-byte output, part C (`0x1009874 .. 0x10098a4`) and the loop branch

The three NEON blocks' stores (the third block's input loaded after the first two blocks'
outputs), then `b.hi` back to the loop head or on to the epilogue.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

noncomputable def eorB : List MI := [
  .v (Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x04#5 0x04#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x05#5 0x05#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x06#5 0x06#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x07#5 0x07#5)]

noncomputable def eorC : List MI := [
  .v (Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x10#5 0x10#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x11#5 0x11#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x13#5 0x13#5)]

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- A virtual view after block `j`. -/
noncomputable def shv (out inp : BitVec 64) (V : Vw) (j : Nat) (m : Memory) : Vw :=
  ⟨Poly.set (Poly.set V.r 0#5 (out + BitVec.ofNat 64 (64 * j))) 1#5 (inp + BitVec.ofNat 64 (64 * j)),
    V.sp, V.ps, m, V.v⟩

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.BLoop
/-!
# q794n: the tail of the 256-byte path: the byte loop copy (`0x10099c4`) and the scrub
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- A view with the keystream of a block in the `kra`/`krb` registers (for `tail_mem`). -/
noncomputable def tlv (V : Vw) (K : Nat → BitVec 64) (x2 : BitVec 64) : Vw :=
  ⟨fun j => if j = 2#5 then x2 else if j = 5#5 then K 0 else if j = 7#5 then K 1 else if j = 9#5 then K 2
    else if j = 11#5 then K 3 else if j = 13#5 then K 4 else if j = 15#5 then K 5 else if j = 17#5 then K 6
    else if j = 20#5 then K 7 else if j ∈ krb then 0 else V.r j, V.sp, V.ps, V.m, V.v⟩

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Body512
/-!
# q794n: the 512-byte loop body (`0x1009b50 .. 0x100a1ac`, again at `0x100a2a8 .. 0x100a904`):
two scalar and six NEON double rounds
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000

namespace Q794N

noncomputable def body512 : List Instr := [
  Instr.simdThreeSame true false 0x2#2 0x01#5 0x10#5 0x00#5 0x00#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x05#5) (Reg.gpr 0x05#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x04#5 0x04#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x06#5) (Reg.gpr 0x06#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x09#5 0x10#5 0x08#5 0x08#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x0d#5 0x10#5 0x0c#5 0x0c#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x08#5) (Reg.gpr 0x08#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x10#5 0x10#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x05#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x15#5 0x10#5 0x14#5 0x14#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x06#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x07#5 0x07#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x08#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5,
  Instr.extr (.W32) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 16,
  Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x0f#5 0x0f#5,
  Instr.extr (.W32) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 16,
  Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x13#5 0x13#5,
  Instr.extr (.W32) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) 16,
  Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x17#5 0x17#5,
  Instr.extr (.W32) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) 16,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x03#5 0x03#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x11#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x07#5 0x07#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0b#5 0x0b#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x14#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x13#5 0x13#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x17#5 0x17#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x03#5 0x10#5 0x02#5 0x02#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x06#5 0x06#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x0b#5 0x10#5 0x0a#5 0x0a#5,
  Instr.extr (.W32) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0e#5 0x0e#5,
  Instr.extr (.W32) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x12#5 0x12#5,
  Instr.extr (.W32) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x17#5 0x10#5 0x16#5 0x16#5,
  Instr.extr (.W32) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 20,
  Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x01#5 0x18#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x05#5) (Reg.gpr 0x05#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x05#5 0x19#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x06#5) (Reg.gpr 0x06#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x09#5 0x1a#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x0d#5 0x1b#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x08#5) (Reg.gpr 0x08#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x11#5 0x1c#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x05#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x15#5 0x1d#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x06#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x18#5 0x01#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x19#5 0x05#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x08#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x1a#5 0x09#5,
  Instr.extr (.W32) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 24,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x1b#5 0x0d#5,
  Instr.extr (.W32) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 24,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x1c#5 0x11#5,
  Instr.extr (.W32) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) 24,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x1d#5 0x15#5,
  Instr.extr (.W32) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) 24,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x18#5 0x01#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x11#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x19#5 0x05#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x1a#5 0x09#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x14#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x1b#5 0x0d#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x1c#5 0x11#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x1d#5 0x15#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x01#5 0x10#5 0x00#5 0x00#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x04#5 0x04#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x09#5 0x10#5 0x08#5 0x08#5,
  Instr.extr (.W32) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 25,
  Instr.simdThreeSame true false 0x2#2 0x0d#5 0x10#5 0x0c#5 0x0c#5,
  Instr.extr (.W32) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 25,
  Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x10#5 0x10#5,
  Instr.extr (.W32) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 25,
  Instr.simdThreeSame true false 0x2#2 0x15#5 0x10#5 0x14#5 0x14#5,
  Instr.extr (.W32) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 25,
  Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x18#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x05#5) (Reg.gpr 0x05#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x07#5 0x19#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x06#5) (Reg.gpr 0x06#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x1a#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x0f#5 0x1b#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x08#5) (Reg.gpr 0x08#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x13#5 0x1c#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x05#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x17#5 0x1d#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x06#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x18#5 0x03#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x19#5 0x07#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x08#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x1a#5 0x0b#5,
  Instr.extr (.W32) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) 16,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x1b#5 0x0f#5,
  Instr.extr (.W32) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 16,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x1c#5 0x13#5,
  Instr.extr (.W32) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 16,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x1d#5 0x17#5,
  Instr.extr (.W32) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) 16,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x18#5 0x03#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x19#5 0x07#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x1a#5 0x0b#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x1b#5 0x0f#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x14#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x1c#5 0x13#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x1d#5 0x17#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x03#5 0x10#5 0x02#5 0x02#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x06#5 0x06#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x0b#5 0x10#5 0x0a#5 0x0a#5,
  Instr.extr (.W32) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0e#5 0x0e#5,
  Instr.extr (.W32) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x12#5 0x12#5,
  Instr.extr (.W32) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x17#5 0x10#5 0x16#5 0x16#5,
  Instr.extr (.W32) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 20,
  Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x01#5 0x18#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x05#5) (Reg.gpr 0x05#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x05#5 0x19#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x06#5) (Reg.gpr 0x06#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x09#5 0x1a#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x0d#5 0x1b#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x08#5) (Reg.gpr 0x08#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x11#5 0x1c#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x05#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x15#5 0x1d#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x06#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x18#5 0x01#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x19#5 0x05#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x08#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x1a#5 0x09#5,
  Instr.extr (.W32) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) 24,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x1b#5 0x0d#5,
  Instr.extr (.W32) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 24,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x1c#5 0x11#5,
  Instr.extr (.W32) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 24,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x1d#5 0x15#5,
  Instr.extr (.W32) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) 24,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x18#5 0x01#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x19#5 0x05#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x1a#5 0x09#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x1b#5 0x0d#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x14#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x1c#5 0x11#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x1d#5 0x15#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 0,
  Instr.simdExt true 0x02#5 0x8#4 0x02#5 0x02#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0,
  Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x06#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0,
  Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5,
  Instr.extr (.W32) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 25,
  Instr.simdExt true 0x0e#5 0x8#4 0x0e#5 0x0e#5,
  Instr.extr (.W32) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 25,
  Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x12#5,
  Instr.extr (.W32) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 25,
  Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5,
  Instr.extr (.W32) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 25,
  Instr.simdExt true 0x03#5 0xc#4 0x03#5 0x03#5,
  Instr.simdExt true 0x07#5 0xc#4 0x07#5 0x07#5,
  Instr.simdExt true 0x0b#5 0xc#4 0x0b#5 0x0b#5,
  Instr.simdExt true 0x0f#5 0xc#4 0x0f#5 0x0f#5,
  Instr.simdExt true 0x13#5 0xc#4 0x13#5 0x13#5,
  Instr.simdExt true 0x17#5 0xc#4 0x17#5 0x17#5,
  Instr.simdExt true 0x01#5 0x4#4 0x01#5 0x01#5,
  Instr.simdExt true 0x05#5 0x4#4 0x05#5 0x05#5,
  Instr.simdExt true 0x09#5 0x4#4 0x09#5 0x09#5,
  Instr.simdExt true 0x0d#5 0x4#4 0x0d#5 0x0d#5,
  Instr.simdExt true 0x11#5 0x4#4 0x11#5 0x11#5,
  Instr.simdExt true 0x15#5 0x4#4 0x15#5 0x15#5,
  Instr.simdThreeSame true false 0x2#2 0x01#5 0x10#5 0x00#5 0x00#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x05#5) (Reg.gpr 0x05#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x04#5 0x04#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x06#5) (Reg.gpr 0x06#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x09#5 0x10#5 0x08#5 0x08#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x0d#5 0x10#5 0x0c#5 0x0c#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x08#5) (Reg.gpr 0x08#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x10#5 0x10#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x05#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x15#5 0x10#5 0x14#5 0x14#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x06#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x07#5 0x07#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x08#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5,
  Instr.extr (.W32) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 16,
  Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x0f#5 0x0f#5,
  Instr.extr (.W32) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 16,
  Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x13#5 0x13#5,
  Instr.extr (.W32) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) 16,
  Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x17#5 0x17#5,
  Instr.extr (.W32) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) 16,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x03#5 0x03#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x11#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x07#5 0x07#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0b#5 0x0b#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x14#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x0f#5 0x0f#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x13#5 0x13#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0,
  Instr.simdTwoRegMisc true true 0x1#2 0x00#5 0x17#5 0x17#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x03#5 0x10#5 0x02#5 0x02#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x06#5 0x06#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x0b#5 0x10#5 0x0a#5 0x0a#5,
  Instr.extr (.W32) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0e#5 0x0e#5,
  Instr.extr (.W32) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x12#5 0x12#5,
  Instr.extr (.W32) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x17#5 0x10#5 0x16#5 0x16#5,
  Instr.extr (.W32) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 20,
  Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x01#5 0x18#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x05#5) (Reg.gpr 0x05#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x05#5 0x19#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x06#5) (Reg.gpr 0x06#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x09#5 0x1a#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x0d#5 0x1b#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x08#5) (Reg.gpr 0x08#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x11#5 0x1c#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x05#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x15#5 0x1d#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x06#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x18#5 0x01#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x19#5 0x05#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x08#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x1a#5 0x09#5,
  Instr.extr (.W32) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 24,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x1b#5 0x0d#5,
  Instr.extr (.W32) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 24,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x1c#5 0x11#5,
  Instr.extr (.W32) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) 24,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x00#5 0x1d#5 0x15#5,
  Instr.extr (.W32) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) 24,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x18#5 0x01#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x11#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x19#5 0x05#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x1a#5 0x09#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x14#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x1b#5 0x0d#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x1c#5 0x11#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x4#3 0x0a#5 0x1d#5 0x15#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x01#5 0x10#5 0x00#5 0x00#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x05#5 0x10#5 0x04#5 0x04#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x09#5 0x10#5 0x08#5 0x08#5,
  Instr.extr (.W32) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 25,
  Instr.simdThreeSame true false 0x2#2 0x0d#5 0x10#5 0x0c#5 0x0c#5,
  Instr.extr (.W32) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 25,
  Instr.simdThreeSame true false 0x2#2 0x11#5 0x10#5 0x10#5 0x10#5,
  Instr.extr (.W32) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 25,
  Instr.simdThreeSame true false 0x2#2 0x15#5 0x10#5 0x14#5 0x14#5,
  Instr.extr (.W32) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 25,
  Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x18#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x05#5) (Reg.gpr 0x05#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x07#5 0x19#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x06#5) (Reg.gpr 0x06#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x1a#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x0f#5 0x1b#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x08#5) (Reg.gpr 0x08#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x13#5 0x1c#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x05#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x17#5 0x1d#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x06#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x18#5 0x03#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x19#5 0x07#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x08#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x1a#5 0x0b#5,
  Instr.extr (.W32) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) 16,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x1b#5 0x0f#5,
  Instr.extr (.W32) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 16,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x1c#5 0x13#5,
  Instr.extr (.W32) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 16,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x00#5 0x1d#5 0x17#5,
  Instr.extr (.W32) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) 16,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x18#5 0x03#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x19#5 0x07#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x1a#5 0x0b#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x1b#5 0x0f#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x14#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x1c#5 0x13#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x5#4 0x0#3 0x0a#5 0x1d#5 0x17#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x03#5 0x10#5 0x02#5 0x02#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x07#5 0x10#5 0x06#5 0x06#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true false 0x2#2 0x0b#5 0x10#5 0x0a#5 0x0a#5,
  Instr.extr (.W32) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x0f#5 0x10#5 0x0e#5 0x0e#5,
  Instr.extr (.W32) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x13#5 0x10#5 0x12#5 0x12#5,
  Instr.extr (.W32) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 20,
  Instr.simdThreeSame true false 0x2#2 0x17#5 0x10#5 0x16#5 0x16#5,
  Instr.extr (.W32) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 20,
  Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x01#5 0x18#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x05#5) (Reg.gpr 0x05#5) (Reg.gpr 0x0a#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x05#5 0x19#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x06#5) (Reg.gpr 0x06#5) (Reg.gpr 0x0b#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x09#5 0x1a#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) (Reg.gpr 0x0c#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x0d#5 0x1b#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x08#5) (Reg.gpr 0x08#5) (Reg.gpr 0x09#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x11#5 0x1c#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x05#5) (ShiftType.LSL) 0,
  Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x15#5 0x1d#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x06#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x18#5 0x01#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x19#5 0x05#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x08#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x1a#5 0x09#5,
  Instr.extr (.W32) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) (Reg.gpr 0x15#5) 24,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x1b#5 0x0d#5,
  Instr.extr (.W32) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) (Reg.gpr 0x11#5) 24,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x1c#5 0x11#5,
  Instr.extr (.W32) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 24,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x00#5 0x1d#5 0x15#5,
  Instr.extr (.W32) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) (Reg.gpr 0x14#5) 24,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x18#5 0x01#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0f#5) (Reg.gpr 0x0f#5) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x19#5 0x05#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x10#5) (Reg.gpr 0x10#5) (Reg.gpr 0x11#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x1a#5 0x09#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0d#5) (Reg.gpr 0x0d#5) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x1b#5 0x0d#5,
  Instr.addSubShift (.W32) (AddSubOp.ADD) (Reg.gpr 0x0e#5) (Reg.gpr 0x0e#5) (Reg.gpr 0x14#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x1c#5 0x11#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0f#5) (ShiftType.LSL) 0,
  Instr.simdImmShift true true 0x4#4 0x7#3 0x0a#5 0x1d#5 0x15#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x10#5) (ShiftType.LSL) 0,
  Instr.simdExt true 0x02#5 0x8#4 0x02#5 0x02#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0d#5) (ShiftType.LSL) 0,
  Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x06#5,
  Instr.logicalShift (.W32) (LogicalOp.EOR) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x0e#5) (ShiftType.LSL) 0,
  Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5,
  Instr.extr (.W32) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) (Reg.gpr 0x0a#5) 25,
  Instr.simdExt true 0x0e#5 0x8#4 0x0e#5 0x0e#5,
  Instr.extr (.W32) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) (Reg.gpr 0x0b#5) 25,
  Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x12#5,
  Instr.extr (.W32) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) (Reg.gpr 0x0c#5) 25,
  Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5,
  Instr.extr (.W32) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) (Reg.gpr 0x09#5) 25,
  Instr.simdExt true 0x03#5 0x4#4 0x03#5 0x03#5,
  Instr.simdExt true 0x07#5 0x4#4 0x07#5 0x07#5,
  Instr.simdExt true 0x0b#5 0x4#4 0x0b#5 0x0b#5,
  Instr.simdExt true 0x0f#5 0x4#4 0x0f#5 0x0f#5,
  Instr.simdExt true 0x13#5 0x4#4 0x13#5 0x13#5,
  Instr.simdExt true 0x17#5 0x4#4 0x17#5 0x17#5,
  Instr.simdExt true 0x01#5 0xc#4 0x01#5 0x01#5,
  Instr.simdExt true 0x05#5 0xc#4 0x05#5 0x05#5,
  Instr.simdExt true 0x09#5 0xc#4 0x09#5 0x09#5,
  Instr.simdExt true 0x0d#5 0xc#4 0x0d#5 0x0d#5,
  Instr.simdExt true 0x11#5 0xc#4 0x11#5 0x11#5,
  Instr.simdExt true 0x15#5 0xc#4 0x15#5 0x15#5]

noncomputable def T5 (a : Nat) : List (BitVec 5) :=
  [BitVec.ofNat 5 a, BitVec.ofNat 5 (a + 1), BitVec.ofNat 5 (a + 2), BitVec.ofNat 5 (a + 3), BitVec.ofNat 5 (24 + a / 4)]

noncomputable def R5 : List (BitVec 5) := T5 0 ++ T5 4 ++ T5 8 ++ T5 12 ++ T5 16 ++ T5 20

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Tail256
/-!
# q794n: the tail of the 256-byte path (`0x10098c8 ..`)

Fewer than 256 bytes left: the scalar block, up to two NEON blocks, then either the epilogue or
the keystream of the next block on the stack and the byte loop.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

noncomputable def eorD : List MI := [
  .v (Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x00#5 0x00#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x01#5 0x01#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x02#5 0x02#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x03#5 0x03#5)]

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Ret2
/-!
# q794n: returns that keep only the low halves of `v8..v15`

The 512-byte path restores `d8..d15` with `ldp d`, which zero-extends: the high halves of `v8..v15`
come back zero. `AbiReturn` and `LowEq` (with `vhi` secret after the call) only look at the low
64 bits, so `Ret'` asks for those only, and `leaf_finish'` is `leaf_finish` for `Ret'`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000

namespace Q794N

structure Ret' (A : BitVec 64 → Prop) (E T : State) : Prop where
  pc : T.pc = E.regs.read 30
  regs : ∀ i : BitVec 5, 18 < i.toNat → T.regs.read i = E.regs.read i
  sp : T.sp = E.sp
  vregs : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (T.vregs.read i).extractLsb' 0 64 = (E.vregs.read i).extractLsb' 0 64
  status : T.status = E.status
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  excl : T.exclFails = E.exclFails
  os : T.os = E.os
  mem : Wrote A E.mem T.mem

/-- `Fin` with `Ret'`. -/
noncomputable def Fin' (E : Bool → State) (F lo out : BitVec 64) (n : Nat) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (T : Bool → State) : Prop :=
  ∀ b, Ret' (Ar F lo out n) (E b) (T b) ∧ readBytes (T b).mem out n = chacha20Encrypt (key b) ctr (nonce b) (P b)

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Epi5
/-!
# q794n: the 512-byte path's epilogue (`0x100ab38`) and the zero-extended `d8..d15` view

After `ldp d8..d15` the high halves of `v8..v15` are zero. `zx8 E` is `E` with those halves zeroed;
runs from `zx8 E` are runs from `E` (`reach_congr`), and its `Fin` gives `Fin'` for `E`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

/-- `E` with `v8..v15` cut to their low 64 bits. -/
noncomputable def zx8 (E : State) : State :=
  { E with vregs := ⟨fun j => if 8 ≤ j.toNat ∧ j.toNat ≤ 15 then
      ((E.vregs.read j).extractLsb' 0 64).zeroExtend 128 else E.vregs.read j⟩ }

/-! ## The epilogue -/

noncomputable def epiL5 : List Instr := [
  .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0x10#64),
  .addSubImm .W64 .ADD .sp .sp 0x0c0#12 false,
  .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset (.gpr 29#5) 0x20#64),
  .ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset (.gpr 29#5) 0x30#64),
  .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset (.gpr 29#5) 0x40#64),
  .ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset (.gpr 29#5) 0x50#64),
  .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x60#64),
  .ret (.gpr 30#5)]

/-! ## Flags and lanes -/

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Round512
/-!
# q794n: the double-round loops of the 512-byte path (`0x1009b4c`, `0x100a2a4`)

Each pass: two scalar double rounds and one double round of each of the six NEON threads.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

noncomputable def TH : List Nat := [0, 4, 8, 12, 16, 20]

/-- After `c` passes of a 512-byte round loop from `V`. -/
structure RDone5 (V : Vw) (c : Nat) (T : Vw) : Prop where
  x4 : T.r 4#5 = 0#64
  vec : nv T.r = Q772.iter (2 * c) (nv V.r)
  zx : ∀ j ∈ wregs, T.r j = zx (lo32 (T.r j))
  oth : ∀ j, j ∉ wregs → j ≠ 4#5 → T.r j = V.r j
  sp : T.sp = V.sp
  m : T.m = V.m
  ps : T.ps = V.ps
  t : ∀ a ∈ TH, th T.v a = Q772.iter c (th V.v a)
  voth : ∀ j, j ∉ R5 → T.v j = V.v j

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Pro
/-!
# q794n: the prologue of `ChaCha20_ctr32_neon` (`0x1009360 .. 0x1009388`) and the branch on
`n ≥ 512`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

/-- After the prologue's stores: the frame saved, `x0..x4` the arguments, `x5` the constants. -/
structure PS (E : State) (F lo out inp : BitVec 64) (n : Nat) (key nce : BitVec 64) (V : Vw) : Prop where
  x0 : V.r 0#5 = out
  x1 : V.r 1#5 = inp
  x2 : V.r 2#5 = BitVec.ofNat 64 n
  x3 : V.r 3#5 = key
  x4 : V.r 4#5 = nce
  x5 : V.r 5#5 = 0x1000440#64
  x29 : V.r 29#5 = F + 64#64
  sp : V.sp = F + 64#64
  r31 : V.r 31#5 = E.regs.read 31#5
  v : ∀ j, V.v j = E.vregs.read j
  sv : ∀ q, q < 12 → V.m.read64 (F + BitVec.ofNat 64 (64 + 8 * q)) = sav E q
  w : Wrote (stackBelow lo (F + 160#64)) E.mem V.m

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Setup
/-!
# q794n: the 256-byte path's setup (`0x100938c .. 0x10093bc`), into the loop head `0x10093c0`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

noncomputable def rodL : List (BitVec 8) := (List.range 32).map fun i => scriptElfAt (0x440 + i)

noncomputable def setN : List MI := [
  .v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1b#5 0x1b#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1b#5 0x1c#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1c#5 0x1d#5),
  .v (Instr.simdImmShift true false 0x4#4 0x2#3 0x0a#5 0x1f#5 0x1f#5)]

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Inv512
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: invariants of the 512-byte loop

The loop keeps `sp = F - 128`: `G = F - 128` holds the rows `A, B, C` (and, during a pass, the
counter rows `D` of the first three NEON blocks); `F .. F + 64` the saved `d8 .. d15`.

The shared shape `Sh` is kept at a virtual view `shv out inp (rv E F) j m` (the frame as the
256-byte path keeps it) with only the memory real.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The reference view of the frame. -/
noncomputable def rv (E : State) (F : BitVec 64) : Vw :=
  ⟨Poly.set E.regs.regs 29#5 (F + 64#64), F, E.pstate, E.mem, E.vregs.regs⟩

/-- At the 512-byte loop head `0x1009a9c`, before blocks `i .. i+7`. -/
structure O5 (E : State) (F lo out inp : BitVec 64) (n : Nat) (key nonce P : List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V : Vw) : Prop where
  sh : Sh E F lo out inp n key nonce P ctr i (shv out inp (rv E F) i V.m)
  x0 : V.r 0#5 = out + BitVec.ofNat 64 (64 * i)
  x1 : V.r 1#5 = inp + BitVec.ofNat 64 (64 * i)
  ge : 512 ≤ n - 64 * i
  x2 : V.r 2#5 = BitVec.ofNat 64 (n - 64 * i - 512)
  x29 : V.r 29#5 = F + 64#64
  r31 : V.r 31#5 = E.regs.read 31#5
  sp : V.sp = F - 128#64
  st : ∀ q (h : q < 8), V.r (sreg[q]'(by simp [sreg]; omega)) = sw (initState key (ctr + BitVec.ofNat 32 i) nonce) q
  d : ∀ t, t < 4 → rows (V.v 24#5) (V.v 25#5) (V.v 26#5) (V.v (BitVec.ofNat 5 (27 + t))) =
    initState key (ctr + BitVec.ofNat 32 (i + 2 + t)) nonce
  one : V.v 31#5 = P4 4#32 0#32 0#32 0#32
  s0 : V.m.read128 (F - 128#64) = V.v 24#5
  s1 : V.m.read128 (F - 128#64 + 16#64) = V.v 25#5
  s2 : V.m.read128 (F - 128#64 + 32#64) = V.v 26#5
  dsv : ∀ q, q < 8 → V.m.read64 (F + BitVec.ofNat 64 (8 * q)) =
    (E.vregs.read (BitVec.ofNat 5 (8 + q))).extractLsb' 0 64

/-- What a pass keeps after its head (scalar block `j`, NEON blocks from `i + 2`). -/
structure C5 (E : State) (F lo out inp : BitVec 64) (n : Nat) (key nonce P : List (BitVec 8))
    (ctr : BitVec 32) (i j : Nat) (V : Vw) : Prop where
  sh : Sh E F lo out inp n key nonce P ctr j (shv out inp (rv E F) j V.m)
  x0 : V.r 0#5 = out + BitVec.ofNat 64 (64 * j)
  x1 : V.r 1#5 = inp + BitVec.ofNat 64 (64 * j)
  ge : 512 ≤ n - 64 * i
  x2 : V.r 2#5 = BitVec.ofNat 64 (n - 64 * i - 512) - (0x200#12).zeroExtend 64
  ps : V.ps = cmpf (BitVec.ofNat 64 (n - 64 * i - 512)) ((0x200#12).zeroExtend 64)
  x29 : V.r 29#5 = F + 64#64
  r31 : V.r 31#5 = E.regs.read 31#5
  sp : V.sp = F - 128#64
  st : ∀ q (h : q < 8), V.r (sreg[q]'(by simp [sreg]; omega)) = sw (initState key (ctr + BitVec.ofNat 32 j) nonce) q
  sd : ∀ t, t < 3 → rows (V.m.read128 (F - 128#64)) (V.m.read128 (F - 128#64 + 16#64))
    (V.m.read128 (F - 128#64 + 32#64)) (V.m.read128 (F - 128#64 + BitVec.ofNat 64 (48 + 16 * t))) =
    initState key (ctr + BitVec.ofNat 32 (i + 2 + t)) nonce
  d30 : rows (V.m.read128 (F - 128#64)) (V.m.read128 (F - 128#64 + 16#64))
    (V.m.read128 (F - 128#64 + 32#64)) (V.v 30#5) = initState key (ctr + BitVec.ofNat 32 (i + 5)) nonce
  one : V.v 31#5 = P4 4#32 0#32 0#32 0#32
  dsv : ∀ q, q < 8 → V.m.read64 (F + BitVec.ofNat 64 (8 * q)) =
    (E.vregs.read (BitVec.ofNat 5 (8 + q))).extractLsb' 0 64

/-- Before a round loop (`x4 = 5`), the NEON threads `c` double rounds in. -/
structure B5 (E : State) (F lo out inp : BitVec 64) (n : Nat) (key nonce P : List (BitVec 8))
    (ctr : BitVec 32) (i j c : Nat) (V : Vw) : Prop where
  c5 : C5 E F lo out inp n key nonce P ctr i j V
  x4 : V.r 4#5 = BitVec.ofNat 64 5
  nv : nv V.r = initState key (ctr + BitVec.ofNat 32 j) nonce
  t : ∀ a ∈ TH, th V.v a = Q772.iter c (initState key (ctr + BitVec.ofNat 32 (i + 2 + a / 4)) nonce)

/-- After a round loop. -/
structure A5 (E : State) (F lo out inp : BitVec 64) (n : Nat) (key nonce P : List (BitVec 8))
    (ctr : BitVec 32) (i j c : Nat) (V : Vw) : Prop where
  c5 : C5 E F lo out inp n key nonce P ctr i j V
  nv : nv V.r = Q772.iter 10 (initState key (ctr + BitVec.ofNat 32 j) nonce)
  zx : ∀ r ∈ wregs, V.r r = zx (lo32 (V.r r))
  t : ∀ a ∈ TH, th V.v a = Q772.iter c (initState key (ctr + BitVec.ofNat 32 (i + 2 + a / 4)) nonce)

/-- At the loop branch `0x100aad8`, after blocks `i .. i+7`. -/
structure L5 (E : State) (F lo out inp : BitVec 64) (n : Nat) (key nonce P : List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V : Vw) : Prop where
  ge : 512 ≤ n - 64 * i
  w : Wrote (Ar F lo out n) E.mem V.m
  sv : ∀ q, q < 12 → V.m.read64 (F + BitVec.ofNat 64 (64 + 8 * q)) = sav E q
  plen : P.length = n
  nw : ctr.toNat + (n + 63) / 64 ≤ 2 ^ 32
  outm : readBytes V.m out (64 * (i + 8)) = (chacha20Encrypt key ctr nonce P).take (64 * (i + 8))
  inm : readBytes V.m (inp + BitVec.ofNat 64 (64 * (i + 8))) (n - 64 * (i + 8)) = P.drop (64 * (i + 8))
  x0 : V.r 0#5 = out + BitVec.ofNat 64 (64 * (i + 8))
  x1 : V.r 1#5 = inp + BitVec.ofNat 64 (64 * (i + 8))
  x2 : V.r 2#5 = BitVec.ofNat 64 (n - 64 * i - 512) - (0x200#12).zeroExtend 64
  ps : V.ps = cmpf (BitVec.ofNat 64 (n - 64 * i - 512)) ((0x200#12).zeroExtend 64)
  x29 : V.r 29#5 = F + 64#64
  r31 : V.r 31#5 = E.regs.read 31#5
  sp : V.sp = F - 128#64
  st : 64 * (i + 8) < n → ∀ q (h : q < 8), V.r (sreg[q]'(by simp [sreg]; omega)) =
    sw (initState key (ctr + BitVec.ofNat 32 (i + 8)) nonce) q
  d : ∀ t, t < 4 → rows (V.v 24#5) (V.v 25#5) (V.v 26#5) (V.v (BitVec.ofNat 5 (27 + t))) =
    initState key (ctr + BitVec.ofNat 32 (i + 8 + 2 + t)) nonce
  one : V.v 31#5 = P4 4#32 0#32 0#32 0#32
  s0 : V.m.read128 (F - 128#64) = V.v 24#5
  s1 : V.m.read128 (F - 128#64 + 16#64) = V.v 25#5
  s2 : V.m.read128 (F - 128#64 + 32#64) = V.v 26#5
  dsv : ∀ q, q < 8 → V.m.read64 (F + BitVec.ofNat 64 (8 * q)) =
    (E.vregs.read (BitVec.ofNat 5 (8 + q))).extractLsb' 0 64

/-- The stack area of the 512-byte path below the saved registers. -/
noncomputable def Lo5 (lo F : BitVec 64) (a : BitVec 64) : Prop := stackBelow lo (F + 160#64) a ∧ a.toNat < F.toNat + 64

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Stk5
/-!
# q794n: 128-bit stack stores and loads of the 512-byte frame
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

/-- The part of the frame below `F`. -/
noncomputable def Lb (lo F : BitVec 64) (a : BitVec 64) : Prop := stackBelow lo (F + 160#64) a ∧ a.toNat < F.toNat

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Head512
/-!
# q794n: the head of a 512-byte pass (`0x1009a9c .. 0x1009b48`)

The six NEON threads and the scalar block set up, the counter rows of the first three threads
stored at `G + 0x30 .. G + 0x60`, `x4 = 5`, `subs x2, x2, #0x200`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

/-- The scalar block setup without `movz x4`. -/
noncomputable def setW : List Op := [.movw 5#5 22#5, .lsr32 6#5 22#5, .movw 7#5 23#5, .lsr32 8#5 23#5,
  .movw 9#5 24#5, .lsr32 10#5 24#5, .movw 11#5 25#5, .lsr32 12#5 25#5, .movw 13#5 26#5,
  .lsr32 14#5 26#5, .movw 15#5 27#5, .lsr32 16#5 27#5, .movw 17#5 28#5, .lsr32 19#5 28#5,
  .movw 20#5 30#5, .lsr32 21#5 30#5]

noncomputable def head5 : List MI := [
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x00#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x04#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x08#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x0c#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x10#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x03#5 0x18#5 0x14#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x01#5),
  .s (.movw 5#5 22#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x05#5),
  .s (.lsr32 6#5 22#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x09#5),
  .s (.movw 7#5 23#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x0d#5),
  .s (.lsr32 8#5 23#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x11#5),
  .s (.movw 9#5 24#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x15#5),
  .s (.lsr32 10#5 24#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1b#5 0x03#5 0x1b#5 0x03#5),
  .s (.movw 11#5 25#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x07#5),
  .s (.lsr32 12#5 25#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1d#5 0x03#5 0x1d#5 0x0b#5),
  .s (.movw 13#5 26#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1e#5 0x03#5 0x1e#5 0x0f#5),
  .s (.lsr32 14#5 26#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x03#5 0x1a#5 0x02#5),
  .s (.movw 15#5 27#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x03#5 0x1a#5 0x06#5),
  .s (.lsr32 16#5 27#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x03#5 0x13#5),
  .s (.movw 17#5 28#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x07#5 0x17#5),
  .s (.lsr32 19#5 28#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x03#5 0x1a#5 0x0a#5),
  .s (.movw 20#5 30#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x03#5 0x1a#5 0x0e#5),
  .s (.lsr32 21#5 30#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x03#5 0x1a#5 0x12#5)]

noncomputable def mv22 : List MI := [.v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x03#5 0x1a#5 0x16#5)]
noncomputable def mz4 : List MI := [.s (.movz 4#5 0x0005#16)]

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FinA0
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the end of a 512-byte pass, part A: the invariant at `0x100a9f4` and helpers

The scalar block `i + 1` finished and its input loaded; the rows `A, B, C, D` reloaded from the
stack and added to the six NEON threads.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

/-- At `0x100a9f4`. -/
structure F5a (E : State) (F lo out inp : BitVec 64) (n : Nat) (key nonce P : List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V : Vw) : Prop where
  sh : Sh E F lo out inp n key nonce P ctr (i + 1) (shv out inp (rv E F) (i + 1) V.m)
  ge : 512 ≤ n - 64 * i
  x0 : V.r 0#5 = out + BitVec.ofNat 64 (64 * (i + 1))
  x1 : V.r 1#5 = inp + BitVec.ofNat 64 (64 * (i + 2))
  x2 : V.r 2#5 = BitVec.ofNat 64 (n - 64 * i - 512) - (0x200#12).zeroExtend 64
  ps : V.ps = cmpf (BitVec.ofNat 64 (n - 64 * i - 512)) ((0x200#12).zeroExtend 64)
  x29 : V.r 29#5 = F + 64#64
  r31 : V.r 31#5 = E.regs.read 31#5
  sp : V.sp = F - 128#64
  st : ∀ q (h : q < 8), V.r (sreg[q]'(by simp [sreg]; omega)) =
    sw (initState key (ctr + BitVec.ofNat 32 (i + 1)) nonce) q
  kq : ∀ q (h : q < 8), V.r (kra[q]'(by simp [kra]; omega)) = sw (ks key nonce (ctr + BitVec.ofNat 32 (i + 1))) q
  iq : ∀ q (h : q < 8), V.r (krb[q]'(by simp [krb]; omega)) =
    V.m.read64 (adr (inp + BitVec.ofNat 64 (64 * (i + 1))) q)
  t : ∀ a ∈ TH, th V.v a = ks key nonce (ctr + BitVec.ofNat 32 (i + 2 + a / 4))
  sd : ∀ t, t < 3 → rows (V.m.read128 (F - 128#64)) (V.m.read128 (F - 128#64 + 16#64))
    (V.m.read128 (F - 128#64 + 32#64)) (V.m.read128 (F - 128#64 + BitVec.ofNat 64 (48 + 16 * t))) =
    initState key (ctr + BitVec.ofNat 32 (i + 2 + t)) nonce
  v28 : V.v 28#5 = V.m.read128 (F - 128#64 + BitVec.ofNat 64 64)
  v29 : V.v 29#5 = V.m.read128 (F - 128#64 + BitVec.ofNat 64 80)
  d30 : rows (V.m.read128 (F - 128#64)) (V.m.read128 (F - 128#64 + 16#64))
    (V.m.read128 (F - 128#64 + 32#64)) (V.v 30#5) = initState key (ctr + BitVec.ofNat 32 (i + 5)) nonce
  one : V.v 31#5 = P4 4#32 0#32 0#32 0#32
  dsv : ∀ q, q < 8 → V.m.read64 (F + BitVec.ofNat 64 (8 * q)) =
    (E.vregs.read (BitVec.ofNat 5 (8 + q))).extractLsb' 0 64

noncomputable def finA : List MI := [
  .s (.addLsr 8#5 8#5 23#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x00#5 0x00#5),
  .s (.add32 9#5 9#5 24#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x04#5 0x04#5),
  .s (.addLsr 10#5 10#5 24#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x08#5 0x08#5),
  .s (.add32 11#5 11#5 25#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x0c#5 0x0c#5),
  .s (.addLsr 12#5 12#5 25#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x10#5 0x10#5),
  .s (.add32 13#5 13#5 26#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x18#5 0x10#5 0x14#5 0x14#5),
  .s (.addLsr 14#5 14#5 26#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x10#5 0x02#5 0x02#5),
  .s (.add32 15#5 15#5 27#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x10#5 0x06#5 0x06#5),
  .s (.addLsr 16#5 16#5 27#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x10#5 0x0a#5 0x0a#5),
  .s (.add32 17#5 17#5 28#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x10#5 0x0e#5 0x0e#5),
  .s (.addLsr 19#5 19#5 28#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x10#5 0x12#5 0x12#5),
  .s (.add32 20#5 20#5 30#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1a#5 0x10#5 0x16#5 0x16#5),
  .s (.addLsr 21#5 21#5 30#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x13#5 0x13#5),
  .s (.addLsl 5#5 5#5 6#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x17#5 0x17#5),
  .s (.addLsl 7#5 7#5 8#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1b#5 0x10#5 0x03#5 0x03#5)]

noncomputable def finB : List MI := [
  .v (Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x07#5 0x07#5),
  .s (.addLsl 9#5 9#5 10#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1d#5 0x10#5 0x0b#5 0x0b#5),
  .s (.addLsl 11#5 11#5 12#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1e#5 0x10#5 0x0f#5 0x0f#5)]

noncomputable def finC : List MI := [
  .v (Instr.simdThreeSame true false 0x2#2 0x1b#5 0x10#5 0x13#5 0x13#5),
  .s (.addLsl 13#5 13#5 14#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1c#5 0x10#5 0x17#5 0x17#5),
  .s (.addLsl 15#5 15#5 16#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x01#5 0x01#5)]

noncomputable def finD : List MI := [
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x05#5 0x05#5),
  .s (.addLsl 17#5 17#5 19#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x09#5 0x09#5),
  .s (.addLsl 20#5 20#5 21#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x0d#5 0x0d#5)]

noncomputable def finE : List MI := [
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x11#5 0x11#5),
  .s (.addi 1#5 1#5 0x040#12),
  .v (Instr.simdThreeSame true false 0x2#2 0x19#5 0x10#5 0x15#5 0x15#5)]

/-! Pointwise evaluation of vector-op runs, for `simp` as pre-lemmas (no unfolding of whole functions). -/

/-! The vector part of `0x100a924 .. 0x100a9f0` on an abstract register file. -/
noncomputable def lA : List VOp := [.add 0 0 24, .add 4 4 24, .add 8 8 24, .add 12 12 24, .add 16 16 24,
    .add 20 20 24, .add 2 2 26, .add 6 6 26, .add 10 10 26, .add 14 14 26, .add 18 18 26, .add 22 22 26,
    .add 19 19 31, .add 23 23 31, .add 3 3 27]
noncomputable def lB : List VOp := [.add 7 7 28, .add 11 11 29, .add 15 15 30]
noncomputable def lC : List VOp := [.add 19 19 27, .add 23 23 28, .add 1 1 25]
noncomputable def lD : List VOp := [.add 5 5 25, .add 9 9 25, .add 13 13 25]
noncomputable def lE : List VOp := [.add 17 17 25, .add 21 21 25]
noncomputable def finV (f : BitVec 5 → BitVec 128) : BitVec 5 → BitVec 128 := vrun lE (vrun lD (vrun lC (vrun lB (vrun lA f))))

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FinB512
/-!
# q794n: the end of a 512-byte pass, part B (`0x100a9f4 .. 0x100aa40`)

Input blocks `i + 2` and `i + 3` loaded; the scalar block `i + 1` xored and stored; the first NEON
block `i + 2` xored into `v0..v3`; the counter `x28` stepped by 7.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

noncomputable def eorF : List MI := [
  .s (.eor64 5#5 5#5 6#5),
  .s (.eor64 7#5 7#5 8#5),
  .s (.eor64 9#5 9#5 10#5),
  .s (.eor64 11#5 11#5 12#5),
  .s (.eor64 13#5 13#5 14#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x00#5 0x00#5),
  .s (.eor64 15#5 15#5 16#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x19#5 0x03#5 0x01#5 0x01#5),
  .s (.eor64 17#5 17#5 19#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x02#5 0x02#5),
  .s (.eor64 20#5 20#5 21#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x03#5 0x03#5)]

/-- After part B (at `0x100aa44`). -/
structure F5b (out inp : BitVec 64) (key nonce : List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (V U : Vw) :
    Prop where
  m : U.m = wblk V.m (out + BitVec.ofNat 64 (64 * (i + 1))) (dI key nonce ctr (i + 1) V.m inp)
  sp : U.sp = V.sp
  ps : U.ps = V.ps
  x0 : U.r 0#5 = out + BitVec.ofNat 64 (64 * (i + 2))
  x1 : U.r 1#5 = inp + BitVec.ofNat 64 (64 * (i + 4))
  x28 : U.r 28#5 = V.r 28#5 + (0x007#12).zeroExtend 64
  oth : ∀ j : BitVec 5, j ∈ [2#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 29#5, 30#5, 31#5] → U.r j = V.r j
  v1 : ∀ q, q < 8 → dv (U.v 0#5) (U.v 1#5) (U.v 2#5) (U.v 3#5) q =
    sw (ks key nonce (ctr + BitVec.ofNat 32 (i + 2))) q ^^^ V.m.read64 (adr (inp + BitVec.ofNat 64 (64 * (i + 2))) q)
  v24 : ∀ q, q < 8 → dv (U.v 24#5) (U.v 25#5) (U.v 26#5) (U.v 27#5) q =
    V.m.read64 (adr (inp + BitVec.ofNat 64 (64 * (i + 3))) q)
  vo : ∀ j : BitVec 5, j ∉ [0#5, 1#5, 2#5, 3#5, 24#5, 25#5, 26#5, 27#5] → U.v j = V.v j

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FinC512
/-!
# q794n: the end of a 512-byte pass, part C1 (`0x100aa44 .. 0x100aa60`)

NEON blocks `i + 2` and `i + 3` stored; input blocks `i + 4` and `i + 5` loaded.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

/-- Output block `j` written. -/
noncomputable def wb (key nonce : List (BitVec 8)) (ctr : BitVec 32) (out inp : BitVec 64) (j : Nat) (m : Memory) : Memory :=
  wblk m (out + BitVec.ofNat 64 (64 * j)) (dI key nonce ctr j m inp)

noncomputable def eorG : List MI := [
  .v (Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x04#5 0x04#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x19#5 0x03#5 0x05#5 0x05#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x06#5 0x06#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x07#5 0x07#5)]

/-- At `0x100aa64`. -/
structure G5 (key nonce : List (BitVec 8)) (ctr : BitVec 32) (out inp : BitVec 64) (i : Nat) (U Z : Vw) :
    Prop where
  m : Z.m = wb key nonce ctr out inp (i + 3) (wb key nonce ctr out inp (i + 2) U.m)
  sp : Z.sp = U.sp
  ps : Z.ps = U.ps
  x0 : Z.r 0#5 = out + BitVec.ofNat 64 (64 * (i + 4))
  x1 : Z.r 1#5 = inp + BitVec.ofNat 64 (64 * (i + 6))
  r : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → Z.r j = U.r j
  v0 : ∀ q, q < 8 → dv (Z.v 0#5) (Z.v 1#5) (Z.v 2#5) (Z.v 3#5) q =
    (wb key nonce ctr out inp (i + 2) U.m).read64 (adr (inp + BitVec.ofNat 64 (64 * (i + 4))) q)
  v4 : ∀ q, q < 8 → dv (Z.v 4#5) (Z.v 5#5) (Z.v 6#5) (Z.v 7#5) q =
    Z.m.read64 (adr (inp + BitVec.ofNat 64 (64 * (i + 5))) q)
  vo : ∀ j : BitVec 5, j ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5] → Z.v j = U.v j

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FinD512
/-!
# q794n: the end of a 512-byte pass, part C2 (`0x100aa64 .. 0x100aad4`)

NEON blocks `i + 4 .. i + 7` stored; the rows `A, B, C` and `D (i + 2)` reloaded; the four `D`
rows stepped by 8. The result is `L5 i` at the loop branch `0x100aad8`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

noncomputable def eorH : List MI := [.v (Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x08#5 0x08#5)]
noncomputable def eorI : List MI := [.v (Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x09#5 0x09#5)]
noncomputable def eorJ : List MI := [
  .v (Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x0a#5 0x0a#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x0b#5 0x0b#5)]
noncomputable def eorK : List MI := [
  .v (Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x0c#5 0x0c#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x0d#5 0x0d#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x0e#5 0x0e#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x0f#5 0x0f#5)]
noncomputable def eorL : List MI := [
  .v (Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x10#5 0x10#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x11#5 0x11#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x12#5 0x12#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x13#5 0x13#5)]
noncomputable def eorM : List MI := [
  .v (Instr.simdImmShift true false 0x4#4 0x1#3 0x0a#5 0x1f#5 0x00#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x0c#5 0x03#5 0x14#5 0x14#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x15#5 0x15#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x16#5 0x16#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x0f#5 0x03#5 0x17#5 0x17#5)]
noncomputable def addN : List MI := [
  .v (Instr.simdThreeSame true false 0x2#2 0x00#5 0x10#5 0x1b#5 0x1b#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x00#5 0x10#5 0x1c#5 0x1c#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x00#5 0x10#5 0x1d#5 0x1d#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x00#5 0x10#5 0x1e#5 0x1e#5)]

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Exit512
/-!
# q794n: leaving the 512-byte loop (`0x100aadc ..`)

`adds x2, #0x200`; `d8..d15` reloaded (zero-extended); the stack rows wiped; then the epilogue
(no bytes left), the 256-byte loop (at least 192 left) or the scalar block loop. The runs after the
`ldp d` are taken from `zx8 E`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

noncomputable def ushr2 : List MI := [.v (Instr.simdImmShift true true 0x7#4 0x6#3 0x00#5 0x1f#5 0x00#5)]
noncomputable def subs3 : List MI := [
  .v (Instr.simdThreeSame true true 0x2#2 0x00#5 0x10#5 0x1b#5 0x1b#5),
  .v (Instr.simdThreeSame true true 0x2#2 0x00#5 0x10#5 0x1c#5 0x1c#5),
  .v (Instr.simdThreeSame true true 0x2#2 0x00#5 0x10#5 0x1d#5 0x1d#5)]
noncomputable def zero6 : List MI := [
  .v (Instr.simdThreeSame true true 0x0#2 0x19#5 0x03#5 0x19#5 0x19#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x1a#5 0x1a#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x1b#5 0x1b#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x1c#5 0x1c#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x1d#5 0x1d#5),
  .v (Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x1e#5 0x1e#5)]

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Set512
/-!
# q794n: the 512-byte path's setup (`0x1009a44 .. 0x1009a98`)

The frame `sub sp, sp, #0xc0`, the state loads, the rows `A, B, C` stored at `sp`, the counters
`D 2 .. D 5`, the step `4`, `d8..d15` saved at `F`, and `x2 - 512`: `O5` at block 0.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

noncomputable def add27 : List MI := [.v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1b#5 0x1b#5)]
noncomputable def setM5 : List MI := [
  .v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1b#5 0x1c#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1c#5 0x1d#5),
  .v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1d#5 0x1e#5),
  .v (Instr.simdImmShift true false 0x4#4 0x2#3 0x0a#5 0x1f#5 0x1f#5)]

end Q794N
end


