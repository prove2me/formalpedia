-- Prove2me | solution 1 for Q812AM3.slowK_of_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T16:19:47.114842+00:00
-- url     : https://prove2.me/submissions/bd1c64fc-f4e1-4805-85ed-612337f3f5ff

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_dd.hex_31.Thm_Arm64Ct_ctTraceEquiv_append
import Theorems.hex_aa.hex_71.Thm_Arm64Ct_ctTraceEquiv_of_clean
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_87.hex_c1.Thm_Q772_Wrote_isRw_q837l
import Theorems.hex_7b.hex_70.Thm_Q772_Wrote_mono_q837l
import Theorems.hex_27.hex_4b.Thm_Q772_Wrote_trans_q837l
import Theorems.hex_de.hex_6f.Thm_Q772_Wrote_w64_q837l
import Theorems.hex_ae.hex_24.Thm_Q772_code_write64_q837l
import Theorems.hex_e6.hex_23.Thm_Q772_isRw_congr_q837l
import Theorems.hex_44.hex_b0.Thm_Q772_read64_congr_q837l
import Theorems.hex_a2.hex_b7.Thm_Q772_rwN_write64_q837l
import Theorems.hex_14.hex_de.Thm_Q812AM3_AC_hal_q837l
import Theorems.hex_77.hex_e3.Thm_Q812AM3_AC_hlt_q837l
import Theorems.hex_21.hex_61.Thm_Q812AM3_AC_mb_q837l
import Theorems.hex_5e.hex_a3.Thm_Q812AM3_AC_os_q837l
import Theorems.hex_dd.hex_79.Thm_Q812AM3_AC_short_q837l
import Theorems.hex_2c.hex_3c.Thm_Q812AM3_AC_si_q837l
import Theorems.hex_02.hex_02.Thm_Q812AM3_AC_sp80_q837l
import Theorems.hex_98.hex_40.Thm_Q812AM3_AC_stk_q837l
import Theorems.hex_7a.hex_e0.Thm_Q812AM3_AC_w336Rw_q837l
import Theorems.hex_07.hex_3d.Thm_Q812AM3_AC_win336_q837l
import Theorems.hex_07.hex_2f.Thm_Q812AM3_canMap_none_q837l
import Theorems.hex_b4.hex_19.Thm_Q812AM3_ctxB_q837l
import Theorems.hex_6a.hex_73.Thm_Q812AM3_ctxF_q837l
import Theorems.hex_7d.hex_5b.Thm_Q812AM3_ctx_image_q837l
import Theorems.hex_9b.hex_6e.Thm_Q812AM3_ctx_word_q837l
import Theorems.hex_63.hex_1a.Thm_Q812AM3_fB_nat_q837l
import Theorems.hex_28.hex_17.Thm_Q812AM3_fM_rd_q837l
import Theorems.hex_0e.hex_d2.Thm_Q812AM3_fM_rwN_q837l
import Theorems.hex_f9.hex_26.Thm_Q812AM3_fM_wrote_q837l
import Theorems.hex_91.hex_50.Thm_Q812AM3_fR_hi_q837l
import Theorems.hex_67.hex_15.Thm_Q812AM3_inR_cases_q837l
import Theorems.hex_41.hex_af.Thm_Q812AM3_inR_sub_q837l
import Theorems.hex_43.hex_3f.Thm_Q812AM3_inRange_add_q837l
import Theorems.hex_b6.hex_7e.Thm_Q812AM3_isRw_of_lazy_q837l
import Theorems.hex_e2.hex_96.Thm_Q812AM3_keepF64i_q837l
import Theorems.hex_13.hex_ae.Thm_Q812AM3_lazy_dflt_q837l
import Theorems.hex_e0.hex_92.Thm_Q812AM3_mTail_q837l
import Theorems.hex_c9.hex_bb.Thm_Q812AM3_mz_cells_in_q837l
import Theorems.hex_9c.hex_03.Thm_Q812AM3_mz_cells_out_q837l
import Theorems.hex_0b.hex_38.Thm_Q812AM3_nimg_page_q837l
import Theorems.hex_90.hex_03.Thm_Q812AM3_np_inMetaArea_q837l
import Theorems.hex_11.hex_8e.Thm_Q812AM3_pRun_q837l
import Theorems.hex_6a.hex_59.Thm_Q812AM3_pg_bytes_q837l
import Theorems.hex_f8.hex_e6.Thm_Q812AM3_r28_img_q837l
import Theorems.hex_a9.hex_55.Thm_Q812AM3_r28_mut_q837l
import Theorems.hex_a0.hex_31.Thm_Q812AM3_r28_set_q837l
import Theorems.hex_03.hex_30.Thm_Q812AM3_r28_toNat_q837l
import Theorems.hex_1a.hex_fb.Thm_Q812AM3_r398_img_q837l
import Theorems.hex_a1.hex_9e.Thm_Q812AM3_r398_set_q837l
import Theorems.hex_98.hex_04.Thm_Q812AM3_r398_toNat_q837l
import Theorems.hex_83.hex_da.Thm_Q812AM3_rM1_rd_q837l
import Theorems.hex_8b.hex_d4.Thm_Q812AM3_rM1_u64_q837l
import Theorems.hex_ba.hex_34.Thm_Q812AM3_rM1_wrote_q837l
import Theorems.hex_f8.hex_e8.Thm_Q812AM3_slowM_q837l
import Theorems.hex_4a.hex_16.Thm_Q812AM3_slowTail_q837l
import Theorems.hex_2d.hex_2c.Thm_Q812AM3_spnf_perm_q837l
import Theorems.hex_d6.hex_35.Thm_Q812AM3_spnf_rd_q837l
import Theorems.hex_7b.hex_fb.Thm_Q812AM3_spnf_vm_q837l
import Theorems.hex_35.hex_92.Thm_Q812AM3_sub_inR_q837l
import Theorems.hex_7f.hex_b0.Thm_Q812AM3_thr64_q837l
import Theorems.hex_71.hex_63.Thm_Q812AM3_top_rw_q837l
import Theorems.hex_7d.hex_18.Thm_Q812AM3_u64_rwN_q837l
import Theorems.hex_53.hex_df.Thm_Q812AM3_u64_same_q837l
import Theorems.hex_c2.hex_6f.Thm_Q812AM3_u64_w64_q837l
import Theorems.hex_66.hex_73.Thm_Q812AM3_uhi_q837l
import Theorems.hex_9c.hex_8e.Thm_Q812AM3_win50_set_q837l
import Theorems.hex_5c.hex_ef.Thm_Q812AM3_x_lsr12_0_q837l
import Theorems.hex_b0.hex_86.Thm_Q812CF4_sSt_q837l
import Theorems.hex_92.hex_e0.Thm_Q812Fr2_add_ofNat_add_q837l
import Theorems.hex_cb.hex_2f.Thm_Q812Fr2_len_leBytes32_q837l
import Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l
import Theorems.hex_12.hex_fa.Thm_Q812L2_SV_cast_q837l
import Theorems.hex_47.hex_91.Thm_Q812L2_allPerm_congr_q837l
import Theorems.hex_cd.hex_b8.Thm_Q812L2_stJ_q837l
import Theorems.hex_4e.hex_52.Thm_Q812L2_stR_q837l
import Theorems.hex_67.hex_a1.Thm_Q812L2_x_addi_q837l
import Theorems.hex_5a.hex_40.Thm_Q812L2_x_b_q837l

section
-- module Solutions.Q837L.Q772.Mem
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

/-! ## `frame` and `bound` -/


theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

theorem allPerm_rw (m : Memory) (p : Option Perm → Bool) (hp : p (some Perm.rw) = true) :
    ∀ n (a : BitVec 64), RwN m a n → m.allPerm p a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.1, hp, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_rw (m : Memory) :
    ∀ n (a : BitVec 64), RwN m a n → m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_rw m _ (by decide) n a h, allMeta_rw m n a h]
  rfl

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  unfold Off at h
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem read8_write64_off (m : Memory) (a x : BitVec 64) (v : BitVec 64) (h : Off x a 8) :
    (m.write64 a v).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 7) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 6) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 5) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 4) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem bytes64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h2 : i < 16
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h3 : i < 24
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h4 : i < 32
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h5 : i < 40
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h6 : i < 48
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h7 : i < 56
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  unfold Mem.read64 Mem.write64
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes64 v

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr_q837l (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

end Q772
end

section
-- module Solutions.Q837L.Q772.Exec
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-! ## Register-only and control-flow instructions -/

theorem exec_adrp (s : State) (d : BitVec 5) (off pcv v : BitVec 64) (hd : (d == 31#5) = false)
    (hpc : s.pc = pcv) (h : (pcv &&& 0xfffffffffffff000#64) + off = v) :
    execInstPure (.adr true (.gpr d) off) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hpc; subst h
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, if_true,
    Bool.false_eq_true, if_false]

/-! ## Loads and stores -/

theorem exec_ldr (s : State) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hd : (d == 31#5) = false) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (hr : s.mem.canRead ea sz.bytes = true)
    (hv : ldVal w (s.mem.readSized sz false ea) = v) :
    execInstPure (.ldr w sz false (.gpr d) addr) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hv
  simp only [execInstPure, execLdr, hal, hea, hr, Bool.not_true, Bool.false_eq_true, if_false]
  cases w <;> simp [ldVal, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem eff_ldr (s s' : State) (w : Width) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ea : BitVec 64) (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : (evalAddrMode s addr).1 = ea) (hr : s.mem.canRead ea sz.bytes = true) :
    instEffects s s' (.ldr w sz false rt addr) = [.memRead ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hr, Bool.not_true, Bool.false_eq_true, if_false]

end Q772
end

section
-- module Solutions.Q837L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n := fun i hi => h.isRw_q837l (hx i hi)


end Q772
end

section
-- module Solutions.Q837L.Q812.Frame2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem mul_succ_le {k i S : Nat} (h : k < i) : k * S + S ≤ i * S := by
  have := Nat.mul_le_mul_right S (show k + 1 ≤ i by omega)
  rw [Nat.succ_mul] at this; exact this

/-! ## Geometry of groups -/

theorem si_wf {st : MallocngState} (hsi : StateInv st) : ∀ g ∈ st.groups, GroupWf st g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_parent {st : MallocngState} (hsi : StateInv st) :
    ∀ g ∈ st.groups, ∀ pid pidx, g.parentSlot = some (pid, pidx) →
    ∃ pg ∈ st.groups, pg.groupId = pid ∧
      ∃ (h : pidx < pg.slots.length) (preq off : Nat),
        pg.slots[pidx]'h = .nestedGroup g.groupId preq off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_metaAreas {st : MallocngState} (hsi : StateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem sizeClassUnits_pos : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc := by decide

theorem gfacts {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) : GFacts g := by
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, _, h12, h13, _, _, _, h17, _, _, _, _, _, _, h24⟩ := hwf
  refine ⟨?_, h17, ?_, ?_, ?_, ?_⟩
  · unfold GroupDesc.stride groupStride
    rcases h9 with h9 | h9
    · simp only [h9, if_true]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have := hc.2; omega
      · have := sizeClassUnits_pos _ h9
        unfold sizeClassStride UNIT; omega
    · have := (h10 h9).2.1
      simp only [h9, MMAP_SC]; simp
      omega
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.1; omega
    · rename_i hp; exact (h13 (by omega)).2.1
  · intro hp; unfold fpLen; simp only [hp, if_true]; exact (h12 hp).2.2.2.1
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.2; unfold PURE_USER_VA_LIMIT at this; omega
    · rename_i hp; have := (h13 (by omega)).2.2; unfold PURE_USER_VA_LIMIT at this; omega
  · intro k hk o r hs
    have := h24 k hk
    revert this hs
    cases g.slots[k] with
    | free _ => intro hs _; simp [slotInt] at hs
    | userAlloc aid req off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1
    | nestedGroup cid preq off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1


theorem wf_slot {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) :
    ∀ (idx : Nat) (hidx : idx < g.slots.length),
    let bitSet := ((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)
    match g.slots[idx]'hidx with
    | .free _ => bitSet = true
    | .userAlloc aid req off =>
        bitSet = false ∧
        aid < st.nextAllocId ∧
        off ≤ 255 ∧
        16 * off + req + 4 ≤ g.stride ∧
        (MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC) ∧
        (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096)
    | .nestedGroup cgid preq off =>
        bitSet = false ∧
        g.sc < 48 ∧
        off ≤ 255 ∧
        16 * off + preq + 4 ≤ g.stride ∧
        ∃ cg ∈ st.groups,
          cg.groupId = cgid ∧
          cg.sc < g.sc ∧
          cg.mapPages = 0 ∧
          cg.parentSlot = some (g.groupId, idx) ∧
          cg.nestingDepth = g.nestingDepth + 1 ∧
          cg.groupAddr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
          preq = cg.nestedBytes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h24⟩ := hwf
  exact h24

theorem isChild_of_slot {st : MallocngState} (hsi : StateInv st) {p : GroupDesc}
    (hp : p ∈ st.groups) {idx : Nat} (hidx : idx < p.slots.length) {cid preq off : Nat}
    (hs : p.slots[idx] = .nestedGroup cid preq off) : ∃ c, IsChild st p c ∧ c.groupId = cid := by
  have h := wf_slot (si_wf hsi p hp) idx hidx
  simp only [hs] at h
  obtain ⟨_, _, _, hb, cg, hcg, hid, _, hmp, _, hdep, haddr, hpreq⟩ := h
  subst hpreq; subst hid
  exact ⟨cg, ⟨hp, hcg, hmp, hdep, idx, hidx, off, hs, hb, haddr⟩, rfl⟩

theorem parent_of {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    (h0 : g.mapPages = 0) : ∃ p, IsChild st p g := by
  have hwf := si_wf hsi g hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _⟩ := hwf
  cases hps : g.parentSlot with
  | none => have := h11.1 hps; omega
  | some ps =>
    obtain ⟨pid, pidx⟩ := ps
    obtain ⟨pg, hpg, _, hidx, preq, off, hs⟩ := si_parent hsi g hg pid pidx hps
    obtain ⟨c, hc, hcid⟩ := isChild_of_slot hsi hpg hidx hs
    have : c = g := nodup_map_inj (si_ids hsi) hc.2.1 hg hcid
    subst this; exact ⟨pg, hc⟩

theorem slotAddr_toNat {st : MallocngState} (hsi : StateInv st) {g : GroupDesc}
    (hg : g ∈ st.groups) {k : Nat} (hk : k < g.slots.length) (o : Nat) (ho : 16 * o + 4 ≤ g.stride) :
    (g.slotAddr k + BitVec.ofNat 64 (16 * o)).toNat = g.groupAddr.toNat + (16 + k * g.stride + 16 * o) := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp; have := F.bound
  unfold GroupDesc.slotAddr
  rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l]
  omega

theorem slotInt_fp {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k : Nat} (hk : k < g.slots.length) {o r : Nat} (hor : 16 * o + r + 4 ≤ g.stride)
    {a : BitVec 64} : InSlotInt g k o r a → InFp g a := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp
  unfold InSlotInt InFp InRange; omega

theorem child_geom {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c) :
    ∃ idx, ∃ hidx : idx < p.slots.length, ∃ off,
      p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
      16 * off + c.nestedBytes + 4 ≤ p.stride ∧
      ∀ a, InFp c a ↔ InSlotInt p idx off c.nestedBytes a := by
  obtain ⟨hp, _, hmp, _, idx, hidx, off, hs, hb, haddr⟩ := hc
  refine ⟨idx, hidx, off, hs, hb, fun a => ?_⟩
  have h1 := slotAddr_toNat hsi hp hidx off (by omega)
  rw [← haddr] at h1
  have : fpLen c = c.nestedBytes := by unfold fpLen; simp [hmp]
  unfold InFp InSlotInt InRange; rw [this, h1]

theorem fp_child {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c)
    {a : BitVec 64} (ha : InFp c a) : InFp p a := by
  obtain ⟨idx, hidx, off, _, hb, hiff⟩ := child_geom hsi hc
  exact slotInt_fp hsi hc.1 hidx hb ((hiff a).1 ha)

theorem fp_top_eq {g : GroupDesc} (hp : 0 < g.mapPages) {a : BitVec 64} :
    InFp g a ↔ InRange g.groupAddr (g.mapPages * 4096) a := by
  unfold InFp fpLen; simp [hp]

theorem fp_top {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth < n → InFp g a → InTopGroup st a := by
  intro n
  induction n with
  | zero => intro g _ h; omega
  | succ n ih =>
    intro g hg hlt ha
    by_cases h0 : g.mapPages = 0
    · obtain ⟨p, hp⟩ := parent_of hsi hg h0
      exact ih p hp.1 (by have := hp.2.2.2.1; omega) (fp_child hsi hp ha)
    · exact ⟨g, hg, by omega, (fp_top_eq (by omega)).1 ha⟩


/-! ## User blocks -/

theorem mem_userBlocks {st : MallocngState} {e : BitVec 64 × Nat} (he : e ∈ userBlocks st) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ e = (h.slotAddr j + BitVec.ofNat 64 (16 * off), req) := by
  unfold userBlocks at he
  rw [List.mem_flatMap] at he
  obtain ⟨h, hh, he⟩ := he
  rw [List.mem_filterMap] at he
  obtain ⟨⟨sl, j⟩, hx, hfx⟩ := he
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hx
  obtain ⟨hj, hsl⟩ := hx
  cases sl with
  | free _ => simp at hfx
  | nestedGroup _ _ _ => simp at hfx
  | userAlloc aid req off =>
    simp only [Option.some.injEq] at hfx
    exact ⟨h, hh, j, hj, aid, req, off, hsl, hfx.symm⟩

theorem live_slot {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ 16 * off + req + 4 ≤ h.stride ∧
      InSlotInt h j off req a := by
  obtain ⟨e, he, hr⟩ := ha
  obtain ⟨h, hh, j, hj, aid, req, off, hs, rfl⟩ := mem_userBlocks ((List.Perm.mem_iff habs).1 he)
  have F := gfacts (si_wf hsi h hh)
  have hb := F.slot j hj off req (by rw [hs]; rfl)
  refine ⟨h, hh, j, hj, aid, req, off, hs, hb, ?_⟩
  have := slotAddr_toNat hsi hh hj off (by omega)
  unfold InRange at hr; unfold InSlotInt; simp only at hr; omega

theorem live_top {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) : InTopGroup st a := by
  obtain ⟨h, hh, j, hj, _, _, _, _, hb, hin⟩ := live_slot hsi habs ha
  exact fp_top hsi _ h hh (Nat.lt_succ_self _) (slotInt_fp hsi hh hj hb hin)


/-! ## Memory transfer -/

/-! ## Groups in memory -/


/-! ## The context and `meta` areas -/

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

end Q812Fr2
end

section
-- module Solutions.Q837L.Q812.Wrap2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 level 1: `malloc`, `free` and `realloc(NULL, n)` as tail calls

`malloc` and `free` are one `b` to `__libc_malloc_impl` / `__libc_free`; `realloc(NULL, n)` runs
ten instructions of `__libc_realloc` (saving and restoring `x29 x30 x21 x22` on the stack) and
branches to `__libc_malloc_impl` with `x0 = n`. Each contract follows from the callee's contract
(`minv_mallocImplOk_v2`, `minv_libcFreeOk_v2`) applied to the state at the tail branch's target.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812W2

/-! ## A tail call in lockstep -/

/-! ## Steps before the tail branch -/

/-! ## Return sites -/

/-! ## A state with only its program counter changed -/

/-! ## `malloc` -/

/-! ## `free` -/

/-! ## `realloc(NULL, n)`: the ten instructions before the tail branch -/

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem e_nil (u u' : State) (i : Instr) (hd : u.dit = true) (hcov : isDitCovered i = true)
    (hb : instEffectsBase u u' i = []) : instEffects u u' i = [] := by
  unfold instEffects; rw [hd, hcov]; exact hb

theorem x_stpPre (u : State) (off : BitVec 64) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    execInstPure (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)) u
      = { u with mem := ((u.mem.write64 (u.sp + off) (u.regs.read 29)).write64 (u.sp + off + 8#64)
          (u.regs.read 30)), sp := u.sp + off, pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.PreIndex .sp off) = (u.sp + off, some (.sp, u.sp + off)) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.writeReg64]
  rfl

theorem e_stpPre (u u' : State) (off : BitVec 64) (hd : u.dit = true) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off))
      = [.memWrite (u.sp + off) 8, .memWrite (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.PreIndex .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_stp (u : State) (r1 r2 : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false) :
    execInstPure (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)) u
      = { u with mem := ((u.mem.write64 (u.sp + off) (u.regs.read r1)).write64 (u.sp + off + 8#64)
          (u.regs.read r2)), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.readReg64, h1, h2]

theorem e_stp (u u' : State) (r1 r2 : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off))
      = [.memWrite (u.sp + off) 8, .memWrite (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_ldpPost (u : State) (off : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    execInstPure (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)) u
      = { u with regs := ((u.regs.write 29 (u.mem.read64 u.sp)).write 30
          (u.mem.read64 (u.sp + 8#64))), sp := u.sp + off, pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.PostIndex .sp off) = (u.sp, some (.sp, u.sp + off)) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rfl

theorem e_ldpPost (u u' : State) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off))
      = [.memRead u.sp 8, .memRead (u.sp + 8#64) 8] := by
  have e : (evalAddrMode u (.PostIndex .sp off)).1 = u.sp := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_movsp (u : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) u
      = { u with regs := u.regs.write 29 u.sp, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [addWC_add, BitVec.add_zero]

theorem x_movx (u : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm,
    shift64]

/-! ## The states of the prefix -/

theorem al16 (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 15#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem spAl (u : State) (h : u.sp.toNat % 16 = 0) : u.spAligned = true := by
  unfold CpuState.spAligned
  rw [show (0b1111#64 : BitVec 64) = 15#64 from rfl, al16 _ h]
  rfl

theorem wrote_w64' {A : BitVec 64 → Prop} {m m' : Memory} (w : Q772.Wrote A m m') (a v : BitVec 64)
    (ha : Q772.InSet A a 8) (h : Q772.RwN m a 8) : Q772.Wrote A m (m'.write64 a v) :=
  w.trans_q837l (Q772.Wrote.w64_q837l v ha (w.rwN h))

/-! ## What the stack writes keep -/

/-! ## `realloc(NULL, n)` -/

end Q812W2
end

section
-- module Solutions.Q837L.Q812.Calloc1
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: stepping tools

One instruction of `calloc` (`0x100b238`–`0x100b318`), of the `malloc` stub, or of the leaf
`__malloc_allzerop` (`0x100cbb4`–`0x100cd20`), the same in both runs, inside a `calloc` call
entered at `s` (whose return addresses lie below `0x100b238`).

`RV E u X v dom ps`: the state `u` of the leaf `__malloc_allzerop` entered at `E`: at `X`, with
the registers of `dom` holding `v`, the flags `ps` (when known), and memory, stack pointer and
the registers above `x18` as at `E`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

/-! ## One step inside `calloc` -/

/-! ## Register files -/

theorem rd_wr (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

/-! ## The leaf's states -/

end Q812C

namespace Q812C

/-! ## Flags of a subtraction -/

theorem fsub64_z (x y : BitVec 64) : (fsub64 x y).z = decide (x = y) := by
  unfold fsub64 AddWithCarry64
  simp only
  by_cases h : x = y
  · subst h; simp
    bv_omega
  · simp [h]
    bv_omega

end Q812C
end

section
-- module Solutions.Q837L.Q812.Calloc2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: the leaf `__malloc_allzerop` (`0x100cbb4`–`0x100cd20`)

On a block `P` whose in-band header and group `meta` are as `mallocng` lays them out, the leaf
returns `1` exactly when the block's group is individually mapped (size class 63) or a trimmed
single-slot group, and `0` otherwise, reading only the header, the `meta`, the `meta_area` check
word, the secret and the size-class table.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem and_page (n : Nat) (hn : n < 2^64) : n &&& 18446744073709547520 = n / 4096 * 4096 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (18446744073709547520 : Nat) = (2^52 - 1) * 2^12 by rfl,
    show (4096 : Nat) = 2^12 by rfl, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : 12 ≤ i
  · simp only [h, decide_true, Bool.true_and, show i - 12 + 12 = i by omega]
    by_cases h2 : i - 12 < 52
    · simp [h2]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h2, this]
  · simp [h]
theorem toNat_page (F : BitVec 64) : (F &&& 0xfffffffffffff000#64).toNat = F.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]; exact and_page _ F.isLt

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).fst = x - y := by
  unfold AddWithCarry64; simp; bv_omega

end Q812C
end

section
-- module Solutions.Q837L.Q812.Calloc3
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: the inputs of `__malloc_allzerop` from the representation

For a user block `P` of a group `g` of the pure state `st` that `MRep` lays out in memory, the
bytes the leaf reads are the slot header, the group's `meta` pointer, the `meta` fields, the
`meta_area` check word and the context's secret (`AZ`), and the leaf returns `1` only for a group of
size class 63 or a trimmed single-slot group.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

/-! ## Little-endian words from bytes -/

theorem or8 (a x : Nat) : a * 2 ^ 8 ||| x % 2 ^ 8 = a * 2 ^ 8 + x % 2 ^ 8 := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]

theorem le64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem rwN_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (n : Nat) (hn : n ≤ bs.length) : Q772.RwN m a n := fun i hi => (h i (by omega)).1

theorem u64_read {m : Memory} {a v : BitVec 64} (h : U64At m a v) :
    m.read64 a = v ∧ m.canRead a 8 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 8 (Nat.le_refl _))⟩
  unfold Mem.read64
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 2 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 3 (by simp [leBytes64, leBytes32, leBytes16])).2,
    (h 4 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 5 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 6 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 7 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le64 v

/-! ## The flags word of a `meta` -/

/-! ## Read-only data: the size-class table -/

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q837L.Q812.Svc
/-!
# q812: one lockstep `svc #0` step

`stSvc`: one `svc #0`, the same in both runs, under `kernelProgram k`: the next states are the
kernel's results `wrapSvcState (S b) (k (S b))`, the step's effects those of `linuxSvcEffects`.
`stSvcRet`: the register-only system calls (`brk`, `munmap`, `mremap`, `mmap`, `madvise`) when
both runs agree on the arguments, on the result `x0`, and the kernel returns normally.
`stPlace`: a placing call (`mmap`, `mremap`) under `KernelOk k` and the two runs' `PlacementView`.
`stMremap`: the `svc` of the `mremap` wrapper at `0x100d244`, with the kernel's normal return
derived from `execMremapRel` (pc + 4, only `x0`, memory and the budget changed).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Sv

open Q812C (TR)

/-! ## The `svc` instruction and its effects -/

theorem instEffects_svc (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
  unfold instEffects
  split
  · rfl
  · rfl

theorem readReg64_gpr (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.read i := by
  unfold CpuState.readReg64
  simp [h]

theorem clean_svcObs (nr : BitVec 64) (l : List (BitVec 64)) : Arm64Ct.Clean [.svcObs nr l] := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  rfl

/-! ## The kernel's result -/

theorem wrap_cells (s r : State) (a : BitVec 64) :
    (wrapSvcState s r).mem.cells a = if (s.mem.perm a).frozen then s.mem.cells a else r.mem.cells a :=
  rfl

/-! ## One `svc #0` in both runs -/

/-! ## `mremap` -/

theorem status_setStatus (s : State) (e : ExecStatus) (h : (s.setStatus e).status = .Running) :
    e = .Running := h

theorem ite_eq_or {c : Prop} [Decidable c] {x a b : State} (h : x = if c then a else b) :
    x = a ∨ x = b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl h
  · rw [if_neg hc] at h; exact Or.inr h

/-! ## Normal returns -/

end Q812Sv
end

section
-- module Solutions.Q837L.Q812.Realloc3S
/-!
# q812 `realloc` over `MInv_v3`: tools for the `mremap` path

One instruction below the realloc frame (`cst2`, for the `mremap` wrapper, `__syscall_ret` and
`__errno_location`, whose pcs lie below `0x100b238`: these steps run with the stack pointer below
the call's entry stack pointer); the outcomes of a MAYMOVE `mremap` of a plain anonymous
read-write mapping (`mremap_out`); and the observables of `Mem.remapRw`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR)

/-! ## One step with the stack pointer below the entry's -/

theorem nns2 {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hsp : u.sp.toNat < t.sp.toNat) (hm : ¬ InMain pcv) : ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, -, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [h1] at hsp; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

/-- One instruction, the same in both runs, with the next states given, the stack pointer strictly
below the entry's. -/
theorem cst2 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i) (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain pcv := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) pcv o i eff (fun b _ => T b) hdec ha ho h4 hi hg hpc
    (fun b => nns2 (hg b).2.1 (hpc b) (hsp b) hpv) hx he hc h

/-! ## `mremap` -/


/-! ## `remapRw`'s observables -/

/-! ## Instructions of the wrapper, `__syscall_ret` and `__errno_location` -/


theorem x_bcN (u : State) (c : CondCode) (off : BitVec 64) (h : ConditionHolds c u.pstate = false) :
    execInstPure (.bCond c off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, h, CpuState.advancePC]

theorem x_cmn4096 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 4096#64 false).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]


/-! ## Memory helpers -/


theorem code_wrap {S r : State} (h : Q772.Code S.mem) : Q772.Code (wrapSvcState S r).mem := by
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  have hf : (S.mem.perm (0x1001000#64 + BitVec.ofNat 64 i)).frozen = true := by rw [h1]; rfl
  have hc : (wrapSvcState S r).mem.cells (0x1001000#64 + BitVec.ofNat 64 i) =
      S.mem.cells (0x1001000#64 + BitVec.ofNat 64 i) := by
    rw [Q812Sv.wrap_cells, if_pos hf]
  refine ⟨?_, ?_⟩
  · unfold Mem.perm at h1 ⊢; rw [hc]; exact h1
  · unfold Mem.read8 at h2 ⊢; rw [hc]; exact h2


/-! ## More instruction forms -/

theorem x_stsp (u : State) (r : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hw : Q772.RwN u.mem (u.sp + off) 8) (hr : (r == 31#5) = false) :
    execInstPure (.str .X64 (.gpr r) (.Offset .sp off)) u
      = { u with mem := u.mem.write64 (u.sp + off) (u.regs.read r), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw, Bool.not_true,
    Bool.false_eq_true, if_false, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.readReg64, hr]

theorem e_stsp (u u' : State) (r : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true) (hw : Q772.RwN u.mem (u.sp + off) 8) :
    instEffects u u' (.str .X64 (.gpr r) (.Offset .sp off)) = [.memWrite (u.sp + off) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self, if_true]

end Q812R3S
end

section
-- module Solutions.Q837L.Q812.Realloc3W
/-!
# q812 `realloc` over `MInv_v3`: the `mremap` wrapper (`0x100d214`)

The wrapper `__mremap` (`__vm_wait` skipped: `MREMAP_FIXED` is not set), its `svc` (the kernel
`k`, `KernelOk`), `__syscall_ret` (`0x100b1fc`) with `__errno_location` (`0x100b0f0`) on an error
return, back to `0x100d104` in both runs: the run's registers `x19`–`x30` and stack pointer
restored, `x0` the result (`-1` after an error, the new base after a move), memory the kernel's
with the 0x90 stack bytes below the entry's stack pointer and, after an error, `errno` written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR rd_wr)

/-! ## `__syscall_ret`'s and the wrapper's epilogue (`0x100b214`–`0x100d254`) -/

/-! ## The wrapper's prologue (`0x100d214`–`0x100d240`) -/

theorem awc_add_c (x y : BitVec 64) : (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  simp only [AddWithCarry64, Bool.false_eq_true, if_false]
  rw [BitVec.msb_eq_decide]
  congr 1
  apply propext
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth]
  omega

theorem c_hi_cmnF (x : BitVec 64) (h : x.toNat + 4096 < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 x 4096#64 false).2 = false := by
  simp only [ConditionHolds, awc_add_c]
  simp; omega

/-! ## After the `svc`: `__syscall_ret` (`0x100d248`–`0x100b210`, then `0x100b214` or the
`errno` path) -/

theorem apartE (x a d : BitVec 64) (hd : x - a = d) (h1 : 8 ≤ d.toNat) (h2 : d.toNat + 8 ≤ 2 ^ 64) :
    Q772.Apart x 8 a 8 := by
  intro i hi
  unfold Q772.Off
  have : x + BitVec.ofNat 64 i - a = d + BitVec.ofNat 64 i := by rw [← hd]; bv_omega
  rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  omega

end Q812R3S
end

section
-- module Solutions.Q837L.Q812.L2Step
/-!
# q812 level 2: lockstep stepping inside the allocator's helper functions (Brief K, item 3)

`SV E u X SP m v ps O`: a run state `u` inside an internal call, at pc `X`, stack pointer `SP`,
memory `m`, every general register `j` holding `v j`, flags `ps` (when known), operating-system
state `O`, and the other fields as at the base state `E`. One step lemma per instruction shape
(`stR` register write, `stF` flags, `stJ` jump, `stStp`/`stStpPre`/`stStr` stores, `stLdp`/
`stLdpPost`/`stLdrSp`/`stLdr` loads, `stMrs`), each the same instruction in both runs, below the
entry stack pointer of the enclosing call (`TR k s`), so never a stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

theorem SV.good {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) :
    Q772.Code u.mem ∧ u.status = .Running ∧ u.dit = true :=
  ⟨by rw [h.mem]; exact h.code, h.status, h.dit⟩

theorem SV.weak {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) : SV E u X SP m v none O :=
  ⟨h.pc, h.sp, h.mem, h.regs, fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp, h.fpsr,
    h.excl, h.os, h.code⟩

/-! ## The generic step -/

/-- One instruction, the same in both runs, below the enclosing call's entry stack pointer. -/
theorem gst {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Q812R3S.cst2 X o i eff T hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hlt b) hx he hc h ha ho h4 hpv hi

/-! ## Step shapes -/

/-- A compare: flags `p b`, next pc `Y`, no effects. -/
theorem stF {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (p : Bool → PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pstate := p b, pc := Y })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (v b) (some (p b)) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, H.regs, fun q hq => (by cases hq; rfl), H.vregs, H.status, H.dit, H.tp,
    H.fpsr, H.excl, H.os, H.code⟩

/-- A store: new memory `m' b`, next pc `Y`, effects `eff`. -/
theorem stM {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (m' : Bool → Memory) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with mem := m' b, sp := SP', pc := Y })
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (hcode : ∀ b, Q772.Code (m' b))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m' b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, rfl, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    hcode b⟩

/-- A load or a pair load: registers `R b` (as the function `v'`), stack pointer `SP'`, next pc
`Y`, effects `eff`. -/
theorem stL {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (R : Bool → RegFile)
    (v' : Bool → BitVec 5 → BitVec 64) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := R b, sp := SP', pc := Y })
    (hR : ∀ b j, (R b).read j = v' b j)
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m b) (v' b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, H.mem, hR b, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    H.code⟩

/-! ## Instruction semantics -/

theorem x_adrp (u : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr true (.gpr d) off) u
      = { u with regs := u.regs.write d ((u.pc &&& 0xfffffffffffff000#64) + off), pc := u.pc + 4#64 } :=
  Q772.exec_adrp u d off u.pc _ hd rfl rfl

theorem x_bl (u : State) (off : BitVec 64) :
    execInstPure (.bl off) u = { u with regs := u.regs.write 30 (u.pc + 4#64), pc := u.pc + off } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.setPC]

theorem x_ret (u : State) :
    execInstPure (.ret (.gpr 30#5)) u = { u with pc := u.regs.read 30 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

theorem x_movz (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d (imm.zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem x_movz32 (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d ((imm.zeroExtend 32).zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem x_subi (u : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (u.regs.read n - BitVec.setWidth 64 imm), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Q812C.awc_sub]

theorem x_addr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n + u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Q812W2.addWC_add]

theorem x_subr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n - u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Q812C.awc_sub]

theorem x_neg (u : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) .xzr (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (-u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, Q812C.awc_sub]

theorem x_andr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .AND (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n &&& u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm,
    shift64]

theorem x_sxtw (u : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .SBFM (.gpr d) (.gpr n) 0 31) u
      = { u with regs := u.regs.write d (sxtwV (u.regs.read n)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execBitfield, CpuState.readReg, CpuState.readReg64, hd, hn,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rfl

/-! ## Stores and loads at the stack pointer -/

section mem

variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

theorem sv_spAl (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) (hal : SP.toNat % 16 = 0)
    (b : Bool) : (S b).spAligned = true := Q812W2.spAl _ (by rw [(hS b).sp]; exact hal)

theorem sv_rwN (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) {a : BitVec 64} {n : Nat}
    (h : ∀ b, Q772.RwN (m b) a n) (b : Bool) : Q772.RwN (S b).mem a n := by
  rw [(hS b).mem]; exact h b

/-- `stp x29, x30, [sp, #off]!` -/
theorem stStpPre (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off)
      (((m b).write64 (SP + off) (v b 29)).write64 (SP + off + 8#64) (v b 30)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have r1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine stM hS hlt o _ X' (SP + off) _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stpPre _ _ (hal' b) (r1 b) (r2 b), (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stpPre _ _ _ (hS b).dit (hal' b) (r1 b) (r2 b), (hS b).sp]
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

/-- `stp xr1, xr2, [sp, #off]` -/
theorem stStp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (r1 r2 : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP
      (((m b).write64 (SP + off) (v b r1)).write64 (SP + off + 8#64) (v b r2)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hr1 : (r1 == 31#5) = false := by decide) (hr2 : (r2 == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine stM hS hlt o _ X' SP _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stp _ _ _ _ (hal' b) (q1 b) (q2 b) hr1 hr2, (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stp _ _ _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

/-- `str xr, [sp, #off]` -/
theorem stStr (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (r : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.str .X64 (.gpr r) (.Offset .sp off)))
    (hw : ∀ b, Q772.RwN (m b) (SP + off) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP
      ((m b).write64 (SP + off) (v b r)) (v b) (ps b) (O b)) → TR k s T Q)
    (hr : (r == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw b
  refine stM hS hlt o _ X' SP _ [.memWrite (SP + off) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812R3S.x_stsp _ _ _ (hal' b) (q b) hr, (hS b).sp, (hS b).mem, (hS b).regs, (hS b).pc, hX']
  · rw [Q812R3S.e_stsp _ _ _ _ (hS b).dit (hal' b) (q b), (hS b).sp]
  · exact Q772.code_write64_q837l _ (hS b).code (hw b)

/-- `ldp x29, x30, [sp], #off` -/
theorem stLdpPost (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)))
    (hr1 : ∀ b, Q772.RwN (m b) SP 8) (hr2 : ∀ b, Q772.RwN (m b) (SP + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off) (m b)
      (upd (upd (v b) 29 ((m b).read64 SP)) 30 ((m b).read64 (SP + 8#64)))
      (ps b) (O b)) → TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem (S b).sp 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr2 b
  refine stL hS hlt o _ X' (SP + off)
    (fun b => ((S b).regs.write 29 ((S b).mem.read64 SP)).write 30 ((S b).mem.read64 (SP + 8#64)))
    _ [.memRead SP 8, .memRead (SP + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_ldpPost _ _ (hal' b) (q1 b) (q2 b), (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write 29 _).write 30 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · rw [Q812W2.e_ldpPost _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]

/-- `ldr xd, [sp, #off]` -/
theorem stLdrSp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (d : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr .W64 .X64 false (.gpr d) (.Offset .sp off)))
    (hr : ∀ b, Q772.RwN (m b) (SP + off) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP (m b)
      (upd (v b) d ((m b).read64 (SP + off))) (ps b) (O b)) → TR k s T Q)
    (hd : (d == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr b
  have hea : ∀ b, evalAddrMode (S b) (.Offset .sp off) = (SP + off, none) := fun b => by
    simp only [evalAddrMode, CpuState.readReg64, (hS b).sp]
  have hca : ∀ b, checkAddrSPAligned (S b) (.Offset .sp off) = true := fun b => by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hal' b]
  refine stL hS hlt o _ X' SP (fun b => (S b).regs.write d ((S b).mem.read64 (SP + off)))
    (fun b => upd (v b) d ((m b).read64 (SP + off)))
    [.memRead (SP + off) 8] hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_)
    (Q772.clean_read _ _) h ha ho h4 hpv (fun e => by cases e)
  · rw [Q772.exec_ldr (S b) .W64 .X64 d _ (SP + off) ((S b).mem.read64 (SP + off)) hd (hca b) (hea b)
      (by rw [(hS b).mem]; exact Q772.canRead_rw (hr b)) rfl, (hS b).pc, hX', (hS b).sp]
  · show ((S b).regs.write d _).read j = _
    rw [rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · exact (hS b).regs j
  · rw [Q772.eff_ldr _ _ _ _ _ _ (SP + off) (hS b).dit (hca b) (by rw [hea b])
      (by rw [(hS b).mem]; exact Q772.canRead_rw (hr b))]

end mem

/-! ## Casting a view -/

/-! ## Stack windows -/

theorem win_set {B x : BitVec 64} {n o : Nat} (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n)
    (hn : n ≤ B.toNat) : Q772.InSet (Win B n) x 8 := by
  intro i hi
  unfold Win
  have : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := B.isLt
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]; omega
  omega

theorem win_rw {B x : BitVec 64} {n o : Nat} {m : Memory} (hW : ∀ a, Win B n a → IsRw m a)
    (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n) (hn : n ≤ B.toNat) : Q772.RwN m x 8 :=
  fun i hi => hW _ (win_set hx ho hn i hi)

theorem win_mono {B B' : BitVec 64} {n n' : Nat} (h1 : B.toNat ≤ B'.toNat)
    (h2 : B'.toNat - n' ≤ B.toNat - n) {a : BitVec 64} (h : Win B n a) : Win B' n' a := by
  unfold Win at *; omega

theorem toNat_addc (x : BitVec 64) (o : Nat) (h : x.toNat + o < 2 ^ 64) :
    (x + BitVec.ofNat 64 o).toNat = x.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]; exact Nat.mod_eq_of_lt h

theorem toNat_subc (x : BitVec 64) (n : Nat) (hn : n ≤ x.toNat) (hn' : 0 < n) (hn2 : n < 2 ^ 64) :
    (x + BitVec.ofNat 64 (2 ^ 64 - n)).toNat = x.toNat - n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ 64 - n < 2 ^ 64 by omega)]
  have := x.isLt
  omega

/-- Reads of a 3-slot frame `[A, A + 24)` after writing it. -/
theorem rd_frame3 (m : Memory) (A v0 v8 v16 : BitVec 64) (hA : A.toNat + 24 ≤ 2 ^ 64) :
    let M := ((m.write64 A v0).write64 (A + 8#64) v8).write64 (A + 16#64) v16
    M.read64 A = v0 ∧ M.read64 (A + 8#64) = v8 ∧ M.read64 (A + 16#64) = v16 := by
  intro M
  refine ⟨?_, ?_, Q772.read64_write64_same _ _ _⟩
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]

end Q812L2
end

section
-- module Solutions.Q837L.Q812.L2Sub
/-!
# q812 level 2: `__syscall_ret`, `__errno_location` and `__vm_wait` in both runs (Brief K, item 3)

- `sysretRun`: `__syscall_ret` (`0x100b1fc`) entered with a result `x0` below `-4096` (every
  system call the allocator makes returns normally): back at the return address with every
  register as at the entry, the 32 bytes below the entry stack pointer written.
- `errnoRun`: `__errno_location` (`0x100b0f0`): `x0 := errnoAddr`.
- `vmwaitRun`: `__vm_wait` (`0x100e948`) with `vmlock` zero (`EnvOk`): `x0`–`x3` set to
  `vmlockAddr`, `vmlockAddr + 4`, `0`, `1`, the 32 bytes below the entry stack pointer written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

theorem upd_apply (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) (j : BitVec 5) :
    upd v d x j = if j = d then x else v j := rfl

theorem upd_restore (v : BitVec 5 → BitVec 64) (a x y z w : BitVec 64) (hy : y = v 19)
    (hz : z = v 29) (hw : w = v 30) (j : BitVec 5) :
    upd (upd (upd (upd (upd v 29 a) 19 x) 19 y) 29 z) 30 w j = v j := by
  simp only [upd_apply]
  by_cases h30 : j = 30#5
  · subst h30; simp [hw]
  by_cases h29 : j = 29#5
  · subst h29; simp [hz]
  by_cases h19 : j = 19#5
  · subst h19; simp [hy]
  simp [h30, h29, h19]

theorem c_hi_cmn (x : BitVec 64) (h : x.toNat + 4096 < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 x 4096#64 false).2 = false := Q812R3S.c_hi_cmnF x h

theorem x_cmn4096 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 4096#64 false).2, pc := u.pc + 4#64 } :=
  Q812R3S.x_cmn4096 u

/-- `__syscall_ret` entered at `0x100b1fc` with stack pointer `SP`, return address `r` and a
result `x` with `x + 4096 < 2^64`: back at `r`, every register as at the entry, the 32 bytes below
`SP` written. -/
theorem sysretRun {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {r x : BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100b1fc#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0) (h20 : 0x20 ≤ SP.toNat)
    (hW : ∀ b a, Win SP 0x20 a → IsRw (m b) a)
    (hr : ∀ b, v b 30 = r) (hx : ∀ b, v b 0#5 = x) (hx4 : x.toNat + 4096 < 2 ^ 64)
    (h : ∀ (T : Bool → State) (M : Bool → Memory), (∀ b, Q772.Wrote (Win SP 0x20) (m b) (M b)) →
      (∀ b, SV (E b) (T b) r SP (M b) (v b) none (O b)) → TR k s T Q) :
    TR k s S Q := by
  have hAn : (SP + 0xffffffffffffffe0#64).toNat = SP.toNat - 0x20 :=
    toNat_subc SP 0x20 h20 (by decide) (by decide)
  have hA8 : (SP + 0xffffffffffffffe0#64 + 8#64).toNat = SP.toNat - 0x20 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hA16 : (SP + 0xffffffffffffffe0#64 + 16#64).toNat = SP.toNat - 0x20 + 16 := by
    rw [toNat_addc _ 16 (by omega), hAn]
  have hAl : (SP + 0xffffffffffffffe0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (SP + 0xffffffffffffffe0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have w0 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64) 8 := fun b =>
    win_rw (o := 0) (hW b) (by rw [hAn]; rfl) (by omega) h20
  have w8 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 8#64) 8 := fun b =>
    win_rw (o := 8) (hW b) hA8 (by omega) h20
  have w16 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 16#64) 8 := fun b =>
    win_rw (o := 16) (hW b) hA16 (by omega) h20
  -- stp x29, x30, [sp, #-0x20]!
  refine stStpPre hS hlt hal 0xa1fc 0xffffffffffffffe0#64 0x100b200#64 rfl w0 w8 (fun T1 h1 => ?_)
  -- cmn x0, #0x1000
  refine stF h1 hlA 0xa200 (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) 0x100b204#64 (fun _ => (AddWithCarry64 x 4096#64 false).2) rfl
    (fun b => by rw [x_cmn4096, (h1 b).regs, hx b, (h1 b).pc]; rfl) (fun T2 h2 => ?_)
  -- mov x29, sp
  refine stR_q837l h2 hlA 0xa204 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100b208#64 29 (fun b => (T2 b).sp) rfl
    (fun b => by rw [Q812W2.x_movsp]; rw [(h2 b).pc]; rfl) (fun T3 h3 => ?_)
    (hi := fun e => by cases e)
  -- str x19, [sp, #0x10]
  refine stStr h3 hlA hAl 0xa208 19 16#64 0x100b20c#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w16 b))) (fun T4 h4 => ?_)
  -- mov x19, x0
  refine stR_q837l h4 hlA 0xa20c (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) 0x100b210#64 19 (fun _ => x) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (h4 b).regs]; simp only [upd_apply]; rw [hx b, (h4 b).pc]; rfl)
    (fun T5 h5 => ?_)
  -- b.hi (not taken)
  refine stJ_q837l h5 hlA 0xa210 (.bCond .HI 16#64) 0x100b214#64 rfl
    (fun b => by rw [Q812R3S.x_bcN _ _ _ (by rw [(h5 b).fl _ rfl]; exact c_hi_cmn x hx4), (h5 b).pc]; rfl)
    (fun T6 h6 => ?_)
  -- the frame's memory
  have F := fun b => rd_frame3 (m b) (SP + 0xffffffffffffffe0#64) (v b 29) (v b 30) (v b 19)
    (by rw [hAn]; omega)
  -- ldr x19, [sp, #0x10]
  refine stLdrSp h6 hlA hAl 0xa214 19 16#64 0x100b218#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w16 b))))
    (fun T7 h7 => ?_)
  -- ldp x29, x30, [sp], #0x20
  refine stLdpPost h7 hlA hAl 0xa218 0x20#64 0x100b21c#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w0 b))))
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w8 b))))
    (fun T8 h8 => ?_)
  have hSP : SP + 0xffffffffffffffe0#64 + 0x20#64 = SP := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero SP
  have H8 := fun b => (h8 b).cast_q837l rfl hSP rfl (upd_restore (v b) _ _ _ _ _ (F b).2.2 (F b).1 (F b).2.1)
  -- ret
  refine stJ_q837l H8 hlt 0xa21c (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (H8 b).regs, hr b]) (fun T9 h9 => ?_)
  refine h T9 _ (fun b => ?_) (fun b => (h9 b).weak)
  have i0 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) h20
  have i8 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 8#64) 8 :=
    win_set (o := 8) hA8 (by omega) h20
  have i16 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 16#64) 8 :=
    win_set (o := 16) hA16 (by omega) h20
  exact Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i0 (w0 b))
    _ _ i8 (w8 b)) _ _ i16 (w16 b)

/-! ## `__errno_location` -/

/-! ## `__vm_wait` (the short path: `vmlock` zero) -/

end Q812L2
end

section
-- module Solutions.Q837L.Q812.L2Kern
/-!
# q812 level 2: the kernel's allocator calls under `KernelOk` (Brief K, item 3)

- `k_brk`, `k_munmap`, `k_mprotect`: under `KernelOk k` the kernel's result at a `brk`, `munmap`,
  `mprotect` call is the deterministic function of upstream's table; `k_mmap`: at an `mmap` call
  it is a transition of `execMmapRel`.
- `KRet s s'`: `s'` is a normal return of a system call at `s` (only `x0`, memory and the OS
  state changed, pc + 4); `mmap_ret`, `munmap_ret`, `mprotect_ret`, `brk_ret`: every outcome of
  these calls in which the process keeps running is a `KRet`.
- `munmap_eq`, `mprotect_eq`, `brk_eq`: the cross-run equality of the returned `x0` and of the
  status of the non-placing calls, from the two runs' agreement on what the call reads (the
  `PlacementView`: arguments, perms, VM metadata, `physMemAvail`, status; for `brk` also `brk`
  and `brkStart`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

/-! ## The kernel's relation at each call -/

theorem k_brk {k : State → State} (hk : KernelOk k) (s : State) (h8 : s.regs.read 8 = 214#64) :
    k s = execBrk s := by
  have hs := hk.1 s
  unfold Syscall.standard Syscall.dispatch at hs
  rw [show s.readReg64 Reg.x8 = 214#64 from h8, show Syscall.standardTable.find? (·.1 == 214#64) =
    some (214#64, SvcRel.ofFn execBrk) from rfl] at hs
  exact hs

theorem k_mprotect {k : State → State} (hk : KernelOk k) (s : State) (h8 : s.regs.read 8 = 226#64) :
    k s = execMprotect s := by
  have hs := hk.1 s
  unfold Syscall.standard Syscall.dispatch at hs
  rw [show s.readReg64 Reg.x8 = 226#64 from h8, show Syscall.standardTable.find? (·.1 == 226#64) =
    some (226#64, SvcRel.ofFn execMprotect) from rfl] at hs
  exact hs

/-! ## Normal returns -/

theorem kret_x (s : State) (x : BitVec 64) : KRet s ((s.writeReg64 Reg.x0 x).advancePC) :=
  ⟨s.mem, s.os, x, rfl⟩

theorem kret_m (s : State) (m : Memory) (x : BitVec 64) :
    KRet s (((s.setMem m).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, s.os, x, rfl⟩

theorem kret_mp (s : State) (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s ((((s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, { s.os with physMemAvail := n }, x, rfl⟩

theorem kret_b (s : State) (b x : BitVec 64) :
    KRet s (((s.setBrk b).writeReg64 Reg.x0 x).advancePC) :=
  ⟨s.mem, { s.os with brk := b }, x, rfl⟩

theorem kret_bmp (s : State) (b : BitVec 64) (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s (((((s.setBrk b).setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, { s.os with brk := b, physMemAvail := n }, x, rfl⟩

theorem kret_svcRet {s r : State} (h : KRet s r) : Q812Sv.SvcRet s (wrapSvcState s r) := by
  obtain ⟨m, o, x, rfl⟩ := h
  refine ⟨rfl, rfl, fun i hi => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show (s.regs.write 0#5 x).read i = s.regs.read i
  rw [rd_wr, if_neg hi]

theorem kret_tac_mprotect {s s' : State} (h : s' = execMprotect s) (hr : s'.status = .Running) :
    KRet s s' := by
  unfold execMprotect at h
  simp only at h
  repeat' (first
    | (refine Or.elim (Q812Sv.ite_eq_or h) (fun h => ?_) (fun h => ?_))
    | (subst h
       first
        | exact kret_x _ _
        | exact kret_m _ _ _
        | exact kret_mp _ _ _ _
        | exact absurd (Q812Sv.status_setStatus _ _ hr) (by intro h; cases h)))

/-- `mprotect`'s outcomes in which the process keeps running are normal returns. -/
theorem mprotect_ret (s : State) (hr : (execMprotect s).status = .Running) :
    KRet s (execMprotect s) :=
  kret_tac_mprotect rfl hr

theorem kret_tac_brk {s s' : State} (h : s' = execBrk s) (hr : s'.status = .Running) :
    KRet s s' := by
  unfold execBrk at h
  simp only at h
  repeat' (first
    | (refine Or.elim (Q812Sv.ite_eq_or h) (fun h => ?_) (fun h => ?_))
    | (subst h
       first
        | exact kret_x _ _
        | exact kret_b _ _ _
        | exact kret_bmp _ _ _ _ _
        | exact absurd (Q812Sv.status_setStatus _ _ hr) (by intro h; cases h)))

/-- `brk`'s outcomes in which the process keeps running are normal returns. -/
theorem brk_ret (s : State) (hr : (execBrk s).status = .Running) : KRet s (execBrk s) :=
  kret_tac_brk rfl hr

/-! ## Cross-run equality of the non-placing calls -/

/-! ## One allocator `svc #0` in both runs, on the `SV` view -/

theorem eff_regOnly' (s s' : State) (nr : BitVec 64) (hnr : s.regs.read 8 = nr) (ho : RegOnly' nr)
    (hst : s'.status = .Running) :
    linuxSvcEffects s s' = [.svcObs nr (Q812Sv.svcArgs s s' nr)] := by
  have r8 : s.readReg64 Reg.x8 = nr := by rw [← hnr]; rfl
  unfold linuxSvcEffects Q812Sv.svcArgs
  rw [r8, hst]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Q812L2
end

section
-- module Solutions.Q837L.Q812.L2Wrap
/-!
# q812 level 2: the `munmap` wrapper in both runs (Brief K, item 3)

`munmapRun`: musl's `munmap` (`0x100d2a4`: frame, `__vm_wait`, `svc #0` with `x8 = 215`,
`__syscall_ret`, epilogue) entered in both runs with the same registers, a call the kernel
accepts (page-aligned address, non-zero length inside the user VA space, no frozen byte, the
stack frames outside the range): back at the return address with `x0 = 0`, the kernel's `munmap`
applied to the memory at the `svc` (which differs from the entry memory only in the 64 bytes
below the entry stack pointer), and those 64 bytes written once more.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

/-! ## The kernel's successful `munmap` -/

theorem cells_read8 {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by
  unfold Mem.read8; rw [h]

theorem cells_isRw {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) (hr : IsRw m a) :
    IsRw m' a := by
  unfold IsRw Mem.perm Mem.metaReadable at *; rw [h]; exact hr

/-! ## `mprotect` -/

theorem ite_cells {c : Prop} [Decidable c] {a b : State} {x : BitVec 64} {y : Option (Option (Perm × LinuxVmMeta) × BitVec 8)}
    (h₁ : c → a.mem.cells x = y) (h₂ : ¬ c → b.mem.cells x = y) :
    (if c then a else b).mem.cells x = y := by
  by_cases hc : c
  · rw [if_pos hc]; exact h₁ hc
  · rw [if_neg hc]; exact h₂ hc

/-- Outside its range, `mprotect` keeps every cell. -/
theorem mprotect_cells_out (u : State) (a : BitVec 64)
    (ha : ¬ (a - untaggedAddr (u.regs.read 0#5)).toNat < pageAlignUp (u.regs.read 1#5).toNat) :
    (execMprotect u).mem.cells a = u.mem.cells a := by
  have r0 : u.readReg64 Reg.x0 = u.regs.read 0#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have r1 : u.readReg64 Reg.x1 = u.regs.read 1#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have hs : ∀ p, (u.mem.setPermNonFrozen (untaggedAddr (u.regs.read 0#5))
      (pageAlignUp (u.regs.read 1#5).toNat) p).cells a = u.mem.cells a := fun p => by
    show (if _ then _ else u.mem.cells a) = _
    rw [if_neg (by intro hc; rw [Bool.and_eq_true, Bool.and_eq_true] at hc; exact ha (of_decide_eq_true hc.1.1))]
  unfold execMprotect
  simp only [r0, r1]
  repeat' (first
    | (refine ite_cells (fun _ => ?_) (fun _ => ?_))
    | rfl
    | exact hs _)

end Q812L2
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_2
/-!
# q812 `__libc_free` (Brief M): the inlined `get_meta` and `get_nominal_size`

From `0x100b7f8` (after the prologue, `x0 = p`) through the in-band header, the group `meta`, its
`mem` back pointer, `last_idx`, the `avail_mask`/`freed_mask` checks, the `meta_area` check word,
the size-class checks and the nominal-size checks (`0x100b934`–`0x100b9cc`, `0x100bad4`–
`0x100bb18`), reading what `Q812Re.DF` describes, to `0x100b9d0` with `x19 = meta`,
`x20 = idx`, `x9 = last_idx`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4


open Q812C (TR rd_wr upd AZ fsub64 fsub32 flog)
open Q812L2
open Q812Re (gBase)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A load of `sz` bytes at `ea` into `d`. -/
theorem sLd (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr w sz false (.gpr d) addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (m b).canRead ea sz.bytes = true)
    (hv : ∀ b, Q772.ldVal w ((m b).readSized sz false ea) = x b)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP (m b) (upd (v b) d (x b)) (ps b) (O b)) → TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (hd : (d == 31#5) = false := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hrS : ∀ b, (S b).mem.canRead ea sz.bytes = true := fun b => by rw [(hS b).mem]; exact hr b
  refine stL hS hlt o _ (X + 4#64) SP (fun b => (S b).regs.write d (x b))
    (fun b => upd (v b) d (x b)) [.memRead ea sz.bytes] hdec (fun b => ?_) (fun b j => ?_)
    (fun b => ?_) (Q772.clean_read _ _) h ha ho h4 hpv (by simp)
  · rw [Q772.exec_ldr (S b) w sz d addr ea (x b) hd (hal _) (hea b) (hrS b)
      (by rw [(hS b).mem]; exact hv b), (hS b).pc, ← (hS b).sp]
  · show ((S b).regs.write d (x b)).read j = _
    rw [rd_wr, (hS b).regs]; rfl
  · exact Q772.eff_ldr _ _ w sz _ addr ea (hS b).dit (hal _) (by rw [hea b]) (hrS b)

end

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_A
/-!
# q812 `__malloc_alloc_meta` (Brief R): the call's context and its stop

* `APre`, `APost`: the contract's pre- and postcondition (`ml2_allocMetaOk_v3`);
* `AC`: what both runs have at the entry;
* `QA`: the stop condition `ctCallOut_of_treach` asks;
* `finalA`: `QA` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem AC.anl (c : AC env p s) (b : Bool) : AvailNotLazy (s b) p.st := (c.pre b).2.1

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_B
/-!
# q812 `__malloc_alloc_meta` (Brief R): words, slots and rings

Generic word facts (`u64_w64`, `u32_w32`, `bytesAt_wrote`), the geometry of carved `meta` slots
(`SlotOf`: 40-byte slots of distinct addresses are apart, off every `meta_area` header, inside a
`meta_area` page, off groups' mappings, live blocks, `others` and the image), and the free ring with
its head removed (`ringPrev_tail`, `ringNext_tail`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag)

/-! ## Words -/

theorem bytesAt_wrote {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (W : Q772.Wrote A m m') (h : ∀ i, i < bs.length → ¬ A (a + BitVec.ofNat 64 i))
    (hb : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨W.isRw_q837l (hb i hi).1, by rw [W.rd _ (h i hi)]; exact (hb i hi).2⟩

/-! ## Ranges -/

/-! ## Carved `meta` slots -/

theorem ma_nat {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas) :
    ma.base.toNat % 4096 = 0 ∧ 65536 ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 ∧
      ma.carvedSlots ≤ 101 := by
  obtain ⟨-, h2, h3, h4, h5⟩ := si_metaAreas hsi ma hma
  unfold PURE_MMAP_MIN_ADDR at h3; unfold PURE_USER_VA_LIMIT at h4; unfold META_AREA_NSLOTS at h5
  exact ⟨h2, h3, h4, h5⟩

theorem SlotOf.at {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (h : SlotOf st x) :
    SlotAt st x := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  exact ⟨ma, hma, k, by have := (ma_nat hsi hma).2.2.2; omega, rfl⟩

theorem slot_nat {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (h : SlotAt st x) :
    ∃ ma k, SlotNat st x ma k := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  obtain ⟨h2, h3, h4, h5⟩ := ma_nat hsi hma
  exact ⟨ma, k, ⟨hma, hk, by rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega, h2, h3, h4⟩⟩

theorem slot_meta {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x)
    {a : BitVec 64} (ha : InRange x 40 a) : InMetaArea st a := by
  obtain ⟨ma, k, X⟩ := slot_nat hsi hx
  refine ⟨ma, X.mem, ?_⟩
  unfold InRange at ha ⊢
  have := X.eq; have := X.klt
  omega

/-! ## The free ring without its head -/

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_H
/-!
# q812 `__malloc_alloc_meta` (Brief R): the return, `0x100bda4`–`0x100bdb4`, and the stop of a
path without system calls

* `retRun`: `stp xzr, xzr, [x19]; mov x0, x19; ldp x19, x20, [sp, #0x10];
  ldp x29, x30, [sp], #0x50; ret`;
* `finNS`: `QA` at the return of a path that only wrote the frame and bytes `HW` of the
  allocator's footprint, with no system call.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag sLd sSt_q837l ML)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## Memory helpers -/

/-- A word kept by a write of a word apart from it. -/
theorem u64_wa {m : Memory} {a x v : BitVec 64} (w : BitVec 64) (ha : Q772.RwN m a 8)
    (hof : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ i, i < 8 → ¬ InRange a 8 (x + BitVec.ofNat 64 i))
    (h : U64At m x v) : U64At (m.write64 a w) x v :=
  bytesAt_wrote (Q772.Wrote.w64_q837l (A := InRange a 8) w (fun i hi => inRange_add_q837l hof hi) ha)
    (fun i hi => hd i (by rw [len_leBytes64_q837l] at hi; exact hi)) h

/-! ## The return -/

/-! ## The stop of a path without system calls -/

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_I
/-!
# q812 `__malloc_alloc_meta` (Brief R): the frame's memory, the slots' bytes, and the stop of the
free-ring pop

* `fM_wrote`, `keepF64`: the prologue's frame only writes the 80 bytes below `sp`;
* `slotByte`: the bytes of a carved or ready `meta` slot that is not in flight are read-write,
  off the image and `others`, and in the call's footprint;
* `popFin`: `QA` at the return of the pop, from the final memory's words.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The bytes of a `meta_area` page are read-write. -/
theorem meta_rw {m : Memory} {st : MallocngState}
    (h : ∀ ma ∈ st.metaAreas, MetaAreaRep m st.secret ma) {a : BitVec 64}
    (ha : InMetaArea st a) : IsRw m a := by
  obtain ⟨ma, hma, hr⟩ := ha
  have := (h ma hma).1 (a.toNat - ma.base.toNat) (by unfold InRange at hr; omega)
  have e : ma.base + BitVec.ofNat 64 (a.toNat - ma.base.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    unfold InRange at hr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (show a.toNat - ma.base.toNat < 2 ^ 64 by omega)]
    rw [show ma.base.toNat + (a.toNat - ma.base.toNat) = a.toNat by omega]
    exact Nat.mod_eq_of_lt a.isLt
  rwa [e] at this

/-! ## The stop of the pop -/

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_R
/-!
# q812 `__malloc_alloc_meta` (Brief R): a new `meta_area` page (the representation)

`NPH`: what a path of the slow path leaves in memory and the OS state before the carve: bytes
changed outside the new mappings `NR` only in the context's mutable words, the old last page's
`next` word and `others`; the new page read-write with its `check` word and `nslots`; the
context's words for `npSt st a`; and the path's own facts about regions (`MSep`,
`AvailInReserve`, `RegionsMapped`, the `PROT_NONE` pages, the program break).
`npBody`: then `StateInv` and `MBody` hold for `npSt st a`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag )

theorem inRange_off {B x : BitVec 64} {n : Nat} (h : InRange B n x) :
    x = B + BitVec.ofNat 64 (x.toNat - B.toNat) ∧ x.toNat - B.toNat < n := by
  unfold InRange at h
  refine ⟨?_, by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat - B.toNat < 2 ^ 64 by omega),
    show B.toNat + (x.toNat - B.toNat) = x.toNat by omega]
  exact (Nat.mod_eq_of_lt x.isLt).symm

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_V
/-!
# q812 `__malloc_alloc_meta` (Brief R): the tail's writes

The tail writes `ctx+0x48`, `ctx+0x28`, `ctx+0x38` (no old tail) or the old tail's `next`,
`ctx+0x40`, the new page's first 20 bytes, and then (`tMf`) `ctx+0x18..0x28` and the first slot's
two words, or (`tMx`, the fictitious memory `carveBody` starts from) `ctx+0x18..0x28` only.
`SA0 ⊇ SA1 ⊇ … ⊇ SA4`: the bytes written from each stage on. `Wrote` facts for each stage.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem lazy_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  have e : ∀ m : Memory, m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := fun m => by
    unfold Mem.isLazyFree Mem.vmMeta
    rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl
  rw [e, e, h]

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.CoreImplS
/-!
# q812 `__libc_malloc_impl` (Brief N): stepping tools

`gst0`: one instruction at the entry stack pointer (the prologue's first store, the final `ret`),
not a stop since its pc is not the return address. `stSvcI`, `svKI`: the `L2Kern` `svc` step with
the stack pointer strictly below the entry's in place of a bound on the return address (the
malloc core returns to `0x100b25c` and `0x100cf8c`). `sLd`, `sSt`, `sBc`: loads, stores and
conditional branches. `mmapRunI`: `L2Mmap.mmapRun` with per-run registers (the caller's
callee-saved and scratch registers may hold secrets). `unlockRun`: `__unlock` with the lock word
zero.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem stSvcI {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (eff : List Effect)
    (hdec : decode (Q772.word o) = some (.system false 0#16)) (hg : Q772.Good S)
    (hpc : ∀ b, (S b).pc = pcv)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) = eff)
    (hc : Arm64Ct.Clean eff)
    (h : TR k s (fun b => wrapSvcState (S b) (k (S b))) Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain pcv := by unfold InMain; decide) :
    TR k s S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some (.system false 0#16) := by
    intro b
    rw [hpc b, Arm64Ct.fetch_of_codeAt (kernelProgram k) (base := 0x1001000#64)
      (code := scriptElfAt) (len := 0xe000) (hg b).1 pcv o ha ho h4 (by decide) (by decide)]
    exact hdec
  have hcl' : Arm64Ct.Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_,
    Arm64Ct.ctTraceEquiv_append (Arm64Ct.ctTraceEquiv_of_clean hcl') hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) :=
    Step.exec_svc (hg b).2.1 (hf b) ⟨k (S b), rfl, rfl⟩
  have e : stepEffects (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) =
      .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [Q812Sv.instEffects_svc, he b, hpc b]
  rw [← e]
  exact .step (Q812R3S.nns2 (hg b).2.1 (hpc b) (hsp b) hpv) hstep (hr b)

attribute [local irreducible] sxtwV zx

end Q812CI
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_X
/-!
# q812 `__malloc_alloc_meta` (Brief R): `mprotect` from `__malloc_alloc_meta`

`svKI3`: the `svc` step for `mprotect` (`x8 = 226`) with the stack pointer below the entry's and
only the three recorded arguments equal in both runs. `mprotectRunI`: `L2Wrap.mprotectRun` with
per-run registers (`x3`..`x7` and the callee-saved registers may differ) and no bound on the
entry's return address.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd)
open Q812L2

theorem bv5_le2 (i : BitVec 5) (h : i.toNat ≤ 2) : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by
  have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
  rcases this with h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [h]; rfl)))
  · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by rw [h]; rfl)))

theorem svcArgs226 (u u' : State) :
    Q812Sv.svcArgs u u' 226#64 = [u.regs.read 0, u.regs.read 1, u.regs.read 2, u'.regs.read 0] := by
  unfold Q812Sv.svcArgs; simp

theorem svKI3 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hsp : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (x : BitVec 64)
    (hdec : decode (Q772.word o) = some (.system false 0#16))
    (hnr : ∀ b, v b 8 = 226#64)
    (harg : ∀ i : BitVec 5, i.toNat ≤ 2 → v false i = v true i)
    (hkr : ∀ b, KRet (S b) (k (S b))) (hx : ∀ b, (k (S b)).regs.read 0 = x)
    (hrun : ∀ b, (k (S b)).status = .Running)
    (h : ∀ T : Bool → State, (∀ b, T b = wrapSvcState (S b) (k (S b))) →
      (∀ b, SV (E b) (T b) (X + 4#64) SP (wrapSvcState (S b) (k (S b))).mem (upd (v b) 0 x) (ps b)
        (k (S b)).os) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) =
      [.svcObs 226#64 (Q812Sv.svcArgs (S false) (wrapSvcState (S false) (k (S false))) 226#64)] := by
    intro b
    rw [eff_regOnly' _ _ 226#64 (by rw [(hS b).regs]; exact hnr b)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by rw [Q812Sv.wrap_status]; exact hrun b)]
    cases b
    · rfl
    · have e : ∀ b, (wrapSvcState (S b) (k (S b))).regs.read 0 = x := fun b => hx b
      rw [svcArgs226, svcArgs226, e, e]
      simp only [(hS false).regs, (hS true).regs, harg 0 (by decide), harg 1 (by decide),
        harg 2 (by decide)]
  refine Q812CI.stSvcI X o _ hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hsp b) he (Q812Sv.clean_svcObs _ _)
    (h _ (fun _ => rfl) (fun b => ?_)) ha ho h4 hpv
  have H := hS b
  have R := kret_svcRet (hkr b)
  exact ⟨by rw [R.pc, H.pc], by rw [R.sp, H.sp], rfl, fun j => by
      by_cases hj : j = 0#5
      · subst hj; show (k (S b)).regs.read 0 = _; rw [hx b]; rfl
      · rw [R.regs j hj, H.regs j]; unfold upd; exact (if_neg hj).symm,
    fun p hp => by rw [R.pstate]; exact H.fl p hp, by rw [R.vregs]; exact H.vregs,
    by rw [R.status]; exact H.status, by rw [R.dit]; exact H.dit, by rw [R.tp]; exact H.tp,
    by rw [R.fpsr]; exact H.fpsr, by rw [R.excl]; exact H.excl, rfl,
    Q812R3S.code_wrap (by rw [H.mem]; exact H.code)⟩

theorem mp_restoreI (v av : BitVec 5 → BitVec 64) (A y29 y30 : BitVec 64)
    (h29 : y29 = v 29) (h30 : y30 = v 30) (j : BitVec 5) :
    upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd v 4 0x1010000#64)
      3 (av 0#5)) 29 A) 4 4096#64) 8 226#64) 2 (sxtwV (av 2#5))) 0 0xfff#64) 4 0xfffffffffffff000#64)
      1 (0xfff#64 + av 1#5)) 0 (av 0#5 &&& 0xfffffffffffff000#64)) 3 (av 0#5 + (0xfff#64 + av 1#5))) 1
      ((av 0#5 + (0xfff#64 + av 1#5)) &&& 0xfffffffffffff000#64)) 1 (mpL av)) 0 0#64) 30 0x100d20c#64)
      29 y29) 30 y30 j = mpRegsI v av j := by
  unfold mpRegsI
  simp only [upd_apply]
  by_cases a30 : j = 30#5
  · subst a30; simp [h30]
  by_cases a29 : j = 29#5
  · subst a29; simp [h29]
  by_cases a8 : j = 8#5
  · subst a8; simp
  by_cases a4 : j = 4#5
  · subst a4; simp
  by_cases a3 : j = 3#5
  · subst a3; simp
  by_cases a0 : j = 0#5
  · subst a0; simp
  by_cases a1 : j = 1#5
  · subst a1; simp
  by_cases a2 : j = 2#5
  · subst a2; simp
  simp [a30, a29, a8, a4, a3, a0, a1, a2]

theorem mprotectRunI {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64} {av : BitVec 5 → BitVec 64} {r : BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} (hk : KernelOk k)
    (hS : ∀ b, SV (E b) (S b) 0x100d1cc#64 B (m b) (v b) (ps b) (O b))
    (hva : ∀ b (i : BitVec 5), i.toNat ≤ 2 → v b i = av i) (hr30 : ∀ b, v b 30 = r)
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x30 ≤ B.toNat)
    (hpw : ∀ i, i < 8 → ¬ Win B 0x10 (BitVec.ofNat 64 0x1010fa8 + BitVec.ofNat 64 i))
    (hW : ∀ b a, Win B 0x30 a → IsRw (m b) a)
    (hpg : ∀ b, (m b).read64 0x1010fa8#64 = 4096#64) (hpr : ∀ b, Q772.RwN (m b) 0x1010fa8#64 8)
    (hok : ∀ b (u : State), u.regs.read 0#5 = mpA av → u.regs.read 1#5 = mpL av →
      u.regs.read 2#5 = sxtwV (av 2#5) → u.regs.read 8#5 = 226#64 →
      Q772.Wrote (Win B 0x30) (m b) u.mem → u.os = O b → u.status = .Running →
      (execMprotect u).regs.read 0 = 0#64 ∧ (execMprotect u).status = .Running)
    (hD : ∀ a, Win B 0x30 a → ¬ (a - untaggedAddr (mpA av)).toNat < pageAlignUp (mpL av).toNat)
    (h : ∀ (T U : Bool → State) (M : Bool → Memory),
      (∀ b, Q772.Wrote (Win B 0x30) (m b) (U b).mem) →
      (∀ b, (U b).regs.read 0#5 = mpA av ∧ (U b).regs.read 1#5 = mpL av ∧
        (U b).regs.read 2#5 = sxtwV (av 2#5)) → (∀ b, (U b).os = O b) →
      (∀ b, k (U b) = execMprotect (U b)) →
      (∀ b, Q772.Wrote (Win B 0x30) (wrapSvcState (U b) (k (U b))).mem (M b)) →
      (∀ b, SV (E b) (T b) r B (M b) (mpRegsI (v b) av) none (k (U b)).os) → TR k s T Q) :
    TR k s S Q := by
  have h10 : 0x10 ≤ B.toNat := by omega
  have hAn : (B + 0xfffffffffffffff0#64).toNat = B.toNat - 0x10 :=
    toNat_subc B 0x10 h10 (by decide) (by decide)
  have hA8 : (B + 0xfffffffffffffff0#64 + 8#64).toNat = B.toNat - 0x10 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hAl : (B + 0xfffffffffffffff0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (B + 0xfffffffffffffff0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have hA20 : 0x20 ≤ (B + 0xfffffffffffffff0#64).toNat := by rw [hAn]; omega
  have sAB : ∀ a, Win (B + 0xfffffffffffffff0#64) 0x20 a → Win B 0x30 a :=
    fun a => win_mono (by rw [hAn]; omega) (by rw [hAn]; omega)
  have sBB : ∀ a, Win B 0x10 a → Win B 0x30 a := fun a => win_mono (Nat.le_refl _) (by omega)
  have nAB : ∀ a, Win B 0x10 a → ¬ Win (B + 0xfffffffffffffff0#64) 0x20 a := by
    intro a h1 h2; unfold Win at h1 h2; rw [hAn] at h2; omega
  have w0 : ∀ b, Q772.RwN (m b) (B + 0xfffffffffffffff0#64) 8 := fun b =>
    win_rw (o := 0) (fun a ha => hW b a (sBB a ha)) (by rw [hAn]; rfl) (by omega) h10
  have w8 : ∀ b, Q772.RwN (m b) (B + 0xfffffffffffffff0#64 + 8#64) 8 := fun b =>
    win_rw (o := 8) (fun a ha => hW b a (sBB a ha)) hA8 (by omega) h10
  have i0 : Q772.InSet (Win B 0x10) (B + 0xfffffffffffffff0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) h10
  have i8 : Q772.InSet (Win B 0x10) (B + 0xfffffffffffffff0#64 + 8#64) 8 :=
    win_set (o := 8) hA8 (by omega) h10
  -- stp x29, x30, [sp, #-0x10]!
  refine stStpPre hS hlt hal 0xc1cc 0xfffffffffffffff0#64 0x100d1d0#64 rfl w0 w8 (fun T1 h1 => ?_)
  have W1 : ∀ b, Q772.Wrote (Win B 0x10) (m b) (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)) := fun b =>
    Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i0 (w0 b)) _ _ i8 (w8 b)
  -- adrp x4, 0x1010000
  refine stR_q837l h1 hlA 0xc1d0 (.adr true (.gpr 4#5) 0x3000#64) 0x100d1d4#64 4 (fun _ => 0x1010000#64) rfl
    (fun b => by
      rw [x_adrp _ _ _ rfl, (h1 b).pc,
        show (0x100d1d0#64 &&& 0xfffffffffffff000#64) + 0x3000#64 = 0x1010000#64 by decide]
      rfl) (fun T2 h2 => ?_)
  -- mov x3, x0
  refine stR_q837l h2 hlA 0xc1d4 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 0#5) .LSL 0) 0x100d1d8#64 3
    (fun _ => av 0#5) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T2 b).regs.read 0#5 = av 0#5 from ((h2 b).regs 0#5).trans (hva b 0#5 (by decide)), (h2 b).pc]
      rfl) (fun T3 h3 => ?_)
  -- mov x29, sp
  refine stR_q837l h3 hlA 0xc1d8 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100d1dc#64 29
    (fun _ => B + 0xfffffffffffffff0#64) rfl
    (fun b => by
      rw [Q812W2.x_movsp, show (T3 b).regs.write 29 (T3 b).sp =
        (T3 b).regs.write 29 (B + 0xfffffffffffffff0#64) by rw [(h3 b).sp], (h3 b).pc]
      rfl) (fun T4 h4 => ?_)
    (hi := fun e => by cases e)
  -- ldr x4, [x4, #0xfa8]
  have hpg1 : ∀ b, (T4 b).mem.read64 0x1010fa8#64 = 4096#64 := fun b => by
    rw [(h4 b).mem]
    exact (Q772.read64_congr_q837l (P := fun x => ¬ Win B 0x10 x) (fun x hx => (W1 b).rd x hx) _
      (fun i hi => hpw i hi)).trans (hpg b)
  have hal4 : ∀ b, checkAddrSPAligned (T4 b) (.Offset (.gpr 4#5) 0xfa8#64) = true := fun b => rfl
  have hea4 : ∀ b, evalAddrMode (T4 b) (.Offset (.gpr 4#5) 0xfa8#64) = (0x1010fa8#64, none) := fun b => by
    show ((T4 b).readReg64 (.gpr 4#5) + 0xfa8#64, none) = _
    rw [Q812Sv.readReg64_gpr _ _ (by decide), show (T4 b).regs.read 4#5 = 0x1010000#64 from (h4 b).regs 4#5]
    rfl
  have hr4 : ∀ b, (T4 b).mem.canRead 0x1010fa8#64 MemWidth.X64.bytes = true := fun b => by
    rw [(h4 b).mem]; exact Q772.canRead_rw ((W1 b).rwN (hpr b))
  refine stL h4 hlA 0xc1dc (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 4#5) 0xfa8#64)) 0x100d1e0#64
    (B + 0xfffffffffffffff0#64) (fun b => (T4 b).regs.write 4 4096#64)
    (fun b => upd (upd (upd (upd (v b) 4 0x1010000#64) 3 (av 0#5)) 29 (B + 0xfffffffffffffff0#64)) 4 4096#64)
    [.memRead 0x1010fa8#64 MemWidth.X64.bytes] rfl
    (fun b => by
      rw [Q772.exec_ldr (T4 b) .W64 .X64 4#5 _ 0x1010fa8#64 4096#64 rfl (hal4 b) (hea4 b) (hr4 b) (hpg1 b),
        (h4 b).sp, (h4 b).pc]
      rfl)
    (fun b j => by
      show ((T4 b).regs.write 4 4096#64).read j = _
      rw [rd_wr, (h4 b).regs]; rfl)
    (fun b => Q772.eff_ldr _ _ .W64 .X64 _ _ 0x1010fa8#64 (h4 b).dit (hal4 b) (by rw [hea4 b]) (hr4 b))
    (Q772.clean_read _ _) (fun T5 h5 => ?_)
  -- movz x8, #226
  refine stR_q837l h5 hlA 0xc1e0 (.moveWide .W64 .MOVZ (.gpr 8#5) 0xe2#16 0) 0x100d1e4#64 8
    (fun _ => 226#64) rfl
    (fun b => by rw [x_movz _ _ _ rfl, (h5 b).pc]; rfl) (fun T6 h6 => ?_)
  -- sxtw x2, w2
  refine stR_q837l h6 hlA 0xc1e4 (.bitfield .W64 .SBFM (.gpr 2#5) (.gpr 2#5) 0 31) 0x100d1e8#64 2
    (fun _ => sxtwV (av 2#5)) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T6 b).regs.read 2#5 = av 2#5 from ((h6 b).regs 2#5).trans (hva b 2#5 (by decide)), (h6 b).pc]
      rfl) (fun T7 h7 => ?_)
  -- sub x0, x4, #1
  refine stR_q837l h7 hlA 0xc1e8 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 4#5) 1#12 false) 0x100d1ec#64 0
    (fun _ => 0xfff#64) rfl
    (fun b => by
      rw [x_subi _ _ _ _ rfl rfl, show (T7 b).regs.read 4#5 = 4096#64 from (h7 b).regs 4#5, (h7 b).pc,
        show (4096#64 : BitVec 64) - BitVec.setWidth 64 1#12 = 0xfff#64 by decide]
      rfl) (fun T8 h8 => ?_)
  -- neg x4, x4
  refine stR_q837l h8 hlA 0xc1ec (.addSubShift .W64 .SUB (.gpr 4#5) .xzr (.gpr 4#5) .LSL 0) 0x100d1f0#64 4
    (fun _ => 0xfffffffffffff000#64) rfl
    (fun b => by
      rw [x_neg _ _ _ rfl rfl, show (T8 b).regs.read 4#5 = 4096#64 from (h8 b).regs 4#5, (h8 b).pc,
        show -(4096#64 : BitVec 64) = 0xfffffffffffff000#64 by decide]
      rfl) (fun T9 h9 => ?_)
  -- add x1, x0, x1
  refine stR_q837l h9 hlA 0xc1f0 (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) 0x100d1f4#64 1
    (fun _ => 0xfff#64 + av 1#5) rfl
    (fun b => by
      rw [x_addr _ _ _ _ rfl rfl rfl, show (T9 b).regs.read 0#5 = 0xfff#64 from (h9 b).regs 0#5,
        show (T9 b).regs.read 1#5 = av 1#5 from ((h9 b).regs 1#5).trans (hva b 1#5 (by decide)), (h9 b).pc]
      rfl) (fun T10 h10 => ?_)
  -- and x0, x3, x4
  refine stR_q837l h10 hlA 0xc1f4 (.logicalShift .W64 .AND (.gpr 0#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) 0x100d1f8#64 0
    (fun _ => av 0#5 &&& 0xfffffffffffff000#64) rfl
    (fun b => by
      rw [x_andr _ _ _ _ rfl rfl rfl, show (T10 b).regs.read 3#5 = av 0#5 from (h10 b).regs 3#5,
        show (T10 b).regs.read 4#5 = 0xfffffffffffff000#64 from (h10 b).regs 4#5, (h10 b).pc]
      rfl) (fun T11 h11 => ?_)
  -- add x3, x3, x1
  refine stR_q837l h11 hlA 0xc1f8 (.addSubShift .W64 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 1#5) .LSL 0) 0x100d1fc#64 3
    (fun _ => av 0#5 + (0xfff#64 + av 1#5)) rfl
    (fun b => by
      rw [x_addr _ _ _ _ rfl rfl rfl, show (T11 b).regs.read 3#5 = av 0#5 from (h11 b).regs 3#5,
        show (T11 b).regs.read 1#5 = 0xfff#64 + av 1#5 from (h11 b).regs 1#5, (h11 b).pc]
      rfl) (fun T12 h12 => ?_)
  -- and x1, x3, x4
  refine stR_q837l h12 hlA 0xc1fc (.logicalShift .W64 .AND (.gpr 1#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) 0x100d200#64 1
    (fun _ => (av 0#5 + (0xfff#64 + av 1#5)) &&& 0xfffffffffffff000#64) rfl
    (fun b => by
      rw [x_andr _ _ _ _ rfl rfl rfl, show (T12 b).regs.read 3#5 = av 0#5 + (0xfff#64 + av 1#5) from
        (h12 b).regs 3#5, show (T12 b).regs.read 4#5 = 0xfffffffffffff000#64 from (h12 b).regs 4#5,
        (h12 b).pc]
      rfl) (fun T13 h13 => ?_)
  -- sub x1, x1, x0
  refine stR_q837l h13 hlA 0xc200 (.addSubShift .W64 .SUB (.gpr 1#5) (.gpr 1#5) (.gpr 0#5) .LSL 0) 0x100d204#64 1
    (fun _ => mpL av) rfl
    (fun b => by
      rw [x_subr _ _ _ _ rfl rfl rfl, show (T13 b).regs.read 1#5 =
        (av 0#5 + (0xfff#64 + av 1#5)) &&& 0xfffffffffffff000#64 from (h13 b).regs 1#5,
        show (T13 b).regs.read 0#5 = av 0#5 &&& 0xfffffffffffff000#64 from (h13 b).regs 0#5, (h13 b).pc]
      rfl) (fun T14 h14 => ?_)
  -- the kernel's mprotect at the svc
  have W14 : ∀ b, Q772.Wrote (Win B 0x30) (m b) (T14 b).mem := fun b => by
    rw [(h14 b).mem]; exact (W1 b).mono_q837l sBB
  have e0 : ∀ b, (T14 b).regs.read 0#5 = mpA av := fun b => (h14 b).regs 0#5
  have e1 : ∀ b, (T14 b).regs.read 1#5 = mpL av := fun b => (h14 b).regs 1#5
  have e2 : ∀ b, (T14 b).regs.read 2#5 = sxtwV (av 2#5) := fun b => (h14 b).regs 2#5
  have e8 : ∀ b, (T14 b).regs.read 8#5 = 226#64 := fun b => (h14 b).regs 8#5
  have KM : ∀ b, k (T14 b) = execMprotect (T14 b) := fun b => k_mprotect hk _ (e8 b)
  have OK := fun b => hok b (T14 b) (e0 b) (e1 b) (e2 b) (e8 b) (W14 b) (h14 b).os (h14 b).status
  -- svc #0
  refine svKI3 h14 hlA 0xc204 0#64 rfl
    (fun b => rfl) (fun i hi => by rcases bv5_le2 i hi with rfl | rfl | rfl <;> rfl)
    (fun b => by rw [KM b]; exact mprotect_ret _ (OK b).2)
    (fun b => by rw [KM b]; exact (OK b).1)
    (fun b => by rw [KM b]; exact (OK b).2)
    (fun T15 hT15 h15 => ?_)
  -- the kernel's memory on the stack
  have CK : ∀ b a, Win B 0x30 a → (wrapSvcState (T14 b) (k (T14 b))).mem.cells a = (T14 b).mem.cells a :=
    fun b a ha => by
      rw [Q812Sv.wrap_cells]
      split
      · rfl
      · rw [KM b]; exact mprotect_cells_out _ a (by rw [e0, e1]; exact hD a ha)
  have WK : ∀ b a, Win B 0x30 a → IsRw (wrapSvcState (T14 b) (k (T14 b))).mem a := fun b a ha =>
    cells_isRw (CK b a ha) ((W14 b).isRw_q837l (hW b a ha))
  -- bl __syscall_ret
  refine stR_q837l h15 hlA 0xc208 (.bl 0xffffffffffffdff4#64) 0x100b1fc#64 30 (fun _ => 0x100d20c#64) rfl
    (fun b => by rw [x_bl, (h15 b).pc]; rfl) (fun T16 h16 => ?_)
  refine sysretRun (r := 0x100d20c#64) (x := 0#64) h16 hlA hAl hA20 (fun b a ha => WK b a (sAB a ha))
    (fun b => rfl) (fun b => rfl) (by decide) (fun T17 M17 W17 h17 => ?_)
  have R17 : ∀ b a, Win B 0x10 a → (M17 b).read8 a = (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)).read8 a := fun b a ha => by
    rw [(W17 b).rd a (nAB a ha), cells_read8 (CK b a (sBB a ha)), (h14 b).mem]
  have rd : ∀ b (x : BitVec 64), Q772.InSet (Win B 0x10) x 8 → (M17 b).read64 x =
      (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)).read64 x := fun b x hx =>
    Q772.read64_congr_q837l (P := Win B 0x10) (fun a ha => R17 b a ha) x hx
  have F := fun b => rd_frame3 (m b) (B + 0xfffffffffffffff0#64) (v b 29) (v b 30) 0#64 (by rw [hAn]; omega)
  have F0 : ∀ b, (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)).read64 (B + 0xfffffffffffffff0#64) = v b 29 := fun b => by
    rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  have F8 : ∀ b, (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)).read64 (B + 0xfffffffffffffff0#64 + 8#64) = v b 30 :=
    fun b => Q772.read64_write64_same _ _ _
  have WM : ∀ b a, Win B 0x30 a → IsRw (M17 b) a := fun b a ha => (W17 b).isRw_q837l (WK b a ha)
  have rw8 : ∀ b x, Q772.InSet (Win B 0x10) x 8 → Q772.RwN (M17 b) x 8 :=
    fun b x hx i hi => WM b _ (sBB _ (hx i hi))
  -- ldp x29, x30, [sp], #0x10
  refine stLdpPost h17 hlA hAl 0xc20c 0x10#64 0x100d210#64 rfl
    (fun b => rw8 b _ i0) (fun b => rw8 b _ i8) (fun T18 h18 => ?_)
  have hSP : B + 0xfffffffffffffff0#64 + 0x10#64 = B := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero B
  have H18 := fun b => (h18 b).cast_q837l rfl hSP rfl
    (mp_restoreI (v b) av _ _ _ ((rd b _ i0).trans (F0 b)) ((rd b _ i8).trans (F8 b)))
  -- ret
  refine stJ_q837l H18 hlt 0xc210 (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (H18 b).regs, show mpRegsI (v b) av 30 = r from hr30 b])
    (fun T19 h19 => h T19 T14 M17 W14 (fun b => ⟨e0 b, e1 b, e2 b⟩) (fun b => (h14 b).os) KM
      (fun b => (W17 b).mono_q837l sAB) (fun b => (h19 b).weak))


end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_Y
/-!
# q812 `__malloc_alloc_meta` (Brief R): a successful `mprotect(P, 4096, PROT_READ|PROT_WRITE)`

`mprotect_ok`: on a page-aligned, all-`protNone` page below `2^48` with `4096` bytes of budget,
`execMprotect` sets the page read-write, charges `4096`, and returns `0`.
Projections of `setPermNonFrozen` (`spnf_perm`, `spnf_vm`, `spnf_rd`), `wrote_spnf`, and the
wrapped memory (`wrap_mp`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

theorem untag_lt' {a : BitVec 64} (h : a.toNat < 2 ^ 48) : untaggedAddr a = a := by
  unfold untaggedAddr
  have h55 : a.getLsbD 55 = false := by
    rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (by omega)
  rw [h55]
  simp only [Bool.false_eq_true, if_false]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem countPerm_none {m : Memory} {p : Option Perm → Bool} :
    ∀ {n : Nat} {a : BitVec 64}, (∀ i < n, p (m.perm (a + BitVec.ofNat 64 i)) = false) →
      m.countPerm p a n = 0
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold Mem.countPerm
    rw [show p (m.perm a) = false by simpa using h 0 (by omega)]
    rw [countPerm_none (fun i hi => ?_)]
    · rfl
    have := h (i + 1) (by omega)
    rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

theorem allPerm_of' {m : Memory} {p : Option Perm → Bool} :
    ∀ (n : Nat) (addr : BitVec 64), (∀ i < n, p (m.perm (addr + BitVec.ofNat 64 i)) = true) →
      m.allPerm p addr n = true
  | 0, _, _ => by simp [Mem.allPerm]
  | n + 1, addr, h => by
    simp only [Mem.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allPerm_of' n _ fun i hi => ?_⟩
    have := h (i + 1) (by omega)
    rw [BitVec.add_assoc, BitVec.ofNat_add, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      BitVec.add_comm (BitVec.ofNat 64 1)] at *
    simpa [BitVec.ofNat_add, Nat.add_comm] using this

theorem mprotect_ok (u : State) {P : BitVec 64} (h0 : u.regs.read 0#5 = P)
    (h1 : u.regs.read 1#5 = 4096#64) (h2 : u.regs.read 2#5 = 3#64) (hal : P.toNat % 4096 = 0)
    (hhi : P.toNat + 4096 ≤ 2 ^ 48)
    (hpn : ∀ i, i < 4096 → u.mem.perm (P + BitVec.ofNat 64 i) = some Perm.protNone)
    (hph : 4096 ≤ u.physMemAvail) :
    execMprotect u = (((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC := by
  have r0 : u.readReg64 Reg.x0 = P := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h0
  have r1 : u.readReg64 Reg.x1 = 4096#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h1
  have r2 : u.readReg64 Reg.x2 = 3#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h2
  have hu : untaggedAddr P = P := untag_lt' (by omega)
  have hfz : u.mem.allPerm (fun p => !p.frozen) P 4096 = true :=
    allPerm_of' 4096 P (fun i hi => by rw [hpn i hi]; rfl)
  have hmp : u.mem.allPerm (·.mapped) P 4096 = true :=
    allPerm_of' 4096 P (fun i hi => by rw [hpn i hi]; rfl)
  have hcr : u.mem.countRw P 4096 = 0 :=
    countPerm_none (fun i hi => by rw [hpn i hi]; rfl)
  have hP1 : P.toNat % PAGE_SIZE = 0 := hal
  have hP2 : P.toNat + 4096 < 2 ^ 64 := by omega
  have hph' : 4096 ≤ u.os.physMemAvail := hph
  unfold execMprotect
  simp only [r0, r1, r2, hu, show pageAlignUp (4096#64 : BitVec 64).toNat = 4096 from rfl, hfz, hmp,
    hcr, hP1]
  simp [MMAP_PROT_NONE, MMAP_PROT_RW, MMAP_PROT_RX, hP2, hhi, hph, hph', CpuState.physMemAvail, PAGE_SIZE]

theorem wrote_spnf {A : BitVec 64 → Prop} {m m' : Memory} (W : Q772.Wrote A m m') (P : BitVec 64)
    (n : Nat) (q : Perm) : Q772.Wrote A (m.setPermNonFrozen P n q) (m'.setPermNonFrozen P n q) :=
  ⟨fun x => by rw [spnf_perm_q837l, spnf_perm_q837l, W.perm], fun x => by rw [spnf_vm_q837l, spnf_vm_q837l, W.vm],
    fun x hx => by rw [spnf_rd_q837l, spnf_rd_q837l, W.rd x hx]⟩

theorem wrap_mp (u : State) {P : BitVec 64} (n : Nat) (r : State)
    (hr : r.mem = u.mem.setPermNonFrozen P n Perm.rw) :
    (wrapSvcState u r).mem = u.mem.setPermNonFrozen P n Perm.rw := by
  show Mem.mk (fun a => if (u.mem.perm a).frozen then u.mem.cells a else r.mem.cells a) = _
  rw [hr]
  unfold Mem.setPermNonFrozen
  congr 1; funext a
  by_cases hf : (u.mem.perm a).frozen = true
  · simp [hf]
  · simp [hf]

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_Z
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's `avail_meta_areas` branch to `0x100bdcc`

`rRun`: from `0x100bc10` with `ctx.avail_meta_area_count = W ≠ 0` and `ctx.avail_meta_areas = P`
(page-aligned, all `protNone`): the two pair stores of `x21`–`x24` (`rM1`), the page-size load,
`mprotect(P, 4096, PROT_READ|PROT_WRITE)` (`mprotectRunI`, `mprotect_ok`), on to `0x100bdcc` with
`x21 = P`, the memory `rM1` with the page read-write, and `4096` bytes charged (`mpOs`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_csel_same (u : State) {x : BitVec 64} (h0 : u.regs.read 0#5 = x) (h3 : u.regs.read 3#5 = x) :
    execInstPure (.condSelect .W64 .CSEL (.gpr 24#5) (.gpr 0#5) (.gpr 3#5) .CS) u
      = { u with regs := u.regs.write 24 x, pc := u.pc + 4#64 } := by
  simp [execCondSelect, h0, h3]

theorem x_tstP (u : State) {P : BitVec 64} (h21 : u.regs.read 21#5 = P)
    (h0 : u.regs.read 0#5 = 0xfff#64) (hP : P &&& 0xfff#64 = 0#64) :
    ConditionHolds .NE
      (execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0) u).pstate = false ∧
    execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0) u
      = { u with pstate := (execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0)
          u).pstate, pc := u.pc + 4#64 } := by
  constructor
  · simp [execLogicalShift, h21, h0, hP]
  · simp [execLogicalShift]

theorem x_csincNE (u : State) (h : ConditionHolds .NE u.pstate = false) :
    execInstPure (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE) u
      = { u with regs := u.regs.write 0 1#64, pc := u.pc + 4#64 } := by
  simp only [ConditionHolds] at h
  simp [execCondSelect, h]

theorem page_and {P : BitVec 64} (h : P.toNat % 4096 = 0) : P &&& 0xfffffffffffff000#64 = P := by
  apply BitVec.eq_of_toNat_eq; rw [Q812C.toNat_page]; omega

theorem page_low {P : BitVec 64} (h : P.toNat % 4096 = 0) : P &&& 0xfff#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xfff#64 : BitVec 64).toNat = 2 ^ 12 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp; omega

theorem rAv_A {P : BitVec 64} (h : P.toNat % 4096 = 0) : mpA (rAv P) = P := by
  unfold mpA rAv; simp only [if_true]; exact page_and h

theorem rAv_L {P : BitVec 64} (h : P.toNat % 4096 = 0) (hhi : P.toNat + 4096 ≤ 2 ^ 48) :
    mpL (rAv P) = 4096#64 := by
  unfold mpL
  rw [show rAv P 0#5 = P by simp [rAv], show rAv P 1#5 = 4096#64 by simp [rAv], page_and h]
  apply BitVec.eq_of_toNat_eq
  have e1 : (P + (0xfff#64 + 4096#64)).toNat = P.toNat + 0x1fff := by
    rw [show (0xfff#64 : BitVec 64) + 4096#64 = BitVec.ofNat 64 0x1fff by rfl,
      toNat_add_ofNat_q837l _ _ (by omega)]
  have e2 : ((P + (0xfff#64 + 4096#64)) &&& 0xfffffffffffff000#64).toNat = P.toNat + 4096 := by
    rw [Q812C.toNat_page, e1]; omega
  rw [BitVec.toNat_sub, e2]
  simp; omega

theorem rAv_2 (P : BitVec 64) : sxtwV (rAv P 2#5) = 3#64 := by
  simp only [rAv, show (2#5 : BitVec 5) ≠ 0#5 by decide, show (2#5 : BitVec 5) ≠ 1#5 by decide, if_false]
  unfold sxtwV; decide

theorem os_mp (u : State) {P : BitVec 64} :
    ((((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC).os = mpOs u.os := by
  simp [CpuState.setMem, CpuState.setPhysMemAvail, mpOs, CpuState.physMemAvail]

theorem mem_mp (u : State) {P : BitVec 64} :
    ((((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC).mem =
      u.mem.setPermNonFrozen P 4096 Perm.rw := by
  simp [CpuState.setMem, CpuState.setPhysMemAvail]

theorem reg0_mp (u : State) {P : BitVec 64} :
    ((((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC).regs.read 0 = 0#64 ∧
    ((((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC).status = u.status := by
  simp [CpuState.setMem, CpuState.setPhysMemAvail, rd_wr]

section
variable {s : Bool → State}

theorem rRun {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B P W : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState} (hk : KernelOk k)
    (hS : ∀ b, SV (s b) (S b) 0x100bc10#64 B (m b) (v b) none (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x30 ≤ B.toNat)
    (hBo : B.toNat + 0x50 ≤ 2 ^ 64)
    (hfr : ∀ b o, o + 8 ≤ 0x50 → Q772.RwN (m b) (B + BitVec.ofNat 64 o) 8)
    (hW : ∀ b a, Win B 0x30 a → IsRw (m b) a)
    (hfi : ∀ y, Win B 0x30 y ∨ InRange B 0x50 y → ¬ InImage y)
    (h1 : ∀ b, v b 1#5 = 0x1011218#64)
    (hpg : ∀ b, U64At (m b) 0x1010fa8#64 4096#64)
    (u28 : ∀ b, U64At (m b) (mallocCtxAddr + 0x28#64) W) (hW0 : W ≠ 0#64)
    (u48 : ∀ b, U64At (m b) (mallocCtxAddr + 0x48#64) P)
    (hPal : P.toNat % 4096 = 0) (hPhi : P.toNat + 4096 ≤ 2 ^ 48)
    (hpn : ∀ b i, i < 4096 → (m b).perm (P + BitVec.ofNat 64 i) = some Perm.protNone)
    (hph : ∀ b, 4096 ≤ (O b).physMemAvail)
    (hD : ∀ a, Win B 0x30 a → ¬ InRange P 4096 a)
    (H : ∀ (T : Bool → State) (Mt : Bool → Memory) (v' : Bool → BitVec 5 → BitVec 64),
      (∀ b, Q772.Wrote (Win B 0x30) ((rM1 (m b) (v b) B).setPermNonFrozen P 4096 Perm.rw) (Mt b)) →
      (∀ b, v' b 20#5 = v b 20#5) → (∀ b, v' b 21#5 = P) →
      (∀ b (j : BitVec 5), 25 ≤ j.toNat → j ≠ 30#5 → v' b j = v b j) →
      (∀ b, SV (s b) (T b) 0x100bdcc#64 B (Mt b) (v' b) none (mpOs (O b))) → TR k s T Q) :
    TR k s S Q := by
  have hBn : ∀ o, o < 0x50 → (B + BitVec.ofNat 64 o).toNat = B.toNat + o := fun o ho =>
    toNat_add_ofNat_q837l _ _ (by omega)
  have e28 : B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 0x28 := by rw [BitVec.add_assoc]; rfl
  have e38 : B + 0x30#64 + 8#64 = B + BitVec.ofNat 64 0x38 := by rw [BitVec.add_assoc]; rfl
  have inB : ∀ o, o + 8 ≤ 0x50 → Q772.InSet (InRange B 0x50) (B + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by
      unfold InRange
      rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]; omega
  -- image words are off the frame
  have offF : ∀ (o : Nat), o + 8 ≤ 0x50 → ∀ x : BitVec 64,
      (∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) →
      ∀ i, i < 8 → ¬ InRange (B + BitVec.ofNat 64 o) 8 (x + BitVec.ofNat 64 i) :=
    fun o ho x hx i hi hr => hfi _ (Or.inr (by
      unfold InRange at hr ⊢; rw [hBn o (by omega)] at hr; omega)) (hx i hi)
  have pgI : ∀ i, i < 8 → InImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have ctxI : ∀ c0, c0 + 8 ≤ 0x3a0 → ∀ i, i < 8 →
      InImage (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := fun c0 hc i hi =>
    ctx_image_q837l (ctx_word_q837l c0 i (by omega))
  -- the four stores keep the image words
  have keep : ∀ b (x y : BitVec 64), (∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) →
      U64At (m b) x y → U64At (rM1 (m b) (v b) B) x y := fun b x y hx h => by
    unfold rM1
    refine u64_wa _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ ?_)))
      ?_ ?_ (u64_wa _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ ?_)) ?_ ?_
        (u64_wa _ (Q772.rwN_write64_q837l _ _ ?_) ?_ ?_ (u64_wa _ ?_ ?_ ?_ h)))
    · rw [e38]; exact hfr b 0x38 (by omega)
    · rw [e38, hBn 0x38 (by omega)]; omega
    · rw [e38]; exact offF 0x38 (by omega) x hx
    · exact hfr b 0x30 (by omega)
    · rw [hBn 0x30 (by omega)]; omega
    · exact offF 0x30 (by omega) x hx
    · rw [e28]; exact hfr b 0x28 (by omega)
    · rw [e28, hBn 0x28 (by omega)]; omega
    · rw [e28]; exact offF 0x28 (by omega) x hx
    · exact hfr b 0x20 (by omega)
    · rw [hBn 0x20 (by omega)]; omega
    · exact offF 0x20 (by omega) x hx
  have pg1 : ∀ b, U64At (rM1 (m b) (v b) B) 0x1010fa8#64 4096#64 := fun b => keep b _ _ pgI (hpg b)
  have c28 : ∀ b, U64At (rM1 (m b) (v b) B) (mallocCtxAddr + 0x28#64) W := fun b =>
    keep b _ _ (ctxI 0x28 (by omega)) (u28 b)
  have c48 : ∀ b, U64At (rM1 (m b) (v b) B) (mallocCtxAddr + 0x48#64) P := fun b =>
    keep b _ _ (ctxI 0x48 (by omega)) (u48 b)
  have WR : ∀ b, Q772.Wrote (InRange B 0x50) (m b) (rM1 (m b) (v b) B) := fun b => by
    unfold rM1
    refine (((Q772.Wrote.w64_q837l _ (inB 0x20 (by omega)) (hfr b 0x20 (by omega))).trans_q837l
      (Q772.Wrote.w64_q837l _ ?_ (Q772.rwN_write64_q837l _ _ ?_))).trans_q837l
      (Q772.Wrote.w64_q837l _ (inB 0x30 (by omega)) (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _
        (hfr b 0x30 (by omega)))))).trans_q837l
      (Q772.Wrote.w64_q837l _ ?_ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ ?_))))
    · rw [e28]; exact inB 0x28 (by omega)
    · rw [e28]; exact hfr b 0x28 (by omega)
    · rw [e38]; exact inB 0x38 (by omega)
    · rw [e38]; exact hfr b 0x38 (by omega)
  -- adrp x0, 0x1010000
  refine stR_q837l hS hlt 0xac10 (.adr true (.gpr 0#5) 0x5000#64) 0x100bc14#64 0 (fun _ => 0x1010000#64) rfl
    (fun b => by
      rw [x_adrp _ _ _ rfl, (hS b).pc,
        show (0x100bc10#64 &&& 0xfffffffffffff000#64) + 0x5000#64 = 0x1010000#64 by decide]
      rfl) (fun T hT => ?_)
  -- stp x21, x22, [sp, #0x20]
  refine stStp hT hlt hal 0xac14 21#5 22#5 0x20#64 0x100bc18#64 rfl (fun b => hfr b 0x20 (by omega))
    (fun b => by rw [e28]; exact hfr b 0x28 (by omega)) (fun T hT' => ?_)
  clear hT
  -- mov x3, #0x1000
  refine stR_q837l hT' hlt 0xac18 (.moveWide .W64 .MOVZ (.gpr 3#5) 0x1000#16 0) 0x100bc1c#64 3
    (fun _ => 4096#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- stp x23, x24, [sp, #0x30]
  refine stStp hT hlt hal 0xac1c 23#5 24#5 0x30#64 0x100bc20#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (hfr b 0x30 (by omega))))
    (fun b => by
      rw [e38]; exact Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (hfr b 0x38 (by omega))))
    (fun T hT' => ?_)
  clear hT
  have hM1 : ∀ b, ((((m b).write64 (B + 0x20#64) (upd (v b) 0#5 0x1010000#64 21#5)).write64
      (B + 0x20#64 + 8#64) (upd (v b) 0#5 0x1010000#64 22#5)).write64 (B + 0x30#64)
      (upd (upd (v b) 0#5 0x1010000#64) 3#5 4096#64 23#5)).write64 (B + 0x30#64 + 8#64)
      (upd (upd (v b) 0#5 0x1010000#64) 3#5 4096#64 24#5) = rM1 (m b) (v b) B := fun b => by
    simp [rM1]
  have hT1 := fun b => (hT' b).cast_q837l rfl rfl (hM1 b) (fun _ => rfl)
  clear hT'
  -- ldr x0, [x0, #0xfa8]
  refine sLd hT1 hlt 0xac20 .W64 .X64 0 (.Offset (.gpr 0#5) 0xfa8#64) 0x1010fa8#64
    (fun _ => 4096#64) rfl (fun b => by simp [(hT1 b).regs])
    (fun b => (Q812C.u64_read (pg1 b)).2) (fun b => by simp [(Q812C.u64_read (pg1 b)).1])
    (fun T hT => ?_)
  clear hT1
  -- ldr x2, [x1, #0x28]
  refine sLd hT hlt 0xac24 .W64 .X64 2 (.Offset (.gpr 1#5) 0x28#64) (mallocCtxAddr + 0x28#64)
    (fun _ => W) rfl (fun b => by simp [(hT b).regs, h1 b, mallocCtxAddr])
    (fun b => (Q812C.u64_read (c28 b)).2) (fun b => by simp [(Q812C.u64_read (c28 b)).1])
    (fun T hT' => ?_)
  clear hT
  -- cmp x0, x3
  refine stF hT' hlt 0xac28 (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 3#5) .LSL 0)
    0x100bc2c#64 (fun _ => fsub64 4096#64 4096#64) rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc, fsub64]) (fun T hT => ?_)
  clear hT'
  -- csel x24, x0, x3, cs
  refine stR_q837l hT hlt 0xac2c (.condSelect .W64 .CSEL (.gpr 24#5) (.gpr 0#5) (.gpr 3#5) .CS) 0x100bc30#64
    24 (fun _ => 4096#64) rfl
    (fun b => by
      rw [x_csel_same (x := 4096#64) _ (by simp [(hT b).regs]) (by simp [(hT b).regs]), (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  -- cbnz x2, 0x100bdb8
  refine stJ_q837l hT' hlt 0xac30 (.cbz .W64 true (.gpr 2#5) 0x188#64) 0x100bdb8#64 rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc, hW0]) (fun T hT => ?_)
  clear hT'
  -- ldr x21, [x1, #0x48]
  refine sLd hT hlt 0xadb8 .W64 .X64 21 (.Offset (.gpr 1#5) 0x48#64) (mallocCtxAddr + 0x48#64)
    (fun _ => P) rfl (fun b => by simp [(hT b).regs, h1 b, mallocCtxAddr])
    (fun b => (Q812C.u64_read (c48 b)).2) (fun b => by simp [(Q812C.u64_read (c48 b)).1])
    (fun T hT' => ?_)
  clear hT
  -- sub x0, x24, #1
  refine stR_q837l hT' hlt 0xadbc (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 24#5) 1#12 false) 0x100bdc0#64 0
    (fun _ => 0xfff#64) rfl
    (fun b => by
      rw [x_subi _ _ _ _ rfl rfl, show (T b).regs.read 24#5 = 4096#64 by simp [(hT' b).regs],
        (hT' b).pc, show (4096#64 : BitVec 64) - BitVec.setWidth 64 1#12 = 0xfff#64 by decide]
      rfl) (fun T hT => ?_)
  clear hT'
  -- tst x21, x0
  have hX := fun b => x_tstP (T b) (P := P) (by simp [(hT b).regs]) (by simp [(hT b).regs])
    (page_low hPal)
  refine stF hT hlt 0xadc0 (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0) 0x100bdc4#64
    (fun b => (execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0) (T b)).pstate)
    rfl (fun b => by rw [(hX b).2, (hT b).pc]; rfl) (fun T' hT' => ?_) (hi := fun e => by cases e)
  -- cset w0, eq
  refine stR_q837l hT' hlt 0xadc4 (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE) 0x100bdc8#64 0
    (fun _ => 1#64) rfl
    (fun b => by rw [x_csincNE _ (by rw [(hT' b).fl _ rfl]; exact (hX b).1), (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  -- cbnz w0, 0x100bd50
  refine stJ_q837l hT hlt 0xadc8 (.cbz .W32 true (.gpr 0#5) 0xffffffffffffff88#64) 0x100bd50#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT' => ?_)
  clear hT
  -- mov x1, x24
  refine stR_q837l hT' hlt 0xad50 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 24#5) .LSL 0) 0x100bd54#64 1
    (fun _ => 4096#64) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T b).regs.read 24#5 = 4096#64 by simp [(hT' b).regs],
        (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- mov x0, x21
  refine stR_q837l hT hlt 0xad54 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0) 0x100bd58#64 0
    (fun _ => P) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T b).regs.read 21#5 = P by simp [(hT b).regs],
        (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- mov w2, #3
  refine stR_q837l hT' hlt 0xad58 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0003#16 0) 0x100bd5c#64 2
    (fun _ => 3#64) rfl (fun b => by rw [x_movz32 _ _ _ rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- bl mprotect
  refine stR_q837l hT hlt 0xad5c (.bl 0x1470#64) 0x100d1cc#64 30 (fun _ => 0x100bd60#64) rfl
    (fun b => by rw [x_bl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  have hpnM : ∀ b i, i < 4096 → (rM1 (m b) (v b) B).perm (P + BitVec.ofNat 64 i) = some Perm.protNone :=
    fun b i hi => by rw [(WR b).perm]; exact hpn b i hi
  refine mprotectRunI (av := rAv P) (r := 0x100bd60#64) hk hT'
    (fun b i hi => by rcases bv5_le2 i hi with rfl | rfl | rfl <;> simp [rAv])
    (fun b => by simp) hlt hal hB
    (fun i hi hw => hfi _ (Or.inl (win_mono (Nat.le_refl _) (by omega) hw)) (pgI i hi))
    (fun b a ha => (WR b).isRw_q837l (hW b a ha)) (fun b => (Q812C.u64_read (pg1 b)).1)
    (fun b => u64_rwN_q837l (pg1 b))
    (fun b u e0 e1 e2 e8 Wu Ou Su => by
      rw [mprotect_ok u (P := P) (e0.trans (rAv_A hPal)) (e1.trans (rAv_L hPal hPhi))
        (e2.trans (rAv_2 P)) hPal hPhi (fun i hi => by rw [Wu.perm]; exact hpnM b i hi)
        (by show 4096 ≤ u.os.physMemAvail; rw [Ou]; exact hph b)]
      exact ⟨(reg0_mp u).1, (reg0_mp u).2.trans Su⟩)
    (fun a ha hl => by
      rw [rAv_A hPal, untag_lt' (by omega), rAv_L hPal hPhi,
        show pageAlignUp (4096#64 : BitVec 64).toNat = 4096 from rfl, BitVec.toNat_sub] at hl
      refine hD a ha ?_
      unfold InRange
      have := a.isLt
      omega)
    (fun T U M WU RU OU KM WM hT => ?_)
  have KE : ∀ b, k (U b) = ((((U b).setMem ((U b).mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      ((U b).physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC := fun b => by
    obtain ⟨e0, e1, e2⟩ := RU b
    rw [KM b, mprotect_ok (U b) (P := P) (e0.trans (rAv_A hPal)) (e1.trans (rAv_L hPal hPhi))
      (e2.trans (rAv_2 P)) hPal hPhi (fun i hi => by rw [(WU b).perm]; exact hpnM b i hi)
      (by show 4096 ≤ (U b).os.physMemAvail; rw [OU b]; exact hph b)]
  have Mm : ∀ b, (wrapSvcState (U b) (k (U b))).mem = (U b).mem.setPermNonFrozen P 4096 Perm.rw :=
    fun b => wrap_mp (U b) 4096 _ (by rw [KE b]; exact mem_mp _)
  have Os : ∀ b, (k (U b)).os = mpOs (O b) := fun b => by rw [KE b, os_mp, OU b]
  have Wt : ∀ b, Q772.Wrote (Win B 0x30) ((rM1 (m b) (v b) B).setPermNonFrozen P 4096 Perm.rw) (M b) :=
    fun b => (wrote_spnf (WU b) P 4096 Perm.rw).trans_q837l (by rw [← Mm b]; exact WM b)
  have hT2 : ∀ b, SV (s b) (T b) 0x100bd60#64 B (M b) (mpRegsI _ (rAv P)) none (mpOs (O b)) :=
    fun b => Os b ▸ hT b
  -- cbz w0, 0x100bdcc
  refine stJ_q837l hT2 hlt 0xad60 (.cbz .W32 false (.gpr 0#5) 0x6c#64) 0x100bdcc#64 rfl
    (fun b => by simp [(hT2 b).regs, (hT2 b).pc, mpRegsI]) (fun T' hT3 => ?_)
  refine H T' M _ Wt (fun b => by simp [mpRegsI]) (fun b => by simp [mpRegsI])
    (fun b j hj h30 => ?_) hT3
  have hne : ∀ c : BitVec 5, c.toNat < 25 → j ≠ c := fun c hc e => by subst e; omega
  simp [mpRegsI, hne 0#5 (by decide), hne 1#5 (by decide), hne 2#5 (by decide), hne 3#5 (by decide),
    hne 4#5 (by decide), hne 8#5 (by decide), hne 21#5 (by decide), hne 24#5 (by decide), h30]

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZA
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `avail_meta_areas` branch

`isRw_of_lazy`, `bytes_tr` (bytes kept through equal permissions, metadata and contents),
`pg_bytes` (the page-size word `libc.page_size = 4096` from `readLe`), `rM1_rd` and `rM1_wrote`
(the two pair stores of `x21`–`x24`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem bytes_tr {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (hP : ∀ x, IsRw m x → m'.perm x = m.perm x) (hV : ∀ x, m'.vmMeta x = m.vmMeta x)
    (hR : ∀ i, i < bs.length → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i))
    (h : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨Q772.isRw_congr_q837l ⟨hP _ (h i hi).1, hV _⟩ (h i hi).1, (hR i hi).trans (h i hi).2⟩

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZB
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path with `avail_meta_areas > 0`

`slowR`: from `0x100bc10` (the slow path's entry, `SlowK`'s state) with `0 < availMetaAreas`, the
run ends in `QA`: `rRun` to `0x100bdcc`, then `slowTail` with the new page `P = availMetaAreaBrk`
(`rArgs`), the new mappings `NR = [P, P + 4096)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem slowR {k : State → State} (hk : KernelOk k) (c : AC env p s) (hinit : p.st.initDone = 1)
    (hring : p.st.freeMetaRing = []) (hc0 : p.st.availMetaCount = 0)
    (hav : 0 < p.st.availMetaAreas) {T : Bool → State}
    (hT : ∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os) :
    TR k s T (QA env p s) := by
  have hsi := c.si_q837l
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  obtain ⟨pAl, pLo, pHi⟩ := i9 hav
  unfold PURE_MMAP_MIN_ADDR at pLo; unfold PURE_USER_VA_LIMIT at pHi
  have h80 := c.sp80_q837l
  have hstk := (c.stk_q837l false).1
  have hsp48 := (c.stk_q837l false).2.1
  unfold allocMetaStack at hstk
  have hBn : (fB (s false).sp).toNat = (s false).sp.toNat - 0x50 := fB_nat_q837l h80
  have hmb := c.mb_q837l
  have hsep := (hmb false).2.1
  have habs := (hmb false).2.2.1
  -- windows
  have w30 : ∀ a, Win (fB (s false).sp) 0x30 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; rw [hBn] at h; omega
  have w50 : ∀ a, InRange (fB (s false).sp) 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold InRange at h; unfold Win; rw [hBn] at h; omega
  have w50' : ∀ a, Win (s false).sp 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; omega
  have winRw : ∀ b a, Win (s false).sp 336 a → IsRw (s b).mem a := fun b a h => (c.w336Rw_q837l b h).1
  have winNI : ∀ a, Win (s false).sp 336 a → ¬ InImage a := fun a h => (c.w336Rw_q837l false h).2
  -- the page
  have hpn0 : ∀ b i, i < 4096 →
      (s b).mem.perm (p.st.availMetaAreaBrk + BitVec.ofNat 64 i) = some Perm.protNone :=
    fun b i hi => (hmb b).1.2.2.2.2.1 i (by omega)
  have pPerm : ∀ b x, InRange p.st.availMetaAreaBrk 4096 x → (s b).mem.perm x = some Perm.protNone :=
    fun b x h => by
      obtain ⟨e, hl⟩ := inRange_off h
      rw [e]; exact hpn0 b _ hl
  have notP : ∀ b x, IsRw (s b).mem x → ¬ InRange p.st.availMetaAreaBrk 4096 x := fun b x hr h => by
    have := hr.1; rw [pPerm b x h] at this; cases this
  obtain ⟨r, hrl, hr1, hr2⟩ := (hmb false).2.2.2.2.2.2.2.1 hav
  have pRes : ∀ x, InRange p.st.availMetaAreaBrk 4096 x → InReserve p.rs x := fun x h =>
    ⟨r, List.mem_of_getLast? hrl, by unfold InRange at h ⊢; omega⟩
  have pReg : ∀ x, InRange p.st.availMetaAreaBrk 4096 x → InMRegion p.st p.rs x := fun x h =>
    Or.inr (Or.inr (Or.inl (pRes x h)))
  have hms : metaShort p.st 1 = true := by simp [metaShort, hring, hc0]
  have hW0 : BitVec.ofNat 64 p.st.availMetaAreas ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this; omega
  have pgI : ∀ i, i < 8 → InImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have pgW : ∀ i, i < 8 → InWritableImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InWritableImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; right; simp; omega
  have hctx := fun b => (hmb b).1.1
  obtain ⟨VV, hVV⟩ : ∃ VV : Bool → BitVec 5 → BitVec 64, VV = fun b =>
      upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount) := ⟨_, rfl⟩
  have hT2 : ∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (VV b) none (s b).os := by subst hVV; exact hT
  have hBo : (fB (s false).sp).toNat + 0x50 < 2 ^ 64 := by rw [hBn]; omega
  refine rRun (B := fB (s false).sp) (P := p.st.availMetaAreaBrk)
    (W := BitVec.ofNat 64 p.st.availMetaAreas) hk hT2 (fun b => c.hlt_q837l b) c.hal_q837l
    (by rw [hBn]; omega) (by rw [hBn]; omega) (fun b o ho => fM_rwN_q837l c b o ho)
    (fun b a ha => (fM_wrote_q837l c b).isRw_q837l (winRw b a (w30 a ha)))
    (fun y hy => winNI y (hy.elim (w30 y) (w50 y)))
    (fun b => by subst hVV; simp [upd])
    (fun b => keepF64i_q837l c b pgI (pg_bytes_q837l ((hmb b).2.2.2.2.2.2.2.2.2.2.2.2)
      (fun i hi => (c.eok b).2.1 _ (pgW i hi))))
    (fun b => ctxF_q837l c b (c0 := 0x28) (by omega) (hctx b).2.2.2.2.2.2.1) hW0
    (fun b => ctxF_q837l c b (c0 := 0x48) (by omega) (hctx b).2.2.2.2.2.2.2.2.2.2.1) pAl (by omega)
    (fun b i hi => by rw [(fM_wrote_q837l c b).perm]; exact hpn0 b i hi)
    (fun b => by have := (c.short_q837l b hms).1; unfold CpuState.physMemAvail at this; omega)
    (fun a ha => notP false a (winRw false a (w30 a ha)))
    (fun T' Mt v' Wt h20 h21 hhi hT' => ?_)
  -- the memory at `0x100bdcc`
  have W336 : ∀ b, Q772.Wrote (Win (s false).sp 336) (s b).mem
      (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)) := fun b =>
    ((fM_wrote_q837l c b).mono_q837l w50').trans_q837l ((rM1_wrote_q837l hBo (fun o ho => fM_rwN_q837l c b o ho)).mono_q837l w50)
  have RD : ∀ b x, ¬ Win (s false).sp 336 x → (Mt b).read8 x = (s b).mem.read8 x := fun b x hx => by
    rw [(Wt b).rd x (fun h => hx (w30 x h)), spnf_rd_q837l, (W336 b).rd x hx]
  have VM : ∀ b x, (Mt b).vmMeta x = (s b).mem.vmMeta x := fun b x => by
    rw [(Wt b).vm, spnf_vm_q837l, (W336 b).vm]
  have PMo : ∀ b x, ¬ InRange p.st.availMetaAreaBrk 4096 x → (Mt b).perm x = (s b).mem.perm x :=
    fun b x hx => by
      rw [(Wt b).perm, spnf_perm_q837l, (W336 b).perm, if_neg]
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, -⟩, -⟩ := h
      apply hx; unfold InRange; rw [BitVec.toNat_sub] at h1; have := x.isLt; omega
  have PMi : ∀ b x, InRange p.st.availMetaAreaBrk 4096 x → (Mt b).perm x = some Perm.rw :=
    fun b x hx => by
      rw [(Wt b).perm, spnf_perm_q837l, (W336 b).perm, pPerm b x hx, if_pos]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, rfl⟩, rfl⟩
      unfold InRange at hx; rw [BitVec.toNat_sub]; have := x.isLt; omega
  have rwT : ∀ b y, IsRw (s b).mem y → IsRw (Mt b) y := fun b y h =>
    Q772.isRw_congr_q837l ⟨PMo b y (notP b y h), VM b y⟩ h
  have ctxImg : ∀ j, j < 0x3a0 → InImage (mallocCtxAddr + BitVec.ofNat 64 j) := fun j hj => by
    unfold InImage InRange mallocCtxAddr
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have ctxT : ∀ b (c0 : Nat), c0 + 8 ≤ 0x3a0 → ∀ {w : BitVec 64},
      U64At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 c0) w →
      U64At (Mt b) (mallocCtxAddr + BitVec.ofNat 64 c0) w := fun b c0 hc w h =>
    bytes_tr (fun x hx => PMo b x (notP b x hx)) (VM b)
      (fun i hi => RD b _ (fun hw => winNI _ hw (by
        rw [add_ofNat_add_q837l]; exact ctxImg _ (by rw [len_leBytes64_q837l] at hi; omega)))) h
  have ctxT32 : ∀ b (c0 : Nat), c0 + 4 ≤ 0x3a0 → ∀ {w : BitVec 32},
      U32At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 c0) w →
      U32At (Mt b) (mallocCtxAddr + BitVec.ofNat 64 c0) w := fun b c0 hc w h =>
    bytes_tr (fun x hx => PMo b x (notP b x hx)) (VM b)
      (fun i hi => RD b _ (fun hw => winNI _ hw (by
        rw [add_ofNat_add_q837l]; exact ctxImg _ (by rw [len_leBytes32_q837l] at hi; omega)))) h
  have ctx0T : ∀ b {w : BitVec 64}, U64At (s b).mem mallocCtxAddr w → U64At (Mt b) mallocCtxAddr w :=
    fun b w h => bytes_tr (fun x hx => PMo b x (notP b x hx)) (VM b)
      (fun i hi => RD b _ (fun hw => winNI _ hw (ctxImg _ (by rw [len_leBytes64_q837l] at hi; omega)))) h
  -- the frame
  have rdR : ∀ b x, ¬ Win (fB (s false).sp) 0x30 x →
      (Mt b).read8 x = (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)).read8 x :=
    fun b x h => by rw [(Wt b).rd x h, spnf_rd_q837l]
  have nwF : ∀ o, o + 8 ≤ 0x50 → ∀ i, i < 8 →
      ¬ Win (fB (s false).sp) 0x30 (fB (s false).sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi h => by
      unfold Win at h; rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)] at h; omega
  have r64 : ∀ b o, o + 8 ≤ 0x50 →
      (Mt b).read64 (fB (s false).sp + BitVec.ofNat 64 o) =
        (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)).read64
          (fB (s false).sp + BitVec.ofNat 64 o) := fun b o ho =>
    Q772.read64_congr_q837l (P := fun y => ¬ Win (fB (s false).sp) 0x30 y) (rdR b) _ (nwF o ho)
  have r640 : ∀ b, (Mt b).read64 (fB (s false).sp) =
      (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)).read64 (fB (s false).sp) :=
    fun b => Q772.read64_congr_q837l (P := fun y => ¬ Win (fB (s false).sp) 0x30 y) (rdR b) _
      (fun i hi h => by
        unfold Win at h; rw [toNat_add_ofNat_q837l _ _ (by omega)] at h; omega)
  have e18 : fB (s false).sp + 0x10#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x18 := by
    rw [BitVec.add_assoc]; rfl
  have e28 : fB (s false).sp + 0x20#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x28 := by
    rw [BitVec.add_assoc]; rfl
  have e38 : fB (s false).sp + 0x30#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x38 := by
    rw [BitVec.add_assoc]; rfl
  have RR := fun b => rM1_rd_q837l (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)
  have FR := fun b => fM_rd_q837l (s b) (fB (s false).sp)
  have vv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → VV b j = (s b).regs.read j :=
    fun b j h1 h2 h3 => by
      subst hVV
      show upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5 _ j = _
      rw [uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1]
      exact fR_hi_q837l _ _ _ j h1 h2 h3
  -- the flight slots and the live blocks are off the page
  have hfl := (hmb false).2.2.2.2.2.2.2.2.2.2.1
  have shl : ∀ (hn : 0 < p.st.availMetaAreas), p.st.availMetaAreas - 1 + 1 = p.st.availMetaAreas :=
    fun hn => by omega
  have newOld : ∀ x, InMRegion (npSt p.st (rArgs p.st)) p.rs x → InMRegion p.st p.rs x := by
    intro x hx
    rcases hx with h | h | h | h
    · exact Or.inl h
    · rcases np_inMetaArea_q837l.mp h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact pReg x h'
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  refine slowTail_q837l c hring hc0 hinit (a := rArgs p.st) (rs' := p.rs)
    (NR := InRange p.st.availMetaAreaBrk 4096) (Mt := Mt) (O := fun b => mpOs (s b).os)
    { fr29 := fun b => by rw [r640, (RR b).2.2.2.2.1, (FR b).1]
      fr30 := fun b => by rw [r64 b 8 (by omega), (RR b).2.2.2.2.2.1, (FR b).2.1]
      fr19 := fun b => by rw [r64 b 0x10 (by omega), (RR b).2.2.2.2.2.2.1, (FR b).2.2.1]
      fr20 := fun b => by
        rw [e18, r64 b 0x18 (by omega), ← e18, (RR b).2.2.2.2.2.2.2, (FR b).2.2.2]
      fr21 := fun b => by
        rw [r64 b 0x20 (by omega), (RR b).1]
        exact vv b 21#5 (by decide) (by decide) (by decide)
      fr22 := fun b => by
        rw [e28, r64 b 0x28 (by omega), ← e28, (RR b).2.1]
        exact vv b 22#5 (by decide) (by decide) (by decide)
      fr23 := fun b => by
        rw [r64 b 0x30 (by omega), (RR b).2.2.1]
        exact vv b 23#5 (by decide) (by decide) (by decide)
      fr24 := fun b => by
        rw [e38, r64 b 0x38 (by omega), ← e38, (RR b).2.2.2.1]
        exact vv b 24#5 (by decide) (by decide) (by decide)
      fw := fun b o ho i hi => rwT b _ (winRw b _ (w50' _ (win50_set_q837l h80 o ho i hi)))
      u0 := fun b => ctx0T b (hctx b).1
      u8 := fun b => ctxT32 b 0x08 (by omega) (hctx b).2.1
      uc := fun b => ctxT32 b 0x0c (by omega) (hctx b).2.2.1
      u10 := fun b => by
        have := ctxT b 0x10 (by omega) (hctx b).2.2.2.1
        rw [hring] at this; exact this
      u28 := fun b => by
        show U64At _ _ (BitVec.ofNat 64 (p.st.availMetaAreas - 1 + 1))
        rw [shl hav]; exact ctxT b 0x28 (by omega) (hctx b).2.2.2.2.2.2.1
      u30 := fun b => ctxT b 0x30 (by omega) (hctx b).2.2.2.2.2.2.2.1
      u38 := fun b => ctxT b 0x38 (by omega) (hctx b).2.2.2.2.2.2.2.2.1
      u40 := fun b => ctxT b 0x40 (by omega) (hctx b).2.2.2.2.2.2.2.2.2.1
      u398 := fun b => ctxT b 0x398 (by omega) (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      avb := rfl
      cnt := by show p.st.availMetaAreas - 1 + 1 < 2 ^ 64; omega
      prw := fun b i hi => isRw_of_lazy_q837l (PMi b _ (inRange_add_q837l (by omega) hi))
        (by rw [lazy_congr (VM b _)]; exact c.anl b i (by omega))
      pnr := fun i hi => inRange_add_q837l (by omega) hi
      pv := fun b x hx => ⟨PMo b x hx, VM b x⟩
      rd := fun b x hx => RD b x (fun h => hx (Or.inl h))
      nreg := fun x hx => Or.inr (Or.inl (np_inMetaArea_q837l.mpr (Or.inr hx)))
      nfp := fun b x hx => Or.inr ⟨pReg x hx,
        fun hl => (hsep.2.2.1 x (live_top c.si_q837l habs hl)).1 (pRes x hx),
        fun ⟨m, hm, hr⟩ => notP b x (meta_rw (hmb b).1.2.1
          (slot_meta c.si_q837l (SlotOf.at c.si_q837l (hfl.2 m hm).1) hr)) hx⟩
      nfz := fun b x hx => Or.inr (pPerm b x hx)
      pAl := pAl
      pLo := pLo
      pHi := by show p.st.availMetaAreaBrk.toNat + 4096 ≤ 2 ^ 48; omega
      pe := fun x => by
        by_cases h : InRange p.st.availMetaAreaBrk 4096 x
        · rw [PMi false x h, PMi true x h]
        · rw [PMo false x h, PMo true x h]; exact c.low.2.2.2.2.1 x
      ve := fun x => by rw [VM, VM]; exact c.low.2.2.2.2.2.1 x
      ml := fun a ha => by
        by_cases hw : Win (s false).sp 336 a
        · exact absurd (Or.inr (c.win336_q837l false hw)) ha
        · rw [RD false a hw, RD true a hw]; exact c.low.2.2.2.2.2.2.1 a (fun h => ha (Or.inl h))
      os := by
        obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := c.os_q837l
        exact ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, by simp only [mpOs]; rw [o11]⟩
      osf := fun b => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ph := fun b => by
        have := (c.short_q837l b hms).1; unfold CpuState.physMemAvail at this
        show (s b).os.physMemAvail - 4096 + 4096 = _; omega
      brk := fun b => (hmb b).1.2.2.2.2.2.1
      gr := fun x hx => by
        rcases hx with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (np_inMetaArea_q837l.mpr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      new := fun b x hx => Or.inl (newOld x hx)
      mg := fun b => ⟨[], by simp, by simp, fun x hx => Or.inl (by
        by_cases h : InRange p.st.availMetaAreaBrk 4096 x
        · rw [pPerm b x h]; rfl
        · rwa [PMo b x h] at hx)⟩
      lz := fun b i hi => by
        have hi' : i < 4096 * (p.st.availMetaAreas - 1) := hi
        show (Mt b).isLazyFree (p.st.availMetaAreaBrk + 4096#64 + BitVec.ofNat 64 i) = false
        rw [lazy_congr (VM b _), add_ofNat_add_q837l]; exact c.anl b (4096 + i) (by omega)
      sep := ⟨fun x hx => hsep.1 x (newOld x hx), hsep.2.1, hsep.2.2.1, hsep.2.2.2.1,
        hsep.2.2.2.2.1,
        fun x hx => (np_inMetaArea_q837l.mp hx).elim (hsep.2.2.2.2.2.1 x) (fun h => Or.inl (pRes x h)),
        hsep.2.2.2.2.2.2.1, hsep.2.2.2.2.2.2.2⟩
      air := fun h => ⟨r, hrl, by
        show r.1.toNat + 4096 ≤ (p.st.availMetaAreaBrk + 4096#64).toNat ∧
          (p.st.availMetaAreaBrk + 4096#64).toNat + 4096 * (p.st.availMetaAreas - 1) ≤
            r.1.toNat + 4096 * r.2
        rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega⟩
      rmap := fun b x hx => by
        by_cases h : InRange p.st.availMetaAreaBrk 4096 x
        · rw [PMi b x h]; rfl
        · rw [PMo b x h]; exact (hmb b).2.2.2.2.2.2.2.2.1 x hx
      pnone := fun b i hi => by
        have hi' : i < 4096 * (p.st.availMetaAreas - 1) := hi
        show (Mt b).perm (p.st.availMetaAreaBrk + 4096#64 + BitVec.ofNat 64 i) = _
        rw [add_ofNat_add_q837l, PMo b _ (by
          unfold InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega)]
        exact (hmb b).1.2.2.2.2.1 (4096 + i) (by omega)
      si1 := fun h => by
        show (p.st.availMetaAreaBrk + 4096#64).toNat % 4096 = 0 ∧
          65536 ≤ (p.st.availMetaAreaBrk + 4096#64).toNat ∧
          (p.st.availMetaAreaBrk + 4096#64).toNat + 4096 * (p.st.availMetaAreas - 1) ≤ 2 ^ 48
        rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega
      si2 := i11
      si3 := by show p.st.brkCur.toNat ≤ _; omega
      si4 := fun h => by have := (i13 h).2.1; omega
      si5 := fun h => i14 ⟨fun h' => by have := (i13 h').2.1; omega, h⟩
      si6 := fun h => by
        have := i28.1 h
        show 2 ^ (p.st.metaAllocShift + 1) - 2 - 2 * p.st.metaAllocShift ≤
          (p.st.metaAreas.filter MetaAreaDesc.fromMmap).length + (if true = true then 1 else 0) +
            (p.st.availMetaAreas - 1)
        simp only [if_true]; omega }
    hT' (fun b => (h20 b).trans (by subst hVV; simp [upd, fR])) h21
    (fun b j h25 h29 h30 => (hhi b j h25 h30).trans (vv b j (by omega) h29 h30))

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZC
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch

`nimg_page`: a page-aligned unmapped range misses the image (every image page has a mapped byte).
`mz_*`: the memory of a `PROT_NONE` anonymous mapping over unmapped bytes. `wrap_eq`: the wrapped
`svc` memory when frozen cells are kept. `mpTail`: `0x100bdc8` (`cbnz w0`) through
`mprotect(P, 4096, PROT_READ|PROT_WRITE)` to `0x100bdcc`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The wrapped `svc` memory is the raw one when the raw call keeps every frozen cell. -/
theorem wrap_eq (u r : State) (h : ∀ a, (u.mem.perm a).frozen = true → r.mem.cells a = u.mem.cells a) :
    (wrapSvcState u r).mem = r.mem := by
  show Mem.mk (fun a => if (u.mem.perm a).frozen then u.mem.cells a else r.mem.cells a) = _
  cases hm : r.mem with
  | mk f =>
    congr 1; funext a
    by_cases hf : (u.mem.perm a).frozen = true
    · rw [if_pos hf, ← h a hf, hm]
    · rw [if_neg hf]

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZD
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's `mmap` branch, `0x100bc70` to `0x100bdcc`

`mRun`: `mmap(0, 4096 << (shift + 1), PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)` through the
wrapper (`mmapRunI`), the failure check (not taken), `ctx.avail_meta_area_count = (2 << shift) - 1`,
`ctx.meta_alloc_shift = shift + 1`, `ctx.avail_meta_areas = x + 4096`, then `mpTail` (the
`mprotect` of the page `x + 4096`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem c_eq_cmn1' (x : BitVec 64) (h : x ≠ 0xffffffffffffffff#64) :
    ConditionHolds .EQ (AddWithCarry64 x 1#64 false).2 = false := by
  have e : (AddWithCarry64 x 1#64 false).2.z = ((AddWithCarry64 x 1#64 false).1 == 0#64) := rfl
  simp only [ConditionHolds, e, Q812W2.addWC_add]
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h'; apply h; bv_omega

theorem x_bcEqN (u : State) (off : BitVec 64) (h : u.pstate.z = false) :
    execInstPure (.bCond .EQ off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, h, CpuState.advancePC]

/-! ## Memory of the mapping -/

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZE
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's prefix with `avail_meta_areas = 0`

`rM1_u64`: the pair stores keep the image words. `pRun`: `0x100bc10` to `0x100bc34` when
`ctx.avail_meta_area_count = 0` (`cbnz x2` not taken). `mDirect`: `0x100bc34` with
`ctx.brk = -1` (`ldr x21`, `cmn x21, #1`, `b.eq`) to `0x100bc70`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_cmn21 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 21#5) 1#12 false) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 21#5) 1#64 false).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]

theorem x_bcEqT (u : State) (off : BitVec 64) (h : u.pstate.z = true) :
    execInstPure (.bCond .EQ off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, h, CpuState.setPC]

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZF
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch's `TailH`

`bytes_tr'` (bytes kept with permissions and metadata kept on the read-write bytes),
`u64_same`, `ctxW_cases`, `inR_sub` / `sub_inR` (ranges against `(a - x).toNat`), `getElem_snoc`,
`mArgs` (the new page and reservation of the branch).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem bytes_tr' {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (hP : ∀ x, IsRw m x → m'.perm x = m.perm x) (hV : ∀ x, IsRw m x → m'.vmMeta x = m.vmMeta x)
    (hR : ∀ i, i < bs.length → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i))
    (h : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨Q772.isRw_congr_q837l ⟨hP _ (h i hi).1, hV _ (h i hi).1⟩ (h i hi).1, (hR i hi).trans (h i hi).2⟩

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZI
/-!
# q812 `__malloc_alloc_meta` (Brief R): `brk` by one page from an aligned break

`brk_ok` / `brk_fail`: `execBrk` with `x0 = C + 4096`, `brk = C` page-aligned (grow by one page):
success maps `[C, C + 4096)` zero-filled read-write, charges a page and returns `C + 4096`; failure
returns `C` and changes nothing else. `mapZero_frozen`, `svKB` (the `svc` step for `brk`, whose
recorded arguments are `x0` and the result).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem brk_pre (u : State) {C : BitVec 64} (h0 : u.regs.read 0#5 = C + 4096#64)
    (hbs : u.brkStart.toNat ≤ C.toNat) (hal : C.toNat % 4096 = 0) (hC : C.toNat + 4096 < 2 ^ 64) :
    u.readReg64 Reg.x0 = C + 4096#64 ∧ ((C + 4096#64 == 0#64) || (C + 4096#64).ult u.brkStart) = false ∧
      pageAlignUp (C + 4096#64).toNat = C.toNat + 4096 ∧ pageAlignUp C.toNat = C.toNat := by
  have eA : (C + 4096#64).toNat = C.toNat + 4096 := toNat_add_ofNat_q837l C 4096 (by omega)
  refine ⟨(Q812Sv.readReg64_gpr _ _ (by decide)).trans h0, ?_, ?_, ?_⟩
  · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, BitVec.ult, decide_eq_false_iff_not]
    refine ⟨fun h => ?_, ?_⟩
    · have := congrArg BitVec.toNat h; rw [eA] at this; simp at this
    · rw [eA]; omega
  · rw [eA]; unfold pageAlignUp PAGE_SIZE; omega
  · unfold pageAlignUp PAGE_SIZE; omega

theorem brk_fail (u : State) {C : BitVec 64} (h0 : u.regs.read 0#5 = C + 4096#64)
    (hb : u.brk = C) (hbs : u.brkStart.toNat ≤ C.toNat) (hal : C.toNat % 4096 = 0)
    (hC : C.toNat + 4096 < 2 ^ 64)
    (hF : C.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT →
      u.mem.canMap C (4096 + BRK_GUARD_GAP) = false) :
    execBrk u = (u.writeReg64 Reg.x0 C).advancePC := by
  obtain ⟨r0, hz, p1, p2⟩ := brk_pre u h0 hbs hal hC
  have eC : BitVec.ofNat 64 C.toNat = C := by simp
  have n1 : (C.toNat + 4096 == C.toNat) = false := by simp
  have n2 : ¬ C.toNat + 4096 < C.toNat := by omega
  have n3 : C.toNat + 4096 - C.toNat = 4096 := by omega
  unfold execBrk
  simp only [r0, hz, hb, p1, p2, eC, n1, n2, n3, if_false, Bool.false_eq_true]
  by_cases hG : C.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT
  · rw [hF hG]; simp
  · simp [hG]

theorem brk_ok (u : State) {C : BitVec 64} (h0 : u.regs.read 0#5 = C + 4096#64)
    (hb : u.brk = C) (hbs : u.brkStart.toNat ≤ C.toNat) (hal : C.toNat % 4096 = 0)
    (hC : C.toNat + 4096 < 2 ^ 64)
    (hG : C.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT)
    (hcm : u.mem.canMap C (4096 + BRK_GUARD_GAP) = true) (hph : 4096 ≤ u.physMemAvail) :
    execBrk u = ((((u.setBrk (C + 4096#64)).setMem (u.mem.mapZero C 4096)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 (C + 4096#64)).advancePC := by
  obtain ⟨r0, hz, p1, p2⟩ := brk_pre u h0 hbs hal hC
  have eC : BitVec.ofNat 64 C.toNat = C := by simp
  have n1 : (C.toNat + 4096 == C.toNat) = false := by simp
  have n2 : ¬ C.toNat + 4096 < C.toNat := by omega
  have n3 : C.toNat + 4096 - C.toNat = 4096 := by omega
  unfold execBrk
  simp only [r0, hz, hb, p1, p2, eC, n1, n2, n3, if_false, Bool.false_eq_true]
  simp [hG, hcm, hph]

theorem mapZero_frozen {m : Memory} {x a : BitVec 64} {n : Nat} (h : (m.perm a).frozen = true) :
    (m.mapZero x n).cells a = m.cells a := by
  unfold Mem.mapZero; dsimp only
  rw [if_neg]
  intro hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  cases hp : m.perm a with
  | none => rw [hp] at h; cases h
  | some q => rw [hp] at hc; simp at hc

theorem svcArgs214 (u u' : State) :
    Q812Sv.svcArgs u u' 214#64 = [u.regs.read 0, u'.regs.read 0] := by
  unfold Q812Sv.svcArgs; simp

theorem svKB {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hsp : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (x : BitVec 64)
    (hdec : decode (Q772.word o) = some (.system false 0#16))
    (hnr : ∀ b, v b 8 = 214#64)
    (harg : v false 0 = v true 0)
    (hkr : ∀ b, KRet (S b) (k (S b))) (hx : ∀ b, (k (S b)).regs.read 0 = x)
    (hrun : ∀ b, (k (S b)).status = .Running)
    (h : ∀ T : Bool → State, (∀ b, T b = wrapSvcState (S b) (k (S b))) →
      (∀ b, SV (E b) (T b) (X + 4#64) SP (wrapSvcState (S b) (k (S b))).mem (upd (v b) 0 x) (ps b)
        (k (S b)).os) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) =
      [.svcObs 214#64 (Q812Sv.svcArgs (S false) (wrapSvcState (S false) (k (S false))) 214#64)] := by
    intro b
    rw [eff_regOnly' _ _ 214#64 (by rw [(hS b).regs]; exact hnr b)
      (Or.inl rfl) (by rw [Q812Sv.wrap_status]; exact hrun b)]
    cases b
    · rfl
    · have e : ∀ b, (wrapSvcState (S b) (k (S b))).regs.read 0 = x := fun b => hx b
      rw [svcArgs214, svcArgs214, e, e]
      simp only [(hS false).regs, (hS true).regs, harg]
  refine Q812CI.stSvcI X o _ hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hsp b) he (Q812Sv.clean_svcObs _ _)
    (h _ (fun _ => rfl) (fun b => ?_)) ha ho h4 hpv
  have H := hS b
  have R := kret_svcRet (hkr b)
  exact ⟨by rw [R.pc, H.pc], by rw [R.sp, H.sp], rfl, fun j => by
      by_cases hj : j = 0#5
      · subst hj; show (k (S b)).regs.read 0 = _; rw [hx b]; rfl
      · rw [R.regs j hj, H.regs j]; unfold upd; exact (if_neg hj).symm,
    fun p hp => by rw [R.pstate]; exact H.fl p hp, by rw [R.vregs]; exact H.vregs,
    by rw [R.status]; exact H.status, by rw [R.dit]; exact H.dit, by rw [R.tp]; exact H.tp,
    by rw [R.fpsr]; exact H.fpsr, by rw [R.excl]; exact H.excl, rfl,
    Q812R3S.code_wrap (by rw [H.mem]; exact H.code)⟩


end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZJ
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `brk` branch with `ctx.brk = C ∉ {0, -1}`

`b2Run`: from `0x100bc34` (`ldr x21, [x1, #0x398]` = `C`, `cmn`/`b.eq` and `cbz` not taken,
`x22 = C + 4096`, `brk(x22)`, `cmp x22, x0`, `b.eq`):
* success (`HS`): at `0x100bd28` with `[C, C + 4096)` mapped zero-filled read-write (`mapZero`), the
  break `C + 4096` and a page charged (`brkOs`);
* failure (`HF`): `x0 = ctx`, `x2 = -1`, `ldr x1, [x0, #0x28]` (= 0), `str x2, [x0, #0x398]`,
  `cbnz x1` not taken, at `0x100bc70` with `ctx.brk = -1`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem bo_parts (u : State) (C : BitVec 64) :
    let r := ((((u.setBrk (C + 4096#64)).setMem (u.mem.mapZero C 4096)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 (C + 4096#64)).advancePC
    r.os = brkOs u.os C ∧ r.mem = u.mem.mapZero C 4096 ∧ r.regs.read 0 = C + 4096#64 ∧
      r.status = u.status := by
  simp [CpuState.setMem, CpuState.setPhysMemAvail, CpuState.setBrk, brkOs, CpuState.physMemAvail, rd_wr]

theorem bf_parts (u : State) (C : BitVec 64) :
    let r := (u.writeReg64 Reg.x0 C).advancePC
    r.os = u.os ∧ r.mem = u.mem ∧ r.regs.read 0 = C ∧ r.status = u.status := by
  simp [rd_wr]

theorem brk_zero (u : State) (h0 : u.regs.read 0#5 = 0#64) :
    execBrk u = (u.writeReg64 Reg.x0 u.brk).advancePC := by
  have r0 : u.readReg64 Reg.x0 = 0#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h0
  unfold execBrk; simp [r0, h0]

theorem x_movnX2 (u : State) :
    execInstPure (.moveWide .W64 .MOVN (.gpr 2#5) 0x0000#16 0) u
      = { u with regs := u.regs.write 2#5 0xffffffffffffffff#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

section
variable {s : Bool → State}

theorem b2Run {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    {O : Bool → LinuxOsState} {C : BitVec 64} (hk : KernelOk k)
    (hS : ∀ b, SV (s b) (S b) 0x100bc34#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (h1 : ∀ b, v b 1#5 = 0x1011218#64)
    (h20 : ∀ b, v b 20#5 = 0x1011000#64) (h24 : ∀ b, v b 24#5 = 4096#64)
    (u398 : ∀ b, U64At (m b) (mallocCtxAddr + 0x398#64) C)
    (u28 : ∀ b, U64At (m b) (mallocCtxAddr + 0x28#64) 0#64)
    (hC0 : C ≠ 0#64) (hCm : C ≠ 0xffffffffffffffff#64)
    (hb : ∀ b, (O b).brk = C) (hbs : ∀ b, (O b).brkStart.toNat ≤ C.toNat)
    (hal : C.toNat % 4096 = 0)
    (hph : ∀ b, 4096 ≤ (O b).physMemAvail)
    (hpe : ∀ a, (m false).perm a = (m true).perm a)
    (HF : ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100bc70#64 B
        ((m b).write64 (mallocCtxAddr + 0x398#64) 0xffffffffffffffff#64)
        (upd (upd (upd (upd (b2V (v b) C) 0#5 C) 0#5 0x1011218#64) 2#5 0xffffffffffffffff#64) 1#5 0#64)
        (some (fsub64 (C + 4096#64) C)) (O b)) → TR k s T Q)
    (HS : C.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT →
      (m false).canMap C (4096 + BRK_GUARD_GAP) = true →
      ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100bd28#64 B ((m b).mapZero C 4096)
        (b2V (v b) C) (some (fsub64 (C + 4096#64) (C + 4096#64))) (brkOs (O b) C)) → TR k s T Q) :
    TR k s S Q := by
  -- ldr x21, [x1, #0x398]
  refine sLd hS hlt 0xac34 .W64 .X64 21 (.Offset (.gpr 1#5) 0x398#64) (mallocCtxAddr + 0x398#64)
    (fun _ => C) rfl (fun b => by simp [(hS b).regs, h1 b, mallocCtxAddr])
    (fun b => (Q812C.u64_read (u398 b)).2) (fun b => by simp [(Q812C.u64_read (u398 b)).1])
    (fun T hT => ?_)
  -- cmn x21, #1
  refine stF hT hlt 0xac38 (.addSubImm .W64 .ADDS .xzr (.gpr 21#5) 0x001#12 false) 0x100bc3c#64
    (fun _ => (AddWithCarry64 C 1#64 false).2) rfl
    (fun b => by rw [x_cmn21, (hT b).regs, (hT b).pc]; simp)
    (fun T hT' => ?_) (hi := fun e => by cases e)
  clear hT
  -- b.eq (not taken)
  refine stJ_q837l hT' hlt 0xac3c (.bCond .EQ 0x34#64) 0x100bc40#64 rfl
    (fun b => by
      rw [x_bcEqN _ _ (by
        rw [(hT' b).fl _ rfl]; have := c_eq_cmn1' C hCm; simpa [ConditionHolds] using this),
        (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  -- cbz x21 (not taken)
  refine stJ_q837l hT hlt 0xac40 (.cbz .W64 false (.gpr 21#5) 0x94#64) 0x100bc44#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, hC0]) (fun T hT' => ?_)
  clear hT
  -- add x22, x21, x24
  refine stR_q837l hT' hlt 0xac44 (.addSubShift .W64 .ADD (.gpr 22#5) (.gpr 21#5) (.gpr 24#5) .LSL 0)
    0x100bc48#64 22 (fun _ => C + 4096#64) rfl
    (fun b => by rw [x_addr _ _ _ _ rfl rfl rfl, (hT' b).pc]; simp [(hT' b).regs, h24 b])
    (fun T hT => ?_)
  clear hT'
  -- mov x8, #0xd6
  refine stR_q837l hT hlt 0xac48 (.moveWide .W64 .MOVZ (.gpr 8#5) 0xd6#16 0) 0x100bc4c#64 8
    (fun _ => 214#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- mov x0, x22
  refine stR_q837l hT' hlt 0xac4c (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 22#5) .LSL 0) 0x100bc50#64 0
    (fun _ => C + 4096#64) rfl
    (fun b => by simp [execLogicalShift, (hT' b).regs, (hT' b).pc]) (fun T hT => ?_)
  clear hT'
  have hT2 := fun b => (hT b).cast_q837l (v' := b2V (v b) C) rfl rfl rfl (fun _ => rfl)
  clear hT
  have r0 : ∀ b, (T b).regs.read 0#5 = C + 4096#64 := fun b => by rw [(hT2 b).regs]; simp [b2V]
  have r8 : ∀ b, (T b).regs.read 8#5 = 214#64 := fun b => by rw [(hT2 b).regs]; simp [b2V]
  have hkb : ∀ b, k (T b) = execBrk (T b) := fun b => k_brk hk _ (r8 b)
  have hbT : ∀ b, (T b).brk = C := fun b => by
    show (T b).os.brk = C; rw [(hT2 b).os]; exact hb b
  have hbsT : ∀ b, (T b).brkStart.toNat ≤ C.toNat := fun b => by
    show (T b).os.brkStart.toNat ≤ C.toNat; rw [(hT2 b).os]; exact hbs b
  have hphT : ∀ b, 4096 ≤ (T b).physMemAvail := fun b => by
    show 4096 ≤ (T b).os.physMemAvail; rw [(hT2 b).os]; exact hph b
  by_cases hG : C.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT ∧
      (m false).canMap C (4096 + BRK_GUARD_GAP) = true
  · have hC : C.toNat + 4096 < 2 ^ 64 := by
      have := hG.1
      have e1 : BRK_GUARD_GAP = 1048576 := rfl
      have e2 : USER_VA_LIMIT = 2 ^ 48 := rfl
      omega
    have hcm : ∀ b, (T b).mem.canMap C (4096 + BRK_GUARD_GAP) = true := fun b => by
      rw [(hT2 b).mem]
      cases b
      · exact hG.2
      · show (m true).allPerm _ C _ = true
        rw [← allPerm_congr_q837l (fun a => hpe a)]; exact hG.2
    have hkS : ∀ b, k (T b) = (((((T b).setBrk (C + 4096#64)).setMem ((T b).mem.mapZero C 4096)).setPhysMemAvail
        ((T b).physMemAvail - 4096)).writeReg64 Reg.x0 (C + 4096#64)).advancePC := fun b => by
      rw [hkb b]; exact brk_ok _ (r0 b) (hbT b) (hbsT b) hal hC hG.1 (hcm b) (hphT b)
    refine svKB hT2 hlt 0xac50 (C + 4096#64) rfl (fun b => by simp [b2V]) (by simp [b2V])
      (fun b => by
        rw [hkb b]; exact brk_ret _ (by rw [← hkb b, hkS b, (bo_parts _ _).2.2.2]; exact (hT2 b).status))
      (fun b => by rw [hkS b]; exact (bo_parts _ _).2.2.1)
      (fun b => by rw [hkS b, (bo_parts _ _).2.2.2]; exact (hT2 b).status) (fun T' _ hT' => ?_)
    have Mm : ∀ b, (wrapSvcState (T b) (k (T b))).mem = (m b).mapZero C 4096 := fun b => by
      rw [wrap_eq _ _ (fun a ha => by rw [hkS b, (bo_parts _ _).2.1]; exact mapZero_frozen ha),
        hkS b, (bo_parts _ _).2.1, (hT2 b).mem]
    have Os : ∀ b, (k (T b)).os = brkOs (O b) C := fun b => by
      rw [hkS b, (bo_parts _ _).1, (hT2 b).os]
    have hT3 : ∀ b, SV (s b) (T' b) 0x100bc54#64 B ((m b).mapZero C 4096) (upd (b2V (v b) C) 0 (C + 4096#64))
        (some (AddWithCarry64 C 1#64 false).2) (brkOs (O b) C) := fun b => by
      have := hT' b; rw [Mm b, Os b] at this; exact this
    clear hT'
    -- cmp x22, x0
    refine stF hT3 hlt 0xac54 (.addSubShift .W64 .SUBS .xzr (.gpr 22#5) (.gpr 0#5) .LSL 0)
      0x100bc58#64 (fun _ => fsub64 (C + 4096#64) (C + 4096#64)) rfl
      (fun b => by simp [(hT3 b).regs, (hT3 b).pc, fsub64, b2V]) (fun T hT => ?_)
    clear hT3
    -- b.eq 0x100bd28 (taken)
    refine stJ_q837l hT hlt 0xac58 (.bCond .EQ 0xd0#64) 0x100bd28#64 rfl
      (fun b => by
        rw [x_bcEqT _ _ (by rw [(hT b).fl _ rfl, Q812C.fsub64_z]; simp), (hT b).pc]; rfl)
      (fun T' hT' => ?_)
    refine HS hG.1 hG.2 T' (fun b => (hT' b).cast_q837l rfl rfl rfl (fun j => ?_))
    unfold b2V upd
    by_cases hj : j = 0#5 <;> simp [hj]
  · have hF : ∀ b, C.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT →
        (T b).mem.canMap C (4096 + BRK_GUARD_GAP) = false := fun b hg => by
      rw [(hT2 b).mem]
      have h' : (m false).canMap C (4096 + BRK_GUARD_GAP) = false := by
        cases h'' : (m false).canMap C (4096 + BRK_GUARD_GAP)
        · rfl
        · exact absurd ⟨hg, h''⟩ hG
      cases b
      · exact h'
      · show (m true).allPerm _ C _ = false
        rw [← allPerm_congr_q837l (fun a => hpe a)]; exact h'
    have hkF : ∀ b, k (T b) = ((T b).writeReg64 Reg.x0 C).advancePC := fun b => by
      rw [hkb b]
      by_cases hC : C.toNat + 4096 < 2 ^ 64
      · exact brk_fail _ (r0 b) (hbT b) (hbsT b) hal hC (hF b)
      · have e0 : C + 4096#64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; have := C.isLt; simp; omega
        rw [← hbT b]
        exact brk_zero _ ((r0 b).trans e0)
    refine svKB hT2 hlt 0xac50 C rfl (fun b => by simp [b2V]) (by simp [b2V])
      (fun b => by
        rw [hkb b]; exact brk_ret _ (by rw [← hkb b, hkF b, (bf_parts _ _).2.2.2]; exact (hT2 b).status))
      (fun b => by rw [hkF b]; exact (bf_parts _ _).2.2.1)
      (fun b => by rw [hkF b, (bf_parts _ _).2.2.2]; exact (hT2 b).status) (fun T' _ hT' => ?_)
    have Mm : ∀ b, (wrapSvcState (T b) (k (T b))).mem = m b := fun b => by
      rw [wrap_eq _ _ (fun a ha => by rw [hkF b, (bf_parts _ _).2.1]), hkF b, (bf_parts _ _).2.1,
        (hT2 b).mem]
    have Os : ∀ b, (k (T b)).os = O b := fun b => by
      rw [hkF b, (bf_parts _ _).1, (hT2 b).os]
    have hT3 : ∀ b, SV (s b) (T' b) 0x100bc54#64 B (m b) (upd (b2V (v b) C) 0 C)
        (some (AddWithCarry64 C 1#64 false).2) (O b) := fun b => by
      have := hT' b; rw [Mm b, Os b] at this; exact this
    clear hT'
    -- cmp x22, x0
    refine stF hT3 hlt 0xac54 (.addSubShift .W64 .SUBS .xzr (.gpr 22#5) (.gpr 0#5) .LSL 0)
      0x100bc58#64 (fun _ => fsub64 (C + 4096#64) C) rfl
      (fun b => by simp [(hT3 b).regs, (hT3 b).pc, fsub64, b2V]) (fun T hT => ?_)
    clear hT3
    have hne : ¬ (C + 4096#64 = C) := by
      intro h; have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_add] at h1; have h2 := C.isLt; simp at h1; omega
    -- b.eq (not taken)
    refine stJ_q837l hT hlt 0xac58 (.bCond .EQ 0xd0#64) 0x100bc5c#64 rfl
      (fun b => by
        rw [x_bcEqN _ _ (by rw [(hT b).fl _ rfl, Q812C.fsub64_z]; exact decide_eq_false hne), (hT b).pc]; rfl)
      (fun T hT' => ?_)
    clear hT
    -- add x0, x20, #0x218
    refine stR_q837l hT' hlt 0xac5c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 0x218#12 false) 0x100bc60#64
      0 (fun _ => 0x1011218#64) rfl
      (fun b => by
        rw [x_addi_q837l _ _ _ _ rfl rfl, (hT' b).pc]; simp [(hT' b).regs, b2V, h20 b])
      (fun T hT => ?_)
    clear hT'
    -- mov x2, #-1
    refine stR_q837l hT hlt 0xac60 (.moveWide .W64 .MOVN (.gpr 2#5) 0x0000#16 0) 0x100bc64#64 2
      (fun _ => 0xffffffffffffffff#64) rfl (fun b => by rw [x_movnX2, (hT b).pc]; rfl) (fun T hT' => ?_)
    clear hT
    -- ldr x1, [x0, #0x28]
    refine sLd hT' hlt 0xac64 .W64 .X64 1 (.Offset (.gpr 0#5) 0x28#64) (mallocCtxAddr + 0x28#64)
      (fun _ => 0#64) rfl (fun b => by simp [(hT' b).regs, mallocCtxAddr])
      (fun b => (Q812C.u64_read (u28 b)).2) (fun b => by simp [(Q812C.u64_read (u28 b)).1])
      (fun T hT => ?_)
    clear hT'
    -- str x2, [x0, #0x398]
    have q398 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x398#64) 8 := fun b => u64_rwN_q837l (u398 b)
    refine sSt_q837l hT hlt 0xac68 .X64 (.gpr 2#5) (.Offset (.gpr 0#5) 0x398#64) (mallocCtxAddr + 0x398#64)
      (fun _ => 0xffffffffffffffff#64) rfl (fun b => by simp [(hT b).regs, mallocCtxAddr]) q398
      (fun b => by simp [(hT b).regs])
      (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT b).code (q398 b))
      (fun T hT' => ?_)
    clear hT
    -- cbnz x1 (not taken)
    refine stJ_q837l hT' hlt 0xac6c (.cbz .W64 true (.gpr 1#5) 0xd0#64) 0x100bc70#64 rfl
      (fun b => by simp [(hT' b).regs, (hT' b).pc]) (fun T hT => ?_)
    exact HF T (fun b => (hT b).cast_q837l rfl rfl (by simp only [Mem.writeSized]) (fun _ => rfl))

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZK
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path with `ctx.brk = C ∉ {0, -1}`

`slowB2`: from `0x100bc10` with `avail_meta_areas = 0` and `ctx.brk = C ∉ {0, -1}`: `pRun`, then
`b2Run`; a failed `brk` goes on through `mTail` (the `mmap` branch); a successful `brk` is handed to
`HOK` (the tail from `0x100bd28`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem slowB2 {k : State → State} (hk : KernelOk k) (c : AC env p s) (hinit : p.st.initDone = 1)
    (hring : p.st.freeMetaRing = []) (hc0 : p.st.availMetaCount = 0)
    (hav : p.st.availMetaAreas = 0) (hcb0 : p.st.ctxBrk ≠ 0#64) (hcbm : p.st.ctxBrk ≠ -1#64)
    {T : Bool → State}
    (hT : ∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os)
    (HOK : p.st.ctxBrk.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT →
      (rM1 (fM (s false) (fB (s false).sp)) (VV0 s p.st.availMetaCount false) (fB (s false).sp)).canMap
        p.st.ctxBrk (4096 + BRK_GUARD_GAP) = true →
      ∀ (v1 : Bool → BitVec 5 → BitVec 64) (T : Bool → State),
      (∀ b, v1 b 1#5 = 0x1011218#64) → (∀ b, v1 b 24#5 = 4096#64) →
      (∀ b (j : BitVec 5), 19 ≤ j.toNat → j ≠ 24#5 → v1 b j = VV0 s p.st.availMetaCount b j) →
      (∀ b, SV (s b) (T b) 0x100bd28#64 (fB (s false).sp)
        ((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).mapZero
          p.st.ctxBrk 4096)
        (b2V (v1 b) p.st.ctxBrk) (some (fsub64 (p.st.ctxBrk + 4096#64) (p.st.ctxBrk + 4096#64)))
        (brkOs (s b).os p.st.ctxBrk)) →
      TR k s T (QA env p s)) :
    TR k s T (QA env p s) := by
  have hsi := c.si_q837l
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  have h80 := c.sp80_q837l
  have hstk := (c.stk_q837l false).1
  have hsp48 := (c.stk_q837l false).2.1
  unfold allocMetaStack at hstk
  have hBn : (fB (s false).sp).toNat = (s false).sp.toNat - 0x50 := fB_nat_q837l h80
  have hmb := c.mb_q837l
  have w50 : ∀ a, InRange (fB (s false).sp) 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold InRange at h; unfold Win; rw [hBn] at h; omega
  have w50' : ∀ a, Win (s false).sp 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; omega
  have winNI : ∀ a, Win (s false).sp 336 a → ¬ InImage a := fun a h => (c.w336Rw_q837l false h).2
  have hms : metaShort p.st 1 = true := by simp [metaShort, hring, hc0]
  have hctx := fun b => (hmb b).1.1
  have hVV : VV0 s p.st.availMetaCount = fun b =>
      upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount) := rfl
  have hBo : (fB (s false).sp).toNat + 0x50 < 2 ^ 64 := by rw [hBn]; omega
  have hfi : ∀ y, InRange (fB (s false).sp) 0x50 y → ¬ InImage y := fun y hy => winNI y (w50 y hy)
  have pgI : ∀ i, i < 8 → InImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have pgW : ∀ i, i < 8 → InWritableImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InWritableImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; right; simp; omega
  have ctxI : ∀ c0, c0 + 8 ≤ 0x3a0 → ∀ i, i < 8 →
      InImage (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := fun c0 hc i hi =>
    ctx_image_q837l (ctx_word_q837l c0 i (by omega))
  have hpgF : ∀ b, U64At (fM (s b) (fB (s false).sp)) 0x1010fa8#64 4096#64 := fun b =>
    keepF64i_q837l c b pgI (pg_bytes_q837l ((hmb b).2.2.2.2.2.2.2.2.2.2.2.2)
      (fun i hi => (c.eok b).2.1 _ (pgW i hi)))
  have u28F : ∀ b, U64At (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x28#64) 0#64 := fun b => by
    have := ctxF_q837l c b (c0 := 0x28) (by omega) (hctx b).2.2.2.2.2.2.1
    rwa [hav] at this
  have rM : ∀ b (x y : BitVec 64), (∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) →
      U64At (fM (s b) (fB (s false).sp)) x y →
      U64At (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)) x y :=
    fun b x y hx h => rM1_u64_q837l (by omega) (fun o ho => fM_rwN_q837l c b o ho) hfi hx h
  have W0 : ∀ b, Q772.Wrote (Win (s false).sp 336) (s b).mem
      (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)) := fun b =>
    ((fM_wrote_q837l c b).mono_q837l w50').trans_q837l ((rM1_wrote_q837l hBo (fun o ho => fM_rwN_q837l c b o ho)).mono_q837l w50)
  -- the break
  have hC := i14 ⟨hcb0, hcbm⟩
  have hbrk := fun b => (hmb b).1.2.2.2.2.2
  have hph : ∀ b, 4096 ≤ (s b).os.physMemAvail := fun b => by
    have := (c.short_q837l b hms).1; unfold CpuState.physMemAvail at this; omega
  -- `0x100bc10` to `0x100bc34`
  refine pRun_q837l (B := fB (s false).sp) hT (fun b => c.hlt_q837l b) c.hal_q837l (by omega)
    (fun b o ho => fM_rwN_q837l c b o ho) hfi (fun b => by simp [upd]) hpgF u28F
    (fun T1 v1 h1' h24' hhi1 hT1 => ?_)
  have h20 : ∀ b, v1 b 20#5 = 0x1011000#64 := fun b => by
    rw [hhi1 b 20#5 (by decide) (by decide)]; simp [upd, fR]
  refine b2Run (C := p.st.ctxBrk) hk hT1 (fun b => c.hlt_q837l b) h1' h20 h24'
    (fun b => rM b _ _ (ctxI 0x398 (by omega))
      (ctxF_q837l c b (c0 := 0x398) (by omega) (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
    (fun b => rM b _ _ (ctxI 0x28 (by omega)) (u28F b)) hcb0
    (by rw [show (0xffffffffffffffff#64 : BitVec 64) = -1#64 by decide]; exact hcbm)
    (fun b => (hbrk b).1.trans hC.1.symm)
    (fun b => by rw [(hbrk b).2, hC.1]; exact i11) hC.2 hph
    (fun a => ((W0 false).perm a).trans ((c.low.2.2.2.2.1 a).trans ((W0 true).perm a).symm))
    (fun T2 hT2 => ?_) (fun hG1 hG2 T2 hT2 => HOK hG1 hG2 v1 T2 h1' h24' hhi1 hT2)
  -- a failed `brk`: on through the `mmap` branch
  have q398 : ∀ b, Q772.RwN (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
      (fB (s false).sp)) (mallocCtxAddr + 0x398#64) 8 := fun b =>
    u64_rwN_q837l (rM b _ _ (ctxI 0x398 (by omega))
      (ctxF_q837l c b (c0 := 0x398) (by omega) (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
  have hne : ∀ (j : BitVec 5), 25 ≤ j.toNat → ∀ d : BitVec 5, d.toNat < 25 → j ≠ d :=
    fun j hj d hd e => by subst e; omega
  refine mTail_q837l hk c hinit hring hc0 hav hVV hT2
    (fun b => ((W0 b).mono_q837l (fun a h => Or.inl h)).trans_q837l
      ((Q772.Wrote.w64_q837l _ r398_set_q837l (q398 b)).mono_q837l (fun a h => Or.inr h)))
    (fun b y hy => (Q772.Wrote.w64_q837l _ r398_set_q837l (q398 b)).rd y
      (fun h => hfi y hy (r398_img_q837l h)))
    (fun b => u64_w64_q837l (q398 b))
    (fun b => by simp [b2V, upd]; exact h20 b)
    (fun b => by simp [b2V, upd]; exact h24' b)
    (fun b j h25 h29 h30 => ?_)
  have e1 : upd (upd (upd (upd (b2V (v1 b) p.st.ctxBrk) 0#5 p.st.ctxBrk) 0#5 0x1011218#64) 2#5
      0xffffffffffffffff#64) 1#5 0#64 j = v1 b j := by
    simp [b2V, upd, hne j h25 0#5 (by decide), hne j h25 1#5 (by decide), hne j h25 2#5 (by decide),
      hne j h25 8#5 (by decide), hne j h25 21#5 (by decide), hne j h25 22#5 (by decide)]
  rw [e1, hhi1 b j (by omega) (hne j h25 24#5 (by decide))]
  show upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5 _ j = _
  rw [uhi_q837l _ _ _ _ (by decide) (by omega), uhi_q837l _ _ _ _ (by decide) (by omega),
    uhi_q837l _ _ _ _ (by decide) (by omega)]
  exact fR_hi_q837l _ _ _ j (by omega) h29 h30

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZL
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `brk` success tail

`b2Ok`: at `0x100bd28` after a successful `brk(C + 4096)` (`C = ctx.brk = brkCur`): `x1 = ctx`,
`x0 = 4096 >> 12 = 1`, `ctx.avail_meta_area_count := 1`, `ctx.brk := C + 4096`, `b 0x100bdcc`,
then `slowTail` with the new page `C` (`bArgs`), the reservations unchanged and `NR = [C, C + 4096)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem mapZ_out {m : Memory} {x a : BitVec 64} {n : Nat} (h : ¬ (a - x).toNat < n) :
    (m.mapZero x n).perm a = m.perm a ∧ (m.mapZero x n).vmMeta a = m.vmMeta a ∧
      (m.mapZero x n).read8 a = m.read8 a := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Mem.perm; rw [mz_cells_out_q837l h]
  · unfold Mem.vmMeta; rw [mz_cells_out_q837l h]
  · unfold Mem.read8; rw [mz_cells_out_q837l h]

theorem mapZ_in {m : Memory} {x a : BitVec 64} {n : Nat} (hu : m.perm a = none)
    (h : (a - x).toNat < n) :
    (m.mapZero x n).perm a = some Perm.rw ∧ (m.mapZero x n).vmMeta a = some VmMeta.defaultMeta ∧
      (m.mapZero x n).read8 a = 0#8 ∧ (m.mapZero x n).isLazyFree a = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Mem.perm; rw [mz_cells_in_q837l hu h]
  · unfold Mem.vmMeta; rw [mz_cells_in_q837l hu h]
  · unfold Mem.read8; rw [mz_cells_in_q837l hu h]
  · unfold Mem.isLazyFree; rw [mz_cells_in_q837l hu h]; rfl

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

set_option maxHeartbeats 2000000 in
theorem b2Ok {k : State → State} (hk : KernelOk k) (c : AC env p s) (hinit : p.st.initDone = 1)
    (hring : p.st.freeMetaRing = []) (hc0 : p.st.availMetaCount = 0)
    (hav : p.st.availMetaAreas = 0) (hcb0 : p.st.ctxBrk ≠ 0#64) (hcbm : p.st.ctxBrk ≠ -1#64)
    (hG1 : p.st.ctxBrk.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT)
    (hG2 : (rM1 (fM (s false) (fB (s false).sp)) (VV0 s p.st.availMetaCount false) (fB (s false).sp)).canMap
        p.st.ctxBrk (4096 + BRK_GUARD_GAP) = true)
    (v1 : Bool → BitVec 5 → BitVec 64) (T : Bool → State)
    (h1 : ∀ b, v1 b 1#5 = 0x1011218#64) (h24 : ∀ b, v1 b 24#5 = 4096#64)
    (hhi1 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j ≠ 24#5 → v1 b j = VV0 s p.st.availMetaCount b j)
    (hT : ∀ b, SV (s b) (T b) 0x100bd28#64 (fB (s false).sp)
        ((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).mapZero
          p.st.ctxBrk 4096)
        (b2V (v1 b) p.st.ctxBrk) (some (fsub64 (p.st.ctxBrk + 4096#64) (p.st.ctxBrk + 4096#64)))
        (brkOs (s b).os p.st.ctxBrk)) :
    TR k s T (QA env p s) := by
  have hsi := c.si_q837l
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  have h80 := c.sp80_q837l
  have hstk := (c.stk_q837l false).1
  have hsp48 := (c.stk_q837l false).2.1
  unfold allocMetaStack at hstk
  have hBn : (fB (s false).sp).toNat = (s false).sp.toNat - 0x50 := fB_nat_q837l h80
  have hmb := c.mb_q837l
  have hsep := (hmb false).2.1
  have hlt := fun b => c.hlt_q837l b
  have w50 : ∀ a, InRange (fB (s false).sp) 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold InRange at h; unfold Win; rw [hBn] at h; omega
  have w50' : ∀ a, Win (s false).sp 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; omega
  have winRw : ∀ b a, Win (s false).sp 336 a → IsRw (s b).mem a := fun b a h => (c.w336Rw_q837l b h).1
  have winNI : ∀ a, Win (s false).sp 336 a → ¬ InImage a := fun a h => (c.w336Rw_q837l false h).2
  have hms : metaShort p.st 1 = true := by simp [metaShort, hring, hc0]
  obtain ⟨-, -, hnr, hva⟩ := c.short_q837l false hms
  have hctx := fun b => (hmb b).1.1
  have hBo : (fB (s false).sp).toNat + 0x50 < 2 ^ 64 := by rw [hBn]; omega
  have hfi : ∀ y, InRange (fB (s false).sp) 0x50 y → ¬ InImage y := fun y hy => winNI y (w50 y hy)
  have W0 : ∀ b, Q772.Wrote (Win (s false).sp 336) (s b).mem
      (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)) := fun b =>
    ((fM_wrote_q837l c b).mono_q837l w50').trans_q837l ((rM1_wrote_q837l hBo (fun o ho => fM_rwN_q837l c b o ho)).mono_q837l w50)
  have hC := i14 ⟨hcb0, hcbm⟩
  have hal := hC.2
  have e1 : BRK_GUARD_GAP = 1048576 := rfl
  have e2 : USER_VA_LIMIT = 2 ^ 48 := rfl
  have e3 : PURE_MMAP_MIN_ADDR = 65536 := rfl
  rw [e1, e2] at hG1; rw [e3] at i10
  have hCs : p.st.brkStart.toNat ≤ p.st.ctxBrk.toNat := by rw [hC.1]; exact i11
  have eC4 : (p.st.ctxBrk + 4096#64).toNat = p.st.ctxBrk.toNat + 4096 :=
    toNat_add_ofNat_q837l _ _ (by omega)
  have hph : ∀ b, 4096 ≤ (s b).os.physMemAvail := fun b => by
    have := (c.short_q837l b hms).1; unfold CpuState.physMemAvail at this; omega
  have hnB : 4096 ≤ p.B := by
    have h3 : 4096 * 2 ^ (p.st.metaAllocShift + 1) ≤ p.B := hnr
    have := Nat.one_le_two_pow (n := p.st.metaAllocShift + 1); omega
  -- the new page `[C, C + 4096)`
  have hcm : ∀ b, (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
      (fB (s false).sp)).canMap p.st.ctxBrk (4096 + BRK_GUARD_GAP) = true := fun b => by
    cases b
    · exact hG2
    · show Mem.allPerm _ _ p.st.ctxBrk _ = true
      rw [← allPerm_congr_q837l (fun a => ((W0 false).perm a).trans
        ((c.low.2.2.2.2.1 a).trans ((W0 true).perm a).symm))]
      exact hG2
  have subC : ∀ y, (y - p.st.ctxBrk).toNat < 4096 → InRange p.st.ctxBrk 4096 y := fun y h =>
    sub_inR_q837l (by omega) h
  have hpn0 : ∀ b y, InRange p.st.ctxBrk 4096 y →
      (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).perm y = none :=
    fun b y h => by
      obtain ⟨i, hi, e⟩ := inR_cases_q837l h (by omega)
      subst e; exact canMap_none_q837l (hcm b) (by rw [e1]; omega)
  have hv0 : ∀ b y, InRange p.st.ctxBrk 4096 y → (s b).mem.perm y = none := fun b y h => by
    rw [← (W0 b).perm]; exact hpn0 b y h
  have nrNI : ∀ y, InRange p.st.ctxBrk 4096 y → ¬ InImage y := fun y h =>
    nimg_page_q837l (c.ld false) (c.eok false) (fun a ha => hv0 false a ha) hal (by decide) h
  have rwNR : ∀ b y, IsRw (s b).mem y → ¬ InRange p.st.ctxBrk 4096 y := fun b y h hn => by
    have := h.1; rw [hv0 b y hn] at this; cases this
  have winNR : ∀ y, Win (s false).sp 336 y → ¬ InRange p.st.ctxBrk 4096 y := fun y h =>
    rwNR false y (winRw false y h)
  -- 0x100bd28: add x1, x20, #0x218
  have v20 : ∀ b, b2V (v1 b) p.st.ctxBrk 20#5 = 0x1011000#64 := fun b => by
    simp only [b2V, upd]; simp
    rw [hhi1 b 20#5 (by decide) (by decide)]; simp [VV0, upd, fR]
  refine stR_q837l hT hlt 0xad28 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false) 0x100bd2c#64
    1 (fun _ => 0x1011218#64) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT b).regs, v20 b, (hT b).pc]; rfl)
    (fun T1 hT1 => ?_)
  -- lsr x0, x24, #12
  refine stR_q837l hT1 hlt 0xad2c (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 24#5) 12 63) 0x100bd30#64
    0 (fun _ => 1#64) rfl
    (fun b => by
      rw [x_lsr12_0_q837l, (hT1 b).regs, (hT1 b).pc]
      simp only [upd, b2V]; simp [h24 b])
    (fun T2 hT2 => ?_)
  clear hT hT1
  -- the memories
  have PMz : ∀ b y, IsRw (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
      (fB (s false).sp)) y →
      ((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).mapZero
        p.st.ctxBrk 4096).perm y = (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
          (fB (s false).sp)).perm y ∧
      ((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).mapZero
        p.st.ctxBrk 4096).vmMeta y = (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
          (fB (s false).sp)).vmMeta y ∧
      ((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).mapZero
        p.st.ctxBrk 4096).read8 y = (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
          (fB (s false).sp)).read8 y := fun b y h => by
    refine mapZ_out (fun h' => ?_)
    have := h.1; rw [hpn0 b y (subC y h')] at this; cases this
  have mzT : ∀ b (x : BitVec 64) (bs : List (BitVec 8)),
      BytesAt (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)) x bs →
      BytesAt ((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
        (fB (s false).sp)).mapZero p.st.ctxBrk 4096) x bs := fun b x bs h =>
    bytes_tr' (fun y hy => (PMz b y hy).1) (fun y hy => (PMz b y hy).2.1)
      (fun i hi => (PMz b _ (h i hi).1).2.2) h
  have ctxI : ∀ c0, c0 + 8 ≤ 0x3a0 → ∀ i, i < 8 →
      InImage (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := fun c0 hc i hi =>
    ctx_image_q837l (ctx_word_q837l c0 i (by omega))
  have rM : ∀ b (x y : BitVec 64), (∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) →
      U64At (fM (s b) (fB (s false).sp)) x y →
      U64At (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)) x y :=
    fun b x y hx h => rM1_u64_q837l (by omega) (fun o ho => fM_rwN_q837l c b o ho) hfi hx h
  have M28 : ∀ b, Q772.RwN ((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
      (fB (s false).sp)).mapZero p.st.ctxBrk 4096) (mallocCtxAddr + 0x28#64) 8 := fun b =>
    u64_rwN_q837l (mzT b _ _ (rM b _ _ (ctxI 0x28 (by omega))
      (ctxF_q837l c b (c0 := 0x28) (by omega) (hctx b).2.2.2.2.2.2.1)))
  have M398 : ∀ b, Q772.RwN ((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
      (fB (s false).sp)).mapZero p.st.ctxBrk 4096) (mallocCtxAddr + 0x398#64) 8 := fun b =>
    u64_rwN_q837l (mzT b _ _ (rM b _ _ (ctxI 0x398 (by omega))
      (ctxF_q837l c b (c0 := 0x398) (by omega) (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
  -- str x0, [x1, #0x28]
  refine sSt_q837l hT2 hlt 0xad30 .X64 (.gpr 0#5) (.Offset (.gpr 1#5) 0x28#64) (mallocCtxAddr + 0x28#64)
    (fun _ => 1#64) rfl (fun b => by simp [(hT2 b).regs, upd, mallocCtxAddr]) M28
    (fun b => by simp [(hT2 b).regs, upd])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT2 b).code (M28 b))
    (fun T3 hT3 => ?_)
  clear hT2
  have M398' : ∀ b, Q772.RwN ((((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
      (fB (s false).sp)).mapZero p.st.ctxBrk 4096).writeSized .X64 (mallocCtxAddr + 0x28#64) 1#64))
      (mallocCtxAddr + 0x398#64) 8 := fun b => by
    simp only [Mem.writeSized]; exact Q772.rwN_write64_q837l _ _ (M398 b)
  -- str x22, [x1, #0x398]
  refine sSt_q837l hT3 hlt 0xad34 .X64 (.gpr 22#5) (.Offset (.gpr 1#5) 0x398#64) (mallocCtxAddr + 0x398#64)
    (fun _ => p.st.ctxBrk + 4096#64) rfl (fun b => by simp [(hT3 b).regs, upd, mallocCtxAddr]) M398'
    (fun b => by simp [(hT3 b).regs, upd, b2V])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT3 b).code (M398' b))
    (fun T4 hT4 => ?_)
  clear hT3
  -- b 0x100bdcc
  refine stJ_q837l hT4 hlt 0xad38 (.b 0x94#64) 0x100bdcc#64 rfl
    (fun b => by rw [x_b_q837l, (hT4 b).pc]; rfl) (fun T5 hT5 => ?_)
  clear hT4
  have hT6 : ∀ b, SV (s b) (T5 b) 0x100bdcc#64 (fB (s false).sp) (mtB s p.st.availMetaCount p.st.ctxBrk b)
      (upd (upd (b2V (v1 b) p.st.ctxBrk) 1#5 0x1011218#64) 0#5 1#64) none (brkOs (s b).os p.st.ctxBrk) :=
    fun b => (hT5 b).weak.cast_q837l rfl rfl (by simp only [Mem.writeSized]; rfl) (fun _ => rfl)
  clear hT5
  -- facts on `m0M` and `mtB`
  have W0' : ∀ b, Q772.Wrote (Win (s false).sp 336) (s b).mem (m0M s p.st.availMetaCount b) := W0
  have hpn0' : ∀ b y, InRange p.st.ctxBrk 4096 y → (m0M s p.st.availMetaCount b).perm y = none := hpn0
  have W1 : ∀ b, Q772.Wrote (fun a => R28 a ∨ R398 a) ((m0M s p.st.availMetaCount b).mapZero p.st.ctxBrk 4096)
      (mtB s p.st.availMetaCount p.st.ctxBrk b) := fun b =>
    ((Q772.Wrote.w64_q837l _ r28_set_q837l (M28 b)).mono_q837l (fun a h => Or.inl h)).trans_q837l
      ((Q772.Wrote.w64_q837l _ r398_set_q837l (Q772.rwN_write64_q837l _ _ (M398 b))).mono_q837l (fun a h => Or.inr h))
  have U28 : ∀ b, U64At (mtB s p.st.availMetaCount p.st.ctxBrk b) (mallocCtxAddr + 0x28#64) 1#64 := fun b =>
    thr64_q837l (Q772.Wrote.w64_q837l (A := R398) _ r398_set_q837l (Q772.rwN_write64_q837l _ _ (M398 b)))
      (fun i hi h => by have := r398_toNat_q837l h; rw [ctxB_q837l 0x28 i (by omega)] at this; omega)
      (u64_w64_q837l (M28 b))
  have U398 : ∀ b, U64At (mtB s p.st.availMetaCount p.st.ctxBrk b) (mallocCtxAddr + 0x398#64)
      (p.st.ctxBrk + 4096#64) := fun b => u64_w64_q837l (Q772.rwN_write64_q837l _ _ (M398 b))
  have PMo : ∀ b y, ¬ InRange p.st.ctxBrk 4096 y →
      (mtB s p.st.availMetaCount p.st.ctxBrk b).perm y = (s b).mem.perm y := fun b y h => by
    rw [(W1 b).perm, (mapZ_out (fun h' => h (subC y h'))).1, (W0' b).perm]
  have VMo : ∀ b y, ¬ InRange p.st.ctxBrk 4096 y →
      (mtB s p.st.availMetaCount p.st.ctxBrk b).vmMeta y = (s b).mem.vmMeta y := fun b y h => by
    rw [(W1 b).vm, (mapZ_out (fun h' => h (subC y h'))).2.1, (W0' b).vm]
  have PMi : ∀ b y, InRange p.st.ctxBrk 4096 y →
      (mtB s p.st.availMetaCount p.st.ctxBrk b).perm y = some Perm.rw := fun b y h => by
    rw [(W1 b).perm]; exact (mapZ_in (hpn0' b y h) (inR_sub_q837l h)).1
  have VMi : ∀ b y, InRange p.st.ctxBrk 4096 y →
      (mtB s p.st.availMetaCount p.st.ctxBrk b).vmMeta y = some VmMeta.defaultMeta := fun b y h => by
    rw [(W1 b).vm]; exact (mapZ_in (hpn0' b y h) (inR_sub_q837l h)).2.1
  have LZi : ∀ b y, InRange p.st.ctxBrk 4096 y →
      (mtB s p.st.availMetaCount p.st.ctxBrk b).isLazyFree y = false := fun b y h => lazy_dflt_q837l (VMi b y h)
  have RD : ∀ b y, ¬ Win (s false).sp 336 y → ¬ R28 y → ¬ R398 y → ¬ InRange p.st.ctxBrk 4096 y →
      (mtB s p.st.availMetaCount p.st.ctxBrk b).read8 y = (s b).mem.read8 y := fun b y h1 h2 h3 h4 => by
    rw [(W1 b).rd y (fun h => h.elim h2 h3), (mapZ_out (fun h' => h4 (subC y h'))).2.2, (W0' b).rd y h1]
  have RDn : ∀ b y, InRange p.st.ctxBrk 4096 y → (mtB s p.st.availMetaCount p.st.ctxBrk b).read8 y = 0#8 :=
    fun b y h => by
      rw [(W1 b).rd y (fun h' => h'.elim (fun h'' => nrNI y h (r28_img_q837l h''))
        (fun h'' => nrNI y h (r398_img_q837l h'')))]
      exact (mapZ_in (hpn0' b y h) (inR_sub_q837l h)).2.2.1
  have rwT : ∀ b y, IsRw (s b).mem y → IsRw (mtB s p.st.availMetaCount p.st.ctxBrk b) y := fun b y h =>
    Q772.isRw_congr_q837l ⟨PMo b y (rwNR b y h), VMo b y (rwNR b y h)⟩ h
  -- the frame
  have hin : ∀ o, o + 8 ≤ 0x50 → ∀ i, i < 8 → InRange (fB (s false).sp) 0x50
      (fB (s false).sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi => by
    unfold InRange; rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]; omega
  have rdR : ∀ b y, InRange (fB (s false).sp) 0x50 y →
      (mtB s p.st.availMetaCount p.st.ctxBrk b).read8 y = (m0M s p.st.availMetaCount b).read8 y :=
    fun b y hy => by
      rw [(W1 b).rd y (fun h => h.elim (fun h' => hfi y hy (r28_img_q837l h')) (fun h' => hfi y hy (r398_img_q837l h'))),
        (mapZ_out (fun h' => winNR y (w50 y hy) (subC y h'))).2.2]
  have r64 : ∀ b o, o + 8 ≤ 0x50 →
      (mtB s p.st.availMetaCount p.st.ctxBrk b).read64 (fB (s false).sp + BitVec.ofNat 64 o) =
        (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).read64
          (fB (s false).sp + BitVec.ofNat 64 o) := fun b o ho =>
    Q772.read64_congr_q837l (P := fun y => InRange (fB (s false).sp) 0x50 y) (rdR b) _ (fun i hi => hin o ho i hi)
  have r640 : ∀ b, (mtB s p.st.availMetaCount p.st.ctxBrk b).read64 (fB (s false).sp) =
      (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).read64
        (fB (s false).sp) := fun b => by
    have := r64 b 0 (by omega)
    rwa [show fB (s false).sp + BitVec.ofNat 64 0 = fB (s false).sp by simp] at this
  have e18 : fB (s false).sp + 0x10#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x18 := by
    rw [BitVec.add_assoc]; rfl
  have e28 : fB (s false).sp + 0x20#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x28 := by
    rw [BitVec.add_assoc]; rfl
  have e38 : fB (s false).sp + 0x30#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x38 := by
    rw [BitVec.add_assoc]; rfl
  have RR := fun b => rM1_rd_q837l (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)
  have FR := fun b => fM_rd_q837l (s b) (fB (s false).sp)
  have vv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 →
      VV0 s p.st.availMetaCount b j = (s b).regs.read j := fun b j h1 h2 h3 => by
    show upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5 _ j = _
    rw [uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1]
    exact fR_hi_q837l _ _ _ j h1 h2 h3
  -- context words
  have ctxImg : ∀ j, j < 0x3a0 → InImage (mallocCtxAddr + BitVec.ofNat 64 j) := fun j hj => by
    unfold InImage InRange mallocCtxAddr
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have ctxRD : ∀ b (c0 i : Nat), c0 + i < 0x398 → (c0 + i < 0x28 ∨ 0x30 ≤ c0 + i) →
      (mtB s p.st.availMetaCount p.st.ctxBrk b).read8 (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) =
        (s b).mem.read8 (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := fun b c0 i hc hd => by
    have hI : InImage (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := by
      rw [add_ofNat_add_q837l]; exact ctxImg _ (by omega)
    refine RD b _ (fun hw => winNI _ hw hI) (fun hr => ?_) (fun hr => ?_) (fun hn => nrNI _ hn hI)
    · have := r28_toNat_q837l hr; rw [ctxB_q837l c0 i (by omega)] at this; omega
    · have := r398_toNat_q837l hr; rw [ctxB_q837l c0 i (by omega)] at this; omega
  have ctxT : ∀ b (c0 : Nat), c0 + 8 ≤ 0x398 → (c0 + 8 ≤ 0x28 ∨ 0x30 ≤ c0) → ∀ {w : BitVec 64},
      U64At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 c0) w →
      U64At (mtB s p.st.availMetaCount p.st.ctxBrk b) (mallocCtxAddr + BitVec.ofNat 64 c0) w :=
    fun b c0 hc hd w h =>
      bytes_tr' (fun y hy => PMo b y (rwNR b y hy)) (fun y hy => VMo b y (rwNR b y hy))
        (fun i hi => by rw [len_leBytes64_q837l] at hi; exact ctxRD b c0 i (by omega) (by omega)) h
  have ctxT32 : ∀ b (c0 : Nat), c0 + 4 ≤ 0x28 → ∀ {w : BitVec 32},
      U32At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 c0) w →
      U32At (mtB s p.st.availMetaCount p.st.ctxBrk b) (mallocCtxAddr + BitVec.ofNat 64 c0) w :=
    fun b c0 hc w h =>
      bytes_tr' (fun y hy => PMo b y (rwNR b y hy)) (fun y hy => VMo b y (rwNR b y hy))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact ctxRD b c0 i (by omega) (by omega)) h
  have ctx0T : ∀ b {w : BitVec 64}, U64At (s b).mem mallocCtxAddr w →
      U64At (mtB s p.st.availMetaCount p.st.ctxBrk b) mallocCtxAddr w := fun b w h => by
    have := ctxT b 0 (by omega) (Or.inl (by omega)) (w := w)
      (by rwa [show mallocCtxAddr + BitVec.ofNat 64 0 = mallocCtxAddr by simp])
    rwa [show mallocCtxAddr + BitVec.ofNat 64 0 = mallocCtxAddr by simp] at this
  -- regions
  have hpa : Arm64.pageAlignUp p.st.brkStart.toNat ≤ p.st.ctxBrk.toNat := by
    unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have brkSplit : ∀ y, InBrkArea (npSt p.st (bArgs p.st)) y →
      InBrkArea p.st y ∨ InRange p.st.ctxBrk 4096 y := fun y h => by
    have h2 : y.toNat < (p.st.ctxBrk + 4096#64).toNat := h.2
    rw [eC4] at h2
    by_cases hl : y.toNat < p.st.ctxBrk.toNat
    · exact Or.inl ⟨h.1, by rw [← hC.1]; exact hl⟩
    · exact Or.inr (by unfold InRange; omega)
  have brkGrow : ∀ y, InBrkArea p.st y → InBrkArea (npSt p.st (bArgs p.st)) y := fun y h => by
    refine ⟨h.1, ?_⟩
    show y.toNat < (p.st.ctxBrk + 4096#64).toNat
    have := h.2; rw [← hC.1] at this; rw [eC4]; omega
  have brkNew : ∀ y, InRange p.st.ctxBrk 4096 y → InBrkArea (npSt p.st (bArgs p.st)) y := fun y h => by
    unfold InRange at h
    refine ⟨by show Arm64.pageAlignUp p.st.brkStart.toNat ≤ y.toNat; omega, ?_⟩
    show y.toNat < (p.st.ctxBrk + 4096#64).toNat
    rw [eC4]; omega
  have newR : ∀ y, InMRegion (npSt p.st (bArgs p.st)) p.rs y →
      InMRegion p.st p.rs y ∨ InRange p.st.ctxBrk 4096 y := by
    intro y hy
    rcases hy with h | h | h | h
    · exact Or.inl (Or.inl h)
    · rcases np_inMetaArea_q837l.mp h with h' | h'
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact Or.inr h'
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · rcases brkSplit y h with h' | h'
      · exact Or.inl (Or.inr (Or.inr (Or.inr h')))
      · exact Or.inr h'
  have hne : ∀ (j : BitVec 5), 25 ≤ j.toNat → ∀ d : BitVec 5, d.toNat < 25 → j ≠ d :=
    fun j hj d hd e => by subst e; omega
  refine slowTail_q837l c hring hc0 hinit (a := bArgs p.st) (rs' := p.rs)
    (NR := InRange p.st.ctxBrk 4096) (Mt := mtB s p.st.availMetaCount p.st.ctxBrk)
    (O := fun b => brkOs (s b).os p.st.ctxBrk)
    { fr29 := fun b => by rw [r640, (RR b).2.2.2.2.1, (FR b).1]
      fr30 := fun b => by rw [r64 b 8 (by omega), (RR b).2.2.2.2.2.1, (FR b).2.1]
      fr19 := fun b => by rw [r64 b 0x10 (by omega), (RR b).2.2.2.2.2.2.1, (FR b).2.2.1]
      fr20 := fun b => by
        rw [e18, r64 b 0x18 (by omega), ← e18, (RR b).2.2.2.2.2.2.2, (FR b).2.2.2]
      fr21 := fun b => by
        rw [r64 b 0x20 (by omega), (RR b).1]
        exact vv b 21#5 (by decide) (by decide) (by decide)
      fr22 := fun b => by
        rw [e28, r64 b 0x28 (by omega), ← e28, (RR b).2.1]
        exact vv b 22#5 (by decide) (by decide) (by decide)
      fr23 := fun b => by
        rw [r64 b 0x30 (by omega), (RR b).2.2.1]
        exact vv b 23#5 (by decide) (by decide) (by decide)
      fr24 := fun b => by
        rw [e38, r64 b 0x38 (by omega), ← e38, (RR b).2.2.2.1]
        exact vv b 24#5 (by decide) (by decide) (by decide)
      fw := fun b o ho i hi => rwT b _ (winRw b _ (w50' _ (win50_set_q837l h80 o ho i hi)))
      u0 := fun b => ctx0T b (hctx b).1
      u8 := fun b => ctxT32 b 0x08 (by omega) (hctx b).2.1
      uc := fun b => ctxT32 b 0x0c (by omega) (hctx b).2.2.1
      u10 := fun b => by
        have := ctxT b 0x10 (by omega) (Or.inl (by omega)) (hctx b).2.2.2.1
        rw [hring] at this; exact this
      u28 := fun b => U28 b
      u30 := fun b => ctxT b 0x30 (by omega) (Or.inr (by omega)) (hctx b).2.2.2.2.2.2.2.1
      u38 := fun b => ctxT b 0x38 (by omega) (Or.inr (by omega)) (hctx b).2.2.2.2.2.2.2.2.1
      u40 := fun b => ctxT b 0x40 (by omega) (Or.inr (by omega)) (hctx b).2.2.2.2.2.2.2.2.2.1
      u398 := fun b => U398 b
      avb := rfl
      cnt := by show 0 + 1 < 2 ^ 64; omega
      prw := fun b i hi => isRw_of_lazy_q837l (PMi b _ (inRange_add_q837l (by omega) hi))
        (LZi b _ (inRange_add_q837l (by omega) hi))
      pnr := fun i hi => inRange_add_q837l (by omega) hi
      pv := fun b y hy => ⟨PMo b y hy, VMo b y hy⟩
      rd := fun b y hy => RD b y (fun h => hy (Or.inl h)) (fun h => hy (Or.inr (Or.inl (r28_mut_q837l h))))
        (fun h => hy (Or.inr (Or.inl (Or.inr h)))) (fun h => hy (Or.inr (Or.inr h)))
      nreg := fun y hy => Or.inr (Or.inl (np_inMetaArea_q837l.mpr (Or.inr hy)))
      nfp := fun b y hy => Or.inl ⟨hv0 b y hy, nrNI y hy⟩
      nfz := fun b y hy => Or.inl (hv0 b y hy)
      pAl := hal
      pLo := by show 65536 ≤ p.st.ctxBrk.toNat; omega
      pHi := by show p.st.ctxBrk.toNat + 4096 ≤ 2 ^ 48; omega
      pe := fun y => by
        by_cases h : InRange p.st.ctxBrk 4096 y
        · rw [PMi false y h, PMi true y h]
        · rw [PMo false y h, PMo true y h]; exact c.low.2.2.2.2.1 y
      ve := fun y => by
        by_cases h : InRange p.st.ctxBrk 4096 y
        · rw [VMi false y h, VMi true y h]
        · rw [VMo false y h, VMo true y h]; exact c.low.2.2.2.2.2.1 y
      ml := fun a ha => by
        by_cases hw : Win (s false).sp 336 a
        · exact absurd (Or.inr (c.win336_q837l false hw)) ha
        by_cases h28 : R28 a
        · obtain ⟨i, hi, e⟩ := inR_cases_q837l h28 (by decide)
          subst e; exact u64_same_q837l (U28 false) (U28 true) hi
        by_cases hr : R398 a
        · obtain ⟨i, hi, e⟩ := inR_cases_q837l hr (by decide)
          subst e; exact u64_same_q837l (U398 false) (U398 true) hi
        by_cases hn : InRange p.st.ctxBrk 4096 a
        · rw [RDn false a hn, RDn true a hn]
        · rw [RD false a hw h28 hr hn, RD true a hw h28 hr hn]
          exact c.low.2.2.2.2.2.2.1 a (fun h => ha (Or.inl h))
      os := by
        obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := c.os_q837l
        exact ⟨o1, rfl, o3, o4, o5, o6, o7, o8, o9, o10, by simp only [brkOs]; rw [o11]⟩
      osf := fun b => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ph := fun b => by
        have := hph b
        show (s b).os.physMemAvail - 4096 + 4096 = _; omega
      brk := fun b => rfl
      gr := fun y hy => by
        rcases hy with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (np_inMetaArea_q837l.mpr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (brkGrow y h)))
      new := fun b y hy => (newR y hy).elim Or.inl (fun h => Or.inr (hv0 b y h))
      mg := fun b => ⟨[(p.st.ctxBrk, 4096)], by simp, by simpa using hnB, fun y hy => by
        by_cases h : InRange p.st.ctxBrk 4096 y
        · exact Or.inr ⟨_, List.mem_singleton_self _, h⟩
        · rw [PMo b y h] at hy; exact Or.inl hy⟩
      lz := fun b i hi => absurd hi (by show ¬ i < 4096 * 0; omega)
      sep := by
        refine ⟨fun y hy => ?_, hsep.2.1, fun y ht => ?_, hsep.2.2.2.1,
          fun y hy hb => ?_, fun y h => ?_, hsep.2.2.2.2.2.2.1, hsep.2.2.2.2.2.2.2⟩
        · rcases newR y hy with h | h
          · exact hsep.1 y h
          · refine ⟨by unfold InRange at h; omega, by unfold InRange at h; omega, fun ho => ?_,
              nrNI y h⟩
            have := (hmb false).2.2.2.2.2.2.1 y ho
            rw [hv0 false y h] at this; cases this
        · obtain ⟨h1, h2⟩ := hsep.2.2.1 y ht
          refine ⟨h1, fun hb => ?_⟩
          rcases brkSplit y hb with h' | h'
          · exact h2 h'
          · have := (top_rw_q837l (hmb false).1.2.2.2.1 ht).1
            rw [hv0 false y h'] at this; cases this
        · rcases brkSplit y hb with h' | h'
          · exact hsep.2.2.2.2.1 y hy h'
          · have := (hmb false).2.2.2.2.2.2.2.2.1 y (Or.inl hy)
            rw [hv0 false y h'] at this; cases this
        · rcases np_inMetaArea_q837l.mp h with h | h
          · rcases hsep.2.2.2.2.2.1 y h with h' | h'
            · exact Or.inl h'
            · exact Or.inr (brkGrow y h')
          · exact Or.inr (brkNew y h)
      air := fun h => absurd h (Nat.lt_irrefl 0)
      rmap := fun b y hy => by
        by_cases h : InRange p.st.ctxBrk 4096 y
        · rw [PMi b y h]; rfl
        · rw [PMo b y h]
          refine (hmb b).2.2.2.2.2.2.2.2.1 y ?_
          rcases hy with h' | h'
          · exact Or.inl h'
          · exact Or.inr ((brkSplit y h').resolve_right h)
      pnone := fun b i hi => absurd hi (by show ¬ i < 4096 * 0; omega)
      si1 := fun h => absurd h (Nat.lt_irrefl 0)
      si2 := by show p.st.brkStart.toNat ≤ (p.st.ctxBrk + 4096#64).toNat; rw [eC4]; omega
      si3 := by
        show (p.st.ctxBrk + 4096#64).toNat ≤ p.st.brkStart.toNat + 8192 + 4096 * (p.st.metaAreas.length + 1)
        have := i12; rw [← hC.1] at this; rw [eC4]; omega
      si4 := by
        show p.st.ctxBrk + 4096#64 ≠ 0#64
        intro h; have h' := congrArg BitVec.toNat h; rw [eC4] at h'; simp at h'
      si5 := fun _ => ⟨rfl, by show (p.st.ctxBrk + 4096#64).toNat % 4096 = 0; rw [eC4]; omega⟩
      si6 := fun h => by
        have := i28.1 h; rw [hav] at this
        show 2 ^ (p.st.metaAllocShift + 1) - 2 - 2 * p.st.metaAllocShift ≤
          (p.st.metaAreas.filter MetaAreaDesc.fromMmap).length + (if false = true then 1 else 0) + 0
        simp only [Bool.false_eq_true, if_false]; omega }
    hT6 (fun b => by rw [upd, if_neg (by decide), upd, if_neg (by decide)]; exact v20 b)
    (fun b => by rw [upd, if_neg (by decide), upd, if_neg (by decide)]; simp [b2V, upd]; rfl)
    (fun b j h25 h29 h30 => ?_)
  have e1' : upd (upd (b2V (v1 b) p.st.ctxBrk) 1#5 0x1011218#64) 0#5 1#64 j = v1 b j := by
    simp [b2V, upd, hne j h25 0#5 (by decide), hne j h25 1#5 (by decide),
      hne j h25 8#5 (by decide), hne j h25 21#5 (by decide), hne j h25 22#5 (by decide)]
  rw [e1', hhi1 b j (by omega) (hne j h25 24#5 (by decide))]
  exact vv b j (by omega) h29 h30

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZM
/-!
# q812 `__malloc_alloc_meta` (Brief R): `SlowK` from its four paths

`slowK_of`: `SlowK` for every `p, s` from `slowR` (`avail_meta_areas > 0`), `slowM`
(`ctx.brk = -1`), `slowB2` + `b2Ok` (`ctx.brk ∉ {0, -1}`) and the `ctx.brk = 0` path `SlowB1`
(taken as a premise here).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem slowK_of_q837l_oai {k : State → State} (hk : KernelOk k) {env : HeapEnv}
    (hB1 : ∀ p s, SlowB1 k env p s) : ∀ p s, SlowK k env p s := by
  intro p s c hinit hring hc0 T hT
  by_cases hav : 0 < p.st.availMetaAreas
  · exact slowR hk c hinit hring hc0 hav hT
  have hav0 : p.st.availMetaAreas = 0 := by omega
  by_cases hm : p.st.ctxBrk = -1#64
  · exact slowM_q837l hk c hinit hring hc0 hav0 hm hT
  by_cases h0 : p.st.ctxBrk = 0#64
  · exact hB1 p s c hinit hring hc0 hav0 h0 T hT
  exact slowB2 hk c hinit hring hc0 hav0 h0 hm hT
    (fun hG1 hG2 v1 T' h1 h24 hhi hT' => b2Ok hk c hinit hring hc0 hav0 h0 hm hG1 hG2 v1 T' h1 h24 hhi hT')

end Q812AM3
end

theorem solution : type_of% @Q812AM3.slowK_of_q837l_oai := @Q812AM3.slowK_of_q837l_oai
