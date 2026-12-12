-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_sampled_edge_deletion
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-12T00:04:38.51732+00:00
-- url     : https://prove2.me/submissions/e0e955f2-8a3f-4e1a-899f-1f7bf7df8be2

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

import Theorems.hex_50.hex_75.Thm_AdaptiveRefresh_Main_RAMImplementation_delCopyCode_correct

import Theorems.hex_a5.hex_94.Thm_AdaptiveRefresh_Main_RAMImplementation_delDegLinkCode_correct

import Theorems.hex_88.hex_01.Thm_AdaptiveRefresh_Main_RAMImplementation_delMetaLoadCode_correct

import Theorems.hex_d5.hex_7f.Thm_AdaptiveRefresh_Main_RAMImplementation_halfUnlinkKernel_correct

import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem swapPopAt_length (H : List ℕ) (hole : ℕ) :
    (swapPopAt H hole).length = H.length - 1 := by
  simp [swapPopAt]

private theorem swapPopAt_getElem (H : List ℕ) (hole k : ℕ) (hk : k < H.length - 1) :
    (swapPopAt H hole)[k]'(by simpa [swapPopAt] using hk) =
      H.getD (if k = hole then H.length - 1 else k) 0 := by
  simp [swapPopAt, hk]

private theorem swapPopAt_nodup (H : List ℕ) (hnd : H.Nodup) (hole : ℕ) (hhole : hole < H.length) :
    (swapPopAt H hole).Nodup := by
  unfold swapPopAt
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro k1 hk1 k2 hk2 heq
  rw [List.mem_range] at hk1 hk2
  have hlt1 : (if k1 = hole then H.length - 1 else k1) < H.length := by split <;> omega
  have hlt2 : (if k2 = hole then H.length - 1 else k2) < H.length := by split <;> omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
    List.getElem?_eq_getElem hlt2, Option.getD_some] at heq
  have hinj := (List.Nodup.getElem_inj_iff hnd).mp heq
  by_cases h1 : k1 = hole <;> by_cases h2 : k2 = hole <;> simp_all <;> omega

private theorem swapPopAt_mem_iff (H : List ℕ) (hnd : H.Nodup) (hole : ℕ) (hhole : hole < H.length)
    (x : ℕ) :
    x ∈ swapPopAt H hole ↔ x ∈ H.erase H[hole] := by
  have hmem_erase : x ∈ H.erase H[hole] ↔ x ∈ H ∧ x ≠ H[hole] := by
    rw [List.Nodup.mem_erase_iff hnd, and_comm]
  rw [hmem_erase]
  unfold swapPopAt
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    have hlt : (if k = hole then H.length - 1 else k) < H.length := by split <;> omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    refine ⟨List.getElem_mem hlt, ?_⟩
    intro heq
    have hinj := (List.Nodup.getElem_inj_iff hnd).mp heq
    split at hinj <;> omega
  · rintro ⟨hx, hne⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hjne : j ≠ hole := fun hc => hne (by subst hc; rfl)
    by_cases hlast : j = H.length - 1
    · refine ⟨hole, List.mem_range.mpr (by omega), ?_⟩
      subst hlast
      simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        Option.getD_some]
    · refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
      simp only [if_neg hjne, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        Option.getD_some]

private theorem halfList_unlink_decompose {l : List ℕ} (hnd : l.Nodup) {h : ℕ} (hx : h ∈ l) :
    ∃ L R : List ℕ, l = L ++ h :: R ∧ L ++ R = l.erase h := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hx
  refine ⟨L, R, rfl, ?_⟩
  have hnd' := List.nodup_append.mp hnd
  have hhL : h ∉ L := fun hc => hnd'.2.2 h hc h List.mem_cons_self rfl
  symm
  rw [List.erase_append, if_neg hhL, List.erase_cons_head]

private theorem mem_getLastD_cons (a : ℕ) (l : List ℕ) : (a :: l).getLastD 0 ∈ a :: l := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
  exact List.getLast_mem _

private theorem sampledGraph_half_bound {b : SampledBases} {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ}
    {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ} (hinv : SampledGraphInv b G H halves w nm rm)
    {u x : ℕ} (hu : u < b.n) (hx : x ∈ halves u) :
    0 < x ∧ x < 2 * b.m + 1 := by
  obtain ⟨idx, _, hi, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := (hinv.half_spec u hu x).mp hx <;>
    have := hinv.gm <;> omega

private theorem sampledGraph_halves_disjoint {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm)
    {u1 u2 x : ℕ} (hu1 : u1 < b.n) (hu2 : u2 < b.n) (hne : u1 ≠ u2)
    (hx1 : x ∈ halves u1) (hx2 : x ∈ halves u2) : False := by
  obtain ⟨i, _, hi, ⟨rfl, hiu⟩ | ⟨rfl, hiv⟩⟩ := (hinv.half_spec u1 hu1 x).mp hx1
  · obtain ⟨j, _, hj, ⟨heq, hju⟩ | ⟨heq, _⟩⟩ := (hinv.half_spec u2 hu2 _).mp hx2
    · have : i = j := by omega
      subst this; exact hne (hiu.symm.trans hju)
    · omega
  · obtain ⟨j, _, hj, ⟨heq, _⟩ | ⟨heq, hjv⟩⟩ := (hinv.half_spec u2 hu2 _).mp hx2
    · omega
    · have : i = j := by omega
      subst this; exact hne (hiv.symm.trans hjv)

private theorem validHalfFor_swapPop_eq {G : Graph} {H : List ℕ} (hnd : H.Nodup) {hole : ℕ}
    (hhole : hole < H.length) (u h : ℕ) :
    validHalfFor G (swapPopAt H hole) u h ↔ validHalfFor G (H.erase H[hole]) u h := by
  constructor <;> rintro ⟨i, hi, hlt, hp⟩
  · exact ⟨i, (swapPopAt_mem_iff H hnd hole hhole i).mp hi, hlt, hp⟩
  · exact ⟨i, (swapPopAt_mem_iff H hnd hole hhole i).mpr hi, hlt, hp⟩

private theorem relocateArithmetic_zero (i : ArithmeticInstruction) : relocateArithmetic 0 i = i := by
  cases i <;> (try rfl)
  all_goals simp [relocateArithmetic]

private theorem map_relocateArithmetic_zero (c : List ArithmeticInstruction) :
    c.map (relocateArithmetic 0) = c := by
  induction c with
  | nil => rfl
  | cons x xs ih => simp [relocateArithmetic_zero, ih]

private theorem arithmeticAt_zero (s : ArithmeticState) : arithmeticAt 0 s = s := by
  cases s; simp [arithmeticAt]

private theorem arithmeticAt_pc_zero {st : ArithmeticState} {off : ℕ} (h : st.pc = off) :
    arithmeticAt off {st with pc := 0} = st := by
  cases st; simp [arithmeticAt] at h ⊢; omega

private theorem arithmeticAt_add_pc_zero {st : ArithmeticState} {a b : ℕ} (h : st.pc = b) :
    arithmeticAt (a + b) {st with pc := 0} = arithmeticAt a st := by
  cases st; simp [arithmeticAt] at h ⊢; omega

private def instrNoRealReg (i : ArithmeticInstruction) : Bool :=
  match i with
  | .realConst .. | .realAdd .. | .realSub .. | .realMul .. | .realDiv .. | .realLoad .. => false
  | _ => true

private theorem iterate_rr_of_noRealReg (code : List ArithmeticInstruction)
    (hno : ∀ i ∈ code, instrNoRealReg i = true) (k : ℕ) (s : ArithmeticState) :
    ((arithmeticStep code)^[k] s).rr = s.rr := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    cases hh : s.halted with
    | true => simp [arithmeticStep, hh]
    | false =>
      cases hget : code[s.pc]? with
      | none => simp [arithmeticStep, hh, hget]
      | some instr =>
        have hi := hno instr (List.mem_of_getElem? hget)
        cases instr <;> simp [instrNoRealReg] at hi <;> simp [arithmeticStep, hh, hget]
        all_goals split <;> rfl

private def instrDstLt100 (i : ArithmeticInstruction) : Bool :=
  match i with
  | .natConst d _ | .natAdd d _ _ | .natSub d _ _ | .natLoad d _ => decide (d < 100)
  | _ => true

private theorem iterate_nr_ge100_of (code : List ArithmeticInstruction)
    (hno : ∀ i ∈ code, instrDstLt100 i = true) (k : ℕ) (s : ArithmeticState) :
    ∀ r, 100 ≤ r → ((arithmeticStep code)^[k] s).nr r = s.nr r := by
  induction k generalizing s with
  | zero => intro r _; rfl
  | succ k ih =>
    intro r hr
    rw [Function.iterate_succ_apply, ih _ r hr]
    cases hh : s.halted with
    | true => simp [arithmeticStep, hh]
    | false =>
      cases hget : code[s.pc]? with
      | none => simp [arithmeticStep, hh, hget]
      | some instr =>
        have hi := hno instr (List.mem_of_getElem? hget)
        cases instr <;> simp [instrDstLt100] at hi <;> simp [arithmeticStep, hh, hget]
        all_goals (try rw [Function.update_of_ne (by omega)])
        all_goals (try (split <;> rfl))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem delMetaWriteCode_correct (b : SampledBases) (s : ArithmeticState)
    (idx tail hole pos1 movedIdx : ℕ) (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h20 : s.nr 20 = idx) (h21 : s.nr 21 = tail) (h22 : s.nr 22 = hole)
    (h23 : s.nr 23 = 1) (h27 : s.nr 27 = pos1) (h28 : s.nr 28 = movedIdx)
    (h30 : s.nr 30 = b.hSlot1Base) (h31 : s.nr 31 = b.hSlot1Base + idx)
    (h32 : s.nr 32 = b.slotIdxBase) :
    ∃ s1, (arithmeticStep delMetaWriteCode)^[6] s = s1 ∧
      s1.pc = 6 ∧ s1.halted = false ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 20, s1.nr r = s.nr r) ∧ (∀ r, 40 ≤ r → s1.nr r = s.nr r) ∧
      s1.nr 20 = idx ∧ s1.nr 21 = tail ∧ s1.nr 22 = hole ∧ s1.nr 23 = 1 ∧
      s1.nm = Function.update (Function.update (Function.update (Function.update
        s.nm 0 tail) (b.slotIdxBase + hole) movedIdx) (b.hSlot1Base + movedIdx) pos1)
        (b.hSlot1Base + idx) 0 := by
  refine ⟨_, rfl, ?_⟩
  have hrun : (arithmeticStep delMetaWriteCode)^[6] s =
      {s with
        pc := 6
        nr := Function.update (Function.update s.nr 33 (b.slotIdxBase + hole))
          34 (b.hSlot1Base + movedIdx)
        nm := Function.update (Function.update (Function.update (Function.update
          s.nm 0 tail) (b.slotIdxBase + hole) movedIdx) (b.hSlot1Base + movedIdx) pos1)
          (b.hSlot1Base + idx) 0} := by
    simp [Function.iterate_succ_apply', arithmeticStep, delMetaWriteCode, hpc, hh,
      h0, h21, h22, h27, h28, h30, h31, h32]
  rw [hrun]
  refine ⟨rfl, hh, rfl, rfl, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [Function.update_apply, (show r ≠ 33 by omega), (show r ≠ 34 by omega)]
  · simp [Function.update_apply, (show r ≠ 33 by omega), (show r ≠ 34 by omega)]
  · simp [Function.update_apply, h20]
  · simp [Function.update_apply, h21]
  · simp [Function.update_apply, h22]
  · simp [Function.update_apply, h23]

private theorem delMidCode_correct (s : ArithmeticState) (v headHBase prevH : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h23 : s.nr 23 = 1) (h25 : s.nr 25 = v) (h26 : s.nr 26 = headHBase) (h93 : s.nr 93 = prevH) :
    ∃ s1, (arithmeticStep delMidCode)^[2] s = s1 ∧
      s1.pc = 2 ∧ s1.halted = false ∧ s1.nm = s.nm ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 90, s1.nr r = s.nr r) ∧
      s1.nr 90 = headHBase + v ∧ s1.nr 91 = s.nr 91 ∧ s1.nr 92 = s.nr 92 ∧
      s1.nr 93 = prevH + 1 := by
  refine ⟨_, rfl, ?_⟩
  have hrun : (arithmeticStep delMidCode)^[2] s =
      {s with
        pc := 2
        nr := Function.update (Function.update s.nr 90 (headHBase + v)) 93 (prevH + 1)} := by
    simp [Function.iterate_succ_apply', arithmeticStep, delMidCode, hpc, hh, h23, h25, h26, h93]
  rw [hrun]
  refine ⟨rfl, hh, rfl, rfl, rfl, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, (show r ≠ 90 by omega), (show r ≠ 93 by omega)]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]

set_option maxHeartbeats 2000000 in
private theorem sampledDeleteKernel_correct (b : SampledBases) (hdisj : DisjointSampledBases b)
    (G : Graph) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ)
    (s : ArithmeticState) (idx : ℕ)
    (hinv : SampledGraphInv b G H halves w s.nm s.rm)
    (hb : SampledBaseRegs b s.nr)
    (hidx : idx < G.length) (hmem : idx ∈ H)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h20 : s.nr 20 = idx) :
    ∃ steps ≤ 85, ∃ hole, ∃ hhole : hole < H.length, H[hole]'hhole = idx ∧
      let a := (arithmeticStep sampledDeleteKernel)^[steps] s
      let e := G[idx]
      let halves' := Function.update (Function.update halves e.u ((halves e.u).erase (2 * idx + 1)))
        e.v ((halves e.v).erase (2 * idx + 2))
      a.pc = 85 ∧ a.halted = false ∧
      (∀ r < 20, a.nr r = s.nr r) ∧
      (∀ r, 40 ≤ r → r < 90 → a.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → a.nr r = s.nr r) ∧
      (∀ r < 21, a.rr r = s.rr r) ∧ (∀ r, 22 ≤ r → a.rr r = s.rr r) ∧
      (∀ addr, b.edgeIdBase ≤ addr → a.nm addr = s.nm addr) ∧
      (∀ addr, b.m ≤ addr → a.rm addr = s.rm addr) ∧
      SampledGraphInv b G (swapPopAt H hole) halves' w a.nm a.rm := by
  obtain ⟨hole, hhole, hHhole⟩ := List.mem_iff_getElem.mp hmem
  have hHpos : 0 < H.length := by omega
  let tail := H.length - 1
  let movedIdx := H[tail]'(by omega)
  let e := G[idx]
  have he_mem : e ∈ G := List.getElem_mem hidx
  have heValid := hinv.validG.2 e he_mem
  have hu_bnd : e.u < b.n := heValid.1
  have hv_bnd : e.v < b.n := heValid.2.1
  have huv : e.u ≠ e.v := heValid.2.2.1
  have hgm : G.length ≤ b.m := hinv.gm
  have htab := hinv.edge_tables idx hidx
  have hH_le : H.length ≤ b.m := by
    have hsub : H.toFinset ⊆ Finset.range G.length := fun x hx => by
      rw [List.mem_toFinset] at hx
      exact Finset.mem_range.mpr (hinv.memG x hx)
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hinv.nodupH, Finset.card_range] at hc
    exact le_trans hc hgm
  have hhole_m : hole < b.m := lt_of_lt_of_le hhole hH_le
  have htail_m : tail < b.m := by omega
  have hidx_m : idx < b.m := lt_of_lt_of_le hidx hgm
  have hmoved_m : movedIdx < b.m :=
    lt_of_lt_of_le (hinv.memG _ (List.getElem_mem (by omega))) hgm
  have hd_SlotIdx := hdisj.hSlotIdx
  have hd_hSlot1 := hdisj.hhSlot1
  have hd_degH := hdisj.hdegH
  have hd_headH := hdisj.hheadH
  have hd_nextH := hdisj.hnextH
  have hd_prevH := hdisj.hprevH
  have hd_edgeId := hdisj.hedgeId
  have hd_edgeU := hdisj.hedgeU
  have hd_edgeV := hdisj.hedgeV
  have hd_halfIdx := hdisj.hhalfIdx
  -- Stage 1: delMetaLoadCode (10 steps)
  have hpos1 : s.nm (b.hSlot1Base + idx) = hole + 1 := by
    rw [← hHhole]; exact hinv.hSlot1_in hole hhole
  have hmoved_nm : s.nm (b.slotIdxBase + (H.length - 1)) = movedIdx :=
    hinv.slot_eq tail (by omega)
  have hb1 : sampledDeleteKernel = placedArithBlock [] delMetaLoadCode
      (delMetaWriteCode.map (relocateArithmetic 10) ++
       delCopyCode.map (relocateArithmetic 16) ++
       delDegLinkCode.map (relocateArithmetic 34) ++
       halfUnlinkKernel.map (relocateArithmetic 55) ++
       delMidCode.map (relocateArithmetic 69) ++
       halfUnlinkKernel.map (relocateArithmetic 71)) := by
    simp [sampledDeleteKernel, placedArithBlock, map_relocateArithmetic_zero, List.append_assoc]
  obtain ⟨s1, hs1, hpc1, hh1, hnm1, hrm1, hrr1, hr20_1, hr40_1, h20_1, h21_1, h22_1, h23_1, h27_1,
      h28_1, h30_1, h31_1, h32_1⟩ :=
    delMetaLoadCode_correct b s idx H.length (hole + 1) movedIdx hpc hh h0 hb.hSlotIdx hb.hhSlot1 h20
      hinv.len_eq hpos1 hmoved_nm
  have hrun1 : (arithmeticStep sampledDeleteKernel)^[10] s = s1 := by
    have hl0 : ([] : List ArithmeticInstruction).length = 0 := rfl
    rw [hb1, ← arithmeticAt_zero s, ← hl0,
      placed_arith_iterate [] delMetaLoadCode _ 10 s (hs1 ▸ hh1), hl0, arithmeticAt_zero, hs1]
  -- Stage 2: delMetaWriteCode (6 steps)
  let s1' : ArithmeticState := {s1 with pc := 0}
  have hs1_0 : s1'.nr 0 = 0 := (hr20_1 0 (by omega)).trans h0
  have hs1_22 : s1'.nr 22 = hole := h22_1
  have hb2 : sampledDeleteKernel = placedArithBlock delMetaLoadCode delMetaWriteCode
      (delCopyCode.map (relocateArithmetic 16) ++
       delDegLinkCode.map (relocateArithmetic 34) ++
       halfUnlinkKernel.map (relocateArithmetic 55) ++
       delMidCode.map (relocateArithmetic 69) ++
       halfUnlinkKernel.map (relocateArithmetic 71)) := by
    simp [sampledDeleteKernel, placedArithBlock, delMetaLoadCode, List.append_assoc]
  obtain ⟨s2, hs2, hpc2, hh2, hrm2, hrr2, hr20_2, hr40_2, h20_2, h21_2, h22_2, h23_2, hnm2⟩ :=
    delMetaWriteCode_correct b s1' idx tail hole (hole + 1) movedIdx rfl hh1 hs1_0
      h20_1 h21_1 hs1_22 h23_1 h27_1 h28_1 h30_1 h31_1 h32_1
  have hrun2 : (arithmeticStep sampledDeleteKernel)^[6] s1 = arithmeticAt 10 s2 := by
    have hlen : delMetaLoadCode.length = 10 := rfl
    rw [hb2, ← arithmeticAt_pc_zero hpc1, ← hlen,
      placed_arith_iterate delMetaLoadCode delMetaWriteCode _ 6 s1' (hs2 ▸ hh2), hlen, hs2]
  -- Stage 3: delCopyCode (18 steps)
  let s2' : ArithmeticState := {s2 with pc := 0}
  have hb3 : sampledDeleteKernel = placedArithBlock
      (delMetaLoadCode ++ delMetaWriteCode.map (relocateArithmetic 10))
      delCopyCode
      (delDegLinkCode.map (relocateArithmetic 34) ++
       halfUnlinkKernel.map (relocateArithmetic 55) ++
       delMidCode.map (relocateArithmetic 69) ++
       halfUnlinkKernel.map (relocateArithmetic 71)) := by
    simp [sampledDeleteKernel, placedArithBlock, delMetaLoadCode, delMetaWriteCode, List.append_assoc]
  obtain ⟨s3, hs3, hpc3, hh3, hr20_3, hr40_3, hrr_lo3, hrr_hi3, h20_3, h23_3, hrm3, hnm3⟩ :=
    delCopyCode_correct s2' tail hole rfl hh2 h21_2 h22_2 h23_2
  have hrun3 : (arithmeticStep sampledDeleteKernel)^[18] (arithmeticAt 10 s2) =
      arithmeticAt 16 s3 := by
    have hlen : (delMetaLoadCode ++ delMetaWriteCode.map (relocateArithmetic 10)).length = 10 + 6 := by
      simp [delMetaLoadCode, delMetaWriteCode]
    rw [hb3, ← arithmeticAt_add_pc_zero hpc2, ← hlen,
      placed_arith_iterate _ delCopyCode _ 18 s2' (hs3 ▸ hh3), hlen, hs3]
  -- Frame helper showing s3.nm equals s.nm above 3*b.m except at slotIdx/hSlot1
  have hs3_above : ∀ addr, b.degHBase ≤ addr → s3.nm addr = s.nm addr := by
    intro addr ha
    rw [hnm3, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), show s2'.nm addr = s2.nm addr from rfl, hnm2,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), hnm1]
  -- Stage 4: delDegLinkCode (21 steps)
  let s3' : ArithmeticState := {s3 with pc := 0}
  have hs3_0 : s3'.nr 0 = 0 :=
    (hr20_3 0 (by omega)).trans ((hr20_2 0 (by omega)).trans hs1_0)
  have hs3_20 : s3'.nr 20 = idx := h20_3.trans h20_2
  have hs3_u : s3'.nm (b.edgeUBase + idx) = e.u := by
    rw [show s3'.nm _ = s3.nm _ from rfl, hs3_above _ (by omega)]; exact htab.2.1
  have hs3_v : s3'.nm (b.edgeVBase + idx) = e.v := by
    rw [show s3'.nm _ = s3.nm _ from rfl, hs3_above _ (by omega)]; exact htab.2.2.1
  have hs3_du : s3'.nm (b.degHBase + e.u) = (halves e.u).length := by
    rw [show s3'.nm _ = s3.nm _ from rfl, hs3_above _ (by omega)]; exact hinv.deg_eq e.u hu_bnd
  have hs3_dv : s3'.nm (b.degHBase + e.v) = (halves e.v).length := by
    rw [show s3'.nm _ = s3.nm _ from rfl, hs3_above _ (by omega)]; exact hinv.deg_eq e.v hv_bnd
  have hs3_103 : s3'.nr 103 = b.degHBase :=
    (hr40_3 103 (by omega)).trans ((hr40_2 103 (by omega)).trans ((hr40_1 103 (by omega)).trans hb.hdegH))
  have hs3_104 : s3'.nr 104 = b.headHBase :=
    (hr40_3 104 (by omega)).trans ((hr40_2 104 (by omega)).trans ((hr40_1 104 (by omega)).trans hb.hheadH))
  have hs3_105 : s3'.nr 105 = b.nextHBase :=
    (hr40_3 105 (by omega)).trans ((hr40_2 105 (by omega)).trans ((hr40_1 105 (by omega)).trans hb.hnextH))
  have hs3_106 : s3'.nr 106 = b.prevHBase :=
    (hr40_3 106 (by omega)).trans ((hr40_2 106 (by omega)).trans ((hr40_1 106 (by omega)).trans hb.hprevH))
  have hs3_108 : s3'.nr 108 = b.edgeUBase :=
    (hr40_3 108 (by omega)).trans ((hr40_2 108 (by omega)).trans ((hr40_1 108 (by omega)).trans hb.hedgeU))
  have hs3_109 : s3'.nr 109 = b.edgeVBase :=
    (hr40_3 109 (by omega)).trans ((hr40_2 109 (by omega)).trans ((hr40_1 109 (by omega)).trans hb.hedgeV))
  have hb4 : sampledDeleteKernel = placedArithBlock
      (delMetaLoadCode ++ delMetaWriteCode.map (relocateArithmetic 10) ++
        delCopyCode.map (relocateArithmetic 16))
      delDegLinkCode
      (halfUnlinkKernel.map (relocateArithmetic 55) ++
       delMidCode.map (relocateArithmetic 69) ++
       halfUnlinkKernel.map (relocateArithmetic 71)) := by
    simp [sampledDeleteKernel, placedArithBlock, delMetaLoadCode, delMetaWriteCode,
      delCopyCode, List.append_assoc]
  obtain ⟨s4, hs4, hpc4, hh4, hrm4, hrr4, hr20_4, hr40_4, hr100_4, h0_4, h23_4, h25_4, h26_4,
      h90_4, h91_4, h92_4, h93_4, hnm4⟩ :=
    delDegLinkCode_correct b s3' idx e.u e.v (halves e.u).length (halves e.v).length
      rfl hh3 huv hs3_0 hs3_103 hs3_104 hs3_105 hs3_106 hs3_108 hs3_109 hs3_20 h23_3
      hs3_u hs3_v hs3_du hs3_dv
  have hrun4 : (arithmeticStep sampledDeleteKernel)^[21] (arithmeticAt 16 s3) =
      arithmeticAt 34 s4 := by
    have hlen : (delMetaLoadCode ++ delMetaWriteCode.map (relocateArithmetic 10) ++
        delCopyCode.map (relocateArithmetic 16)).length = 16 + 18 := by
      simp [delMetaLoadCode, delMetaWriteCode, delCopyCode]
    rw [hb4, ← arithmeticAt_add_pc_zero hpc3, ← hlen,
      placed_arith_iterate _ delDegLinkCode _ 21 s3' (hs4 ▸ hh4), hlen, hs4]
  -- Stage 5: halfUnlinkKernel at (e.u, 2*idx + 1)
  let s4' : ArithmeticState := {s4 with pc := 0}
  have hmem_u : 2 * idx + 1 ∈ halves e.u :=
    (hinv.half_spec e.u hu_bnd (2 * idx + 1)).mpr ⟨idx, hmem, hidx, Or.inl ⟨rfl, rfl⟩⟩
  have hmem_v : 2 * idx + 2 ∈ halves e.v :=
    (hinv.half_spec e.v hv_bnd (2 * idx + 2)).mpr ⟨idx, hmem, hidx, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨Lu, Ru, hLuRu, hLuRu_erase⟩ := halfList_unlink_decompose (hinv.half_inv e.u hu_bnd).nodup hmem_u
  obtain ⟨Lv, Rv, hLvRv, hLvRv_erase⟩ := halfList_unlink_decompose (hinv.half_inv e.v hv_bnd).nodup hmem_v
  have hdisjHN_u : ∀ x < 2 * b.m + 1, b.headHBase + e.u ≠ b.nextHBase + x := fun x _ => by omega
  have hdisjHP_u : ∀ x < 2 * b.m + 1, b.headHBase + e.u ≠ b.prevHBase + x := fun x _ => by omega
  have hdisjNP : ∀ x < 2 * b.m + 1, ∀ y < 2 * b.m + 1, b.nextHBase + x ≠ b.prevHBase + y :=
    fun x _ y _ => by omega
  have helb_u : ∀ x ∈ Lu ++ (2 * idx + 1) :: Ru, x < 2 * b.m + 1 := fun x hx =>
    (sampledGraph_half_bound hinv hu_bnd (hLuRu ▸ hx)).2
  have hs4_half_u : HalfListInv s4'.nm (b.headHBase + e.u) b.nextHBase b.prevHBase
      (Lu ++ (2 * idx + 1) :: Ru) := by
    have heq_nm : ∀ addr, b.headHBase ≤ addr → s4'.nm addr = s.nm addr := by
      intro addr ha
      rw [show s4'.nm addr = s4.nm addr from rfl, hnm4,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), hs3_above addr (by omega)]
    have hi := hinv.half_inv e.u hu_bnd
    rw [hLuRu] at hi
    refine ⟨hi.nodup, hi.pos, ?_, ?_, ?_⟩
    · rw [heq_nm _ (by omega), hi.head_eq]
    · intro x hx; rw [heq_nm _ (by omega), hi.next_eq x hx]
    · intro x hx; rw [heq_nm _ (by omega), hi.prev_eq x hx]
  obtain ⟨k5, hk5, hpc5, hh5, hrm5, hr90_5, hrKeep5, hhalf5, _, _, hframe5⟩ :=
    halfUnlinkKernel_correct s4' (b.headHBase + e.u) b.nextHBase b.prevHBase (2 * idx + 1)
      (2 * b.m + 1) Lu Ru rfl hh4 h0_4 h90_4 h91_4 h92_4 h93_4 helb_u hs4_half_u
      hdisjHN_u hdisjHP_u hdisjNP
  set s5 := (arithmeticStep halfUnlinkKernel)^[k5] s4'
  change s5.pc = 14 at hpc5
  change s5.halted = false at hh5
  change s5.rm = s4'.rm at hrm5
  change ∀ r < 90, s5.nr r = s4'.nr r at hr90_5
  change ∀ r ∈ ([90, 91, 92, 93] : List ℕ), s5.nr r = s4'.nr r at hrKeep5
  change HalfListInv s5.nm (b.headHBase + e.u) b.nextHBase b.prevHBase (Lu ++ Ru) at hhalf5
  change ∀ addr, addr ≠ b.headHBase + e.u → addr ≠ b.nextHBase + (2 * idx + 1) →
    addr ≠ b.prevHBase + (2 * idx + 1) → addr ≠ b.nextHBase + Lu.getLastD 0 →
    addr ≠ b.prevHBase + Ru.headD 0 → s5.nm addr = s4'.nm addr at hframe5
  have hrr5 : s5.rr = s4'.rr :=
    iterate_rr_of_noRealReg halfUnlinkKernel (by decide) k5 s4'
  have hb5 : sampledDeleteKernel = placedArithBlock
      (delMetaLoadCode ++ delMetaWriteCode.map (relocateArithmetic 10) ++
        delCopyCode.map (relocateArithmetic 16) ++
        delDegLinkCode.map (relocateArithmetic 34))
      halfUnlinkKernel
      (delMidCode.map (relocateArithmetic 69) ++
       halfUnlinkKernel.map (relocateArithmetic 71)) := by
    simp [sampledDeleteKernel, placedArithBlock, delMetaLoadCode, delMetaWriteCode,
      delCopyCode, delDegLinkCode, List.append_assoc]
  have hr100_5 : ∀ r, 100 ≤ r → s5.nr r = s4'.nr r :=
    iterate_nr_ge100_of halfUnlinkKernel (by decide) k5 s4'
  have hrun5 : (arithmeticStep sampledDeleteKernel)^[k5] (arithmeticAt 34 s4) =
      arithmeticAt 55 s5 := by
    have hlen : (delMetaLoadCode ++ delMetaWriteCode.map (relocateArithmetic 10) ++
        delCopyCode.map (relocateArithmetic 16) ++
        delDegLinkCode.map (relocateArithmetic 34)).length = 34 + 21 := by
      simp [delMetaLoadCode, delMetaWriteCode, delCopyCode, delDegLinkCode]
    rw [hb5, ← arithmeticAt_add_pc_zero hpc4, ← hlen,
      placed_arith_iterate _ halfUnlinkKernel _ k5 s4' hh5, hlen]
  -- Stage 6: delMidCode (2 steps)
  let s5' : ArithmeticState := {s5 with pc := 0}
  have hs5_23 : s5'.nr 23 = 1 := (hr90_5 23 (by omega)).trans h23_4
  have hs5_25 : s5'.nr 25 = e.v := (hr90_5 25 (by omega)).trans h25_4
  have hs5_26 : s5'.nr 26 = b.headHBase := (hr90_5 26 (by omega)).trans h26_4
  have hs5_91 : s5'.nr 91 = b.nextHBase := (hrKeep5 91 (by decide)).trans h91_4
  have hs5_92 : s5'.nr 92 = b.prevHBase := (hrKeep5 92 (by decide)).trans h92_4
  have hs5_93 : s5'.nr 93 = 2 * idx + 1 := (hrKeep5 93 (by decide)).trans h93_4
  have hb6 : sampledDeleteKernel = placedArithBlock
      (delMetaLoadCode ++ delMetaWriteCode.map (relocateArithmetic 10) ++
        delCopyCode.map (relocateArithmetic 16) ++
        delDegLinkCode.map (relocateArithmetic 34) ++
        halfUnlinkKernel.map (relocateArithmetic 55))
      delMidCode
      (halfUnlinkKernel.map (relocateArithmetic 71)) := by
    simp [sampledDeleteKernel, placedArithBlock, delMetaLoadCode, delMetaWriteCode,
      delCopyCode, delDegLinkCode, halfUnlinkKernel, List.append_assoc]
  obtain ⟨s6, hs6, hpc6, hh6, hnm6, hrm6, hrr6, hr90_6, h90_6, h91_6, h92_6, h93_6⟩ :=
    delMidCode_correct s5' e.v b.headHBase (2 * idx + 1) rfl hh5 hs5_23 hs5_25 hs5_26 hs5_93
  have hr100_6 : ∀ r, 100 ≤ r → s6.nr r = s5'.nr r := fun r hr =>
    hs6 ▸ iterate_nr_ge100_of delMidCode (by decide) 2 s5' r hr
  have hrun6 : (arithmeticStep sampledDeleteKernel)^[2] (arithmeticAt 55 s5) =
      arithmeticAt 69 s6 := by
    have hlen : (delMetaLoadCode ++ delMetaWriteCode.map (relocateArithmetic 10) ++
        delCopyCode.map (relocateArithmetic 16) ++
        delDegLinkCode.map (relocateArithmetic 34) ++
        halfUnlinkKernel.map (relocateArithmetic 55)).length = 55 + 14 := by
      simp [delMetaLoadCode, delMetaWriteCode, delCopyCode, delDegLinkCode, halfUnlinkKernel]
    rw [hb6, ← arithmeticAt_add_pc_zero hpc5, ← hlen,
      placed_arith_iterate _ delMidCode _ 2 s5' (hs6 ▸ hh6), hlen, hs6]
  -- Stage 7: halfUnlinkKernel at (e.v, 2*idx + 2)
  let s6' : ArithmeticState := {s6 with pc := 0}
  have hs6_0 : s6'.nr 0 = 0 :=
    (hr90_6 0 (by omega)).trans ((hr90_5 0 (by omega)).trans h0_4)
  have hs6_91 : s6'.nr 91 = b.nextHBase := h91_6.trans hs5_91
  have hs6_92 : s6'.nr 92 = b.prevHBase := h92_6.trans hs5_92
  have hs6_93 : s6'.nr 93 = 2 * idx + 2 := by rw [show s6'.nr 93 = s6.nr 93 from rfl, h93_6]
  have hdisjHN_v : ∀ x < 2 * b.m + 1, b.headHBase + e.v ≠ b.nextHBase + x := fun x _ => by omega
  have hdisjHP_v : ∀ x < 2 * b.m + 1, b.headHBase + e.v ≠ b.prevHBase + x := fun x _ => by omega
  have helb_v : ∀ x ∈ Lv ++ (2 * idx + 2) :: Rv, x < 2 * b.m + 1 := fun x hx =>
    (sampledGraph_half_bound hinv hv_bnd (hLvRv ▸ hx)).2
  have hLu_lt : Lu.getLastD 0 < 2 * b.m + 1 := by
    cases hLu : Lu with
    | nil => simp
    | cons a as => exact helb_u _ (by rw [hLu]; exact List.mem_append_left _ (mem_getLastD_cons a as))
  have hRu_lt : Ru.headD 0 < 2 * b.m + 1 := by
    cases hRu : Ru with
    | nil => simp
    | cons a as => exact helb_u _ (by rw [hRu]; exact List.mem_append_right Lu (List.mem_cons_of_mem _ List.mem_cons_self))
  have hLv_lt : Lv.getLastD 0 < 2 * b.m + 1 := by
    cases hLv : Lv with
    | nil => simp
    | cons a as => exact helb_v _ (by rw [hLv]; exact List.mem_append_left _ (mem_getLastD_cons a as))
  have hRv_lt : Rv.headD 0 < 2 * b.m + 1 := by
    cases hRv : Rv with
    | nil => simp
    | cons a as => exact helb_v _ (by rw [hRv]; exact List.mem_append_right Lv (List.mem_cons_of_mem _ List.mem_cons_self))
  have hLu_ne_v : ∀ x ∈ halves e.v, x ≠ Lu.getLastD 0 := by
    intro x hx
    cases hLu : Lu with
    | nil => exact (sampledGraph_half_bound hinv hv_bnd hx).1.ne'
    | cons a as =>
      have hm1 : (a :: as).getLastD 0 ∈ halves e.u := by
        rw [← hLu]; exact hLuRu ▸ List.mem_append_left _ (by rw [hLu]; exact mem_getLastD_cons a as)
      exact fun hc => sampledGraph_halves_disjoint hinv hv_bnd hu_bnd huv.symm hx (hc ▸ hm1)
  have hRu_ne_v : ∀ x ∈ halves e.v, x ≠ Ru.headD 0 := by
    intro x hx
    cases hRu : Ru with
    | nil => exact (sampledGraph_half_bound hinv hv_bnd hx).1.ne'
    | cons a as =>
      have hm1 : (a :: as).headD 0 ∈ halves e.u := by
        rw [← hRu]; exact hLuRu ▸ List.mem_append_right Lu (List.mem_cons_of_mem _ (by rw [hRu]; exact List.mem_cons_self))
      exact fun hc => sampledGraph_halves_disjoint hinv hv_bnd hu_bnd huv.symm hx (hc ▸ hm1)
  have hs6_half_v : HalfListInv s6'.nm (b.headHBase + e.v) b.nextHBase b.prevHBase
      (Lv ++ (2 * idx + 2) :: Rv) := by
    have heq_nm : ∀ addr, (addr = b.headHBase + e.v ∨
        (∃ x ∈ halves e.v, addr = b.nextHBase + x) ∨
        (∃ x ∈ halves e.v, addr = b.prevHBase + x)) → s6'.nm addr = s.nm addr := by
      intro addr ha
      have hxb : ∀ x ∈ halves e.v, x < 2 * b.m + 1 := fun x hx =>
        (sampledGraph_half_bound hinv hv_bnd hx).2
      have hne_21 : ∀ x ∈ halves e.v, x ≠ 2 * idx + 1 := fun x hx => by
        intro hc
        exact sampledGraph_halves_disjoint hinv hv_bnd hu_bnd huv.symm hx (hc ▸ hmem_u)
      have hbnd_addr : addr = b.headHBase + e.v ∨
          (∃ x ∈ halves e.v, x < 2 * b.m + 1 ∧ addr = b.nextHBase + x) ∨
          (∃ x ∈ halves e.v, x < 2 * b.m + 1 ∧ addr = b.prevHBase + x) := by
        rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨x, hx, hxb x hx, rfl⟩)
        · exact Or.inr (Or.inr ⟨x, hx, hxb x hx, rfl⟩)
      rw [show s6'.nm addr = s6.nm addr from rfl, hnm6, hframe5 addr
        (by rcases hbnd_addr with rfl | ⟨x, _, _, rfl⟩ | ⟨x, _, _, rfl⟩ <;> omega)
        (by rcases hbnd_addr with rfl | ⟨x, hx, _, rfl⟩ | ⟨x, _, _, rfl⟩
            · omega
            · exact fun hc => hne_21 x hx (by omega)
            · omega)
        (by rcases hbnd_addr with rfl | ⟨x, _, _, rfl⟩ | ⟨x, hx, _, rfl⟩
            · omega
            · omega
            · exact fun hc => hne_21 x hx (by omega))
        (by rcases hbnd_addr with rfl | ⟨x, hx, hlt, rfl⟩ | ⟨x, _, hlt, rfl⟩
            · omega
            · exact fun hc => hLu_ne_v x hx (by omega)
            · have := hLu_lt; omega)
        (by rcases hbnd_addr with rfl | ⟨x, _, hlt, rfl⟩ | ⟨x, hx, hlt, rfl⟩
            · omega
            · have := hRu_lt; omega
            · exact fun hc => hRu_ne_v x hx (by omega))]
      rw [show s4'.nm addr = s4.nm addr from rfl, hnm4,
        Function.update_of_ne (by rcases hbnd_addr with rfl | ⟨x, _, _, rfl⟩ | ⟨x, _, _, rfl⟩ <;> omega),
        Function.update_of_ne (by rcases hbnd_addr with rfl | ⟨x, _, _, rfl⟩ | ⟨x, _, _, rfl⟩ <;> omega),
        hs3_above addr (by rcases hbnd_addr with rfl | ⟨x, _, _, rfl⟩ | ⟨x, _, _, rfl⟩ <;> omega)]
    have hi := hinv.half_inv e.v hv_bnd
    rw [hLvRv] at hi
    refine ⟨hi.nodup, hi.pos, ?_, ?_, ?_⟩
    · rw [heq_nm _ (Or.inl rfl), hi.head_eq]
    · intro x hx; rw [heq_nm _ (Or.inr (Or.inl ⟨x, hLvRv ▸ hx, rfl⟩)), hi.next_eq x (hLvRv ▸ hx)]
    · intro x hx; rw [heq_nm _ (Or.inr (Or.inr ⟨x, hLvRv ▸ hx, rfl⟩)), hi.prev_eq x (hLvRv ▸ hx)]
  obtain ⟨k7, hk7, hpc7, hh7, hrm7, hr90_7, _, hhalf7, _, _, hframe7⟩ :=
    halfUnlinkKernel_correct s6' (b.headHBase + e.v) b.nextHBase b.prevHBase (2 * idx + 2)
      (2 * b.m + 1) Lv Rv rfl hh6 hs6_0 h90_6 hs6_91 hs6_92 hs6_93 helb_v hs6_half_v
      hdisjHN_v hdisjHP_v hdisjNP
  set s7 := (arithmeticStep halfUnlinkKernel)^[k7] s6'
  change s7.pc = 14 at hpc7
  change s7.halted = false at hh7
  change s7.rm = s6'.rm at hrm7
  change ∀ r < 90, s7.nr r = s6'.nr r at hr90_7
  change HalfListInv s7.nm (b.headHBase + e.v) b.nextHBase b.prevHBase (Lv ++ Rv) at hhalf7
  change ∀ addr, addr ≠ b.headHBase + e.v → addr ≠ b.nextHBase + (2 * idx + 2) →
    addr ≠ b.prevHBase + (2 * idx + 2) → addr ≠ b.nextHBase + Lv.getLastD 0 →
    addr ≠ b.prevHBase + Rv.headD 0 → s7.nm addr = s6'.nm addr at hframe7
  have hrr7 : s7.rr = s6'.rr :=
    iterate_rr_of_noRealReg halfUnlinkKernel (by decide) k7 s6'
  have hb7 : sampledDeleteKernel = placedArithBlock
      (delMetaLoadCode ++ delMetaWriteCode.map (relocateArithmetic 10) ++
        delCopyCode.map (relocateArithmetic 16) ++
        delDegLinkCode.map (relocateArithmetic 34) ++
        halfUnlinkKernel.map (relocateArithmetic 55) ++
        delMidCode.map (relocateArithmetic 69))
      halfUnlinkKernel [] := by
    simp [sampledDeleteKernel, placedArithBlock, delMetaLoadCode, delMetaWriteCode,
      delCopyCode, delDegLinkCode, halfUnlinkKernel, delMidCode, List.append_assoc]
  have hr100_7 : ∀ r, 100 ≤ r → s7.nr r = s6'.nr r :=
    iterate_nr_ge100_of halfUnlinkKernel (by decide) k7 s6'
  have hrun7 : (arithmeticStep sampledDeleteKernel)^[k7] (arithmeticAt 69 s6) =
      arithmeticAt 71 s7 := by
    have hlen : (delMetaLoadCode ++ delMetaWriteCode.map (relocateArithmetic 10) ++
        delCopyCode.map (relocateArithmetic 16) ++
        delDegLinkCode.map (relocateArithmetic 34) ++
        halfUnlinkKernel.map (relocateArithmetic 55) ++
        delMidCode.map (relocateArithmetic 69)).length = 69 + 2 := by
      simp [delMetaLoadCode, delMetaWriteCode, delCopyCode, delDegLinkCode, halfUnlinkKernel,
        delMidCode]
    rw [hb7, ← arithmeticAt_add_pc_zero hpc6, ← hlen,
      placed_arith_iterate _ halfUnlinkKernel [] k7 s6' hh7, hlen]
  -- Combine all 7 stages
  refine ⟨k7 + (2 + (k5 + (21 + (18 + (6 + 10))))), by omega, hole, hhole, hHhole, ?_⟩
  have hcomp : (arithmeticStep sampledDeleteKernel)^[k7 + (2 + (k5 + (21 + (18 + (6 + 10)))))] s =
      arithmeticAt 71 s7 := by
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      hrun1, hrun2, hrun3, hrun4, hrun5, hrun6, hrun7]
  rw [hcomp]
  dsimp only
  have hrm_final : s7.rm = Function.update s.rm hole (s.rm tail) := by
    rw [hrm7, hrm6, hrm5, hrm4, hrm3, hrm2, hrm1]
  have hrr_lo_final : ∀ r < 21, s7.rr r = s.rr r := fun r hr => by
    rw [hrr7, show s6'.rr r = s6.rr r from rfl, hrr6, show s5'.rr r = s5.rr r from rfl, hrr5,
      show s4'.rr r = s4.rr r from rfl, hrr4, show s3'.rr r = s3.rr r from rfl,
      hrr_lo3 r hr, show s2'.rr r = s2.rr r from rfl, hrr2,
      show s1'.rr r = s1.rr r from rfl, hrr1]
  have hrr_hi_final : ∀ r, 22 ≤ r → s7.rr r = s.rr r := fun r hr => by
    rw [hrr7, show s6'.rr r = s6.rr r from rfl, hrr6, show s5'.rr r = s5.rr r from rfl, hrr5,
      show s4'.rr r = s4.rr r from rfl, hrr4, show s3'.rr r = s3.rr r from rfl,
      hrr_hi3 r hr, show s2'.rr r = s2.rr r from rfl, hrr2,
      show s1'.rr r = s1.rr r from rfl, hrr1]
  have hs7_eq_s3 : ∀ addr,
      addr ≠ b.degHBase + e.u → addr ≠ b.degHBase + e.v →
      addr ≠ b.headHBase + e.u → addr ≠ b.headHBase + e.v →
      addr ≠ b.nextHBase + (2 * idx + 1) → addr ≠ b.nextHBase + (2 * idx + 2) →
      addr ≠ b.prevHBase + (2 * idx + 1) → addr ≠ b.prevHBase + (2 * idx + 2) →
      addr ≠ b.nextHBase + Lu.getLastD 0 → addr ≠ b.prevHBase + Ru.headD 0 →
      addr ≠ b.nextHBase + Lv.getLastD 0 → addr ≠ b.prevHBase + Rv.headD 0 →
      s7.nm addr = s3.nm addr := by
    intro addr a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    rw [hframe7 addr a4 a6 a8 a11 a12, hnm6, hframe5 addr a3 a5 a7 a9 a10, hnm4,
      Function.update_of_ne a2, Function.update_of_ne a1]
  have h_s3_below : ∀ addr, addr < b.hSlot1Base + b.m → s7.nm addr = s3.nm addr := by
    intro addr ha
    have ha_deg : addr < b.degHBase := lt_of_lt_of_le ha hd_degH
    have ha_hd : addr < b.headHBase := lt_of_lt_of_le ha_deg (le_trans (Nat.le_add_right _ _) hd_headH)
    have ha_nx : addr < b.nextHBase := lt_of_lt_of_le ha_hd (le_trans (Nat.le_add_right _ _) hd_nextH)
    have ha_pv : addr < b.prevHBase := lt_of_lt_of_le ha_nx (le_trans (Nat.le_add_right _ _) hd_prevH)
    exact hs7_eq_s3 addr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h_s3_above : ∀ addr, b.edgeIdBase ≤ addr → s7.nm addr = s.nm addr := by
    intro addr ha
    have ha_pv : b.prevHBase + (2 * b.m + 1) ≤ addr := le_trans hd_edgeId ha
    have ha_nx : b.nextHBase + (2 * b.m + 1) ≤ addr :=
      le_trans (le_trans hd_prevH (Nat.le_add_right _ _)) ha_pv
    have ha_hd : b.headHBase + b.n ≤ addr :=
      le_trans (le_trans hd_nextH (Nat.le_add_right _ _)) ha_nx
    have ha_deg : b.degHBase + b.n ≤ addr :=
      le_trans (le_trans hd_headH (Nat.le_add_right _ _)) ha_hd
    have h21_lt : 2 * idx + 1 < 2 * b.m + 1 := by have := hidx_m; omega
    have h22_lt : 2 * idx + 2 < 2 * b.m + 1 := by have := hidx_m; omega
    have h_du : addr ≠ b.degHBase + e.u := Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hu_bnd _) ha_deg)
    have h_dv : addr ≠ b.degHBase + e.v := Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hv_bnd _) ha_deg)
    have h_hu : addr ≠ b.headHBase + e.u := Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hu_bnd _) ha_hd)
    have h_hv : addr ≠ b.headHBase + e.v := Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hv_bnd _) ha_hd)
    have h_nx_ne : ∀ x < 2 * b.m + 1, addr ≠ b.nextHBase + x := fun x hx =>
      Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hx _) ha_nx)
    have h_pv_ne : ∀ x < 2 * b.m + 1, addr ≠ b.prevHBase + x := fun x hx =>
      Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hx _) ha_pv)
    rw [hs7_eq_s3 addr h_du h_dv h_hu h_hv
      (h_nx_ne _ h21_lt) (h_nx_ne _ h22_lt) (h_pv_ne _ h21_lt) (h_pv_ne _ h22_lt)
      (h_nx_ne _ hLu_lt) (h_pv_ne _ hRu_lt) (h_nx_ne _ hLv_lt) (h_pv_ne _ hRv_lt)]
    exact hs3_above addr (le_trans (Nat.le_add_right b.degHBase b.n) ha_deg)
  refine ⟨by simp [arithmeticAt, hpc7], hh7, fun r hr => ?_, fun r hr1 hr2 => ?_, fun r hr => ?_,
      hrr_lo_final, hrr_hi_final, h_s3_above, fun addr ha => ?_, ?_⟩
  · exact (hr90_7 r (by omega)).trans ((hr90_6 r (by omega)).trans
      ((hr90_5 r (by omega)).trans ((hr20_4 r hr).trans ((hr20_3 r hr).trans
      ((hr20_2 r hr).trans (hr20_1 r hr))))))
  · exact (hr90_7 r (by omega)).trans ((hr90_6 r (by omega)).trans
      ((hr90_5 r hr2).trans ((hr40_4 r hr1 hr2).trans ((hr40_3 r hr1).trans
      ((hr40_2 r hr1).trans (hr40_1 r hr1))))))
  · change s7.nr r = s.nr r
    exact (hr100_7 r hr).trans ((hr100_6 r hr).trans ((hr100_5 r hr).trans
      ((hr100_4 r hr).trans ((hr40_3 r (by omega)).trans ((hr40_2 r (by omega)).trans (hr40_1 r (by omega)))))))
  · change s7.rm addr = s.rm addr
    rw [hrm_final, Function.update_of_ne (by omega)]
  · change SampledGraphInv b G (swapPopAt H hole)
      (Function.update (Function.update halves e.u ((halves e.u).erase (2 * idx + 1)))
        e.v ((halves e.v).erase (2 * idx + 2)))
      w s7.nm s7.rm
    refine ⟨hinv.validG, hinv.gm, swapPopAt_nodup H hinv.nodupH hole hhole, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- memG
    · intro x hx
      rw [swapPopAt_mem_iff H hinv.nodupH hole hhole] at hx
      exact hinv.memG x (List.mem_of_mem_erase hx)
    -- len_eq
    · have h0_lt : 0 < b.hSlot1Base + b.m := by
        have := hd_SlotIdx; have := hd_hSlot1; omega
      rw [h_s3_below 0 h0_lt, hnm3,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), show s2'.nm 0 = s2.nm 0 from rfl, hnm2,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
      simp [swapPopAt_length, tail]
    -- slot_eq
    · intro k hk
      rw [swapPopAt_length] at hk
      rw [swapPopAt_getElem H hole k hk]
      have hslot_lt : b.slotIdxBase + k < b.hSlot1Base + b.m := by
        have := hd_hSlot1; omega
      rw [h_s3_below (b.slotIdxBase + k) hslot_lt, hnm3,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), show s2'.nm _ = s2.nm _ from rfl, hnm2,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      by_cases hkh : k = hole
      · subst hkh
        rw [Function.update_self]
        simp [List.getD_eq_getElem?_getD, tail, movedIdx, hHpos]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          show s1'.nm _ = s1.nm _ from rfl, hnm1]
        have hkL : k < H.length := by omega
        simp only [if_neg hkh, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL, Option.getD_some]
        exact hinv.slot_eq k hkL
    -- hSlot1_in
    · intro k hk
      rw [swapPopAt_length] at hk
      rw [swapPopAt_getElem H hole k hk]
      have hlt : (if k = hole then H.length - 1 else k) < H.length := by split <;> omega
      have hne_hole : (if k = hole then H.length - 1 else k) ≠ hole := by
        split <;> omega
      have h_el_ne : H.getD (if k = hole then H.length - 1 else k) 0 ≠ idx := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        intro hc
        have := (List.Nodup.getElem_inj_iff hinv.nodupH).mp (hc.trans hHhole.symm)
        exact hne_hole this
      have h_el_m : H.getD (if k = hole then H.length - 1 else k) 0 < b.m := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact lt_of_lt_of_le (hinv.memG _ (List.getElem_mem hlt)) hgm
      rw [h_s3_below _ (Nat.add_lt_add_left h_el_m _), hnm3,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), show s2'.nm _ = s2.nm _ from rfl, hnm2,
        Function.update_of_ne (by omega :
          b.hSlot1Base + H.getD (if k = hole then H.length - 1 else k) 0 ≠ b.hSlot1Base + idx)]
      by_cases hkh : k = hole
      · subst hkh
        have htail_lt : H.length - 1 < H.length := by omega
        simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htail_lt,
          Option.getD_some]
        rw [show H[H.length - 1] = movedIdx from rfl, Function.update_self]
      · have hk_len : k < H.length := by omega
        simp only [if_neg hkh, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_len,
          Option.getD_some]
        have h_el_idx : H[k] ≠ idx := by
          simpa [List.getD_eq_getElem?_getD, hk_len, hkh] using h_el_ne
        have h_el_moved : H[k] ≠ movedIdx := by
          intro hc
          have := (List.Nodup.getElem_inj_iff hinv.nodupH).mp hc
          exact absurd this (by omega)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), show s1'.nm _ = s1.nm _ from rfl, hnm1]
        exact hinv.hSlot1_in k hk_len
    -- hSlot1_out
    · intro j hj hjn
      have hjm : j < b.m := lt_of_lt_of_le hj hgm
      rw [swapPopAt_mem_iff H hinv.nodupH hole hhole, hHhole, List.Nodup.mem_erase_iff hinv.nodupH,
        not_and_or, not_not] at hjn
      rw [h_s3_below _ (Nat.add_lt_add_left hjm _), hnm3,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), show s2'.nm _ = s2.nm _ from rfl, hnm2]
      rcases hjn with rfl | hjH
      · rw [Function.update_self]
      · have hj_ne_idx : j ≠ idx := fun hc => hjH (hc ▸ hmem)
        have hj_ne_moved : j ≠ movedIdx := fun hc => hjH (hc ▸ List.getElem_mem (by omega))
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          show s1'.nm _ = s1.nm _ from rfl, hnm1]
        exact hinv.hSlot1_out j hj hjH
    -- out_edge
    · intro k hk
      rw [swapPopAt_length] at hk
      have h_get : (swapPopAt H hole)[k]'(by rw [swapPopAt_length]; exact hk) =
          H[if k = hole then tail else k]'(by split <;> omega) := by
        rw [swapPopAt_getElem H hole k hk]
        have hlt : (if k = hole then tail else k) < H.length := by split <;> omega
        simp [List.getD_eq_getElem?_getD, hlt, tail]
      simp only [h_get]
      have ho := hinv.out_edge (if k = hole then tail else k) (by split <;> omega)
      dsimp only at ho ⊢
      have hk1_lt : 3 * k + 1 < b.hSlot1Base + b.m := by
        have := hd_SlotIdx; have := hd_hSlot1; omega
      have hk2_lt : 3 * k + 2 < b.hSlot1Base + b.m := by
        have := hd_SlotIdx; have := hd_hSlot1; omega
      have hk3_lt : 3 * k + 3 < b.hSlot1Base + b.m := by
        have := hd_SlotIdx; have := hd_hSlot1; omega
      rw [h_s3_below (3 * k + 1) hk1_lt, h_s3_below (3 * k + 2) hk2_lt,
        h_s3_below (3 * k + 3) hk3_lt, hrm_final]
      by_cases hkh : k = hole
      · subst hkh
        simp only [↓reduceIte] at ho ⊢
        have hnm_tail1 : s2'.nm (3 * tail + 1) = s.nm (3 * tail + 1) := by
          rw [show s2'.nm _ = s2.nm _ from rfl, hnm2,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            show s1'.nm _ = s1.nm _ from rfl, hnm1]
        have hnm_tail2 : s2'.nm (3 * tail + 2) = s.nm (3 * tail + 2) := by
          rw [show s2'.nm _ = s2.nm _ from rfl, hnm2,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            show s1'.nm _ = s1.nm _ from rfl, hnm1]
        have hnm_tail3 : s2'.nm (3 * tail + 3) = s.nm (3 * tail + 3) := by
          rw [show s2'.nm _ = s2.nm _ from rfl, hnm2,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            show s1'.nm _ = s1.nm _ from rfl, hnm1]
        have hrm_tail : s2'.rm tail = s.rm tail := by
          rw [show s2'.rm _ = s2.rm _ from rfl, hrm2, show s1'.rm _ = s1.rm _ from rfl, hrm1]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [congrFun hnm3 _, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self, hnm_tail1, ho.1]
        · rw [congrFun hnm3 _, Function.update_of_ne (by omega), Function.update_self, hnm_tail2, ho.2.1]
        · rw [congrFun hnm3 _, Function.update_self, hnm_tail3, ho.2.2.1]
        · rw [Function.update_self, ho.2.2.2]
      · simp only [if_neg hkh] at ho ⊢
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [congrFun hnm3 _, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), show s2'.nm _ = s2.nm _ from rfl, hnm2,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            show s1'.nm _ = s1.nm _ from rfl, hnm1, ho.1]
        · rw [congrFun hnm3 _, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), show s2'.nm _ = s2.nm _ from rfl, hnm2,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            show s1'.nm _ = s1.nm _ from rfl, hnm1, ho.2.1]
        · rw [congrFun hnm3 _, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), show s2'.nm _ = s2.nm _ from rfl, hnm2,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            show s1'.nm _ = s1.nm _ from rfl, hnm1, ho.2.2.1]
        · rw [Function.update_of_ne (by omega), ho.2.2.2]
    -- edge_tables
    · intro j hj
      rw [h_s3_above _ (by omega), h_s3_above _ (by omega), h_s3_above _ (by omega),
        h_s3_above _ (by omega), h_s3_above _ (by omega)]
      exact hinv.edge_tables j hj
    -- deg_eq
    · intro wv hwv
      by_cases hwu : wv = e.u
      · subst wv
        have hdeg_pv : b.degHBase + b.n ≤ b.prevHBase := by
          have := hd_headH; have := hd_nextH; have := hd_prevH; omega
        have heq_deg : s7.nm (b.degHBase + e.u) = s4.nm (b.degHBase + e.u) := by
          rw [hframe7 _ (by omega) (by omega) (by omega) (by omega) (by omega),
            show s6'.nm _ = s6.nm _ from rfl, hnm6,
            show s5'.nm _ = s5.nm _ from rfl,
            hframe5 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
        rw [heq_deg, show s4'.nm _ = s4.nm _ from rfl, hnm4, Function.update_of_ne (by omega), Function.update_self,
          Function.update_of_ne huv, Function.update_self, List.length_erase_of_mem hmem_u]
      · by_cases hwv_eq : wv = e.v
        · subst wv
          have hdeg_pv : b.degHBase + b.n ≤ b.prevHBase := by
            have := hd_headH; have := hd_nextH; have := hd_prevH; omega
          have heq_deg : s7.nm (b.degHBase + e.v) = s4.nm (b.degHBase + e.v) := by
            rw [hframe7 _ (by omega) (by omega) (by omega) (by omega) (by omega),
              show s6'.nm _ = s6.nm _ from rfl, hnm6,
              show s5'.nm _ = s5.nm _ from rfl,
              hframe5 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
          rw [heq_deg, show s4'.nm _ = s4.nm _ from rfl, hnm4, Function.update_self, Function.update_self,
            List.length_erase_of_mem hmem_v]
        · have hdeg_pv : b.degHBase + b.n ≤ b.prevHBase := by
            have := hd_headH; have := hd_nextH; have := hd_prevH; omega
          rw [hs7_eq_s3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            hs3_above _ (by omega), Function.update_of_ne hwv_eq, Function.update_of_ne hwu]
          exact hinv.deg_eq wv hwv
    -- half_inv
    · intro wv hwv
      by_cases hwu : wv = e.u
      · subst wv
        rw [Function.update_of_ne huv, Function.update_self, ← hLuRu_erase]
        have h_u_frame : ∀ addr,
            (addr = b.headHBase + e.u ∨
             (∃ x ∈ Lu ++ Ru, addr = b.nextHBase + x) ∨
             (∃ x ∈ Lu ++ Ru, addr = b.prevHBase + x)) →
            s7.nm addr = s5.nm addr := by
          intro addr ha
          have hsub_u : ∀ x ∈ Lu ++ Ru, x ∈ halves e.u := fun x hx =>
            hLuRu ▸ (List.Sublist.append_left (List.sublist_cons_self _ _) Lu).subset hx
          have hxb : ∀ x ∈ Lu ++ Ru, x < 2 * b.m + 1 := fun x hx =>
            (sampledGraph_half_bound hinv hu_bnd (hsub_u x hx)).2
          have hne_22 : ∀ x ∈ Lu ++ Ru, x ≠ 2 * idx + 2 := fun x hx hc =>
            sampledGraph_halves_disjoint hinv hu_bnd hv_bnd huv (hsub_u x hx) (hc ▸ hmem_v)
          have hne_Lv : ∀ x ∈ Lu ++ Ru, x ≠ Lv.getLastD 0 := fun x hx => by
            cases hLv : Lv with
            | nil => exact (sampledGraph_half_bound hinv hu_bnd (hsub_u x hx)).1.ne'
            | cons a as =>
              have hm2 : (a :: as).getLastD 0 ∈ halves e.v := by
                rw [← hLv]; exact hLvRv ▸ List.mem_append_left _ (by rw [hLv]; exact mem_getLastD_cons a as)
              exact fun hc => sampledGraph_halves_disjoint hinv hu_bnd hv_bnd huv (hsub_u x hx) (hc ▸ hm2)
          have hne_Rv : ∀ x ∈ Lu ++ Ru, x ≠ Rv.headD 0 := fun x hx => by
            cases hRv : Rv with
            | nil => exact (sampledGraph_half_bound hinv hu_bnd (hsub_u x hx)).1.ne'
            | cons a as =>
              have hm2 : (a :: as).headD 0 ∈ halves e.v := by
                rw [← hRv]; exact hLvRv ▸ List.mem_append_right Lv (List.mem_cons_of_mem _ (by rw [hRv]; exact List.mem_cons_self))
              exact fun hc => sampledGraph_halves_disjoint hinv hu_bnd hv_bnd huv (hsub_u x hx) (hc ▸ hm2)
          rw [hframe7 addr]
          · rw [show s6'.nm addr = s6.nm addr from rfl, hnm6]
          · rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
              (have := hxb x hx; omega); (have := hxb x hx; omega)]
          · rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
              exact fun hc => hne_22 x hx (by omega); exact fun hc => (by have := hxb x hx; omega)]
          · rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
              exact fun hc => (by have := hxb x hx; omega); exact fun hc => hne_22 x hx (by omega)]
          · rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
              exact fun hc => hne_Lv x hx (by omega); exact fun hc => (by have := hxb x hx; have := hLv_lt; omega)]
          · rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
              exact fun hc => (by have := hxb x hx; have := hRv_lt; omega); exact fun hc => hne_Rv x hx (by omega)]
        refine ⟨hhalf5.nodup, hhalf5.pos, ?_, ?_, ?_⟩
        · rw [h_u_frame _ (Or.inl rfl), hhalf5.head_eq]
        · intro x hx; rw [h_u_frame _ (Or.inr (Or.inl ⟨x, hx, rfl⟩)), hhalf5.next_eq x hx]
        · intro x hx; rw [h_u_frame _ (Or.inr (Or.inr ⟨x, hx, rfl⟩)), hhalf5.prev_eq x hx]
      · by_cases hwv_eq : wv = e.v
        · subst wv; rw [Function.update_self, ← hLvRv_erase]; exact hhalf7
        · rw [Function.update_of_ne hwv_eq, Function.update_of_ne hwu]
          have heq_w : ∀ addr, (addr = b.headHBase + wv ∨
              (∃ x ∈ halves wv, addr = b.nextHBase + x) ∨
              (∃ x ∈ halves wv, addr = b.prevHBase + x)) → s7.nm addr = s.nm addr := by
            intro addr ha
            have hxb : ∀ x ∈ halves wv, x < 2 * b.m + 1 := fun x hx =>
              (sampledGraph_half_bound hinv hwv hx).2
            have hne_21 : ∀ x ∈ halves wv, x ≠ 2 * idx + 1 := fun x hx hc =>
              sampledGraph_halves_disjoint hinv hwv hu_bnd hwu hx (hc ▸ hmem_u)
            have hne_22 : ∀ x ∈ halves wv, x ≠ 2 * idx + 2 := fun x hx hc =>
              sampledGraph_halves_disjoint hinv hwv hv_bnd hwv_eq hx (hc ▸ hmem_v)
            have hne_Lu : ∀ x ∈ halves wv, x ≠ Lu.getLastD 0 := fun x hx => by
              cases hLu : Lu with
              | nil => exact (sampledGraph_half_bound hinv hwv hx).1.ne'
              | cons a as =>
                have hm1 : (a :: as).getLastD 0 ∈ halves e.u := by
                  rw [← hLu]; exact hLuRu ▸ List.mem_append_left _ (by rw [hLu]; exact mem_getLastD_cons a as)
                exact fun hc => sampledGraph_halves_disjoint hinv hwv hu_bnd hwu hx (hc ▸ hm1)
            have hne_Ru : ∀ x ∈ halves wv, x ≠ Ru.headD 0 := fun x hx => by
              cases hRu : Ru with
              | nil => exact (sampledGraph_half_bound hinv hwv hx).1.ne'
              | cons a as =>
                have hm1 : (a :: as).headD 0 ∈ halves e.u := by
                  rw [← hRu]; exact hLuRu ▸ List.mem_append_right Lu (List.mem_cons_of_mem _ (by rw [hRu]; exact List.mem_cons_self))
                exact fun hc => sampledGraph_halves_disjoint hinv hwv hu_bnd hwu hx (hc ▸ hm1)
            have hne_Lv : ∀ x ∈ halves wv, x ≠ Lv.getLastD 0 := fun x hx => by
              cases hLv : Lv with
              | nil => exact (sampledGraph_half_bound hinv hwv hx).1.ne'
              | cons a as =>
                have hm2 : (a :: as).getLastD 0 ∈ halves e.v := by
                  rw [← hLv]; exact hLvRv ▸ List.mem_append_left _ (by rw [hLv]; exact mem_getLastD_cons a as)
                exact fun hc => sampledGraph_halves_disjoint hinv hwv hv_bnd hwv_eq hx (hc ▸ hm2)
            have hne_Rv : ∀ x ∈ halves wv, x ≠ Rv.headD 0 := fun x hx => by
              cases hRv : Rv with
              | nil => exact (sampledGraph_half_bound hinv hwv hx).1.ne'
              | cons a as =>
                have hm2 : (a :: as).headD 0 ∈ halves e.v := by
                  rw [← hRv]; exact hLvRv ▸ List.mem_append_right Lv (List.mem_cons_of_mem _ (by rw [hRv]; exact List.mem_cons_self))
                exact fun hc => sampledGraph_halves_disjoint hinv hwv hv_bnd hwv_eq hx (hc ▸ hm2)
            have h_gt_deg : b.degHBase + b.n ≤ addr := by
              rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
              · exact le_trans hd_headH (Nat.le_add_right _ _)
              · have := hxb x hx; exact le_trans hd_headH (le_trans (Nat.le_add_right _ _) (le_trans hd_nextH (Nat.le_add_right _ _)))
              · have := hxb x hx; exact le_trans hd_headH (le_trans (Nat.le_add_right _ _) (le_trans hd_nextH (le_trans (Nat.le_add_right _ _) (le_trans hd_prevH (Nat.le_add_right _ _)))))
            rw [hs7_eq_s3 addr (by omega) (by omega)
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega; (have := hxb x hx; omega); (have := hxb x hx; omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega; (have := hxb x hx; omega); (have := hxb x hx; omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
                exact fun hc => hne_21 x hx (by omega); exact fun hc => (by have := hxb x hx; omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
                exact fun hc => hne_22 x hx (by omega); exact fun hc => (by have := hxb x hx; omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
                exact fun hc => (by have := hxb x hx; omega); exact fun hc => hne_21 x hx (by omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
                exact fun hc => (by have := hxb x hx; omega); exact fun hc => hne_22 x hx (by omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
                exact fun hc => hne_Lu x hx (by omega); exact fun hc => (by have := hxb x hx; have := hLu_lt; omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
                exact fun hc => (by have := hxb x hx; have := hRu_lt; omega); exact fun hc => hne_Ru x hx (by omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
                exact fun hc => hne_Lv x hx (by omega); exact fun hc => (by have := hxb x hx; have := hLv_lt; omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
                exact fun hc => (by have := hxb x hx; have := hRv_lt; omega); exact fun hc => hne_Rv x hx (by omega)])]
            exact hs3_above addr (le_trans (Nat.le_add_right _ _) h_gt_deg)
          have hi := hinv.half_inv wv hwv
          refine ⟨hi.nodup, hi.pos, ?_, ?_, ?_⟩
          · rw [heq_w _ (Or.inl rfl), hi.head_eq]
          · intro x hx; rw [heq_w _ (Or.inr (Or.inl ⟨x, hx, rfl⟩)), hi.next_eq x hx]
          · intro x hx; rw [heq_w _ (Or.inr (Or.inr ⟨x, hx, rfl⟩)), hi.prev_eq x hx]
    -- half_spec
    · intro wv hwv h
      rw [validHalfFor_swapPop_eq hinv.nodupH hhole, hHhole]
      by_cases hwu : wv = e.u
      · subst wv
        rw [Function.update_of_ne huv, Function.update_self,
          List.Nodup.mem_erase_iff (hinv.half_inv e.u hu_bnd).nodup, hinv.half_spec e.u hu_bnd]
        constructor
        · rintro ⟨hne, ⟨i, hi, hlt, hp⟩⟩
          refine ⟨i, (List.Nodup.mem_erase_iff hinv.nodupH).mpr ⟨?_, hi⟩, hlt, hp⟩
          intro hc; subst hc
          rcases hp with ⟨rfl, _⟩ | ⟨rfl, h2⟩
          · exact hne rfl
          · exact absurd h2 huv.symm
        · rintro ⟨i, hi, hlt, ⟨rfl, h1⟩ | ⟨rfl, h2⟩⟩
          · rw [List.Nodup.mem_erase_iff hinv.nodupH] at hi
            exact ⟨by have := hi.1; omega, ⟨i, hi.2, hlt, Or.inl ⟨rfl, h1⟩⟩⟩
          · rw [List.Nodup.mem_erase_iff hinv.nodupH] at hi
            exact ⟨by have := hi.1; omega, ⟨i, hi.2, hlt, Or.inr ⟨rfl, h2⟩⟩⟩
      · by_cases hwv_eq : wv = e.v
        · subst wv
          rw [Function.update_self,
            List.Nodup.mem_erase_iff (hinv.half_inv e.v hv_bnd).nodup, hinv.half_spec e.v hv_bnd]
          constructor
          · rintro ⟨hne, ⟨i, hi, hlt, hp⟩⟩
            refine ⟨i, (List.Nodup.mem_erase_iff hinv.nodupH).mpr ⟨?_, hi⟩, hlt, hp⟩
            intro hc; subst hc
            rcases hp with ⟨rfl, h1⟩ | ⟨rfl, _⟩
            · exact absurd h1 huv
            · exact hne rfl
          · rintro ⟨i, hi, hlt, ⟨rfl, h1⟩ | ⟨rfl, h2⟩⟩
            · rw [List.Nodup.mem_erase_iff hinv.nodupH] at hi
              exact ⟨by have := hi.1; omega, ⟨i, hi.2, hlt, Or.inl ⟨rfl, h1⟩⟩⟩
            · rw [List.Nodup.mem_erase_iff hinv.nodupH] at hi
              exact ⟨by have := hi.1; omega, ⟨i, hi.2, hlt, Or.inr ⟨rfl, h2⟩⟩⟩
        · rw [Function.update_of_ne hwv_eq, Function.update_of_ne hwu, hinv.half_spec wv hwv]
          constructor
          · rintro ⟨i, hi, hlt, ⟨rfl, h1⟩ | ⟨rfl, h2⟩⟩
            · exact ⟨i, (List.Nodup.mem_erase_iff hinv.nodupH).mpr ⟨fun hc => hwu (by subst hc; exact h1.symm), hi⟩,
                hlt, Or.inl ⟨rfl, h1⟩⟩
            · exact ⟨i, (List.Nodup.mem_erase_iff hinv.nodupH).mpr ⟨fun hc => hwv_eq (by subst hc; exact h2.symm), hi⟩,
                hlt, Or.inr ⟨rfl, h2⟩⟩
          · rintro ⟨i, hi, hlt, hp⟩
            exact ⟨i, List.mem_of_mem_erase hi, hlt, hp⟩

end AdaptiveRefresh.Main.RAMImplementation

end

theorem solution : type_of% (@AdaptiveRefresh.Main.RAMImplementation.sampledDeleteKernel_correct) := @AdaptiveRefresh.Main.RAMImplementation.sampledDeleteKernel_correct


