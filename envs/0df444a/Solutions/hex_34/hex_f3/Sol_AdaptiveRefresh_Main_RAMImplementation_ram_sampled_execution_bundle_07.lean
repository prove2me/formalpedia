-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_07
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-12T00:00:40.588463+00:00
-- url     : https://prove2.me/submissions/38495f3a-0d6b-4123-8b19-d5e70e608271

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

import Theorems.hex_d1.hex_c5.Thm_AdaptiveRefresh_Main_RAMImplementation_OnlinePlacement_iterate_of_running

import Theorems.hex_0f.hex_27.Thm_AdaptiveRefresh_Main_RAMImplementation_incidentForestMask_leafOrder

import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate

import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate

import Theorems.hex_81.hex_08.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_arithmetic

import Theorems.hex_33.hex_2d.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_01

import Theorems.hex_fe.hex_cc.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_03

import Theorems.hex_2f.hex_11.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_04

import Theorems.hex_54.hex_15.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_05

import Theorems.hex_84.hex_1f.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_06

import Theorems.hex_a6.hex_c9.Thm_AdaptiveRefresh_Main_RAMImplementation_rankKernel_correct

import Theorems.hex_e3.hex_f7.Thm_AdaptiveRefresh_Main_RAMImplementation_rankKernel_nr_rr_frame

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

private theorem AdaptiveRefresh.Main.RAMImplementation.gapCollector_with_frame_and_trace : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03))))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03))))

private theorem AdaptiveRefresh.Main.RAMImplementation.refresh_gap_edges_eq_reference : type_of% (@And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))) := @And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))

private theorem AdaptiveRefresh.Main.RAMImplementation.refresh_get_249 : type_of% (@And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06))) := @And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06))

private theorem AdaptiveRefresh.Main.RAMImplementation.removeIncidentKernel_correct : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)))

private theorem AdaptiveRefresh.Main.RAMImplementation.removeIncident_to_exit93 : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))))))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))))))

private theorem AdaptiveRefresh.Main.RAMImplementation.repairBefore684_len : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06))))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06))))

private theorem AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_part1a1 : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05)))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05)))

private theorem AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_part1a2_prep : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))))

private theorem AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_part2 : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06))))))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06))))))

private theorem AdaptiveRefresh.Main.RAMImplementation.repair_get934 : type_of% (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06))))))) := @And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06))))))

private theorem AdaptiveRefresh.Main.RAMImplementation.sampledGraphInv_congr_below : type_of% (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))))) := @And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))))

private theorem AdaptiveRefresh.Main.RAMImplementation.sampledInsertKernel_correct : type_of% (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01))) := @And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01))

local notation "natToRealKernel_correct" => (And.right AdaptiveRefresh.Main.RAMImplementation.ram_rate_arithmetic)

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Child subtrees occupy adjacent, disjoint ranges of leaf addresses. -/
private theorem activeTreeLeaves_range (alive : ℕ → Bool) (depth node k : ℕ)
    (hk : k ∈ activeTreeLeaves alive depth node) :
    2^depth * node ≤ k ∧ k < 2^depth * (node+1) := by
  induction depth generalizing node with
  | zero =>
    unfold activeTreeLeaves at hk
    split at hk <;> simp_all
  | succ depth ih =>
    rw [activeTreeLeaves, List.mem_append] at hk
    rw [pow_succ]
    have heq : 2^depth*2*(node+1) = 2^depth*(2*node+1+1) := by ring
    have hlo : 2^depth*2*node = 2^depth*(2*node) := by ring
    rw [heq,hlo]
    rcases hk with hl | hr
    · obtain ⟨ha,hb⟩ := ih _ hl
      exact ⟨ha,hb.trans_le (Nat.mul_le_mul_left _ (by omega))⟩
    · obtain ⟨ha,hb⟩ := ih _ hr
      exact ⟨(Nat.mul_le_mul_left _ (by omega)).trans ha,hb⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- The same tree walk can translate a rank emitted by the skip sampler into
an incident-edge address. It uses no further tape draw. -/
private theorem rankKernel_read_rank (s : ArithmeticState) (base depth rank : ℕ)
    (alive : ℕ → Bool)
    (hpc : s.pc = 0) (hh : s.halted = false) (hb : s.nr 60 = base)
    (hd : s.nr 61 = depth)
    (hr : rank < (activeTreeLeaves alive depth 1).length)
    (hu : s.rr 60 = (rank : ℝ) / ((activeTreeLeaves alive depth 1).length : ℝ))
    (hcounts : ValidActiveTree s.rm base alive depth 1) :
    let leaves := activeTreeLeaves alive depth 1
    let a := (arithmeticStep rankKernel)^[9 * depth + 7] s
    leaves[rank]? = some (a.nr 62) ∧
      a.pc = 17 ∧ a.halted = false ∧ a.nm = s.nm ∧ a.rm = s.rm := by
  let leaves := activeTreeLeaves alive depth 1
  have hpos : 0 < (leaves.length : ℝ) := Nat.cast_pos.mpr (by dsimp [leaves] at *; omega)
  have hu' : (rank : ℝ) / (leaves.length : ℝ) ∈ Set.Ico 0 1 :=
    ⟨by positivity, (div_lt_one hpos).mpr (by exact_mod_cast hr)⟩
  have hne : leaves ≠ [] := by
    intro h
    change rank < leaves.length at hr
    simp [h] at hr
  have he := rankKernel_correct s base depth ((rank : ℝ)/(leaves.length : ℝ))
    alive hpc hh hb hd hu hu' hcounts hne
  have hcancel : (rank : ℝ)/(leaves.length : ℝ)*(leaves.length : ℝ) = rank :=
    div_mul_cancel₀ _ hpos.ne'
  change leaves[⌊(rank : ℝ)/(leaves.length : ℝ)*(leaves.length : ℝ)⌋₊]? = some
      (((arithmeticStep rankKernel)^[9*depth+7] s).nr 62) ∧ _ at he
  rw [hcancel, Nat.floor_natCast] at he
  exact he

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Enumerating active leaves in heap order preserves the order of dense
edge indices, including distinct edges with identical endpoints. -/
private theorem activeTreeLeaves_eq_filter_range (alive : ℕ → Bool) (depth node : ℕ) :
    activeTreeLeaves alive depth node =
      (List.range' (2^depth*node) (2^depth)).filter alive := by
  induction depth generalizing node with
  | zero =>
    by_cases h : alive node = true <;> simp [activeTreeLeaves,h]
  | succ d ih =>
    rw [activeTreeLeaves,ih,ih,← List.filter_append]
    congr 1
    rw [show 2^d*(2*node+1) = 2^d*(2*node)+2^d by ring,List.range'_append_1]
    congr 1 <;> ring

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem sampledInsertKernel_length :
    sampledInsertKernel.length = 65 := by
  simp [sampledInsertKernel, insertLoadCode, insertWriteOutCode, insertDegLinkCode,
    halfLinkKernel, insertMidCode]

private theorem sampledDeleteKernel_length :
    sampledDeleteKernel.length = 85 := by
  simp [sampledDeleteKernel, delMetaLoadCode, delMetaWriteCode, delCopyCode,
    delDegLinkCode, halfUnlinkKernel, delMidCode]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem activeTreeLeaves_length_le_pow (alive : ℕ → Bool) (depth node : ℕ) :
    (activeTreeLeaves alive depth node).length ≤ 2 ^ depth := by
  induction depth generalizing node with
  | zero =>
    unfold activeTreeLeaves
    split <;> simp
  | succ depth ih =>
    rw [activeTreeLeaves, List.length_append, pow_succ]
    have h1 := ih (2 * node)
    have h2 := ih (2 * node + 1)
    omega

private theorem arithAt_pc_zero {s : ArithmeticState} {off : ℕ} (h : s.pc = off) :
    arithmeticAt off {s with pc := 0} = s := by
  cases s; simp [arithmeticAt] at h ⊢; exact h.symm

private theorem sampledBaseRegs_congr {b : SampledBases} {nr nr' : ℕ → ℕ}
    (hb : SampledBaseRegs b nr) (heq : ∀ r, 100 ≤ r → nr' r = nr r) :
    SampledBaseRegs b nr' :=
  ⟨(heq 101 (by omega)).trans hb.hSlotIdx,
   (heq 102 (by omega)).trans hb.hhSlot1,
   (heq 103 (by omega)).trans hb.hdegH,
   (heq 104 (by omega)).trans hb.hheadH,
   (heq 105 (by omega)).trans hb.hnextH,
   (heq 106 (by omega)).trans hb.hprevH,
   (heq 107 (by omega)).trans hb.hedgeId,
   (heq 108 (by omega)).trans hb.hedgeU,
   (heq 109 (by omega)).trans hb.hedgeV,
   (heq 110 (by omega)).trans hb.hhalfIdx⟩

private theorem batch_get_0 :
    sampledBatchInsertKernel[0]? = some (.natBranch 11 10 111 1) := rfl

private theorem batch_get_1 :
    sampledBatchInsertKernel[1]? = some (.natLoad 15 10) := rfl

private theorem batch_placed_ntr :
    placedArithBlock batchHead natToRealKernel
      (batchPrepRank ++ rankKernel.map (relocateArithmetic 25) ++
       batchLoadEdge ++ sampledInsertKernel.map (relocateArithmetic 44) ++ batchTail) =
      sampledBatchInsertKernel := by
  simp only [placedArithBlock, sampledBatchInsertKernel, batchHead,
    List.length_cons, List.length_nil, List.append_assoc]

private theorem batch_placed_prep :
    placedArithBlock (batchHead ++ natToRealKernel.map (relocateArithmetic 2)) batchPrepRank
      (rankKernel.map (relocateArithmetic 25) ++ batchLoadEdge ++
        sampledInsertKernel.map (relocateArithmetic 44) ++ batchTail) =
      sampledBatchInsertKernel := by
  have hlen : (batchHead ++ natToRealKernel.map (relocateArithmetic 2)).length = 19 := rfl
  have hmap : batchPrepRank.map (relocateArithmetic 19) = batchPrepRank := by
    simp [batchPrepRank, relocateArithmetic]
  rw [placedArithBlock, hlen, hmap, sampledBatchInsertKernel]
  simp only [List.append_assoc]

private theorem batch_placed_rank :
    placedArithBlock
      (batchHead ++ natToRealKernel.map (relocateArithmetic 2) ++ batchPrepRank)
      rankKernel
      (batchLoadEdge ++ sampledInsertKernel.map (relocateArithmetic 44) ++ batchTail) =
      sampledBatchInsertKernel := by
  have hlen : (batchHead ++ natToRealKernel.map (relocateArithmetic 2) ++ batchPrepRank).length = 25 := rfl
  rw [placedArithBlock, hlen, sampledBatchInsertKernel]
  simp only [List.append_assoc]

private theorem batch_placed_loadEdge :
    placedArithBlock
      (batchHead ++ natToRealKernel.map (relocateArithmetic 2) ++
        batchPrepRank ++ rankKernel.map (relocateArithmetic 25))
      batchLoadEdge
      (sampledInsertKernel.map (relocateArithmetic 44) ++ batchTail) =
      sampledBatchInsertKernel := by
  have hlen : (batchHead ++ natToRealKernel.map (relocateArithmetic 2) ++
      batchPrepRank ++ rankKernel.map (relocateArithmetic 25)).length = 42 := rfl
  have hmap : batchLoadEdge.map (relocateArithmetic 42) = batchLoadEdge := by
    simp [batchLoadEdge, relocateArithmetic]
  rw [placedArithBlock, hlen, hmap, sampledBatchInsertKernel]
  simp only [List.append_assoc]

private theorem batch_placed_insert :
    placedArithBlock
      (batchHead ++ natToRealKernel.map (relocateArithmetic 2) ++
        batchPrepRank ++ rankKernel.map (relocateArithmetic 25) ++ batchLoadEdge)
      sampledInsertKernel
      batchTail =
      sampledBatchInsertKernel := by
  have hlen : (batchHead ++ natToRealKernel.map (relocateArithmetic 2) ++
      batchPrepRank ++ rankKernel.map (relocateArithmetic 25) ++ batchLoadEdge).length = 44 := rfl
  rw [placedArithBlock, hlen, sampledBatchInsertKernel]

private theorem batch_get_tail0 :
    sampledBatchInsertKernel[109]? = some (.natAdd 10 10 16) := by
  have hlen : (batchHead ++ natToRealKernel.map (relocateArithmetic 2) ++
      batchPrepRank ++ rankKernel.map (relocateArithmetic 25) ++
      batchLoadEdge ++ sampledInsertKernel.map (relocateArithmetic 44)).length = 109 := by
    have hs : sampledInsertKernel.length = 65 := sampledInsertKernel_length
    simp [batchHead, natToRealKernel, batchPrepRank, rankKernel, batchLoadEdge, hs]
  rw [sampledBatchInsertKernel, List.getElem?_append_right (by omega), hlen]
  rfl

private theorem batch_get_tail1 :
    sampledBatchInsertKernel[110]? = some (.jump 0) := by
  have hlen : (batchHead ++ natToRealKernel.map (relocateArithmetic 2) ++
      batchPrepRank ++ rankKernel.map (relocateArithmetic 25) ++
      batchLoadEdge ++ sampledInsertKernel.map (relocateArithmetic 44)).length = 109 := by
    have hs : sampledInsertKernel.length = 65 := sampledInsertKernel_length
    simp [batchHead, natToRealKernel, batchPrepRank, rankKernel, batchLoadEdge, hs]
  rw [sampledBatchInsertKernel, List.getElem?_append_right (by omega), hlen]
  rfl

private theorem batchPrepRank_correct (treeBase depth len : ℕ) (rReal : ℝ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h12 : s.nr 12 = treeBase) (h13 : s.nr 13 = depth)
    (h60 : s.rr 60 = rReal) (hm : s.rm (treeBase + 1) = (len : ℝ)) :
    let a := (arithmeticStep batchPrepRank)^[6] s
    a.pc = 6 ∧ a.halted = false ∧
    a.nr 16 = 1 ∧ a.nr 60 = treeBase ∧ a.nr 61 = depth ∧
    a.rr 60 = rReal / (len : ℝ) ∧
    (∀ reg, reg < 16 ∨ (20 ≤ reg ∧ reg < 60) ∨ 62 ≤ reg → a.nr reg = s.nr reg) ∧
    (∀ reg, reg ≠ 60 → reg ≠ 63 → a.rr reg = s.rr reg) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, batchPrepRank, hpc, hh, h0, h12, h13,
      h60, hm, Function.update_apply] <;>
    (try (intro reg hreg; split_ifs <;> omega)) <;>
    (try (intro reg hr60 hr63; simp [hr60, hr63]))

private theorem batchLoadEdge_correct (leafEdgeBase leaf idx : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h14 : s.nr 14 = leafEdgeBase) (h62 : s.nr 62 = leaf)
    (hnm : s.nm (leafEdgeBase + leaf) = idx) :
    let a := (arithmeticStep batchLoadEdge)^[2] s
    a.pc = 2 ∧ a.halted = false ∧ a.nr 20 = idx ∧
    (∀ reg, reg ≠ 17 → reg ≠ 20 → a.nr reg = s.nr reg) ∧
    a.rr = s.rr ∧ a.nm = s.nm ∧ a.rm = s.rm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, batchLoadEdge, hpc, hh, h14, h62,
      hnm, Function.update_apply] <;>
    (try (intro reg h17 h20; split_ifs <;> omega))

private theorem sampledBatchInsertKernel_correct
    (b : SampledBases) (hdisj : DisjointSampledBases b)
    (G : Graph) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ)
    (alive : ℕ → Bool) (depth treeBase posStart leafEdgeBase : ℕ)
    (wNew : ℝ) (selected : List ℕ) (s : ArithmeticState)
    (hpos : b.edgeIdBase ≤ posStart) (hleaf : b.edgeIdBase ≤ leafEdgeBase)
    (htree : b.m ≤ treeBase)
    (hvalid : ValidActiveTree s.rm treeBase alive depth 1)
    (hinv : SampledGraphInv b G H halves w s.nm s.rm)
    (hb : SampledBaseRegs b s.nr)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h10 : s.nr 10 = posStart) (h11 : s.nr 11 = posStart + selected.length)
    (h12 : s.nr 12 = treeBase) (h13 : s.nr 13 = depth) (h14 : s.nr 14 = leafEdgeBase)
    (hrr20 : s.rr 20 = wNew)
    (hsel : ∀ j (hj : j < selected.length),
      s.nm (posStart + j) = selected[j] ∧ selected[j] < (activeTreeLeaves alive depth 1).length)
    (selectedEdges : List ℕ)
    (hedges : selectedEdges =
      selected.map (fun r => s.nm (leafEdgeBase + (activeTreeLeaves alive depth 1)[r]?.getD 0)))
    (hnodup : selectedEdges.Nodup)
    (hnew : ∀ idx ∈ selectedEdges, idx < G.length ∧ idx ∉ H) :
    ∃ steps ≤ 1 + selected.length * (87 + 9 * depth + (depth + 1) * (5 * depth + 10)),
      ∃ halves' w',
      let a := (arithmeticStep sampledBatchInsertKernel)^[steps] s
      a.pc = 111 ∧ a.halted = false ∧ a.nr 0 = 0 ∧
      (∀ r, 40 ≤ r → r < 60 → a.nr r = s.nr r) ∧
      (∀ r, 70 ≤ r → r < 90 → a.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → a.nr r = s.nr r) ∧
      a.rr 20 = wNew ∧
      (∀ addr, b.edgeIdBase ≤ addr → a.nm addr = s.nm addr) ∧
      (∀ addr, b.m ≤ addr → a.rm addr = s.rm addr) ∧
      SampledGraphInv b G (H ++ selectedEdges) halves' w' a.nm a.rm ∧
      (∀ idx ∈ selectedEdges, w' idx = wNew) ∧
      (∀ idx ∉ selectedEdges, w' idx = w idx) := by
  induction selected generalizing H halves w posStart selectedEdges s with
  | nil =>
    subst selectedEdges
    simp only [List.length_nil, Nat.add_zero, List.map_nil] at h11 ⊢
    have hle : s.nr 11 ≤ s.nr 10 := by omega
    refine ⟨1, by omega, halves, w, ?_⟩
    simp [arithmeticStep, batch_get_0, hpc, hh, hle]
    exact ⟨h0, hrr20, by simpa using hinv⟩
  | cons r rest ih =>
    have hgt : ¬ s.nr 11 ≤ s.nr 10 := by simp [h10, h11]
    -- Phase 1: PC 0 -> 1 -> 2
    have h012 :
        let s1 := (arithmeticStep sampledBatchInsertKernel)^[2] s
        s1.pc = 2 ∧ s1.halted = false ∧ s1.nr 0 = 0 ∧
        s1.nr 10 = posStart ∧ s1.nr 11 = posStart + (rest.length + 1) ∧
        s1.nr 12 = treeBase ∧ s1.nr 13 = depth ∧ s1.nr 14 = leafEdgeBase ∧
        s1.nr 15 = r ∧ s1.rr 20 = wNew ∧
        (∀ reg, reg < 15 ∨ 16 ≤ reg → s1.nr reg = s.nr reg) ∧
        s1.rr = s.rr ∧ s1.nm = s.nm ∧ s1.rm = s.rm := by
      have hr0 := hsel 0 (by simp)
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      rw [show arithmeticStep sampledBatchInsertKernel s = {s with pc := 1} from by
        simp [arithmeticStep, batch_get_0, hpc, hh, hgt]]
      rw [show arithmeticStep sampledBatchInsertKernel {s with pc := 1} =
        {s with pc := 2, nr := Function.update s.nr 15 (s.nm (s.nr 10))} from by
        simp [arithmeticStep, batch_get_1, hh]]
      refine ⟨rfl, hh, h0, h10, by simpa using h11, h12, h13, h14, ?_, hrr20,
        fun reg hreg => Function.update_of_ne (by omega) _ _, rfl, rfl, rfl⟩
      rw [h10]; exact hr0.1
    set s1 := (arithmeticStep sampledBatchInsertKernel)^[2] s
    obtain ⟨hs1_pc, hs1_hh, hs1_0, hs1_10, hs1_11, hs1_12, hs1_13, hs1_14, hs1_15, hs1_rr20,
      hs1_nr, hs1_rr, hs1_nm, hs1_rm⟩ := h012
    -- Phase 2: natToRealKernel at offset 2
    have hr_lt_len : r < (activeTreeLeaves alive depth 1).length := (hsel 0 (by simp)).2
    have hr_lt_pow : r < 2 ^ (depth + 1) := by
      have hp := activeTreeLeaves_length_le_pow alive depth 1
      have hpow : 2 ^ depth < 2 ^ (depth + 1) := by
        rw [pow_succ]; exact lt_mul_of_one_lt_right (by positivity) (by norm_num)
      omega
    obtain ⟨kntr, hkntr, hntr_pc, hntr_hh, hntr_60, hntr_nr, hntr_rr, hntr_nm, hntr_rm⟩ :=
      natToRealKernel_correct depth r {s1 with pc := 0} rfl hs1_hh hs1_0 hs1_13 hs1_15 hr_lt_pow
    have hntr_placed := placed_arith_iterate batchHead natToRealKernel
      (batchPrepRank ++ rankKernel.map (relocateArithmetic 25) ++
       batchLoadEdge ++ sampledInsertKernel.map (relocateArithmetic 44) ++ batchTail)
      kntr {s1 with pc := 0} hntr_hh
    rw [batch_placed_ntr, arithAt_pc_zero (by simpa [batchHead] using hs1_pc)] at hntr_placed
    set s2 := (arithmeticStep sampledBatchInsertKernel)^[kntr] s1
    have hs2_pc : s2.pc = 19 := by
      rw [hntr_placed]; simp [arithmeticAt, batchHead, hntr_pc]
    have hs2_hh : s2.halted = false := by rw [hntr_placed]; exact hntr_hh
    have hs2_nr : ∀ reg, reg < 15 ∨ 20 ≤ reg → s2.nr reg = s1.nr reg := by
      intro reg hreg; rw [hntr_placed]; exact hntr_nr reg hreg
    have hs2_rr : ∀ reg, reg ≠ 60 → reg ≠ 64 → s2.rr reg = s1.rr reg := by
      intro reg h60 h64; rw [hntr_placed]; exact hntr_rr reg h60 h64
    have hs2_rr60 : s2.rr 60 = (r : ℝ) := by rw [hntr_placed]; exact hntr_60
    have hs2_nm : s2.nm = s1.nm := by rw [hntr_placed]; exact hntr_nm
    have hs2_rm : s2.rm = s1.rm := by rw [hntr_placed]; exact hntr_rm
    -- Phase 3: batchPrepRank at offset 19
    have hm1 : ({s2 with pc := 0}).rm (treeBase + 1) = ((activeTreeLeaves alive depth 1).length : ℝ) := by
      change s2.rm (treeBase + 1) = _; rw [hs2_rm, hs1_rm]
      exact match depth, hvalid with | 0, h => h | _ + 1, h => h.1
    obtain ⟨hpr_pc, hpr_hh, hpr_16, hpr_60, hpr_61, hpr_rr60, hpr_nr, hpr_rr, hpr_nm, hpr_rm⟩ :=
      batchPrepRank_correct treeBase depth (activeTreeLeaves alive depth 1).length (r : ℝ)
        {s2 with pc := 0} rfl hs2_hh ((hs2_nr 0 (by omega)).trans hs1_0)
        ((hs2_nr 12 (by omega)).trans hs1_12) ((hs2_nr 13 (by omega)).trans hs1_13) hs2_rr60 hm1
    have hpr_placed := placed_arith_iterate
      (batchHead ++ natToRealKernel.map (relocateArithmetic 2)) batchPrepRank
      (rankKernel.map (relocateArithmetic 25) ++ batchLoadEdge ++
        sampledInsertKernel.map (relocateArithmetic 44) ++ batchTail)
      6 {s2 with pc := 0} hpr_hh
    rw [batch_placed_prep,
      arithAt_pc_zero (by simpa [batchHead, natToRealKernel] using hs2_pc)] at hpr_placed
    set s3 := (arithmeticStep sampledBatchInsertKernel)^[6] s2
    have hs3_pc : s3.pc = 25 := by rw [hpr_placed]; simp only [arithmeticAt, hpr_pc]; rfl
    have hs3_hh : s3.halted = false := by rw [hpr_placed]; exact hpr_hh
    have hs3_nr : ∀ reg, reg < 16 ∨ (20 ≤ reg ∧ reg < 60) ∨ 62 ≤ reg → s3.nr reg = s2.nr reg := by
      intro reg hreg; rw [hpr_placed]; exact hpr_nr reg hreg
    have hs3_rr : ∀ reg, reg ≠ 60 → reg ≠ 63 → s3.rr reg = s2.rr reg := by
      intro reg h60 h63; rw [hpr_placed]; exact hpr_rr reg h60 h63
    have hs3_16 : s3.nr 16 = 1 := by rw [hpr_placed]; exact hpr_16
    have hs3_60 : s3.nr 60 = treeBase := by rw [hpr_placed]; exact hpr_60
    have hs3_61 : s3.nr 61 = depth := by rw [hpr_placed]; exact hpr_61
    have hs3_rr60 : s3.rr 60 = (r : ℝ) / ((activeTreeLeaves alive depth 1).length : ℝ) := by
      rw [hpr_placed]; exact hpr_rr60
    have hs3_nm : s3.nm = s2.nm := by rw [hpr_placed]; exact hpr_nm
    have hs3_rm : s3.rm = s2.rm := by rw [hpr_placed]; exact hpr_rm
    -- Phase 4: rankKernel at offset 25
    have hvalid3 : ValidActiveTree ({s3 with pc := 0}).rm treeBase alive depth 1 := by
      simpa [hs3_rm, hs2_rm, hs1_rm] using hvalid
    obtain ⟨hrank_leaf, hrank_pc, hrank_hh, hrank_nm, hrank_rm⟩ :=
      rankKernel_read_rank {s3 with pc := 0} treeBase depth r alive rfl hs3_hh
        hs3_60 hs3_61 hr_lt_len hs3_rr60 hvalid3
    obtain ⟨hrf_nr, hrf_rr, _, _⟩ := rankKernel_nr_rr_frame (9 * depth + 7) {s3 with pc := 0}
    have hrank_placed := placed_arith_iterate
      (batchHead ++ natToRealKernel.map (relocateArithmetic 2) ++ batchPrepRank) rankKernel
      (batchLoadEdge ++ sampledInsertKernel.map (relocateArithmetic 44) ++ batchTail)
      (9 * depth + 7) {s3 with pc := 0} hrank_hh
    rw [batch_placed_rank,
      arithAt_pc_zero (by simpa [batchHead, natToRealKernel, batchPrepRank] using hs3_pc)] at hrank_placed
    set s4 := (arithmeticStep sampledBatchInsertKernel)^[9 * depth + 7] s3
    have hs4_pc : s4.pc = 42 := by rw [hrank_placed]; simp only [arithmeticAt, hrank_pc]; rfl
    have hs4_hh : s4.halted = false := by rw [hrank_placed]; exact hrank_hh
    have hs4_62 : (activeTreeLeaves alive depth 1)[r]? = some (s4.nr 62) := by
      simpa [hrank_placed, arithmeticAt] using hrank_leaf
    have hs4_nr : ∀ reg, reg < 61 ∨ 67 ≤ reg → s4.nr reg = s3.nr reg := by
      intro reg hreg; rw [hrank_placed]; exact hrf_nr reg hreg
    have hs4_rr : ∀ reg, reg ≠ 61 → reg ≠ 62 → s4.rr reg = s3.rr reg := by
      intro reg h1 h2; rw [hrank_placed]; exact hrf_rr reg h1 h2
    have hs4_nm : s4.nm = s3.nm := by rw [hrank_placed]; exact hrank_nm
    have hs4_rm : s4.rm = s3.rm := by rw [hrank_placed]; exact hrank_rm
    -- Phase 5: batchLoadEdge at offset 42
    set leaf := s4.nr 62
    set idx := s.nm (leafEdgeBase + leaf)
    have hidx_mem : idx ∈ selectedEdges := by
      rw [hedges]; simp [leaf, hs4_62, idx]
    obtain ⟨hidx_lt, hidx_not⟩ := hnew idx hidx_mem
    have hs4_14 : s4.nr 14 = leafEdgeBase :=
      (hs4_nr 14 (by omega)).trans ((hs3_nr 14 (by omega)).trans ((hs2_nr 14 (by omega)).trans hs1_14))
    have hs4_nm_eq : ({s4 with pc := 0}).nm (leafEdgeBase + leaf) = idx := by
      change s4.nm (leafEdgeBase + leaf) = idx; rw [hs4_nm, hs3_nm, hs2_nm, hs1_nm]
    obtain ⟨hld_pc, hld_hh, hld_20, hld_nr, hld_rr, hld_nm, hld_rm⟩ :=
      batchLoadEdge_correct leafEdgeBase leaf idx {s4 with pc := 0} rfl hs4_hh hs4_14 rfl hs4_nm_eq
    have hld_placed := placed_arith_iterate
      (batchHead ++ natToRealKernel.map (relocateArithmetic 2) ++
        batchPrepRank ++ rankKernel.map (relocateArithmetic 25))
      batchLoadEdge
      (sampledInsertKernel.map (relocateArithmetic 44) ++ batchTail)
      2 {s4 with pc := 0} hld_hh
    rw [batch_placed_loadEdge,
      arithAt_pc_zero (by simpa [batchHead, natToRealKernel, batchPrepRank, rankKernel] using hs4_pc)] at hld_placed
    set s5 := (arithmeticStep sampledBatchInsertKernel)^[2] s4
    have hs5_pc : s5.pc = 44 := by rw [hld_placed]; simp only [arithmeticAt, hld_pc]; rfl
    have hs5_hh : s5.halted = false := by rw [hld_placed]; exact hld_hh
    have hs5_20 : s5.nr 20 = idx := by rw [hld_placed]; exact hld_20
    have hs5_nr : ∀ reg, reg ≠ 17 → reg ≠ 20 → s5.nr reg = s4.nr reg := by
      intro reg h17 h20; rw [hld_placed]; exact hld_nr reg h17 h20
    have hs5_rr : s5.rr = s4.rr := by rw [hld_placed]; exact hld_rr
    have hs5_nm : s5.nm = s4.nm := by rw [hld_placed]; exact hld_nm
    have hs5_rm : s5.rm = s4.rm := by rw [hld_placed]; exact hld_rm
    -- Phase 6: sampledInsertKernel at offset 44
    have hs5_0 : s5.nr 0 = 0 :=
      (hs5_nr 0 (by omega) (by omega)).trans ((hs4_nr 0 (by omega)).trans
        ((hs3_nr 0 (by omega)).trans ((hs2_nr 0 (by omega)).trans hs1_0)))
    have hs5_rr20 : s5.rr 20 = wNew := by
      rw [hs5_rr, hs4_rr 20 (by omega) (by omega), hs3_rr 20 (by omega) (by omega),
        hs2_rr 20 (by omega) (by omega), hs1_rr20]
    have hinv5 : SampledGraphInv b G H halves w {s5 with pc := 0}.nm {s5 with pc := 0}.rm := by
      simpa [hs5_nm, hs4_nm, hs3_nm, hs2_nm, hs1_nm,
        hs5_rm, hs4_rm, hs3_rm, hs2_rm, hs1_rm] using hinv
    have hb5 : SampledBaseRegs b {s5 with pc := 0}.nr :=
      sampledBaseRegs_congr hb fun reg hreg =>
        (hs5_nr reg (by omega) (by omega)).trans ((hs4_nr reg (by omega)).trans
          ((hs3_nr reg (by omega)).trans ((hs2_nr reg (by omega)).trans (hs1_nr reg (by omega)))))
    obtain ⟨kins, hkins, hins_pc, hins_hh, hins_lt20, hins_40_90, hins_ge100, hins_rr,
      hins_nm_frame, hins_rm_frame, hins_inv⟩ :=
      sampledInsertKernel_correct b hdisj G H halves w {s5 with pc := 0} idx wNew
        hinv5 hb5 hidx_lt hidx_not rfl hs5_hh hs5_0 hs5_20 hs5_rr20
    have hins_placed := placed_arith_iterate
      (batchHead ++ natToRealKernel.map (relocateArithmetic 2) ++
        batchPrepRank ++ rankKernel.map (relocateArithmetic 25) ++ batchLoadEdge)
      sampledInsertKernel batchTail kins {s5 with pc := 0} hins_hh
    rw [batch_placed_insert,
      arithAt_pc_zero (by simpa [batchHead, natToRealKernel, batchPrepRank, rankKernel, batchLoadEdge] using hs5_pc)] at hins_placed
    set s6 := (arithmeticStep sampledBatchInsertKernel)^[kins] s5
    have hs6_pc : s6.pc = 109 := by rw [hins_placed]; simp [arithmeticAt, hins_pc]; rfl
    have hs6_hh : s6.halted = false := by rw [hins_placed]; exact hins_hh
    have hs6_lt20 : ∀ reg < 20, s6.nr reg = s5.nr reg := by
      intro reg hreg; rw [hins_placed]; exact hins_lt20 reg hreg
    have hs6_40_90 : ∀ reg, 40 ≤ reg → reg < 90 → s6.nr reg = s5.nr reg := by
      intro reg h1 h2; rw [hins_placed]; exact hins_40_90 reg h1 h2
    have hs6_ge100 : ∀ reg, 100 ≤ reg → s6.nr reg = s5.nr reg := by
      intro reg hreg; rw [hins_placed]; exact hins_ge100 reg hreg
    have hs6_rr : s6.rr = s5.rr := by rw [hins_placed]; exact hins_rr
    have hs6_nm_frame : ∀ addr, b.edgeIdBase ≤ addr → s6.nm addr = s5.nm addr := by
      intro addr ha; rw [hins_placed]; exact hins_nm_frame addr ha
    have hs6_rm_frame : ∀ addr, b.m ≤ addr → s6.rm addr = s5.rm addr := by
      intro addr ha; rw [hins_placed]; exact hins_rm_frame addr ha
    let halves1 := Function.update (Function.update halves G[idx].u ((2 * idx + 1) :: halves G[idx].u))
      G[idx].v ((2 * idx + 2) :: halves G[idx].v)
    have hs6_inv : SampledGraphInv b G (H ++ [idx]) halves1 (Function.update w idx wNew) s6.nm s6.rm := by
      simpa [hins_placed, arithmeticAt] using hins_inv
    -- Phase 7: batchTail at PC 109 -> 0
    have hs6_10 : s6.nr 10 = posStart :=
      (hs6_lt20 10 (by omega)).trans ((hs5_nr 10 (by omega) (by omega)).trans
        ((hs4_nr 10 (by omega)).trans ((hs3_nr 10 (by omega)).trans
          ((hs2_nr 10 (by omega)).trans hs1_10))))
    have hs6_11 : s6.nr 11 = posStart + (rest.length + 1) :=
      (hs6_lt20 11 (by omega)).trans ((hs5_nr 11 (by omega) (by omega)).trans
        ((hs4_nr 11 (by omega)).trans ((hs3_nr 11 (by omega)).trans
          ((hs2_nr 11 (by omega)).trans hs1_11))))
    have hs6_12 : s6.nr 12 = treeBase :=
      (hs6_lt20 12 (by omega)).trans ((hs5_nr 12 (by omega) (by omega)).trans
        ((hs4_nr 12 (by omega)).trans ((hs3_nr 12 (by omega)).trans
          ((hs2_nr 12 (by omega)).trans hs1_12))))
    have hs6_13 : s6.nr 13 = depth :=
      (hs6_lt20 13 (by omega)).trans ((hs5_nr 13 (by omega) (by omega)).trans
        ((hs4_nr 13 (by omega)).trans ((hs3_nr 13 (by omega)).trans
          ((hs2_nr 13 (by omega)).trans hs1_13))))
    have hs6_14 : s6.nr 14 = leafEdgeBase :=
      (hs6_lt20 14 (by omega)).trans ((hs5_nr 14 (by omega) (by omega)).trans hs4_14)
    have hs6_16 : s6.nr 16 = 1 :=
      (hs6_lt20 16 (by omega)).trans ((hs5_nr 16 (by omega) (by omega)).trans
        ((hs4_nr 16 (by omega)).trans hs3_16))
    have hs6_0 : s6.nr 0 = 0 := (hs6_lt20 0 (by omega)).trans hs5_0
    have htail :
        let s7 := (arithmeticStep sampledBatchInsertKernel)^[2] s6
        s7.pc = 0 ∧ s7.halted = false ∧
        s7.nr 0 = 0 ∧ s7.nr 10 = posStart + 1 ∧ s7.nr 11 = (posStart + 1) + rest.length ∧
        s7.nr 12 = treeBase ∧ s7.nr 13 = depth ∧ s7.nr 14 = leafEdgeBase ∧
        (∀ reg, 40 ≤ reg → reg < 90 → s7.nr reg = s6.nr reg) ∧
        (∀ reg, 100 ≤ reg → s7.nr reg = s6.nr reg) ∧
        s7.rr = s6.rr ∧ s7.nm = s6.nm ∧ s7.rm = s6.rm := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      rw [show arithmeticStep sampledBatchInsertKernel s6 =
        {s6 with pc := 110, nr := Function.update s6.nr 10 (posStart + 1)} from by
        simp [arithmeticStep, batch_get_tail0, hs6_pc, hs6_hh, hs6_10, hs6_16]]
      rw [show arithmeticStep sampledBatchInsertKernel
          {s6 with pc := 110, nr := Function.update s6.nr 10 (posStart + 1)} =
        {s6 with pc := 0, nr := Function.update s6.nr 10 (posStart + 1)} from by
        simp [arithmeticStep, batch_get_tail1, hs6_hh]]
      refine ⟨rfl, hs6_hh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · simp [Function.update_apply, hs6_0]
      · simp [Function.update_apply]
      · simp [Function.update_apply]; rw [hs6_11]; omega
      · simp [Function.update_apply, hs6_12]
      · simp [Function.update_apply, hs6_13]
      · simp [Function.update_apply, hs6_14]
      · intro reg h1 h2; simp [Function.update_apply, show reg ≠ 10 by omega]
      · intro reg hreg; simp [Function.update_apply, show reg ≠ 10 by omega]
    set s7 := (arithmeticStep sampledBatchInsertKernel)^[2] s6
    obtain ⟨hs7_pc, hs7_hh, hs7_0, hs7_10, hs7_11, hs7_12, hs7_13, hs7_14,
      hs7_40_90, hs7_ge100, hs7_rr, hs7_nm, hs7_rm⟩ := htail
    -- Establish IH hypotheses on s7
    have hs7_nm_ge : ∀ addr, b.edgeIdBase ≤ addr → s7.nm addr = s.nm addr := by
      intro addr ha
      rw [hs7_nm, hs6_nm_frame addr ha, hs5_nm, hs4_nm, hs3_nm, hs2_nm, hs1_nm]
    have hs7_rm_ge : ∀ addr, b.m ≤ addr → s7.rm addr = s.rm addr := by
      intro addr ha
      rw [hs7_rm, hs6_rm_frame addr ha, hs5_rm, hs4_rm, hs3_rm, hs2_rm, hs1_rm]
    have hvalid7 : ValidActiveTree s7.rm treeBase alive depth 1 := by
      have hcongr : ∀ d node, ValidActiveTree s.rm treeBase alive d node →
          ValidActiveTree s7.rm treeBase alive d node := by
        intro d
        induction d with
        | zero =>
          intro node hv
          change s7.rm (treeBase + node) = _
          rw [hs7_rm_ge _ (by omega)]
          exact hv
        | succ d ihd =>
          intro node hv
          refine ⟨?_, ihd _ hv.2.1, ihd _ hv.2.2⟩
          change s7.rm (treeBase + node) = _
          rw [hs7_rm_ge _ (by omega)]
          exact hv.1
      exact hcongr depth 1 hvalid
    have hb7 : SampledBaseRegs b s7.nr :=
      sampledBaseRegs_congr hb5 fun reg hreg =>
        (hs7_ge100 reg hreg).trans (hs6_ge100 reg hreg)
    have hsel7 : ∀ j (hj : j < rest.length),
        s7.nm (posStart + 1 + j) = rest[j] ∧ rest[j] < (activeTreeLeaves alive depth 1).length := by
      intro j hj
      rw [hs7_nm_ge _ (by omega), show posStart + 1 + j = posStart + (j + 1) by omega]
      have h' := hsel (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h'
      exact h'
    set restEdges := rest.map (fun r' => s.nm (leafEdgeBase + (activeTreeLeaves alive depth 1)[r']?.getD 0))
    have hedges_cons : selectedEdges = idx :: restEdges := by
      rw [hedges]; simp [idx, restEdges, leaf, hs4_62]
    have hnodup_rest : restEdges.Nodup := by
      rw [hedges_cons] at hnodup
      exact (List.nodup_cons.mp hnodup).2
    have hidx_not_rest : idx ∉ restEdges := by
      rw [hedges_cons] at hnodup
      exact (List.nodup_cons.mp hnodup).1
    have hnew_rest : ∀ i ∈ restEdges, i < G.length ∧ i ∉ H ++ [idx] := by
      intro i hi
      have himem : i ∈ selectedEdges := by rw [hedges_cons]; exact List.mem_cons_of_mem idx hi
      have hne : i ≠ idx := fun h => hidx_not_rest (h ▸ hi)
      refine ⟨(hnew i himem).1, ?_⟩
      simp [List.mem_append, (hnew i himem).2, hne]
    have hedges7 : restEdges =
        rest.map (fun r' => s7.nm (leafEdgeBase + (activeTreeLeaves alive depth 1)[r']?.getD 0)) := by
      apply List.map_congr_left
      intro r' _
      exact (hs7_nm_ge _ (by omega)).symm
    have hinv7 : SampledGraphInv b G (H ++ [idx]) halves1 (Function.update w idx wNew) s7.nm s7.rm := by
      simpa [hs7_nm, hs7_rm] using hs6_inv
    have hrr20_7 : s7.rr 20 = wNew := by rw [hs7_rr, hs6_rr]; exact hs5_rr20
    obtain ⟨krec, hkrec, halves', w', hpcR, hhR, h0R, h40R, h70R, h100R, h20R,
      hnmR, hrmR, hinvR, hwIn, hwOut⟩ :=
      ih (H ++ [idx]) halves1 (Function.update w idx wNew) (posStart + 1) s7
        (by omega) hvalid7 hinv7 hb7 hs7_pc hs7_hh hs7_0 hs7_10 hs7_11
        hs7_12 hs7_13 hs7_14 hrr20_7 hsel7 restEdges hedges7 hnodup_rest hnew_rest
    have hiter : 2 + (kins + (2 + ((9 * depth + 7) + (6 + (kntr + 2))))) ≤
        87 + 9 * depth + (depth + 1) * (5 * depth + 10) := by omega
    have htot : krec + (2 + (kins + (2 + ((9 * depth + 7) + (6 + (kntr + 2)))))) ≤
        1 + (r :: rest).length * (87 + 9 * depth + (depth + 1) * (5 * depth + 10)) := by
      rw [show (r :: rest).length = rest.length + 1 from rfl, Nat.add_mul rest.length 1, Nat.one_mul]
      omega
    have hs_eq : (arithmeticStep sampledBatchInsertKernel)^[krec + (2 + (kins + (2 + ((9 * depth + 7) + (6 + (kntr + 2))))))] s =
        (arithmeticStep sampledBatchInsertKernel)^[krec] s7 := by
      rw [Function.iterate_add_apply]; congr 1
      change _ = (arithmeticStep sampledBatchInsertKernel)^[2] s6
      rw [Function.iterate_add_apply]; congr 1
      change _ = (arithmeticStep sampledBatchInsertKernel)^[kins] s5
      rw [Function.iterate_add_apply]; congr 1
      change _ = (arithmeticStep sampledBatchInsertKernel)^[2] s4
      rw [Function.iterate_add_apply]; congr 1
      change _ = (arithmeticStep sampledBatchInsertKernel)^[9 * depth + 7] s3
      rw [Function.iterate_add_apply]; congr 1
      change _ = (arithmeticStep sampledBatchInsertKernel)^[6] s2
      rw [Function.iterate_add_apply]; congr 1
    refine ⟨krec + (2 + (kins + (2 + ((9 * depth + 7) + (6 + (kntr + 2)))))), htot, halves', w', ?_⟩
    · dsimp only; rw [hs_eq]
      refine ⟨hpcR, hhR, h0R, ?_, ?_, ?_, h20R, ?_, ?_, ?_, ?_, ?_⟩
      · intro reg h40 h60
        rw [h40R reg h40 h60, hs7_40_90 reg h40 (by omega), hs6_40_90 reg h40 (by omega),
          hs5_nr reg (by omega) (by omega), hs4_nr reg (by omega), hs3_nr reg (by omega),
          hs2_nr reg (by omega), hs1_nr reg (by omega)]
      · intro reg h70 h90
        rw [h70R reg h70 h90, hs7_40_90 reg (by omega) h90, hs6_40_90 reg (by omega) h90,
          hs5_nr reg (by omega) (by omega), hs4_nr reg (by omega), hs3_nr reg (by omega),
          hs2_nr reg (by omega), hs1_nr reg (by omega)]
      · intro reg h100
        rw [h100R reg h100, hs7_ge100 reg h100, hs6_ge100 reg h100,
          hs5_nr reg (by omega) (by omega), hs4_nr reg (by omega), hs3_nr reg (by omega),
          hs2_nr reg (by omega), hs1_nr reg (by omega)]
      · intro addr ha
        rw [hnmR addr ha, hs7_nm_ge addr ha]
      · intro addr ha
        rw [hrmR addr ha, hs7_rm_ge addr ha]
      · rw [hedges_cons, show idx :: restEdges = [idx] ++ restEdges from rfl, ← List.append_assoc]
        exact hinvR
      · intro i hi
        rw [hedges_cons, List.mem_cons] at hi
        rcases hi with rfl | hi
        · rw [hwOut idx hidx_not_rest, Function.update_self]
        · exact hwIn i hi
      · intro i hi
        rw [hedges_cons, List.mem_cons, not_or] at hi
        rw [hwOut i hi.2, Function.update_of_ne hi.1]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem removeIncidentKernel_length :
    removeIncidentKernel.length = 94 := by
  simp [removeIncidentKernel, removeIncidentHeaderCode, sampledDeleteKernel_length]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem realToNatKernel_length : realToNatKernel.length = 17 := rfl

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem canonicalSampledBases_disjoint (n m : ℕ) :
    DisjointSampledBases (canonicalSampledBases n m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [canonicalSampledBases] <;> omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem removeIncidentLoopCode_length : removeIncidentLoopCode.length = 93 := by
  simp [removeIncidentLoopCode, removeIncidentKernel_length]

private theorem writeSelectedPositions_outside (mem : ℕ → ℕ) (pos : ℕ) (l : List ℕ) (addr : ℕ)
    (h : addr < pos ∨ pos + l.length ≤ addr) :
    writeSelectedPositions mem pos l addr = mem addr := by
  induction l generalizing mem pos with
  | nil => rfl
  | cons p rest ih =>
    rw [writeSelectedPositions, ih _ (pos + 1) (by simp at h ⊢; omega),
      Function.update_of_ne (by simp at h ⊢; omega)]

private theorem writeSelectedPositions_getElem (mem : ℕ → ℕ) (pos : ℕ) (l : List ℕ) (j : ℕ)
    (hj : j < l.length) :
    writeSelectedPositions mem pos l (pos + j) = l[j] := by
  induction l generalizing mem pos j with
  | nil => simp at hj
  | cons p rest ih =>
    cases j with
    | zero =>
      simp [writeSelectedPositions, writeSelectedPositions_outside _ (pos + 1) rest pos (Or.inl (by omega))]
    | succ j' =>
      rw [writeSelectedPositions, show pos + (j' + 1) = (pos + 1) + j' by omega,
        ih _ (pos + 1) j' (by simp at hj; omega)]
      rfl

private theorem gapPrefix_length :
    (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode).length = 35 := rfl

private theorem refresh_placed_remove (tail : OnlineProgram) :
    placedOnlineBlock
      (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
        refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
        sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
        [ .core (.jump 250) ])
      removeIncidentLoopCode
      (refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245) ++
        [ .core (.jump 32) ] ++ tail) =
      vertexRefreshProgram tail := by
  have hlen : (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
      refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
      sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
      [OnlineInstruction.core (.jump 250)]).length = 152 := by
    have hs : sampledBatchInsertKernel.length = 111 := rfl
    simp [gapKernel, GuardedGapCollector.gapCollectorCode, refreshAfterGapArith, hs]
  rw [placedOnlineBlock, hlen, vertexRefreshProgram, GuardedGapCollector.gapCollectorProgram,
    onlineCorePrefix, refreshBody]
  simp only [List.append_assoc]

private theorem refresh_placed_prepGap (tail : OnlineProgram) :
    placedOnlineBlock
      (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
        refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
        sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
        [OnlineInstruction.core (.jump 250)] ++
        removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152))
      refreshPrepGapArith
      ([ .core (.jump 32) ] ++ tail) =
      vertexRefreshProgram tail := by
  have hlen : (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
      refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
      sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
      [OnlineInstruction.core (.jump 250)] ++
      removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152)).length = 245 := by
    have hs : sampledBatchInsertKernel.length = 111 := rfl
    have hr : removeIncidentLoopCode.length = 93 := removeIncidentLoopCode_length
    simp [gapKernel, GuardedGapCollector.gapCollectorCode, refreshAfterGapArith, hs, hr]
  rw [placedOnlineBlock, hlen, vertexRefreshProgram, GuardedGapCollector.gapCollectorProgram,
    onlineCorePrefix, refreshBody]
  simp only [List.append_assoc]

private theorem refresh_placed_afterGap (tail : OnlineProgram) :
    placedOnlineBlock
      (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode)
      refreshAfterGapArith
      (sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
        [OnlineInstruction.core (.jump 250)] ++
        removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152) ++
        refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245) ++
        [ .core (.jump 32) ] ++ tail) =
      vertexRefreshProgram tail := by
  rw [placedOnlineBlock, gapPrefix_length, vertexRefreshProgram, GuardedGapCollector.gapCollectorProgram,
    onlineCorePrefix, refreshBody]
  simp only [List.append_assoc]

private theorem refresh_len_40 :
    (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
      refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35)).length = 40 := rfl

private theorem refresh_len_152 :
    (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
      refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
      sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
      [OnlineInstruction.core (.jump 250)]).length = 152 := by
  have hs : sampledBatchInsertKernel.length = 111 := rfl
  simp [gapKernel, GuardedGapCollector.gapCollectorCode, refreshAfterGapArith, hs]

private theorem refresh_len_245 :
    (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
      refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
      sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
      [OnlineInstruction.core (.jump 250)] ++
      removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152)).length = 245 := by
  have hs : sampledBatchInsertKernel.length = 111 := rfl
  have hr : removeIncidentLoopCode.length = 93 := removeIncidentLoopCode_length
  simp [gapKernel, GuardedGapCollector.gapCollectorCode, refreshAfterGapArith, hs, hr]

private theorem refresh_placed_batch (tail : OnlineProgram) :
    placedOnlineBlock
      (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
        refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35))
      sampledBatchInsertKernel
      ([ .core (.jump 250) ] ++
        removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152) ++
        refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245) ++
        [ .core (.jump 32) ] ++ tail) =
      vertexRefreshProgram tail := by
  have hlen : (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
      refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35)).length = 40 := rfl
  rw [placedOnlineBlock, hlen, vertexRefreshProgram, GuardedGapCollector.gapCollectorProgram,
    onlineCorePrefix, refreshBody]
  simp only [List.append_assoc]

private theorem refresh_get_151 (tail : OnlineProgram) :
    (vertexRefreshProgram tail)[151]? = some (.core (.jump 250)) := by
  have hlen : (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
      refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
      sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40)).length = 151 := by
    have hs : sampledBatchInsertKernel.length = 111 := rfl
    simp [gapKernel, GuardedGapCollector.gapCollectorCode, refreshAfterGapArith, hs]
  rw [vertexRefreshProgram, GuardedGapCollector.gapCollectorProgram, onlineCorePrefix, refreshBody]
  have hdecomp :
      gapKernel.map OnlineInstruction.core ++ (GuardedGapCollector.gapCollectorCode ++
        (refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
          sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
          [.core (.jump 250)] ++
          removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152) ++
          refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245) ++
          [.core (.jump 32)] ++ tail)) =
      (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
        refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
        sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40)) ++
      ([.core (.jump 250)] ++
        (removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152) ++
          refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245) ++
          [.core (.jump 32)] ++ tail)) := by
    simp only [List.append_assoc]
  rw [hdecomp, List.getElem?_append_right (by omega), hlen]
  rfl

private theorem onlineStep_core_jump (P : OnlineProgram) (n m b T : ℕ)
    (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (target : ℕ) (hdone : s.done = false)
    (hh : s.machine.halted = false) (hget : P[s.machine.pc]? = some (.core (.jump target))) :
    onlineStep P n m b T η G dec S ω s =
      {s with machine := {s.machine with pc := target}, work := s.work + 1} := by
  simp [onlineStep, arithmeticStep, hdone, hh, hget]

private theorem arithAt_pc_zero_on {s : ArithmeticState} {off : ℕ} (h : s.pc = off) :
    arithmeticAt off {s with pc := 0} = s := by
  cases s; simp [arithmeticAt] at h ⊢; exact h.symm

private theorem refreshPrepGap_correct (posStart : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h58 : s.nr 58 = posStart) :
    let a := (arithmeticStep refreshPrepGapArith)^[4] s
    a.pc = 4 ∧ a.halted = false ∧
    a.nr 43 = 0 ∧ a.nr 44 = 1 ∧ a.nr 51 = posStart ∧ a.nr 52 = 0 ∧
    (∀ r, r ≠ 43 → r ≠ 44 → r ≠ 51 → r ≠ 52 → a.nr r = s.nr r) ∧
    a.rr = s.rr ∧ a.nm = s.nm ∧ a.rm = s.rm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, refreshPrepGapArith, hpc, hh,
      h0, h58, Function.update_apply] <;>
    (try (intro r h43 h44 h51 h52; split_ifs <;> omega))

private theorem refreshAfterGap_correct (treeBase depth leafEdgeBase posStart posEnd : ℕ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h55 : s.nr 55 = treeBase) (h56 : s.nr 56 = depth)
    (h57 : s.nr 57 = leafEdgeBase) (h58 : s.nr 58 = posStart) (h51 : s.nr 51 = posEnd) :
    let a := (arithmeticStep refreshAfterGapArith)^[5] s
    a.pc = 5 ∧ a.halted = false ∧
    a.nr 10 = posStart ∧ a.nr 11 = posEnd ∧
    a.nr 12 = treeBase ∧ a.nr 13 = depth ∧ a.nr 14 = leafEdgeBase ∧
    (∀ r, r < 10 ∨ (15 ≤ r ∧ r < 100) ∨ 100 ≤ r → a.nr r = s.nr r) ∧
    a.rr = s.rr ∧ a.nm = s.nm ∧ a.rm = s.rm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, refreshAfterGapArith, hpc, hh,
      h0, h55, h56, h57, h58, h51, Function.update_apply] <;>
    (try (intro r hr; split_ifs <;> omega))

private theorem validActiveTree_congr_below {rm rm' : ℕ → ℝ} {base : ℕ} {alive : ℕ → Bool}
    (d node : ℕ) (hv : ValidActiveTree rm base alive d node)
    (hrm : ∀ x < 2 ^ d * (node + 1), rm' (base + x) = rm (base + x)) :
    ValidActiveTree rm' base alive d node := by
  induction d generalizing node with
  | zero =>
    change rm' (base + node) = _
    rw [hrm node (by simp)]; exact hv
  | succ d ih =>
    refine ⟨?_, ih (2 * node) hv.2.1 ?_, ih (2 * node + 1) hv.2.2 ?_⟩
    · change rm' (base + node) = _
      have hn : node < 2 ^ (d + 1) * (node + 1) := by
        have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      rw [hrm node hn]; exact hv.1
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1) := hx
        _ ≤ 2 ^ d * (2 * node + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * 2 ^ d * (node + 1) := by ring
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1 + 1) := hx
        _ = 2 * 2 ^ d * (node + 1) := by ring

private theorem gapSelect_mem_range (q : ℝ) (ω : ℕ → ℝ) (length : ℕ) :
    ∀ start offset x : ℕ, x ∈ gapSelect q ω start offset length →
      offset ≤ x ∧ x < offset + length := by
  induction length using Nat.strong_induction_on with
  | h length ih =>
    intro start offset x hx
    cases length with
    | zero =>
      rw [gapSelect] at hx; simp at hx
    | succ l =>
      rw [gapSelect] at hx
      split at hx
      · rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · rename_i hg; omega
        · rename_i hg
          have hsub := ih (l + 1 - geometricGap q (ω start) (l + 1) - 1) (by omega)
            (start + 1) (offset + geometricGap q (ω start) (l + 1) + 1) x hx
          omega
      · simp at hx

private theorem gapSelect_length_le (q : ℝ) (ω : ℕ → ℝ) (length : ℕ) :
    ∀ start offset : ℕ, (gapSelect q ω start offset length).length ≤ length := by
  induction length using Nat.strong_induction_on with
  | h length ih =>
    intro start offset
    cases length with
    | zero => rw [gapSelect]; simp
    | succ l =>
      rw [gapSelect]
      split
      · simp only [List.length_cons]
        have hsub := ih (l + 1 - geometricGap q (ω start) (l + 1) - 1) (by omega)
          (start + 1) (offset + geometricGap q (ω start) (l + 1) + 1)
        omega
      · simp

private def instrRrLt70 (i : ArithmeticInstruction) : Bool :=
  match i with
  | .realConst d _ | .realAdd d _ _ | .realSub d _ _ | .realMul d _ _ | .realDiv d _ _ | .realLoad d _ =>
      decide (d < 70)
  | _ => true

private theorem sampledBatchInsertKernel_rr_check :
    ∀ i ∈ sampledBatchInsertKernel, instrRrLt70 i = true := by
  decide

private theorem sampledBatchInsertKernel_rr_frame (k : ℕ) (s : ArithmeticState) :
    ∀ r, 70 ≤ r → ((arithmeticStep sampledBatchInsertKernel)^[k] s).rr r = s.rr r := by
  induction k generalizing s with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro r hr
    rw [Function.iterate_succ_apply, ih _ r hr]
    cases hh : s.halted with
    | true => simp [arithmeticStep, hh]
    | false =>
      cases hget : sampledBatchInsertKernel[s.pc]? with
      | none => simp [arithmeticStep, hh, hget]
      | some ins =>
        have hchk := sampledBatchInsertKernel_rr_check ins (List.mem_of_getElem? hget)
        cases ins <;> simp [instrRrLt70] at hchk <;> simp [arithmeticStep, hh, hget]
        all_goals first
          | exact Function.update_of_ne (by omega) _ _
          | (split <;> rfl)
          | rfl

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

set_option maxHeartbeats 1500000 in
/-- A refresh preserves every real-memory cell between the output weights
and gap scratch, including rank trees placed before the current vertex tree. -/
private theorem vertexRefreshProgram_with_trace (tail : OnlineProgram)
    (b : SampledBases) (hdisj : DisjointSampledBases b)
    (G : Graph) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ)
    (alive : ℕ → Bool) (depth treeBase leafEdgeBase posStart gapScratchBase v len cap n m bk T : ℕ)
    (η p wNew : ℝ) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hinv : SampledGraphInv b G H halves w s.machine.nm s.machine.rm)
    (hb : SampledBaseRegs b s.machine.nr)
    (hvalid : ValidActiveTree s.machine.rm treeBase alive depth 1)
    (hv : v < b.n)
    (hpos_low : b.halfEdgeIdxBase + (2 * b.m + 1) ≤ posStart)
    (hleaf_low : b.edgeIdBase ≤ leafEdgeBase)
    (hleaf_hi : leafEdgeBase + 2 ^ (depth + 1) ≤ posStart)
    (hspace : posStart + len ≤ gapScratchBase)
    (htree_low : b.m ≤ treeBase)
    (htree_hi : treeBase + 2 ^ (depth + 1) ≤ gapScratchBase)
    (hlen : len = (activeTreeLeaves alive depth 1).length)
    (hcap : len ≤ cap)
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hpc : s.machine.pc = 152) (hh : s.machine.halted = false) (hd : s.done = false)
    (h0 : s.machine.nr 0 = 0) (h10 : s.machine.nr 10 = v)
    (h40 : s.machine.nr 40 = len) (h41 : s.machine.nr 41 = gapScratchBase)
    (h55 : s.machine.nr 55 = treeBase) (h56 : s.machine.nr 56 = depth)
    (h57 : s.machine.nr 57 = leafEdgeBase) (h58 : s.machine.nr 58 = posStart)
    (hrr20 : s.machine.rr 20 = wNew) (hrr40 : s.machine.rr 40 = p)
    (selectedEdges : List ℕ)
    (hedges : selectedEdges =
      (gapSelect p ω s.history.2.2.length 0 len).map
        (fun r => s.machine.nm (leafEdgeBase + (activeTreeLeaves alive depth 1)[r]?.getD 0)))
    (hnodup : selectedEdges.Nodup)
    (hinc : ∀ idx ∈ selectedEdges,
      idx < G.length ∧ (let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = v ∨ e.v = v)) :
    let selected := gapSelect p ω s.history.2.2.length 0 len
    ∃ steps ≤ (5 + 93 * (halves v).length) + 5 +
        (19 + 18 * (cap.log2 + 1)) * (selected.length + 1) + 5 +
        (1 + selected.length * (87 + 9 * depth + (depth + 1) * (5 * depth + 10))) + 1,
      GapDrawTrace (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)
        s steps p ω s.history.2.2.length len ∧
      ∃ (H_rem : List ℕ) (halves' : ℕ → List ℕ) (w' : ℕ → ℝ),
      let a := (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)^[steps] s
      a.machine.pc = 250 ∧ a.machine.halted = false ∧ a.done = false ∧
      a.work = s.work + steps ∧
      a.history.2.2.length = s.history.2.2.length + GuardedGapCollector.draws p ω s.history.2.2.length len ∧
      a.history.1 = s.history.1 ∧ a.history.2.1 = s.history.2.1 ∧
      a.G = s.G ∧ a.outputs = s.outputs ∧ a.message = s.message ∧
      a.machine.nr 0 = 0 ∧
      (∀ r, 100 ≤ r → a.machine.nr r = s.machine.nr r) ∧
      (∀ r, 55 ≤ r → r < 60 → a.machine.nr r = s.machine.nr r) ∧
      (∀ r, 70 ≤ r → r < 90 → a.machine.nr r = s.machine.nr r) ∧
      a.machine.rr 20 = wNew ∧
      (∀ r, 70 ≤ r → a.machine.rr r = s.machine.rr r) ∧
      (∀ addr, b.edgeIdBase ≤ addr → addr < posStart → a.machine.nm addr = s.machine.nm addr) ∧
      (∀ addr, b.m ≤ addr → addr < gapScratchBase → a.machine.rm addr = s.machine.rm addr) ∧
      SampledGraphInv b G (H_rem ++ selectedEdges) halves' w' a.machine.nm a.machine.rm ∧
      H_rem.Perm (H.filter fun idx =>
        let e := G.getD idx ⟨0, 0, 0, 0⟩
        e.u ≠ v ∧ e.v ≠ v) ∧
      (∀ idx ∈ selectedEdges, w' idx = wNew) ∧
      (∀ idx ∉ selectedEdges, w' idx = w idx) := by
  dsimp only
  -- Phase 1: removeIncidentLoopCode at offset 152
  obtain ⟨krem_raw, hkrem_raw, H_rem, halves1, hhalt1, hinv1, _, hperm1,
      hr10_1, h10_1, hr40_1, hr100_1, hrrlo_1, hrrhi_1, hnm1, hrm1⟩ :=
    removeIncidentKernel_correct b hdisj G H halves w {s.machine with pc := 0} v hv
      hinv hb rfl hh h0 h10
  obtain ⟨krem, hkrem_lt, hpc_rem, hh_rem, hnr_rem, hrr_rem, hnm_rem, hrm_rem⟩ :=
    removeIncident_to_exit93 krem_raw {s.machine with pc := 0} (by simp) hh hhalt1
  have hrem_placed := placed_online_iterate
    (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
      refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
      sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
      [OnlineInstruction.core (.jump 250)])
    (refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245) ++
      [OnlineInstruction.core (.jump 32)] ++ tail)
    removeIncidentLoopCode
    n m bk T krem η G dec S ω s {s.machine with pc := 0} hd hh_rem
  rw [refresh_placed_remove, refresh_len_152, arithAt_pc_zero_on hpc] at hrem_placed
  set s1 := (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)^[krem] s
  have hs1_pc : s1.machine.pc = 245 := by
    rw [hrem_placed]; simp only [arithmeticAt, hpc_rem]
  have hs1_hh : s1.machine.halted = false := by rw [hrem_placed]; exact hh_rem
  have hs1_hd : s1.done = false := by rw [hrem_placed]; exact hd
  have hs1_work : s1.work = s.work + krem := by rw [hrem_placed]
  have hs1_hist : s1.history = s.history := by rw [hrem_placed]
  have hs1_G : s1.G = s.G := by rw [hrem_placed]
  have hs1_out : s1.outputs = s.outputs := by rw [hrem_placed]
  have hs1_msg : s1.message = s.message := by rw [hrem_placed]
  have hs1_nr_eq : ∀ r, s1.machine.nr r = ((arithmeticStep removeIncidentKernel)^[krem_raw] {s.machine with pc := 0}).nr r := by
    intro r; rw [hrem_placed]; exact congrFun hnr_rem r
  have hs1_rr_eq : ∀ r, s1.machine.rr r = ((arithmeticStep removeIncidentKernel)^[krem_raw] {s.machine with pc := 0}).rr r := by
    intro r; rw [hrem_placed]; exact congrFun hrr_rem r
  have hs1_nm_eq : s1.machine.nm = ((arithmeticStep removeIncidentKernel)^[krem_raw] {s.machine with pc := 0}).nm := by
    rw [hrem_placed]; exact hnm_rem
  have hs1_rm_eq : s1.machine.rm = ((arithmeticStep removeIncidentKernel)^[krem_raw] {s.machine with pc := 0}).rm := by
    rw [hrem_placed]; exact hrm_rem
  have hs1_0 : s1.machine.nr 0 = 0 := by rw [hs1_nr_eq, hr10_1 0 (by omega)]; exact h0
  have hs1_40 : s1.machine.nr 40 = len := by rw [hs1_nr_eq, hr40_1 40 (by omega) (by omega)]; exact h40
  have hs1_41 : s1.machine.nr 41 = gapScratchBase := by rw [hs1_nr_eq, hr40_1 41 (by omega) (by omega)]; exact h41
  have hs1_55 : s1.machine.nr 55 = treeBase := by rw [hs1_nr_eq, hr40_1 55 (by omega) (by omega)]; exact h55
  have hs1_56 : s1.machine.nr 56 = depth := by rw [hs1_nr_eq, hr40_1 56 (by omega) (by omega)]; exact h56
  have hs1_57 : s1.machine.nr 57 = leafEdgeBase := by rw [hs1_nr_eq, hr40_1 57 (by omega) (by omega)]; exact h57
  have hs1_58 : s1.machine.nr 58 = posStart := by rw [hs1_nr_eq, hr40_1 58 (by omega) (by omega)]; exact h58
  have hs1_rr20 : s1.machine.rr 20 = wNew := by rw [hs1_rr_eq, hrrlo_1 20 (by omega)]; exact hrr20
  have hs1_rr40 : s1.machine.rr 40 = p := by rw [hs1_rr_eq, hrrhi_1 40 (by omega)]; exact hrr40
  -- Phase 2: refreshPrepGapArith (offset 245) + jump 32 (PC 249)
  obtain ⟨hpg_pc, hpg_hh, hpg_43, hpg_44, hpg_51, hpg_52, hpg_nr, hpg_rr, hpg_nm, hpg_rm⟩ :=
    refreshPrepGap_correct posStart {s1.machine with pc := 0} rfl hs1_hh hs1_0 hs1_58
  have hpg_placed := placed_online_iterate
    (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
      refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
      sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
      [OnlineInstruction.core (.jump 250)] ++
      removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152))
    ([OnlineInstruction.core (.jump 32)] ++ tail)
    refreshPrepGapArith
    n m bk T 4 η G dec S ω s1 {s1.machine with pc := 0} hs1_hd hpg_hh
  rw [refresh_placed_prepGap, refresh_len_245, arithAt_pc_zero_on hs1_pc] at hpg_placed
  set s2a := (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)^[4] s1
  have hs2a_pc : s2a.machine.pc = 249 := by
    rw [hpg_placed]; simp only [arithmeticAt, hpg_pc]
  have hs2a_hh : s2a.machine.halted = false := by rw [hpg_placed]; exact hpg_hh
  have hs2a_hd : s2a.done = false := by rw [hpg_placed]; exact hs1_hd
  have hs2a_jump := onlineStep_core_jump (vertexRefreshProgram tail) n m bk T η G dec S ω
    s2a 32 hs2a_hd hs2a_hh (by rw [hs2a_pc]; exact refresh_get_249 tail)
  set s2 := onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω s2a
  have hs2_eq : s2 = {s2a with machine := {s2a.machine with pc := 32}, work := s2a.work + 1} :=
    hs2a_jump
  have hs2_pc : s2.machine.pc = 32 := by rw [hs2_eq]
  have hs2_hh : s2.machine.halted = false := by rw [hs2_eq]; exact hs2a_hh
  have hs2_hd : s2.done = false := by rw [hs2_eq]; exact hs2a_hd
  have hs2_work : s2.work = s1.work + 5 := by rw [hs2_eq, hpg_placed]
  have hs2_hist : s2.history = s.history := by rw [hs2_eq, hpg_placed]; exact hs1_hist
  have hs2_G : s2.G = s.G := by rw [hs2_eq, hpg_placed]; exact hs1_G
  have hs2_out : s2.outputs = s.outputs := by rw [hs2_eq, hpg_placed]; exact hs1_out
  have hs2_msg : s2.message = s.message := by rw [hs2_eq, hpg_placed]; exact hs1_msg
  have hs2_nr_eq : ∀ r, r ≠ 43 → r ≠ 44 → r ≠ 51 → r ≠ 52 → s2.machine.nr r = s1.machine.nr r := by
    intro r h43 h44 h51 h52; rw [hs2_eq, hpg_placed]; exact hpg_nr r h43 h44 h51 h52
  have hs2_rr_eq : s2.machine.rr = s1.machine.rr := by rw [hs2_eq, hpg_placed]; exact hpg_rr
  have hs2_nm_eq : s2.machine.nm = s1.machine.nm := by rw [hs2_eq, hpg_placed]; exact hpg_nm
  have hs2_rm_eq : s2.machine.rm = s1.machine.rm := by rw [hs2_eq, hpg_placed]; exact hpg_rm
  have hs2_43 : s2.machine.nr 43 = 0 := by rw [hs2_eq, hpg_placed]; exact hpg_43
  have hs2_51 : s2.machine.nr 51 = posStart := by rw [hs2_eq, hpg_placed]; exact hpg_51
  have hs2_52 : s2.machine.nr 52 = 0 := by rw [hs2_eq, hpg_placed]; exact hpg_52
  have hin2 : GapCollectorInput s2 p gapScratchBase posStart 0 len :=
    ⟨hs2_pc, (hs2_nr_eq 40 (by omega) (by omega) (by omega) (by omega)).trans hs1_40,
     (hs2_nr_eq 41 (by omega) (by omega) (by omega) (by omega)).trans hs1_41,
     hs2_51, hs2_52, (congrFun hs2_rr_eq 40).trans hs1_rr40, hs2_hh, hs2_hd⟩
  -- Phase 3: gapCollector_with_frame from PC 32 to PC 35
  obtain ⟨kgap, hkgap, htrace, hs3_pc, hs3_51, hs3_nm_below, hs3_rm_below, hs3_nr_gap, hs3_rr_gap,
      hs3_work, hs3_draws, hs3_h1, hs3_h21, hs3_G, hs3_out, hs3_msg, hs3_hd, hs3_hh⟩ :=
    gapCollector_with_frame_and_trace (refreshBody ++ tail) n m bk T cap gapScratchBase η G dec S ω p
      s2 posStart 0 len hin2 hs2_43 hcap hspace hp hω
  set s3 := (onlineStep (GuardedGapCollector.gapCollectorProgram (refreshBody ++ tail)) n m bk T η G dec S ω)^[kgap] s2
  have hs3_hist_len : s2.history.2.2.length = s.history.2.2.length := by rw [hs2_hist]
  rw [hs3_hist_len] at hkgap hs3_51 hs3_nm_below hs3_draws
  -- Phase 4: refreshAfterGapArith at offset 35
  have hs3_0 : s3.machine.nr 0 = 0 :=
    (hs3_nr_gap 0 (by omega)).trans ((hs2_nr_eq 0 (by omega) (by omega) (by omega) (by omega)).trans hs1_0)
  have hs3_55 : s3.machine.nr 55 = treeBase :=
    (hs3_nr_gap 55 (by omega)).trans ((hs2_nr_eq 55 (by omega) (by omega) (by omega) (by omega)).trans hs1_55)
  have hs3_56 : s3.machine.nr 56 = depth :=
    (hs3_nr_gap 56 (by omega)).trans ((hs2_nr_eq 56 (by omega) (by omega) (by omega) (by omega)).trans hs1_56)
  have hs3_57 : s3.machine.nr 57 = leafEdgeBase :=
    (hs3_nr_gap 57 (by omega)).trans ((hs2_nr_eq 57 (by omega) (by omega) (by omega) (by omega)).trans hs1_57)
  have hs3_58 : s3.machine.nr 58 = posStart :=
    (hs3_nr_gap 58 (by omega)).trans ((hs2_nr_eq 58 (by omega) (by omega) (by omega) (by omega)).trans hs1_58)
  obtain ⟨hag_pc, hag_hh, hag_10, hag_11, hag_12, hag_13, hag_14, hag_nr, hag_rr, hag_nm, hag_rm⟩ :=
    refreshAfterGap_correct treeBase depth leafEdgeBase posStart
      (posStart + (gapSelect p ω s.history.2.2.length 0 len).length)
      {s3.machine with pc := 0} rfl hs3_hh hs3_0 hs3_55 hs3_56 hs3_57 hs3_58 hs3_51
  have hag_placed := placed_online_iterate
    (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode)
    (sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
      [OnlineInstruction.core (.jump 250)] ++
      removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152) ++
      refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245) ++
      [OnlineInstruction.core (.jump 32)] ++ tail)
    refreshAfterGapArith
    n m bk T 5 η G dec S ω s3 {s3.machine with pc := 0} hs3_hd hag_hh
  rw [refresh_placed_afterGap, gapPrefix_length, arithAt_pc_zero_on hs3_pc] at hag_placed
  set s4 := (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)^[5] s3
  have hs4_pc : s4.machine.pc = 40 := by
    rw [hag_placed]; simp only [arithmeticAt, hag_pc]
  have hs4_hh : s4.machine.halted = false := by rw [hag_placed]; exact hag_hh
  have hs4_hd : s4.done = false := by rw [hag_placed]; exact hs3_hd
  have hs4_work : s4.work = s3.work + 5 := by rw [hag_placed]
  have hs4_hist : s4.history = s3.history := by rw [hag_placed]
  have hs4_G : s4.G = s3.G := by rw [hag_placed]
  have hs4_out : s4.outputs = s3.outputs := by rw [hag_placed]
  have hs4_msg : s4.message = s3.message := by rw [hag_placed]
  have hs4_nr_eq : ∀ r, r < 10 ∨ 15 ≤ r → s4.machine.nr r = s3.machine.nr r := by
    intro r hr; rw [hag_placed]; exact hag_nr r (by omega)
  have hs4_10 : s4.machine.nr 10 = posStart := by rw [hag_placed]; exact hag_10
  have hs4_11 : s4.machine.nr 11 = posStart + (gapSelect p ω s.history.2.2.length 0 len).length := by
    rw [hag_placed]; exact hag_11
  have hs4_12 : s4.machine.nr 12 = treeBase := by rw [hag_placed]; exact hag_12
  have hs4_13 : s4.machine.nr 13 = depth := by rw [hag_placed]; exact hag_13
  have hs4_14 : s4.machine.nr 14 = leafEdgeBase := by rw [hag_placed]; exact hag_14
  have hs4_rr_eq : s4.machine.rr = s3.machine.rr := by rw [hag_placed]; exact hag_rr
  have hs4_nm_eq : s4.machine.nm = s3.machine.nm := by rw [hag_placed]; exact hag_nm
  have hs4_rm_eq : s4.machine.rm = s3.machine.rm := by rw [hag_placed]; exact hag_rm
  -- Phase 5: sampledBatchInsertKernel at offset 40
  have hs4_nm_lt_pos : ∀ addr, b.edgeIdBase ≤ addr → addr < posStart → s4.machine.nm addr = s.machine.nm addr := by
    intro addr hlo hhi
    rw [hs4_nm_eq, hs3_nm_below addr (by omega),
      writeSelectedPositions_outside _ _ _ addr (Or.inl hhi),
      hs2_nm_eq, hs1_nm_eq, hnm1 addr hlo]
  have hs4_rm_lt_gap : ∀ addr, b.m ≤ addr → addr < gapScratchBase → s4.machine.rm addr = s.machine.rm addr := by
    intro addr hlo hhi
    rw [hs4_rm_eq, hs3_rm_below addr hhi, hs2_rm_eq, hs1_rm_eq, hrm1 addr hlo]
  have hvalid4 : ValidActiveTree ({s4.machine with pc := 0}).rm treeBase alive depth 1 :=
    validActiveTree_congr_below depth 1 hvalid fun x hx =>
      hs4_rm_lt_gap (treeBase + x) (by omega) (by omega)
  have hinv4 : SampledGraphInv b G H_rem halves1 w ({s4.machine with pc := 0}).nm ({s4.machine with pc := 0}).rm := by
    apply sampledGraphInv_congr_below hdisj (nm := s1.machine.nm) (rm := s1.machine.rm)
    · simpa [hs1_nm_eq, hs1_rm_eq] using hinv1
    · intro addr ha
      change s4.machine.nm addr = s1.machine.nm addr
      rw [hs4_nm_eq, hs3_nm_below addr (by omega),
        writeSelectedPositions_outside _ _ _ addr (Or.inl (by omega)), hs2_nm_eq]
    · intro addr ha
      change s4.machine.rm addr = s1.machine.rm addr
      rw [hs4_rm_eq, hs3_rm_below addr (by omega), hs2_rm_eq]
  have hb4 : SampledBaseRegs b {s4.machine with pc := 0}.nr := by
    change SampledBaseRegs b s4.machine.nr
    have heq100 : ∀ r, 100 ≤ r → s4.machine.nr r = s.machine.nr r := fun r hr =>
      (hs4_nr_eq r (Or.inr (by omega))).trans ((hs3_nr_gap r (by omega)).trans
        ((hs2_nr_eq r (by omega) (by omega) (by omega) (by omega)).trans
          ((hs1_nr_eq r).trans (hr100_1 r hr))))
    exact ⟨(heq100 101 (by omega)).trans hb.hSlotIdx,
      (heq100 102 (by omega)).trans hb.hhSlot1,
      (heq100 103 (by omega)).trans hb.hdegH,
      (heq100 104 (by omega)).trans hb.hheadH,
      (heq100 105 (by omega)).trans hb.hnextH,
      (heq100 106 (by omega)).trans hb.hprevH,
      (heq100 107 (by omega)).trans hb.hedgeId,
      (heq100 108 (by omega)).trans hb.hedgeU,
      (heq100 109 (by omega)).trans hb.hedgeV,
      (heq100 110 (by omega)).trans hb.hhalfIdx⟩
  have hs4_0 : ({s4.machine with pc := 0}).nr 0 = 0 := by
    change s4.machine.nr 0 = 0
    exact (hs4_nr_eq 0 (Or.inl (by omega))).trans hs3_0
  have hs4_rr20 : ({s4.machine with pc := 0}).rr 20 = wNew := by
    change s4.machine.rr 20 = wNew
    rw [congrFun hs4_rr_eq 20, hs3_rr_gap 20 (by omega), congrFun hs2_rr_eq 20, hs1_rr20]
  have hsel4 : ∀ j (hj : j < (gapSelect p ω s.history.2.2.length 0 len).length),
      ({s4.machine with pc := 0}).nm (posStart + j) = (gapSelect p ω s.history.2.2.length 0 len)[j] ∧
      (gapSelect p ω s.history.2.2.length 0 len)[j] < (activeTreeLeaves alive depth 1).length := by
    intro j hj
    constructor
    · change s4.machine.nm (posStart + j) = _
      have hj_len : j < len :=
        hj.trans_le (gapSelect_length_le p ω len s.history.2.2.length 0)
      have hbd : posStart + j < gapScratchBase := by omega
      rw [hs4_nm_eq, hs3_nm_below _ hbd, writeSelectedPositions_getElem _ posStart _ j hj]
    · rw [← hlen]
      simpa using (gapSelect_mem_range p ω len s.history.2.2.length 0 _ (List.getElem_mem hj)).2
  have hedges4 : selectedEdges =
      (gapSelect p ω s.history.2.2.length 0 len).map
        (fun r => ({s4.machine with pc := 0}).nm (leafEdgeBase + (activeTreeLeaves alive depth 1)[r]?.getD 0)) := by
    rw [hedges]
    apply List.map_congr_left
    intro r hr
    by_cases hlt : r < (activeTreeLeaves alive depth 1).length
    · have hmem : (activeTreeLeaves alive depth 1)[r] ∈ activeTreeLeaves alive depth 1 := List.getElem_mem hlt
      have hrb := (activeTreeLeaves_range alive depth 1 _ hmem).2
      have hgetd : (activeTreeLeaves alive depth 1)[r]?.getD 0 = (activeTreeLeaves alive depth 1)[r] := by
        simp [List.getElem?_eq_getElem hlt]
      rw [hgetd, hs4_nm_lt_pos _ (by omega) (by omega)]
    · have hgetd : (activeTreeLeaves alive depth 1)[r]?.getD 0 = 0 := by
        rw [List.getElem?_eq_none (by omega)]; rfl
      have h1pos : 1 ≤ 2 ^ (depth + 1) := Nat.one_le_pow _ _ (by omega)
      rw [hgetd, Nat.add_zero, hs4_nm_lt_pos leafEdgeBase hleaf_low (by omega)]
  have hnew4 : ∀ idx ∈ selectedEdges, idx < G.length ∧ idx ∉ H_rem := by
    intro idx hidx
    obtain ⟨hlt, hinc_idx⟩ := hinc idx hidx
    refine ⟨hlt, ?_⟩
    intro hmem
    have hfilt := (hperm1.mem_iff.mp hmem)
    rw [List.mem_filter] at hfilt
    simp only [decide_eq_true_eq] at hfilt
    rcases hinc_idx with hu | hv_eq
    · exact hfilt.2.1 hu
    · exact hfilt.2.2 hv_eq
  obtain ⟨kins, hkins, halves', w', hins_pc, hins_hh, hins_0, hins_40_60, hins_70_90, hins_ge100,
      hins_rr20, hins_nm_frame, hins_rm_frame, hins_inv, hwIn, hwOut⟩ :=
    sampledBatchInsertKernel_correct b hdisj G H_rem halves1 w alive depth treeBase posStart leafEdgeBase
      wNew (gapSelect p ω s.history.2.2.length 0 len) {s4.machine with pc := 0}
      (by have := hdisj.hedgeU; have := hdisj.hedgeV; have := hdisj.hhalfIdx; omega)
      hleaf_low htree_low hvalid4 hinv4 hb4 rfl hs4_hh hs4_0 hs4_10 hs4_11 hs4_12 hs4_13 hs4_14
      hs4_rr20 hsel4 selectedEdges hedges4 hnodup hnew4
  have hins_placed := placed_online_iterate
    (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
      refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35))
    ([OnlineInstruction.core (.jump 250)] ++
      removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152) ++
      refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245) ++
      [OnlineInstruction.core (.jump 32)] ++ tail)
    sampledBatchInsertKernel
    n m bk T kins η G dec S ω s4 {s4.machine with pc := 0} hs4_hd hins_hh
  rw [refresh_placed_batch, refresh_len_40, arithAt_pc_zero_on hs4_pc] at hins_placed
  set s5 := (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)^[kins] s4
  have hs5_pc : s5.machine.pc = 151 := by
    rw [hins_placed]; simp only [arithmeticAt, hins_pc]
  have hs5_hh : s5.machine.halted = false := by rw [hins_placed]; exact hins_hh
  have hs5_hd : s5.done = false := by rw [hins_placed]; exact hs4_hd
  have hs5_jump := onlineStep_core_jump (vertexRefreshProgram tail) n m bk T η G dec S ω
    s5 250 hs5_hd hs5_hh (by rw [hs5_pc]; exact refresh_get_151 tail)
  set s6 := onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω s5
  have hsteps_bound :
      1 + (kins + (5 + (kgap + (5 + krem)))) ≤
        (5 + 93 * (halves v).length) + 5 +
        (19 + 18 * (cap.log2 + 1)) * ((gapSelect p ω s.history.2.2.length 0 len).length + 1) + 5 +
        (1 + (gapSelect p ω s.history.2.2.length 0 len).length *
          (87 + 9 * depth + (depth + 1) * (5 * depth + 10))) + 1 := by
    omega
  refine ⟨1 + (kins + (5 + (kgap + (5 + krem)))), hsteps_bound, ?_, H_rem, halves', w', ?_⟩
  · intro j rem h
    rw [hs3_hist_len] at htrace
    obtain ⟨i,hi,hv⟩ := htrace j rem h
    refine ⟨i+(5+krem),by omega,?_⟩
    rw [Function.iterate_add_apply]
    have he : (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)^[5+krem] s = s2 := by
      rw [Function.iterate_add_apply,show (5:ℕ) = 1+4 by rfl,Function.iterate_add_apply,Function.iterate_one]
    rw [he]; exact hv
  have hseq :
      (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)^[1 + (kins + (5 + (kgap + (5 + krem))))] s = s6 := by
    rw [Function.iterate_add_apply, Function.iterate_one]; congr 1
    change (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)^[kins + (5 + (kgap + (5 + krem)))] s = s5
    rw [Function.iterate_add_apply]; congr 1
    change (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)^[5 + (kgap + (5 + krem))] s = s4
    rw [Function.iterate_add_apply]; congr 1
    change (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)^[kgap + (5 + krem)] s = s3
    rw [Function.iterate_add_apply]; congr 1
    change (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)^[5 + krem] s = s2
    rw [Function.iterate_add_apply, show (5 : ℕ) = 1 + 4 by rfl, Function.iterate_add_apply, Function.iterate_one]
  rw [hseq, hs5_jump]
  refine ⟨rfl, hs5_hh, hs5_hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwIn, hwOut⟩
  · rw [hins_placed]; dsimp only; rw [hs4_work, hs3_work, hs2_work, hs1_work]; omega
  · rw [hins_placed]; dsimp only; rw [hs4_hist]; exact hs3_draws
  · rw [hins_placed]; dsimp only; rw [hs4_hist]; exact hs3_h1.trans (hs2_hist.symm ▸ rfl)
  · rw [hins_placed]; dsimp only; rw [hs4_hist]; exact hs3_h21.trans (hs2_hist.symm ▸ rfl)
  · rw [hins_placed]; dsimp only; rw [hs4_G, hs3_G, hs2_G]
  · rw [hins_placed]; dsimp only; rw [hs4_out, hs3_out, hs2_out]
  · rw [hins_placed]; dsimp only; rw [hs4_msg, hs3_msg, hs2_msg]
  · rw [hins_placed]; exact hins_0
  · intro r hr
    rw [hins_placed]
    exact (hins_ge100 r hr).trans ((hs4_nr_eq r (Or.inr (by omega))).trans
      ((hs3_nr_gap r (by omega)).trans ((hs2_nr_eq r (by omega) (by omega) (by omega) (by omega)).trans
        ((hs1_nr_eq r).trans (hr100_1 r hr)))))
  · intro r h55r h60r
    rw [hins_placed]
    exact (hins_40_60 r (by omega) h60r).trans ((hs4_nr_eq r (Or.inr (by omega))).trans
      ((hs3_nr_gap r (by omega)).trans ((hs2_nr_eq r (by omega) (by omega) (by omega) (by omega)).trans
        ((hs1_nr_eq r).trans (hr40_1 r (by omega) (by omega))))))
  · intro r h70r h90r
    rw [hins_placed]
    exact (hins_70_90 r h70r h90r).trans ((hs4_nr_eq r (Or.inr (by omega))).trans
      ((hs3_nr_gap r (by omega)).trans ((hs2_nr_eq r (by omega) (by omega) (by omega) (by omega)).trans
        ((hs1_nr_eq r).trans (hr40_1 r (by omega) (by omega))))))
  · rw [hins_placed]; exact hins_rr20
  · intro r h70r
    have hrr5 := sampledBatchInsertKernel_rr_frame kins {s4.machine with pc := 0} r h70r
    change ((arithmeticStep sampledBatchInsertKernel)^[kins] {s4.machine with pc := 0}).rr r = s4.machine.rr r at hrr5
    rw [hins_placed]; dsimp only [arithmeticAt]
    rw [hrr5, congrFun hs4_rr_eq r, hs3_rr_gap r (by omega), congrFun hs2_rr_eq r,
      hs1_rr_eq r, hrrhi_1 r (by omega)]
  · intro addr ha hb_pos
    rw [hins_placed]
    exact (hins_nm_frame addr ha).trans (hs4_nm_lt_pos addr ha hb_pos)
  · intro addr ha hb_gap
    rw [hins_placed]
    exact (hins_rm_frame addr ha).trans (hs4_rm_lt_gap addr ha hb_gap)
  · rw [hins_placed]; exact hins_inv
  · exact hperm1

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem halves_length_lt_pow {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm) (v : Fin b.n) :
    (halves v.val).length ≤ 2 * b.m := by
  have hnodup : (halves v.val).Nodup := (hinv.half_inv v.val v.isLt).nodup
  have hsub : (halves v.val).toFinset ⊆ ((List.range (2 * b.m)).map (· + 1)).toFinset := by
    intro h hh
    rw [List.mem_toFinset] at hh ⊢
    obtain ⟨j, _, hjG, hdir⟩ := (hinv.half_spec v.val v.isLt h).mp hh
    have hjm : j < b.m := hjG.trans_le hinv.gm
    have hpos : 1 ≤ h ∧ h ≤ 2 * b.m := by rcases hdir with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    exact List.mem_map.mpr ⟨h - 1, List.mem_range.mpr (by omega), by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup] at hcard
  exact hcard.trans (by simpa using List.toFinset_card_le ((List.range (2 * b.m)).map (· + 1)))

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapLeafUpdateCode_length : heapLeafUpdateCode.length = 28 := by
  simp [heapLeafUpdateCode, counterPathKernel, counterSummaryKernel]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem phase1Arith_length : phase1Arith.length = 31 := by
  simp [phase1Arith, heapLeafUpdateCode_length]

private theorem phase2PrefixArith_length : phase2PrefixArith.length = 6 := rfl

private theorem phase45Arith_length : phase45Arith.length = 42 := by
  simp [phase45Arith, phase4Arith, heapLeafUpdateCode_length]

private theorem rankKernel_length' : rankKernel.length = 17 := by
  simp [rankKernel]

private theorem counterContractCode_length : counterContractCode.length = 98 := by
  simp [counterContractCode, phase1Arith_length, phase2PrefixArith_length,
    rankKernel_length', phase45Arith_length]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem refreshPrepCode_length : refreshPrepCode.length = 38 := by
  simp [refreshPrepCode, rpPre, saveIncidentCode, rpMid, realToNatKernel_length]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem arithmeticAt_pc_zero_eq (off : ℕ) (x : ArithmeticState) (hx : x.pc = off) :
    arithmeticAt off { x with pc := 0 } = x := by
  rcases x with ⟨pc, nr, rr, nm, rm, halted⟩
  simp [arithmeticAt] at hx ⊢
  exact hx.symm

private theorem gapSelect_range_nodup (q : ℝ) (ω : ℕ → ℝ) (length : ℕ) :
    ∀ start offset : ℕ,
      (∀ x ∈ gapSelect q ω start offset length, offset ≤ x ∧ x < offset + length) ∧
      (gapSelect q ω start offset length).Nodup ∧
      (gapSelect q ω start offset length).length ≤ length := by
  induction length using Nat.strong_induction_on with
  | h length ih =>
    intro start offset
    cases length with
    | zero =>
      rw [gapSelect]
      simp
    | succ l =>
      rw [gapSelect]
      split
      · rename_i hg
        have hlt : l + 1 - geometricGap q (ω start) (l + 1) - 1 < l + 1 := by omega
        obtain ⟨hr, hnd, hlen⟩ := ih _ hlt (start + 1) (offset + geometricGap q (ω start) (l + 1) + 1)
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := hr x hx'; omega
        · refine List.nodup_cons.mpr ⟨?_, hnd⟩
          intro hmem
          have := hr _ hmem
          omega
        · simp only [List.length_cons]; omega
      · simp

set_option maxRecDepth 8192 in
private theorem heapInitFront_nil_length (K : ℕ) : (heapInitFront K []).length = 532 := by
  have len409 : (forestInitFront K []).length = 409 := by
    have len294 : (indexedScanFront K []).length = 294 := rfl
    have hbf : buildForestEntry.length = 48 := rfl
    have hfa : forestAddressCode.length = 15 := rfl
    have hfp : forestParentCode.length = 11 := rfl
    have hfl : forestLeafTablesCode.length = 9 := rfl
    have hfc : (forestCapacityCode K).length = 28 := by
      simp [forestCapacityCode, placedArithBlock, log2Kernel, forestParamCode]
    have lenPre : (forestInitPrefix K).length = 115 := by
      simp [forestInitPrefix, placedOnlineBlock, forestPrepOnline, forestBuildArith,
        hfc, hfa, hfp, hfl, hbf]
    have hlay : forestInitFront K [] = indexedScanFront K [] ++
        (forestInitPrefix K).map (OnlinePlacement.relocateOnline 294) := by
      simp only [forestInitFront, forestInitTail, indexedScanFront, sampledScanFront,
        List.append_nil, List.append_assoc]
    rw [hlay, List.length_append, List.length_map, len294, lenPre]
  have h123 : heapInitCode.length = 123 := by
    simp [heapInitCode, heapAddrCode, counterHeapInitCode, degreeHeapInitCode]
    decide
  have hsplit : heapInitFront K [] =
      forestInitFront K [] ++ heapInitCode.map (OnlineInstruction.core ∘ relocateArithmetic 409) := by
    simp only [heapInitFront, heapInitTail, forestInitFront, forestInitTail,
      indexedScanFront, sampledScanFront, List.append_nil, List.append_assoc]
  rw [hsplit, List.length_append, List.length_map, len409, h123]

private theorem sampledRefreshProgram_split_tail (K : ℕ) :
    sampledRefreshProgram K = heapInitFront K [] ++ sampledLoopTail := by
  simp [sampledRefreshProgram, heapInitFront, forestInitFront, heapInitTail,
    forestInitTail, indexedScanFront, sampledScanFront, List.append_assoc]

private theorem refreshPrep_to_vertexRefresh_arith (s : ArithmeticState) (p : ℝ)
    (hpc : s.pc = 0) (hh : s.halted = false) (hp131 : s.rr 131 = p) :
    let code : List ArithmeticInstruction := [.realConst 40 1, .realSub 40 40 131, .jump 155]
    (arithmeticStep code)^[3] s =
      { s with pc := 155, rr := Function.update s.rr 40 (1 - p) } := by
  simp [Function.iterate_succ_apply', arithmeticStep, hpc, hh, hp131, Function.update_idem]

private theorem activeTreeLeaves_forest_mem {G : Graph} {d : ℕ} {liveBool : ℕ → Bool}
    {u l : ℕ} (hl : l ∈ activeTreeLeaves (incidentForestMask G d liveBool u) d 1) :
    2 ^ d ≤ l ∧ l - 2 ^ d < G.length ∧ liveBool (l - 2 ^ d) = true ∧
      ((G.getD (l - 2 ^ d) ⟨0, 0, 0, 0⟩).u = u ∨ (G.getD (l - 2 ^ d) ⟨0, 0, 0, 0⟩).v = u) := by
  rw [activeTreeLeaves_eq_filter_range, List.mem_filter] at hl
  obtain ⟨_, hm⟩ := hl
  simp only [incidentForestMask, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact ⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩

private theorem budgetSamplingRate_mem_Icc (K m : ℕ) (η Δ : ℝ) (hη : 0 < η) (hΔ : 0 ≤ Δ) :
    budgetSamplingRate K m η Δ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold budgetSamplingRate
  constructor
  · apply le_min (by norm_num)
    have : 0 ≤ Δ⁻¹ := inv_nonneg.mpr hΔ
    positivity
  · exact min_le_left _ _

private theorem le_foldl_max_loop (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

private theorem initialMaxDegree_nonneg (n : ℕ) (G : Graph) :
    0 ≤ initialMaxDegree n G := by
  unfold initialMaxDegree
  exact le_foldl_max_loop _ 0

private theorem vertexTreeBase_end_le (arena d n u : ℕ) (hu : u < n) :
    vertexTreeBase arena d u + 2 ^ (d + 1) ≤ arena + n * (2 * 2 ^ d) := by
  have h1 : (u + 1) * (2 * 2 ^ d) ≤ n * (2 * 2 ^ d) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hu)
  have h2 : u * (2 ^ d * 2) + 2 ^ (d + 1) = (u + 1) * (2 * 2 ^ d) := by
    rw [Nat.succ_mul, pow_succ]; ring
  dsimp [vertexTreeBase]
  rw [Nat.add_assoc, h2]
  exact Nat.add_le_add_left h1 arena

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem DrawTick.extend {step s k draw pc test} (h : DrawTick step s k draw pc test)
    {z : InteractionState} {before total : ℕ} (he : step^[before] z = s) (hk : k+before ≤ total) :
    DrawTick step z total draw pc test := by
  obtain ⟨t,ht,hs⟩ := h
  exact ⟨t+before,by omega,by simpa only [Function.iterate_add_apply,he] using hs⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem repairBefore544_len (K : ℕ) : (repairBefore544 K).length = 544 := by
  simp only [repairBefore544, heapInitFront_nil_length, repairChoiceCode,
    List.length_append, List.length_map, List.length_cons, List.length_nil]

private theorem repairBefore545_len (K : ℕ) : (repairBefore545 K).length = 545 := by
  simp only [repairBefore545, repairBefore544_len, List.length_append, List.length_cons, List.length_nil]

private theorem repairBefore643_len (K : ℕ) : (repairBefore643 K).length = 643 := by
  simp only [repairBefore643, repairBefore545_len, counterContractCode_length, List.length_append, List.length_map]

private theorem repairBefore681_len (K : ℕ) : (repairBefore681 K).length = 681 := by
  simp only [repairBefore681, repairBefore643_len, refreshPrepCode_length, List.length_append, List.length_map]

private theorem repairCode681_reloc :
    repairCode681.map (OnlineInstruction.core ∘ relocateArithmetic 681) =
      [.core (.realConst 40 1), .core (.realSub 40 40 131), .core (.jump 836)] := rfl

private def repairSuffix681 : OnlineProgram :=
  (vertexRefreshProgram []).map (OnlinePlacement.relocateOnline 684) ++
  [.core (.natAdd 10 150 0)] ++
  refreshPostCode.map (OnlineInstruction.core ∘ relocateArithmetic 935) ++
  [.core (.jump 532)] ++ yieldSubroutine

private theorem repair_placed681 (K : ℕ) :
    placedOnlineBlock (repairBefore681 K) repairCode681 repairSuffix681 = sampledRefreshProgram K := by
  dsimp only [placedOnlineBlock]
  rw [repairBefore681_len]
  simp only [repairBefore681, repairCode681_reloc, repairSuffix681, repairBefore643, repairBefore545,
    repairBefore544, sampledRefreshProgram_split_tail, sampledLoopTail, repairSubroutine, List.append_assoc]

private def repairSuffix684 : OnlineProgram :=
  [.core (.natAdd 10 150 0)] ++
  refreshPostCode.map (OnlineInstruction.core ∘ relocateArithmetic 935) ++
  [.core (.jump 532)] ++ yieldSubroutine

private theorem repair_placed684 (K : ℕ) :
    repairBefore684 K ++ (vertexRefreshProgram []).map (OnlinePlacement.relocateOnline 684) ++ repairSuffix684 =
      sampledRefreshProgram K := by
  simp only [repairBefore684, repairBefore681, repairBefore643, repairBefore545, repairBefore544,
    repairSuffix684, sampledRefreshProgram_split_tail, sampledLoopTail, repairSubroutine,
    repairCode681_reloc, List.append_assoc]

set_option maxHeartbeats 1200000 in
private theorem repairSubroutine_part1a2 (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s t2 : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n) (u : Fin n) (score est' : Fin n → ℝ)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hinv_base : SampledLoopCore K n m T η G { s with machine := { s.machine with pc := 532 } }
      H halves w liveBool ref)
    (ht2_pc : t2.machine.pc = 643) (ht2_hh : t2.machine.halted = false) (ht2_hd : t2.done = false)
    (ht2_hist : t2.history = (s.history.1, s.history.2.1, s.history.2.2 ++ [ω s.history.2.2.length]))
    (ht2_G : t2.G = s.G) (ht2_out : t2.outputs = s.outputs) (ht2_msg : t2.message = s.message)
    (ht2_nr : ∀ r, r ≠ 10 → r ≠ 21 → r ≠ 22 → (r < 60 ∨ (67 ≤ r ∧ (r < 80 ∨ 89 < r))) → r ≠ 150 →
      t2.machine.nr r = s.machine.nr r)
    (ht2_10 : t2.machine.nr 10 = u.val) (ht2_150 : t2.machine.nr 150 = u.val)
    (ht2_rr : ∀ r, r < 60 ∨ (66 ≤ r ∧ r ≠ 80 ∧ r ≠ 81) → t2.machine.rr r = s.machine.rr r)
    (ht2_below_s : ∀ addr < s.machine.nr 135, t2.machine.nm addr = s.machine.nm addr ∧ t2.machine.rm addr = s.machine.rm addr)
    (hheap1 : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 135) est' t2.machine.nm t2.machine.rm)
    (ht2_degHeap : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 136) score t2.machine.nm t2.machine.rm) :
    let b := canonicalSampledBases n m
    let d := (max 2 m).log2 + 1
    let width := 2 ^ d
    let stride := 2 * width
    let table := s.machine.nr 151
    let leaf := table + n
    let dense := leaf + stride
    let links := dense + m
    let arena := links + stride
    let treeBase := vertexTreeBase (s.machine.nr 153) d u.val
    let posStart := s.machine.nr 137 + (2 * m + 2)
    let gapScratchBase := posStart + (m + 2)
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let bound1a2 := (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3
    ∃ k1a2 ≤ bound1a2, ∃ t4 : InteractionState,
      t4 = (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω)^[k1a2] t2 ∧
      t4.machine.pc = 836 ∧ t4.machine.halted = false ∧ t4.done = false ∧
      t4.work = t2.work + k1a2 ∧
      t4.history = t2.history ∧
      t4.G = s.G ∧ t4.outputs = s.outputs ∧ t4.message = s.message ∧
      SampledGraphInv b G H halves w t4.machine.nm t4.machine.rm ∧
      SampledBaseRegs b t4.machine.nr ∧
      ValidActiveTree t4.machine.rm treeBase (incidentForestMask G d liveBool u.val) d 1 ∧
      t4.machine.nr 0 = 0 ∧ t4.machine.nr 10 = u.val ∧
      t4.machine.nr 40 = (incident ref.live u.val).length ∧
      t4.machine.nr 41 = gapScratchBase ∧
      t4.machine.nr 55 = treeBase ∧ t4.machine.nr 56 = d ∧
      t4.machine.nr 57 = leaf ∧ t4.machine.nr 58 = posStart ∧
      t4.machine.nr 147 = s.machine.nr 137 + (halves u.val).length ∧
      t4.machine.nr 150 = u.val ∧
      (∀ r, 100 ≤ r → r ≠ 144 → r ≠ 145 → r ≠ 146 → r ≠ 147 → r ≠ 150 →
        t4.machine.nr r = s.machine.nr r) ∧
      t4.machine.rr 20 = p⁻¹ ∧ t4.machine.rr 40 = 1 - p ∧ t4.machine.rr 131 = p ∧
      t4.machine.rr 140 = 8 * initialMaxDegree n G ∧
      t4.machine.rr 141 = η * initialMaxDegree n G / 2 ∧
      MaxHeapInv n width (s.machine.nr 135) est' t4.machine.nm t4.machine.rm ∧
      MaxHeapInv n width (s.machine.nr 136) score t4.machine.nm t4.machine.rm ∧
      (∀ (i : ℕ) (hi : i < (halves u.val).length),
        t4.machine.nm (s.machine.nr 137 + i) = (halves u.val)[i]'hi) ∧
      (∀ addr, b.edgeIdBase ≤ addr → addr < s.machine.nr 135 →
        t4.machine.nm addr = s.machine.nm addr) ∧
      (∀ addr, m ≤ addr → addr < s.machine.nr 135 →
        t4.machine.rm addr = s.machine.rm addr) := by
  dsimp only
  obtain ⟨k2, hk2, t3, ht3_step, ht3_pc, ht3_hh, ht3_hd, ht3_wk, ht3_hist, ht3_G, ht3_out, ht3_msg,
    ht3_inv, ht3_bases, ht3_valid, ht3_nr0, ht3_nr10, ht3_nr40, ht3_nr41, ht3_nr55, ht3_nr56,
    ht3_nr57, ht3_nr58, ht3_nr147, ht3_nr150, ht3_nr100, ht3_rr20, ht3_rr131, ht3_rr140,
    ht3_rr141, hheap1_t3, hheap_deg_t3, hbuf_t3, ht3_nm_lo, ht3_rm_lo⟩ :=
    repairSubroutine_part1a2_prep K n m T η G S ω s t2 H halves w liveBool ref u score est'
      hK hg hm hw hη hdense hω hinv_base ht2_pc ht2_hh ht2_hd ht2_hist ht2_G ht2_out ht2_msg
      ht2_nr ht2_10 ht2_150 ht2_rr ht2_below_s hheap1 ht2_degHeap
  let P := sampledRefreshProgram K
  let d := (max 2 m).log2 + 1
  let p := budgetSamplingRate K m η (initialMaxDegree n G)
  let a3 : ArithmeticState := { t3.machine with pc := 0 }
  have har4 : (arithmeticStep repairCode681)^[3] a3 =
      { pc := 155, nr := a3.nr, rr := Function.update a3.rr 40 (1 - p),
        nm := a3.nm, rm := a3.rm, halted := a3.halted } :=
    refreshPrep_to_vertexRefresh_arith a3 p rfl ht3_hh ht3_rr131
  have hpl3 := placed_online_iterate (repairBefore681 K) repairSuffix681 repairCode681 n m 0 T 3 η G true S ω t3 a3 ht3_hd
    (by rw [har4]; exact ht3_hh)
  rw [repair_placed681, repairBefore681_len, arithmeticAt_pc_zero_eq 681 t3.machine ht3_pc, har4] at hpl3
  let t4 : InteractionState :=
    { t3 with
      machine := { t3.machine with pc := 836, rr := Function.update t3.machine.rr 40 (1 - p) }
      work := t3.work + 3 }
  have ht4_step : (onlineStep P n m 0 T η G true S ω)^[3] t3 = t4 := by
    dsimp only [t4, a3, arithmeticAt] at hpl3 ⊢
    exact hpl3
  let k1a2 := 3 + k2
  have hk1a2 : k1a2 ≤ (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 := by
    dsimp only [k1a2, d]; omega
  have hcomp1a2 : (onlineStep P n m 0 T η G true S ω)^[k1a2] t2 = t4 := by
    rw [Function.iterate_add_apply, ← ht3_step, ht4_step]
  refine ⟨k1a2, hk1a2, t4, hcomp1a2.symm, rfl, ht3_hh, ht3_hd, ?_, ht3_hist, ht3_G, ht3_out, ht3_msg,
    ht3_inv, ht3_bases, ht3_valid, ht3_nr0, ht3_nr10, ht3_nr40, ht3_nr41, ht3_nr55, ht3_nr56,
    ht3_nr57, ht3_nr58, ht3_nr147, ht3_nr150, ht3_nr100, ?_, by simp [t4, p], ?_, ?_, ?_,
    hheap1_t3, hheap_deg_t3, hbuf_t3, ht3_nm_lo, ht3_rm_lo⟩
  · change t3.work + 3 = _; rw [ht3_wk]; dsimp only [k1a2]; omega
  · change Function.update t3.machine.rr 40 (1 - p) 20 = _; rw [Function.update_of_ne (by decide)]; exact ht3_rr20
  · change Function.update t3.machine.rr 40 (1 - p) 131 = _; rw [Function.update_of_ne (by decide)]; exact ht3_rr131
  · change Function.update t3.machine.rr 40 (1 - p) 140 = _; rw [Function.update_of_ne (by decide)]; exact ht3_rr140
  · change Function.update t3.machine.rr 40 (1 - p) 141 = _; rw [Function.update_of_ne (by decide)]; exact ht3_rr141

set_option maxHeartbeats 1200000 in
private theorem repairSubroutine_part1b (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s t4 : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n) (u : Fin n) (score est' : Fin n → ℝ)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hinv_base : SampledLoopCore K n m T η G { s with machine := { s.machine with pc := 532 } }
      H halves w liveBool ref)
    (ht4_pc : t4.machine.pc = 836) (ht4_hh : t4.machine.halted = false) (ht4_hd : t4.done = false)
    (ht4_hist : t4.history = (s.history.1, s.history.2.1, s.history.2.2 ++ [ω s.history.2.2.length]))
    (ht4_G : t4.G = s.G) (ht4_out : t4.outputs = s.outputs) (ht4_msg : t4.message = s.message)
    (ht4_inv : SampledGraphInv (canonicalSampledBases n m) G H halves w t4.machine.nm t4.machine.rm)
    (ht4_bases : SampledBaseRegs (canonicalSampledBases n m) t4.machine.nr)
    (ht4_valid : ValidActiveTree t4.machine.rm
      (vertexTreeBase (s.machine.nr 153) ((max 2 m).log2 + 1) u.val)
      (incidentForestMask G ((max 2 m).log2 + 1) liveBool u.val) ((max 2 m).log2 + 1) 1)
    (ht4_nr0 : t4.machine.nr 0 = 0) (ht4_nr10 : t4.machine.nr 10 = u.val)
    (ht4_nr40 : t4.machine.nr 40 = (incident ref.live u.val).length)
    (ht4_nr41 : t4.machine.nr 41 = s.machine.nr 137 + (2 * m + 2) + (m + 2))
    (ht4_nr55 : t4.machine.nr 55 = vertexTreeBase (s.machine.nr 153) ((max 2 m).log2 + 1) u.val)
    (ht4_nr56 : t4.machine.nr 56 = (max 2 m).log2 + 1)
    (ht4_nr57 : t4.machine.nr 57 = s.machine.nr 151 + n)
    (ht4_nr58 : t4.machine.nr 58 = s.machine.nr 137 + (2 * m + 2))
    (ht4_nr147 : t4.machine.nr 147 = s.machine.nr 137 + (halves u.val).length)
    (ht4_nr150 : t4.machine.nr 150 = u.val)
    (ht4_nr100 : ∀ r, 100 ≤ r → r ≠ 144 → r ≠ 145 → r ≠ 146 → r ≠ 147 → r ≠ 150 →
      t4.machine.nr r = s.machine.nr r)
    (ht4_rr20 : t4.machine.rr 20 = (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹)
    (ht4_rr40 : t4.machine.rr 40 = 1 - budgetSamplingRate K m η (initialMaxDegree n G))
    (ht4_rr131 : t4.machine.rr 131 = budgetSamplingRate K m η (initialMaxDegree n G))
    (ht4_rr140 : t4.machine.rr 140 = 8 * initialMaxDegree n G)
    (ht4_rr141 : t4.machine.rr 141 = η * initialMaxDegree n G / 2)
    (hheap1_t4 : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 135) est' t4.machine.nm t4.machine.rm)
    (hheap_deg_t4 : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 136) score t4.machine.nm t4.machine.rm)
    (hbuf_t4 : ∀ (i : ℕ) (hi : i < (halves u.val).length),
      t4.machine.nm (s.machine.nr 137 + i) = (halves u.val)[i]'hi)
    (ht4_nm_lo : ∀ addr, (canonicalSampledBases n m).edgeIdBase ≤ addr → addr < s.machine.nr 135 →
      t4.machine.nm addr = s.machine.nm addr)
    (ht4_rm_lo : ∀ addr, m ≤ addr → addr < s.machine.nr 135 →
      t4.machine.rm addr = s.machine.rm addr) :
    let d := (max 2 m).log2 + 1
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let len := (incident ref.live u.val).length
    let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
    let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
    let bound1b := ((5 + 93 * (halves u.val).length) + 5 +
      (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
      (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) + 1
    ∃ k1b ≤ bound1b, (∀ j rem, GapDrawAt (1-p) ω (s.history.2.2.length+1) len j rem →
      DrawTick (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω) t4 k1b j 717 (fun z => z.machine.nr 40 = rem)) ∧ ∃ H_rem selectedEdges : List ℕ, ∃ halves' : ℕ → List ℕ, ∃ w' : ℕ → ℝ,
      ∃ t6 : InteractionState,
      t6 = (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω)^[k1b] t4 ∧
      t6.machine.pc = 935 ∧ t6.machine.halted = false ∧ t6.done = false ∧
      t6.work = t4.work + k1b ∧
      t6.history.1 = s.history.1 ∧ t6.history.2.1 = s.history.2.1 ∧
      t6.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
      t6.G = s.G ∧ t6.outputs = s.outputs ∧ t6.message = s.message ∧
      t6.machine.nr 0 = 0 ∧ t6.machine.nr 10 = u.val ∧
      t6.machine.nr 147 = s.machine.nr 137 + (halves u.val).length ∧
      (∀ r, 100 ≤ r → r ≠ 144 → r ≠ 145 → r ≠ 146 → r ≠ 147 → r ≠ 150 →
        t6.machine.nr r = s.machine.nr r) ∧
      t6.machine.rr 20 = p⁻¹ ∧ t6.machine.rr 131 = p ∧
      t6.machine.rr 140 = 8 * initialMaxDegree n G ∧
      t6.machine.rr 141 = η * initialMaxDegree n G / 2 ∧
      SampledGraphInv (canonicalSampledBases n m) G (H_rem ++ selectedEdges) halves' w' t6.machine.nm t6.machine.rm ∧
      H_rem.Perm (H.filter (fun idx =>
        let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
      (∀ j ∈ selectedEdges, w' j = p⁻¹) ∧
      (∀ j ∉ selectedEdges, w' j = w j) ∧
      selectedEdges.length = selected.length ∧
      (selectedEdges.map (fun i => G.getD i ⟨0,0,0,0⟩) =
        selected.map (fun r => (incident ref.live u.val).getD r ⟨0,0,0,0⟩)) ∧
      (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
        let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
      MaxHeapInv n (2 ^ d) (s.machine.nr 135) est' t6.machine.nm t6.machine.rm ∧
      MaxHeapInv n (2 ^ d) (s.machine.nr 136) score t6.machine.nm t6.machine.rm ∧
      (∀ (i : ℕ) (hi : i < (halves u.val).length),
        t6.machine.nm (s.machine.nr 137 + i) = (halves u.val)[i]'hi) ∧
      (∀ addr, (canonicalSampledBases n m).edgeIdBase ≤ addr → addr < s.machine.nr 135 →
        t6.machine.nm addr = s.machine.nm addr) ∧
      (∀ addr, m ≤ addr → addr < s.machine.nr 135 →
        t6.machine.rm addr = s.machine.rm addr) := by
  dsimp only
  let P := sampledRefreshProgram K
  let b := canonicalSampledBases n m
  let d := (max 2 m).log2 + 1
  let width := 2 ^ d
  let stride := 2 * width
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  let table := s.machine.nr 151
  let leaf := table + n
  let dense := leaf + stride
  let links := dense + m
  let arena := links + stride
  let counterHeapBase := arena + n * stride
  let degreeHeapBase := counterHeapBase + stride
  let worklistBase := degreeHeapBase + stride
  let posStart := worklistBase + (2 * m + 2)
  let gapScratchBase := posStart + (m + 2)
  let treeBase := vertexTreeBase arena d u.val
  let mask := incidentForestMask G d liveBool
  let leaves := activeTreeLeaves (mask u.val) d 1
  let len := (incident ref.live u.val).length
  let xs := halves u.val
  have hinv0 := hinv_base.inv
  have hdisj := canonicalSampledBases_disjoint n m
  have hcap_m : m < width := (le_max_right 2 m).trans_lt Nat.lt_log2_self
  have hcap_G : G.length ≤ width := hm.trans hcap_m.le
  have hle_n : n ≤ width := hdense.le.trans hcap_G
  have hlen_ord : leaves.map (fun l => G.getD (l - width) ⟨0, 0, 0, 0⟩) = incident ref.live u.val := by
    rw [hinv_base.live_sub]
    exact incidentForestMask_leafOrder G d u.val liveBool hcap_G
  have hlen_eq : leaves.length = len := by
    simpa [List.length_map] using congrArg List.length hlen_ord
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 :=
    budgetSamplingRate_mem_Icc K m η Δ hη (initialMaxDegree_nonneg n G)
  have hq_mem : (1 - p) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hp_mem.2, by linarith [hp_mem.1]⟩
  have h119_le : s.machine.nr 119 ≤ table := hinv_base.dir_le.2
  have h119_eq : s.machine.nr 119 = b.halfEdgeIdxBase + 2 * m + n + 1 := hinv_base.dir_le.1
  have h117_s : s.machine.nr 117 = leaf := hinv_base.nr117
  have h135_s : s.machine.nr 135 = counterHeapBase := hinv_base.nr135
  have h136_s : s.machine.nr 136 = degreeHeapBase := by
    have := hinv_base.nr136
    change s.machine.nr 136 = s.machine.nr 135 + stride at this
    rwa [h135_s] at this
  have h137_s : s.machine.nr 137 = worklistBase := by
    have := hinv_base.nr137
    change s.machine.nr 137 = s.machine.nr 136 + stride at this
    rwa [h136_s] at this
  have h153_s : s.machine.nr 153 = arena := hinv_base.nr153
  have hdisj_b : DisjointSampledBases b := hdisj
  have hb_edgeId_edgeU : b.edgeIdBase + m ≤ b.edgeUBase := hdisj_b.hedgeU
  have hb_edgeU_edgeV : b.edgeUBase + m ≤ b.edgeVBase := hdisj_b.hedgeV
  have hb_edgeV_half : b.edgeVBase + m ≤ b.halfEdgeIdxBase := hdisj_b.hhalfIdx
  have hb_prev_edgeId : b.prevHBase + (2 * m + 1) ≤ b.edgeIdBase := hdisj_b.hedgeId
  have hb_next_prev : b.nextHBase + (2 * m + 1) ≤ b.prevHBase := hdisj_b.hprevH
  have hb_head_next : b.headHBase + n ≤ b.nextHBase := hdisj_b.hnextH
  have hb_deg_head : b.degHBase + n ≤ b.headHBase := hdisj_b.hheadH
  have hb_half_table : b.halfEdgeIdxBase + 2 * m + n + 1 ≤ table := by linarith [h119_eq, h119_le]
  have hbm_eq : b.m = m := rfl
  have hbn_eq : b.n = n := rfl
  have hb_edgeId_table : b.edgeIdBase ≤ table := by omega
  have htable_le_leaf : table + n = leaf := rfl
  have hleaf_le_links : leaf + stride ≤ links := by dsimp [links, dense]; omega
  have hlinks_le_ch : links + stride ≤ counterHeapBase := by dsimp [counterHeapBase, arena]; omega
  have hch_le_deg : counterHeapBase + stride = degreeHeapBase := rfl
  have hdeg_le_wl : degreeHeapBase + stride = worklistBase := rfl
  have hwl_le_pos : worklistBase + (2 * m + 2) = posStart := rfl
  have hpos_le_gap : posStart + (m + 2) = gapScratchBase := rfl
  have hstride_def : stride = 2 * width := rfl
  have htree_end_u : treeBase + 2 ^ (d + 1) ≤ counterHeapBase :=
    (vertexTreeBase_end_le arena d n u.val u.isLt).trans_eq rfl
  -- Step 5: vertexRefreshProgram (152 -> 250, relocated by 684 => 836 -> 934)
  let a4 : InteractionState := { t4 with machine := { t4.machine with pc := 152 } }
  have ht4_inv' : SampledGraphInv b G H halves w a4.machine.nm a4.machine.rm := ht4_inv
  have ha4_bases' : SampledBaseRegs b a4.machine.nr := ht4_bases
  have ha4_valid' : ValidActiveTree a4.machine.rm treeBase (mask u.val) d 1 := by
    simpa [treeBase, arena, h153_s] using ht4_valid
  have ha4_rr20 : a4.machine.rr 20 = p⁻¹ := ht4_rr20
  let selected := gapSelect (1 - p) ω a4.history.2.2.length 0 leaves.length
  let selectedEdges := selected.map (fun r => a4.machine.nm (leaf + leaves[r]?.getD 0))
  obtain ⟨hsel_rng, hsel_nd, _⟩ := gapSelect_range_nodup (1 - p) ω leaves.length a4.history.2.2.length 0
  have hleaf_eq : ∀ r (hr : r < leaves.length),
      a4.machine.nm (leaf + leaves[r]?.getD 0) = leaves[r] - width := by
    intro r hr
    rw [List.getElem?_eq_getElem hr, Option.getD_some]
    obtain ⟨hl_ge, hsub, _, _⟩ := activeTreeLeaves_forest_mem (List.getElem_mem hr)
    have hlt_ch : leaf + leaves[r] < counterHeapBase := by omega
    have hge_id : b.edgeIdBase ≤ leaf + leaves[r] := by omega
    have hnm_eq : a4.machine.nm (leaf + leaves[r]) = s.machine.nm (leaf + leaves[r]) :=
      ht4_nm_lo _ hge_id (by rwa [h135_s])
    rw [hnm_eq]
    have h1 := (hinv_base.leaves_ok (leaves[r] - width) hsub).1
    change s.machine.nm (s.machine.nr 117 + (2 ^ d + (leaves[r] - width))) = _ at h1
    rw [h117_s] at h1
    rwa [show 2 ^ d + (leaves[r] - width) = leaves[r] by dsimp [width]; omega] at h1
  have hselEdges_nd : selectedEdges.Nodup := by
    apply List.Nodup.map_on _ hsel_nd
    intro r1 hr1 r2 hr2 heq
    have h1 := (hsel_rng r1 hr1).2
    have h2 := (hsel_rng r2 hr2).2
    simp only [Nat.zero_add] at h1 h2
    rw [hleaf_eq r1 h1, hleaf_eq r2 h2] at heq
    have hge1 := (activeTreeLeaves_forest_mem (List.getElem_mem h1)).1
    have hge2 := (activeTreeLeaves_forest_mem (List.getElem_mem h2)).1
    have hln : leaves[r1] = leaves[r2] := by omega
    have hnd_leaves : leaves.Nodup := by
      dsimp only [leaves]
      rw [activeTreeLeaves_eq_filter_range]
      exact List.Nodup.filter _ List.nodup_range'
    exact (List.Nodup.getElem_inj_iff hnd_leaves).mp hln
  have hselEdges_inc : ∀ idx ∈ selectedEdges,
      idx < G.length ∧ (let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) := by
    intro idx hidx
    rw [List.mem_map] at hidx
    obtain ⟨r, hr, rfl⟩ := hidx
    have hlt := (hsel_rng r hr).2
    simp only [Nat.zero_add] at hlt
    rw [hleaf_eq r hlt]
    obtain ⟨_, hsub, _, hinc⟩ := activeTreeLeaves_forest_mem (List.getElem_mem hlt)
    exact ⟨hsub, hinc⟩
  have hleaves_le_m : leaves.length ≤ m := by
    have hlive_len : ref.live.length ≤ G.length := by
      rw [hinv_base.live_sub, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    exact hlen_eq ▸ ((List.length_filter_le _ _).trans (hlive_len.trans hm))
  have href := vertexRefreshProgram_with_trace [] b hdisj G H halves w (mask u.val)
    d treeBase leaf posStart gapScratchBase u.val leaves.length m n m 0 T η (1 - p) p⁻¹
    true S ω a4 ht4_inv' ha4_bases' ha4_valid' u.isLt
    (by rw [hbm_eq]; omega)
    (by omega)
    (by have hp1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
        have : 2 ^ (d + 1) = 2 * width := by rw [pow_succ']
        omega)
    (by omega)
    (by have : arena ≤ treeBase := Nat.le_add_right _ _; dsimp [counterHeapBase] at hlinks_le_ch; omega)
    (by omega)
    rfl hleaves_le_m
    hq_mem hω rfl ht4_hh ht4_hd
    ht4_nr0 ht4_nr10 (ht4_nr40.trans hlen_eq.symm)
    (ht4_nr41.trans (by rw [h137_s]))
    (ht4_nr55.trans (by rw [h153_s])) ht4_nr56 ht4_nr57
    (ht4_nr58.trans (by rw [h137_s]))
    ha4_rr20 ht4_rr40
    selectedEdges rfl hselEdges_nd hselEdges_inc
  dsimp only at href
  obtain ⟨k3, hk3, hgap_trace, H_rem, halves', w', pc3, hh3, hd3, wk3, hist3_len, hist3_1, hist3_2,
    G3, out3, msg3, n0_3, nr100_3, _, _, rr20_3, rr70_3, nm3_frame, rm3_frame,
    hinv3, hperm3, hw3_sel, hw3_out⟩ := href
  let s5 := (onlineStep (vertexRefreshProgram []) n m 0 T η G true S ω)^[k3] a4
  have hpl4 := OnlinePlacement.iterate_of_running (repairBefore684 K) (vertexRefreshProgram []) repairSuffix684
    n m 0 T k3 η G true S ω a4 hh3
  rw [repairBefore684_len, repair_placed684] at hpl4
  have hst4 : { a4 with machine := arithmeticAt 684 a4.machine } = t4 := by
    rcases t4 with ⟨m4, G4, msg4, hist4, out4, wk4, dn4⟩
    rcases m4 with ⟨pc4, nr4, rr4, nm4, rm4, hlt4⟩
    dsimp only at ht4_pc
    subst ht4_pc
    rfl
  rw [hst4] at hpl4
  let t5 : InteractionState := { s5 with machine := arithmeticAt 684 s5.machine }
  have ht5_step : (onlineStep P n m 0 T η G true S ω)^[k3] t4 = t5 := hpl4
  have ht5_pc : t5.machine.pc = 934 := by change 684 + s5.machine.pc = 934; rw [pc3]
  have ht5_hh : t5.machine.halted = false := hh3
  have ht5_hd : t5.done = false := hd3
  -- Step 6: 1 step restoring nr 10 := nr 150 (934 -> 935)
  have hget934 : P[934]? = some (.core (.natAdd 10 150 0)) := repair_get934 K
  have ht5_150 : t5.machine.nr 150 = u.val := by
    change s5.machine.nr 150 = u.val
    rw [nr100_3 150 (by decide)]
    exact ht4_nr150
  let t6 : InteractionState :=
    { t5 with machine := { t5.machine with pc := 935, nr := Function.update t5.machine.nr 10 u.val }, work := t5.work + 1 }
  have ht6_step : onlineStep P n m 0 T η G true S ω t5 = t6 := by
    have ht5_0 : t5.machine.nr 0 = 0 := n0_3
    simp [P, onlineStep, ht5_hh, ht5_hd, ht5_pc, hget934, arithmeticStep, ht5_0, ht5_150, t6]
  -- Complete part1b at t6 (pc = 935)
  let k1b := 1 + k3
  have hk1b : k1b ≤ ((5 + 93 * (halves u.val).length) + 5 +
      (19 + 18 * (m.log2 + 1)) * ((gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len).length + 1) + 5 +
      (1 + (gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len).length *
        (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) + 1 := by
    have hsel_eq : selected.length = (gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len).length := by
      simp [selected, a4, ht4_hist, hlen_eq, len]
    change k3 ≤ _ at hk3
    rw [hsel_eq] at hk3
    omega
  have hcomp1b : (onlineStep P n m 0 T η G true S ω)^[k1b] t4 = t6 := by
    rw [Function.iterate_add_apply, Function.iterate_one, ht5_step, ht6_step]
  have ht6_nr100 : ∀ r, 100 ≤ r → r ≠ 144 → r ≠ 145 → r ≠ 146 → r ≠ 147 → r ≠ 150 →
      t6.machine.nr r = s.machine.nr r := by
    intro r hr h144 h145 h146 h147 h150
    change (Function.update t5.machine.nr 10 u.val) r = s.machine.nr r
    rw [Function.update_of_ne (by omega)]
    change s5.machine.nr r = _
    rw [nr100_3 r hr]
    exact ht4_nr100 r hr h144 h145 h146 h147 h150
  have ht6_nm_lo : ∀ addr, b.edgeIdBase ≤ addr → addr < counterHeapBase →
      t6.machine.nm addr = s.machine.nm addr := by
    intro addr h0 h1
    have hlt_pos : addr < posStart := by omega
    change s5.machine.nm addr = _
    exact (nm3_frame addr h0 hlt_pos).trans (ht4_nm_lo addr h0 (by rwa [h135_s]))
  have ht6_rm_lo : ∀ addr, m ≤ addr → addr < counterHeapBase →
      t6.machine.rm addr = s.machine.rm addr := by
    intro addr h0 h1
    have hlt_gap : addr < gapScratchBase := by omega
    change s5.machine.rm addr = _
    exact (rm3_frame addr h0 hlt_gap).trans (ht4_rm_lo addr h0 (by rwa [h135_s]))
  have hheap1_t6 : MaxHeapInv n (2 ^ d) counterHeapBase est' t6.machine.nm t6.machine.rm := by
    intro j hj
    have hlt_pos : counterHeapBase + j < posStart := by omega
    have hlt_gap : counterHeapBase + j < gapScratchBase := by omega
    have hge_id : b.edgeIdBase ≤ counterHeapBase + j := by omega
    have hge_m : m ≤ counterHeapBase + j := by
      have : counterHeapBase = arena + n * stride := rfl
      have : arena = links + stride := rfl
      have : links = dense + m := rfl
      omega
    change s5.machine.rm _ = _ ∧ s5.machine.nm _ = _
    rw [rm3_frame _ hge_m hlt_gap, nm3_frame _ hge_id hlt_pos]
    change t4.machine.rm (counterHeapBase + j) = _ ∧ t4.machine.nm (counterHeapBase + j) = _
    rw [← h135_s]; exact hheap1_t4 j hj
  have hheap_deg_t6 : MaxHeapInv n (2 ^ d) degreeHeapBase score t6.machine.nm t6.machine.rm := by
    intro j hj
    have hge_m : m ≤ degreeHeapBase + j := by
      have : counterHeapBase = arena + n * stride := rfl
      have : arena = links + stride := rfl
      have : links = dense + m := rfl
      omega
    have hlt_gap : degreeHeapBase + j < gapScratchBase := by omega
    have hge_id : b.edgeIdBase ≤ degreeHeapBase + j := by omega
    have hlt_pos : degreeHeapBase + j < posStart := by omega
    change s5.machine.rm _ = _ ∧ s5.machine.nm _ = _
    rw [rm3_frame _ hge_m hlt_gap, nm3_frame _ hge_id hlt_pos]
    change t4.machine.rm (degreeHeapBase + j) = _ ∧ t4.machine.nm (degreeHeapBase + j) = _
    rw [← h136_s]; exact hheap_deg_t4 j hj
  have hbuf_t6 : ∀ (i : ℕ) (hi : i < xs.length),
      t6.machine.nm (s.machine.nr 137 + i) = xs[i]'hi := by
    intro i hi
    dsimp only [xs] at hi
    have hxs_bd : (halves u.val).length ≤ 2 * m := by
      have h1 := halves_length_lt_pow hinv0 ⟨u.val, u.isLt⟩
      rwa [hbm_eq] at h1
    have hge_id : b.edgeIdBase ≤ worklistBase + i := by omega
    have hlt_pos : worklistBase + i < posStart := by omega
    change s5.machine.nm (s.machine.nr 137 + i) = _
    rw [h137_s, nm3_frame _ hge_id hlt_pos]
    change t4.machine.nm (worklistBase + i) = _
    rw [← h137_s]; exact hbuf_t4 i hi
  have hgt : ∀ j rem, GapDrawAt (1-p) ω (s.history.2.2.length+1) len j rem →
      DrawTick (onlineStep P n m 0 T η G true S ω) t4 k1b j 717 (fun z => z.machine.nr 40 = rem) := by
    intro j rem hj
    have hj' : GapDrawAt (1-p) ω a4.history.2.2.length leaves.length j rem := by
      simpa only [a4,ht4_hist,List.length_append,List.length_singleton,hlen_eq] using hj
    obtain ⟨i,hi,hpc0,hnr,hcnt,hd0,hh0⟩ := hgap_trace j rem hj'
    have hpi := OnlinePlacement.iterate_of_running (repairBefore684 K) (vertexRefreshProgram []) repairSuffix684
      n m 0 T i η G true S ω a4 hh0
    rw [repairBefore684_len,repair_placed684,hst4] at hpi
    refine ⟨i,by dsimp [k1b]; omega,?_⟩
    rw [hpi]
    exact ⟨hd0,hh0,by change 684+_ = 717; rw [hpc0],hcnt,hnr⟩
  refine ⟨k1b, hk1b, hgt, H_rem, selectedEdges, halves', w', t6, hcomp1b.symm, rfl, hh3, hd3,
    ?_, hist3_1.trans (by simp [a4, ht4_hist]),
    hist3_2.trans (by simp [a4, ht4_hist]), ?_, G3.trans ht4_G,
    out3.trans ht4_out, msg3.trans ht4_msg, ?_, ?_, ?_, ht6_nr100, ?_, ?_, ?_, ?_,
    hinv3, hperm3, hw3_sel, hw3_out, ?_, ?_, fun idx hidx => ?_,
    ?_, ?_, hbuf_t6, ?_, ?_⟩
  · change t5.work + 1 = _; change s5.work + 1 = _
    change s5.work = t4.work + k3 at wk3
    rw [wk3]; dsimp only [k1b]; omega
  · rw [hist3_len]
    change a4.history.2.2.length + GuardedGapCollector.draws (1 - p) ω a4.history.2.2.length leaves.length = _
    simp [a4, ht4_hist, hlen_eq, len, p, Δ, Nat.add_assoc]
  · change (Function.update t5.machine.nr 10 u.val) 0 = 0
    rw [Function.update_of_ne (by decide)]; exact n0_3
  · change (Function.update t5.machine.nr 10 u.val) 10 = u.val; simp
  · change (Function.update t5.machine.nr 10 u.val) 147 = s.machine.nr 137 + xs.length
    rw [Function.update_of_ne (by decide)]
    change s5.machine.nr 147 = _; rw [nr100_3 147 (by decide)]
    exact ht4_nr147
  · change s5.machine.rr 20 = p⁻¹; exact rr20_3
  · change s5.machine.rr 131 = p; rw [rr70_3 131 (by decide)]; exact ht4_rr131
  · change s5.machine.rr 140 = _; rw [rr70_3 140 (by decide)]; exact ht4_rr140
  · change s5.machine.rr 141 = _; rw [rr70_3 141 (by decide)]; exact ht4_rr141
  · simp [selectedEdges, selected, a4, ht4_hist, hlen_eq, len, p, Δ]
  · have hlookup : selectedEdges = selected.map (fun r => leaves[r]?.getD 0 - width) := by
      apply List.map_congr_left
      intro r hr
      have hr' : r < leaves.length := by simpa using (hsel_rng r hr).2
      simpa only [List.getElem?_eq_getElem hr', Option.getD_some] using hleaf_eq r hr'
    rw [hlookup]
    have hmatch := refresh_gap_edges_eq_reference G ref.live d u.val 0 liveBool
      (fun l => l - width) (1-p) ω a4.history.2.2.length (hm.trans (Nat.le_of_lt hcap_m))
      hinv_base.live_sub (fun i _ => by simp [width])
    dsimp only at hmatch
    simp only [Nat.zero_add] at hmatch
    have he : (selected.map (fun r => leaves[r]?.getD 0 - width)).map
          (fun i => G.getD i ⟨0,0,0,0⟩) =
        selected.map (fun r => (incident ref.live u.val).getD r ⟨0,0,0,0⟩) := hmatch
    rw [he]
    simp [selected, a4, ht4_hist, hlen_eq, len, p, Δ]
  · rw [List.mem_map] at hidx
    obtain ⟨r, hr, rfl⟩ := hidx
    have hlt := (hsel_rng r hr).2
    simp only [Nat.zero_add] at hlt
    rw [hleaf_eq r hlt]
    exact (activeTreeLeaves_forest_mem (List.getElem_mem hlt)).2
  · rw [h135_s]; exact hheap1_t6
  · rw [h136_s]; exact hheap_deg_t6
  · intro addr h0 h1; rw [h135_s] at h1; exact ht6_nm_lo addr h0 h1
  · intro addr h0 h1; rw [h135_s] at h1; exact ht6_rm_lo addr h0 h1

private theorem repairSubroutine_correct_with_trace (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n) (u : Fin n) (score : Fin n → ℝ)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hpc : s.machine.pc = 544) (h10 : s.machine.nr 10 = u.val)
    (hinv_base : SampledLoopCore K n m T η G { s with machine := { s.machine with pc := 532 } }
      H halves w liveBool ref)
    (hheap_deg : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 136) score s.machine.nm s.machine.rm)
    (hscore_cover : ∀ v : Fin n, v ≠ u →
      (∀ x ∈ halves u.val,
        let idx := s.machine.nm ((canonicalSampledBases n m).halfEdgeIdxBase + x)
        (G.getD idx ⟨0, 0, 0, 0⟩).u ≠ v.val ∧ (G.getD idx ⟨0, 0, 0, 0⟩).v ≠ v.val) →
      score v = if η * initialMaxDegree n G / 2 < |degree n ref.H v - degree n ref.live v| then 1 else 0) :
    let d := (max 2 m).log2 + 1
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let len := (incident ref.live u.val).length
    let drawCtr := ω s.history.2.2.length
    let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
    let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
    let stepDeg := (d + 1) * (5 * d + 10) + 15 * (d + 1) + 32
    let workBound := 1 + (30 * (d + 1) + 9 * d + 52) +
      (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
      ((5 + 93 * (halves u.val).length) + 5 +
        (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
        (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
      1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1
    ∃ k ≤ workBound, RepairDrawTrace (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω) s k s.history.2.2.length (1-p) ω len ∧ ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
      let t := (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω)^[k] s
      let ref' := { ref with
        H := readOutput t.machine
        estimated := est' }
      SampledLoopInv K n m T η G t H' halves' w' liveBool ref' ∧
      t.work = s.work + k ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
      t.outputs = s.outputs ∧ t.message = s.message ∧
      H'.Perm (H_rem ++ selectedEdges) ∧
      H_rem.Perm (H.filter (fun idx =>
        let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
      selectedEdges.length = selected.length ∧
      (selectedEdges.map (fun i => G.getD i ⟨0,0,0,0⟩) =
        selected.map (fun r => (incident ref.live u.val).getD r ⟨0,0,0,0⟩)) ∧
      (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
        let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
      (est' = (contract u true false drawCtr ref).estimated) := by
  dsimp only
  obtain ⟨k1a1, hk1a1, hcounterTrace, est', t2, ht2_step, ht2_pc, ht2_hh, ht2_hd, ht2_wk, ht2_hist, ht2_G, ht2_out,
    ht2_msg, ht2_nr, ht2_10, ht2_150, ht2_rr, ht2_below, hest'_eq, hest'_nonneg, hheap1, ht2_degHeap⟩ :=
    repairSubroutine_part1a1 K n m T η G S ω s H halves w liveBool ref u score
      hK hg hm hw hη hdense hω hpc h10 hinv_base hheap_deg
  obtain ⟨k1a2, hk1a2, t4, ht4_step, ht4_pc, ht4_hh, ht4_hd, ht4_wk, ht4_hist, ht4_G, ht4_out,
    ht4_msg, ht4_inv, ht4_bases, ht4_valid, ht4_nr0, ht4_nr10, ht4_nr40, ht4_nr41, ht4_nr55,
    ht4_nr56, ht4_nr57, ht4_nr58, ht4_nr147, ht4_nr150, ht4_nr100, ht4_rr20, ht4_rr40, ht4_rr131,
    ht4_rr140, ht4_rr141, hheap1_t4, hheap_deg_t4, hbuf_t4, ht4_nm_lo, ht4_rm_lo⟩ :=
    repairSubroutine_part1a2 K n m T η G S ω s t2 H halves w liveBool ref u score est'
      hK hg hm hw hη hdense hω hinv_base ht2_pc ht2_hh ht2_hd ht2_hist ht2_G ht2_out ht2_msg
      ht2_nr ht2_10 ht2_150 ht2_rr ht2_below hheap1 ht2_degHeap
  obtain ⟨k1b, hk1b, hgapsTrace, H_rem, selectedEdges, halves', w', t6, ht6_step, ht6_pc, ht6_hh, ht6_hd,
    ht6_wk, ht6_hist1, ht6_hist21, ht6_hist22, ht6_G, ht6_out, ht6_msg, ht6_nr0, ht6_nr10, ht6_147,
    ht6_nr100, ht6_rr20, ht6_rr131, ht6_rr140, ht6_rr141, hinv3, hperm3, hw3_sel, hw3_out,
    hsel_len, hedge_match, hsel_spec, hheap1_t6, hheap_deg_t6, hbuf_t6, ht6_nm_lo, ht6_rm_lo⟩ :=
    repairSubroutine_part1b K n m T η G S ω s t4 H halves w liveBool ref u score est'
      hK hg hm hw hη hdense hnp hω hinv_base ht4_pc ht4_hh ht4_hd (ht4_hist.trans ht2_hist)
      ht4_G ht4_out ht4_msg ht4_inv ht4_bases ht4_valid ht4_nr0 ht4_nr10 ht4_nr40 ht4_nr41 ht4_nr55
      ht4_nr56 ht4_nr57 ht4_nr58 ht4_nr147 ht4_nr150 ht4_nr100 ht4_rr20 ht4_rr40 ht4_rr131
      ht4_rr140 ht4_rr141 hheap1_t4 hheap_deg_t4 hbuf_t4 ht4_nm_lo ht4_rm_lo
  obtain ⟨k34, hk34, hinv_fin, hwk_fin, hhist_fin, hout_fin, hmsg_fin⟩ :=
    repairSubroutine_part2 K n m T η G S ω s t6 H H_rem selectedEdges halves halves' w w'
      liveBool ref u score est' hK hg hm hw hη hdense hinv_base hscore_cover
      ht6_pc ht6_hh ht6_hd ht6_G ht6_nr0 ht6_nr10 ht6_147 ht6_nr100
      ht6_rr20 ht6_rr131 ht6_rr140 ht6_rr141 hinv3 hperm3 hw3_sel hw3_out
      hsel_len hsel_spec hest'_eq hest'_nonneg hheap1_t6 hheap_deg_t6 hbuf_t6 ht6_nm_lo ht6_rm_lo
  refine ⟨k34 + (k1b + (k1a2 + k1a1)), by omega, ?_, H_rem ++ selectedEdges, halves', w', est', H_rem, selectedEdges, ?_⟩
  · refine ⟨hcounterTrace.extend (before := 0) rfl (by omega),?_⟩
    intro j rem hj
    apply (hgapsTrace j rem hj).extend (before := k1a2+k1a1) _ (by omega)
    rw [Function.iterate_add_apply,← ht2_step,← ht4_step]
  iterate 3 rw [Function.iterate_add_apply]
  rw [← ht2_step, ← ht4_step, ← ht6_step]
  exact ⟨hinv_fin, by omega, hhist_fin ▸ ht6_hist1, hhist_fin ▸ ht6_hist21,
    by rw [hhist_fin, ht6_hist22], hout_fin.trans ht6_out, hmsg_fin.trans ht6_msg,
    List.Perm.refl _, hperm3, hsel_len, hedge_match, hsel_spec, hest'_eq⟩

end AdaptiveRefresh.Main.RAMImplementation

end

set_option maxHeartbeats 3000000 in
theorem solution : (type_of% (@AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_correct_with_trace)) :=
  @AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_correct_with_trace


