-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_sampler_vertex_refresh_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T16:47:30.194677+00:00
-- url     : https://prove2.me/submissions/044ec81b-4dcb-4b0d-89c2-0702e835b3e5

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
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


end

section

open VehicleRoutingSurvey.Routing


end

section

open VehicleRoutingSurvey.Routing


end

section

open VehicleRoutingSurvey.Routing


end

section

open VehicleRoutingSurvey.Routing


end

section

open VehicleRoutingSurvey.Routing


end

section

open VehicleRoutingSurvey.Routing

end

set_option autoImplicit false

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem solution :
  (∀ (alive : ℕ → Bool) (depth node : ℕ),
    activeTreeLeaves alive depth node =
      (List.range' (2^depth*node) (2^depth)).filter alive) ∧
  (∀ (n m : ℕ),
    DisjointSampledBases (canonicalSampledBases n m)) ∧
  (removeIncidentLoopCode.length = 93) ∧
  (∀ (tail : OnlineProgram),
    placedOnlineBlock
      (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
        refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
        sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
        [ .core (.jump 250) ])
      removeIncidentLoopCode
      (refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245) ++
        [ .core (.jump 32) ] ++ tail) =
      vertexRefreshProgram tail) ∧
  ((gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
      refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
      sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
      [OnlineInstruction.core (.jump 250)]).length = 152) ∧
  (∀ (tail : OnlineProgram)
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
      idx < G.length ∧ (let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = v ∨ e.v = v)),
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
      (∀ idx ∉ selectedEdges, w' idx = w idx)) :=
  ⟨@AdaptiveRefresh.Main.RAMImplementation.activeTreeLeaves_eq_filter_range,
   @AdaptiveRefresh.Main.RAMImplementation.canonicalSampledBases_disjoint,
   @AdaptiveRefresh.Main.RAMImplementation.removeIncidentLoopCode_length,
   @AdaptiveRefresh.Main.RAMImplementation.refresh_placed_remove,
   @AdaptiveRefresh.Main.RAMImplementation.refresh_len_152,
   @AdaptiveRefresh.Main.RAMImplementation.vertexRefreshProgram_with_trace⟩

#print axioms solution
