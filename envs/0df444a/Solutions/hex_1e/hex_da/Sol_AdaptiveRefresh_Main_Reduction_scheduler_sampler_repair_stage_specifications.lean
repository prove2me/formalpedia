-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_sampler_repair_stage_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T17:00:34.714217+00:00
-- url     : https://prove2.me/submissions/a34425e9-294f-4a1c-a449-75c20f131cf8

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
import Theorems.hex_d1.hex_c5.Thm_AdaptiveRefresh_Main_RAMImplementation_OnlinePlacement_iterate_of_running
import Theorems.hex_0f.hex_27.Thm_AdaptiveRefresh_Main_RAMImplementation_incidentForestMask_leafOrder
import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate
import Theorems.hex_81.hex_08.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_arithmetic
import Theorems.hex_54.hex_15.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_05
import Theorems.hex_84.hex_1f.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_06
import Theorems.hex_13.hex_d9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_vertex_refresh_specifications

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
open AdaptiveRefresh.Main.Reduction

local notation "natToRealKernel_correct" => (And.right AdaptiveRefresh.Main.RAMImplementation.ram_rate_arithmetic)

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

section

open VehicleRoutingSurvey.Routing


end

section

open VehicleRoutingSurvey.Routing


end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

set_option linter.defProp false in
private abbrev refresh_gap_edges_eq_reference := @And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))

set_option linter.defProp false in
private abbrev repairBefore684_len := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06))))

set_option linter.defProp false in
private abbrev repairSubroutine_part1a2_prep := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))))

set_option linter.defProp false in
private abbrev repair_get934 := @And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06))))))

set_option linter.defProp false in
private abbrev activeTreeLeaves_eq_filter_range := @scheduler_sampler_vertex_refresh_specifications.1

set_option linter.defProp false in
private abbrev canonicalSampledBases_disjoint := @scheduler_sampler_vertex_refresh_specifications.2.1

set_option linter.defProp false in
private abbrev vertexRefreshProgram_with_trace := @scheduler_sampler_vertex_refresh_specifications.2.2.2.2.2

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

private theorem phase45Arith_length : phase45Arith.length = 42 := by
  simp [phase45Arith, phase4Arith, heapLeafUpdateCode_length]

private theorem rankKernel_length' : rankKernel.length = 17 := by
  simp [rankKernel]

private theorem phase2PrefixArith_length : phase2PrefixArith.length = 6 := rfl

private theorem counterContractCode_length : counterContractCode.length = 98 := by
  simp [counterContractCode, phase1Arith_length, phase2PrefixArith_length,
    rankKernel_length', phase45Arith_length]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem realToNatKernel_length : realToNatKernel.length = 17 := rfl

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

end AdaptiveRefresh.Main.RAMImplementation
end

set_option autoImplicit false

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem solution :
  (∀ {step s k draw pc test} (h : DrawTick step s k draw pc test)
    {z : InteractionState} {before total : ℕ} (he : step^[before] z = s) (hk : k+before ≤ total),
    DrawTick step z total draw pc test) ∧
  (∀ (K : ℕ),
    repairBefore684 K ++ (vertexRefreshProgram []).map (OnlinePlacement.relocateOnline 684) ++ ([.core (.natAdd 10 150 0)] ++
  refreshPostCode.map (OnlineInstruction.core ∘ relocateArithmetic 935) ++
  [.core (.jump 532)] ++ yieldSubroutine) =
      sampledRefreshProgram K) ∧
  (∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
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
    (ht2_degHeap : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 136) score t2.machine.nm t2.machine.rm),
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
        t4.machine.rm addr = s.machine.rm addr)) ∧
  (∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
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
      t4.machine.rm addr = s.machine.rm addr),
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
        t6.machine.rm addr = s.machine.rm addr)) :=
  ⟨@AdaptiveRefresh.Main.RAMImplementation.DrawTick.extend,
   @AdaptiveRefresh.Main.RAMImplementation.repair_placed684,
   @AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_part1a2,
   @AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_part1b⟩

#print axioms solution
