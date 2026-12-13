-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.expanderSampled_restart_transfer
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-13T00:14:29.755384+00:00
-- url     : https://prove2.me/submissions/9daf5195-595b-4c48-8aa2-296367e95e42

import Definitions.hex_1b.hex_c6.Def_AdaptiveRefresh_Main_ExpanderCoordinatorInterface
import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
import Theorems.hex_fd.hex_13.Thm_AdaptiveRefresh_Main_RAMImplementation_CoupledInput_expanderSamplerYieldNodes
import Theorems.hex_9c.hex_d0.Thm_AdaptiveRefresh_Main_RAMImplementation_maxHeapInv_root
import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate
import Theorems.hex_2f.hex_11.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_04
import Theorems.hex_84.hex_1f.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_06
import Theorems.hex_c6.hex_4f.Thm_AdaptiveRefresh_Main_tape_outer_measure_preimage
import Definitions.hex_89.hex_cf.Def_AdaptiveRefresh_Main_RAMTapeReplay
import Theorems.hex_4a.hex_11.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_replay_law
import Theorems.hex_a2.hex_e2.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_replay_outputs

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

open MeasureTheory VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction AdaptiveRefresh.Main.RAMImplementation

private theorem AdaptiveRefresh.Main.RAMImplementation.repairChoiceCode_correct : type_of% (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))))))) := @And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))))))
private theorem AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_length : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)))))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)))))

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

theorem run_add (e : CoupledInput) (i k : ℕ) :
    e.run (i + k) = e.step^[i] (e.run k) :=
  Function.iterate_add_apply _ _ _ _

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderScanAllocateCode_correct (s : ArithmeticState)
    (hPC : s.pc = 0) (hActive : s.halted = false) :
    let t := (arithmeticStep expanderScanAllocateCode)^[14] s
    t.pc = 14 ∧ t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      t.nr 4 = 0 ∧ t.nr 25 = t.nr 17 + 3 ∧ t.nr 26 = t.nr 18 + 1 ∧
      s.nr 107 + s.nr 112 ≤ t.nr 17 ∧ s.nr 108 + s.nr 112 ≤ t.nr 17 ∧
      s.nr 109 + s.nr 112 ≤ t.nr 17 ∧ s.nr 151 + s.nr 100 ≤ t.nr 17 ∧
      t.nr 18 = s.nr 156 ∧ (∀ j ≥ 100, t.nr j = s.nr j) := by
  simp +contextual [expanderScanAllocateCode, arithmeticStep, Function.iterate_succ_apply', hPC, hActive]
  repeat' apply And.intro
  all_goals first
    | omega
    | (intro j hj
       simp only [Function.update_of_ne (by omega : j ≠ 4), Function.update_of_ne (by omega : j ≠ 8),
         Function.update_of_ne (by omega : j ≠ 17), Function.update_of_ne (by omega : j ≠ 18),
         Function.update_of_ne (by omega : j ≠ 25), Function.update_of_ne (by omega : j ≠ 26)])

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem ExpanderScanBuffer.append {nm : ℕ → ℕ} {rm : ℕ → ℝ} {a r : ℕ}
    {rows : Graph} (h : ExpanderScanBuffer nm rm a r rows) (edge : Edge) :
    let dst := a + 3 * rows.length
    let weight := r + rows.length
    let nm' := Function.update (Function.update (Function.update nm dst edge.id)
      (dst + 1) edge.u) (dst + 2) edge.v
    let rm' := Function.update rm weight edge.weight
    ExpanderScanBuffer nm' rm' a r (rows ++ [edge]) := by
  dsimp only
  intro i hi
  by_cases hOld : i < rows.length
  · rw [List.getElem_append_left hOld]
    obtain ⟨hId, hU, hV, hWeight⟩ := h i hOld
    have hKeep (j : ℕ) (hj : j < a + 3 * rows.length) :
        Function.update (Function.update (Function.update nm (a + 3 * rows.length) edge.id)
          (a + 3 * rows.length + 1) edge.u) (a + 3 * rows.length + 2) edge.v j = nm j := by
      simp only [Function.update_of_ne (by omega : j ≠ a + 3 * rows.length + 2),
        Function.update_of_ne (by omega : j ≠ a + 3 * rows.length + 1),
        Function.update_of_ne (by omega : j ≠ a + 3 * rows.length)]
    exact ⟨(hKeep _ (by omega)).trans hId, (hKeep _ (by omega)).trans hU,
      (hKeep _ (by omega)).trans hV,
      (Function.update_of_ne (by omega : r + i ≠ r + rows.length) _ _).trans hWeight⟩
  · have hEnd : i = rows.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    simp [List.getElem_append_right, Function.update_apply]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem appendChildEdge_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let t := (arithmeticStep appendChildEdgeCode)^[9] s
    let a := s.nr 25
    let b := s.nr 26
    t.pc = 9 ∧ t.halted = false ∧ t.nr 25 = a+3 ∧ t.nr 26 = b+1 ∧
      t.nm = Function.update (Function.update (Function.update s.nm a (s.nr 13)) (a+1) (s.nr 14))
        (a+2) (s.nr 15) ∧ t.rm = Function.update s.rm b (s.rr 14) ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 8 → j ≠ 25 → j ≠ 26 → t.nr j = s.nr j) := by
  simp [appendChildEdgeCode,Function.iterate_succ_apply',arithmeticStep,hp,hl,Nat.add_assoc]
  intro j h₈ h₂₅ h₂₆
  simp [Function.update_apply,h₈,h₂₅,h₂₆]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

def shiftPC (base : ℕ) (s : ArithmeticState) : ArithmeticState :=
  {s with pc := base + s.pc}

theorem relocateBranch_step (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (hpc : s.pc < block.length) :
    arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing)
        (shiftPC leading.length s) =
      shiftPC leading.length (arithmeticStep block s) := by
  have hGet : (leading ++ block.map (relocateBranch leading.length) ++ trailing)[leading.length + s.pc]? =
      some (relocateBranch leading.length block[s.pc]) := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa), List.getElem?_map, List.getElem?_eq_getElem hpc]
    rfl
  simp only [List.append_assoc] at hGet
  by_cases h : s.halted = true
  · simp [arithmeticStep, shiftPC, h]
  · have hh : s.halted = false := Bool.eq_false_iff.mpr h
    have hCore := List.getElem?_eq_getElem hpc
    generalize hOp : block[s.pc] = op at hGet hCore
    cases op <;> simp [arithmeticStep, shiftPC, hh, hGet, hCore, relocateBranch, Nat.add_assoc] <;>
      split <;> simp_all

/-- Relocation preserves the exact number of arithmetic steps up to the
first exit from the block. The exit program counter is relocated too. -/
theorem relocateBranch_run (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length) :
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s) := by
  induction steps with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun j hj => hpc j (hj.trans (Nat.lt_succ_self i)))]
    exact relocateBranch_step leading block trailing _ (hpc i (Nat.lt_succ_self i))

theorem arithmeticRun_halted (block : List ArithmeticInstruction) (s : ArithmeticState)
    (hh : s.halted = true) (k : ℕ) : (arithmeticStep block)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, arithmeticStep, hh]

theorem arithmeticRun_live_prefix (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false) :
    ∀ i ≤ steps, ((arithmeticStep block)^[i] s).halted = false := by
  intro i hi
  cases hflag : ((arithmeticStep block)^[i] s).halted with
  | false => rfl
  | true =>
    rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply,
      arithmeticRun_halted _ _ hflag] at h
    simp [hflag] at h

theorem arithmeticRun_live_addresses (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false) :
    ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length := by
  have hprefix := arithmeticRun_live_prefix block s steps h
  intro i hi
  by_contra! hout
  have hnext := hprefix (i+1) hi
  rw [Function.iterate_succ_apply'] at hnext
  simp [arithmeticStep, hprefix i hi.le, List.getElem?_eq_none hout] at hnext

theorem relocateBranch_liveRun (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false) :
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s) :=
  relocateBranch_run leading block trailing s steps (arithmeticRun_live_addresses block s steps h)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderPhaseEdgeGate_correct (s : ArithmeticState) (live : Bool) (take skip : ℕ)
    (hPC : s.pc = 0) (hActive : s.halted = false) (hBit : s.rr 5 = if live then 1 else 0) :
    let t := (arithmeticStep (expanderPhaseEdgeGate take skip))^[2] s
    t.pc = (if live then take else skip) ∧ t.halted = false ∧
      t.nr = s.nr ∧ t.nm = s.nm ∧ t.rm = s.rm := by
  cases live <;>
    norm_num [expanderPhaseEdgeGate, arithmeticStep, Function.iterate_succ_apply', hPC, hActive, hBit]

theorem loadExpanderPhaseRow_correct (s : ArithmeticState)
    (hPC : s.pc = 0) (hActive : s.halted = false) :
    let t := (arithmeticStep loadExpanderPhaseRow)^[7] s
    t.pc = 7 ∧ t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      t.nr 25 = s.nr 25 ∧ t.nr 26 = s.nr 26 ∧
      t.nr 13 = s.nm (s.nr 107 + s.nr 4) ∧ t.nr 14 = s.nm (s.nr 108 + s.nr 4) ∧
      t.nr 15 = s.nm (s.nr 109 + s.nr 4) ∧ t.rr 14 = 1 := by
  simp [loadExpanderPhaseRow, arithmeticStep, hPC, hActive, Function.iterate_succ_apply']

/-- Append the chosen live edge to the next child's input arrays in a
fixed number of instructions. The caller has already checked the live bit. -/
theorem appendExpanderPhaseRow_correct (s : ArithmeticState)
    (hPC : s.pc = 0) (hActive : s.halted = false) :
    let t := (arithmeticStep appendExpanderPhaseRow)^[16] s
    let a := s.nr 25
    let r := s.nr 26
    t.pc = 16 ∧ t.halted = false ∧ t.nr 25 = a + 3 ∧ t.nr 26 = r + 1 ∧
      t.nm = Function.update (Function.update (Function.update s.nm a (s.nm (s.nr 107 + s.nr 4)))
        (a + 1) (s.nm (s.nr 108 + s.nr 4))) (a + 2) (s.nm (s.nr 109 + s.nr 4)) ∧
      t.rm = Function.update s.rm r 1 := by
  let u := (arithmeticStep loadExpanderPhaseRow)^[7] s
  obtain ⟨hPos, hLive, hNat, hReal, hA, hR, hId, hU, hV, hWeight⟩ :=
    loadExpanderPhaseRow_correct s hPC hActive
  change u.nm = _ at hNat
  change u.rm = _ at hReal
  change u.nr 25 = _ at hA
  change u.nr 26 = _ at hR
  change u.nr 13 = _ at hId
  change u.nr 14 = _ at hU
  change u.nr 15 = _ at hV
  change u.rr 14 = _ at hWeight
  have hFront : (arithmeticStep appendExpanderPhaseRow)^[7] s = u := by
    have hRun := relocateBranch_liveRun [] loadExpanderPhaseRow
      (appendChildEdgeCode.map (relocateBranch loadExpanderPhaseRow.length)) s 7 hLive
    have hMap : loadExpanderPhaseRow.map (relocateBranch 0) = loadExpanderPhaseRow := rfl
    simpa only [List.length_nil, List.nil_append, hMap, shiftPC, Nat.zero_add, appendExpanderPhaseRow]
      using hRun
  let reset := {u with pc := 0}
  have hResume : shiftPC loadExpanderPhaseRow.length reset = u := by
    have atExit : u.pc = 7 := hPos
    have hAddress : loadExpanderPhaseRow.length + reset.pc = u.pc := by
      simpa [reset, loadExpanderPhaseRow] using atExit.symm
    change { reset with pc := loadExpanderPhaseRow.length + reset.pc } = u
    rw [hAddress]
  obtain ⟨hPC₂, hLive₂, hDst, hDstR, hNat₂, hReal₂, _, _⟩ :=
    appendChildEdge_correct reset rfl hLive
  have hBack : (arithmeticStep appendExpanderPhaseRow)^[9] u =
      shiftPC loadExpanderPhaseRow.length ((arithmeticStep appendChildEdgeCode)^[9] reset) := by
    rw [← hResume]
    exact relocateBranch_liveRun loadExpanderPhaseRow appendChildEdgeCode [] reset 9 hLive₂
  change ((arithmeticStep appendExpanderPhaseRow)^[16] s).pc = 16 ∧ _
  rw [show (16 : ℕ) = 9 + 7 by decide, Function.iterate_add_apply, hFront, hBack]
  exact ⟨by change 7 + ((arithmeticStep appendChildEdgeCode)^[9] reset).pc = 16; rw [hPC₂], hLive₂,
    by simpa only [shiftPC, reset, hA] using hDst, by simpa only [shiftPC, reset, hR] using hDstR,
    by simpa only [shiftPC, reset, hNat, hA, hId, hU, hV] using hNat₂,
    by simpa only [shiftPC, reset, hReal, hR, hWeight] using hReal₂⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem activeTree_leaf_bit {mem : ℕ → ℝ} {base : ℕ} {alive : ℕ → Bool}
    (depth root leaf : ℕ) (hTree : ValidActiveTree mem base alive depth root)
    (hLo : 2 ^ depth * root ≤ leaf) (hHi : leaf < 2 ^ depth * (root + 1)) :
    mem (base + leaf) = if alive leaf then 1 else 0 := by
  induction depth generalizing root with
  | zero =>
      simp only [pow_zero, one_mul] at hLo hHi
      have hLeaf : leaf = root := by omega
      subst leaf
      change mem (base + root) = _ at hTree
      rw [hTree]
      cases hFlag : alive root <;> simp [activeTreeLeaves, hFlag]
  | succ depth ih =>
      obtain ⟨_, hLeft, hRight⟩ := hTree
      have hLo' : 2 ^ depth * (2 * root) ≤ leaf := by
        calc
          _ = 2 ^ (depth + 1) * root := by rw [pow_succ]; ring
          _ ≤ _ := hLo
      have hHi' : leaf < 2 ^ depth * (2 * root + 1 + 1) := by
        calc
          _ < 2 ^ (depth + 1) * (root + 1) := hHi
          _ = _ := by rw [pow_succ]; ring
      by_cases hMid : leaf < 2 ^ depth * (2 * root + 1)
      · exact ih (2 * root) hLeft hLo' hMid
      · exact ih (2 * root + 1) hRight (Nat.le_of_not_gt hMid) hHi'

/-- At the cutoff we can recover every live edge from its original endpoint
table and its leaf bit, including edges absent from the sample. -/
theorem sampled_phase_live_leaf {K n m T : ℕ} {eta : ℝ} {G : Graph} {s : InteractionState}
    {H : List ℕ} {halves : ℕ → List ℕ} {w : ℕ → ℝ} {live : ℕ → Bool}
    {ref : RefreshState n} (hInv : SampledLoopCore K n m T eta G s H halves w live ref)
    (hG : ValidGraph n G) (hCap : G.length ≤ m) (j : ℕ) (hj : j < G.length) :
    let u := s.machine.nm (s.machine.nr 108 + j)
    let tree := s.machine.nm (s.machine.nr 151 + u)
    s.machine.rm (tree + (s.machine.nr 113 + j)) = if live j then 1 else 0 := by
  let depth := (max 2 m).log2 + 1
  have hRow := hInv.inv.edge_tables j hj
  have hU : G[j].u < n := (hG.2 G[j] (List.getElem_mem hj)).1
  have hWidth : m < 2 ^ depth := by
    have hNat : max 2 m < 2 ^ ((max 2 m).log2 + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide) _
    exact (le_max_right 2 m).trans_lt hNat
  have hJWidth : j < 2 ^ depth := (hj.trans_le hCap).trans hWidth
  simp only [hInv.bases.hedgeU, hRow.2.1, hInv.table_ptrs G[j].u hU, hInv.nr113]
  have hLeaf := activeTree_leaf_bit depth 1 (2 ^ depth + j) (hInv.forest_inv.tree _ hU)
    (by simp) (by norm_num; omega)
  have hFlag : incidentForestMask G depth live G[j].u (2 ^ depth + j) = live j := by
    simp [incidentForestMask, List.getD_eq_getElem?_getD, hj]
  change s.machine.rm (vertexTreeBase (s.machine.nr 153) depth G[j].u + (2 ^ depth + j)) =
    (if incidentForestMask G depth live G[j].u (2 ^ depth + j) then 1 else 0) at hLeaf
  rw [hFlag] at hLeaf
  exact hLeaf

theorem sampledPhaseLiveBitCode_correct (s : ArithmeticState) (hp : s.pc = 0)
    (hh : s.halted = false) :
    let t := (arithmeticStep sampledPhaseLiveBitCode)^[7] s
    let j := s.nr 4
    let u := s.nm (s.nr 108 + j)
    let tree := s.nm (s.nr 151 + u)
    t.pc = 7 ∧ t.halted = false ∧ t.rr 5 = s.rm (tree + (s.nr 113 + j)) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ r : ℕ, r ≠ 5 → t.rr r = s.rr r) ∧
      (∀ r : ℕ, r ≠ 5 → r ≠ 6 → r ≠ 7 → t.nr r = s.nr r) := by
  simp +contextual [sampledPhaseLiveBitCode, arithmeticStep, hp, hh,
    Function.iterate_succ_apply', Function.update_of_ne]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

def expanderScanSlotTicks (live : Bool) : ℕ := if live then 25 else 9

theorem shift_zero (s : ArithmeticState) : shiftPC 0 s = s := by
  simp [shiftPC]

theorem shifted_reset (s : ArithmeticState) (pc : ℕ) (h : s.pc = pc) :
    shiftPC pc {s with pc := 0} = s := by
  simp [shiftPC, ← h]

theorem append_keeps_scan_register (s : ArithmeticState) (j : ℕ)
    (hPC : s.pc = 0) (hActive : s.halted = false)
    (hSafe : j = 4 ∨ j ≥ 100) :
    ((arithmeticStep appendExpanderPhaseRow)^[16] s).nr j = s.nr j := by
  have h5 : j ≠ 5 := by omega
  have h8 : j ≠ 8 := by omega
  have h13 : j ≠ 13 := by omega
  have h14 : j ≠ 14 := by omega
  have h15 : j ≠ 15 := by omega
  have h25 : j ≠ 25 := by omega
  have h26 : j ≠ 26 := by omega
  simp [appendExpanderPhaseRow, appendChildEdgeCode, loadExpanderPhaseRow, relocateBranch,
    arithmeticStep, Function.iterate_succ_apply', hPC, hActive, h5, h8, h13, h14, h15, h25, h26]

/-- Read the old phase's actual live bit and conditionally append one
unweighted edge record to the new phase's virtual input buffers. -/
theorem expanderScanSlotCode_correct (s : ArithmeticState) (live : Bool)
    (hPC : s.pc = 0) (hActive : s.halted = false)
    (hBit : s.rm (s.nm (s.nr 151 + s.nm (s.nr 108 + s.nr 4)) + (s.nr 113 + s.nr 4)) =
      if live then 1 else 0) :
    let t := (arithmeticStep expanderScanSlotCode)^[expanderScanSlotTicks live] s
    let a := s.nr 25
    let r := s.nr 26
    t.pc = 25 ∧ t.halted = false ∧
      t.nr 25 = a + (if live then 3 else 0) ∧ t.nr 26 = r + (if live then 1 else 0) ∧
      t.nm = (if live then
        Function.update (Function.update (Function.update s.nm a (s.nm (s.nr 107 + s.nr 4)))
          (a + 1) (s.nm (s.nr 108 + s.nr 4))) (a + 2) (s.nm (s.nr 109 + s.nr 4)) else s.nm) ∧
      t.rm = (if live then Function.update s.rm r 1 else s.rm) ∧
      (∀ j : ℕ, j = 4 ∨ j ≥ 100 → t.nr j = s.nr j) := by
  let bits := sampledPhaseLiveBitCode
  let gate := expanderPhaseEdgeGate 2 18
  let tail := appendExpanderPhaseRow
  let next := arithmeticStep expanderScanSlotCode
  let bitState := (arithmeticStep bits)^[7] s
  have hRead := sampledPhaseLiveBitCode_correct s hPC hActive
  change bitState.pc = 7 ∧ bitState.halted = false ∧ _ at hRead
  obtain ⟨hBitPC, hBitLive, hReadBit, hReadNat, hReadReal, _, hReadReg⟩ := hRead
  change bitState.rr 5 = _ at hReadBit
  change bitState.nm = _ at hReadNat
  change bitState.rm = _ at hReadReal
  change ∀ j : ℕ, j ≠ 5 → j ≠ 6 → j ≠ 7 → bitState.nr j = s.nr j at hReadReg
  have hFirst : next^[7] s = bitState := by
    have hMap : bits.map (relocateBranch 0) = bits := rfl
    have hRun := relocateBranch_liveRun [] bits
      (gate.map (relocateBranch 7) ++ tail.map (relocateBranch 9)) s 7 hBitLive
    simpa only [List.length_nil, List.nil_append, hMap, shift_zero, next,
      expanderScanSlotCode, List.append_assoc, bits, gate, tail] using hRun
  let gateStart := {bitState with pc := 0}
  let gateEnd := (arithmeticStep gate)^[2] gateStart
  let selected := shiftPC 7 gateEnd
  have hGate := expanderPhaseEdgeGate_correct gateStart live 2 18 rfl hBitLive (hReadBit.trans hBit)
  change gateEnd.pc = _ ∧ gateEnd.halted = false ∧ gateEnd.nr = gateStart.nr ∧
    gateEnd.nm = gateStart.nm ∧ gateEnd.rm = gateStart.rm at hGate
  obtain ⟨hGatePC, hGateLive, hGateReg, hGateNat, hGateReal⟩ := hGate
  have hSecond : next^[2] bitState = selected := by
    have hMount : shiftPC bits.length gateStart = bitState := shifted_reset bitState 7 hBitPC
    rw [← hMount]
    exact relocateBranch_liveRun bits gate (tail.map (relocateBranch 9)) gateStart 2 hGateLive
  have hSelectedPC : selected.pc = if live then 9 else 25 := by
    cases live <;> simp [selected, shiftPC, hGatePC]
  have hSelectedReg (j : ℕ) (h5 : j ≠ 5) (h6 : j ≠ 6) (h7 : j ≠ 7) :
      selected.nr j = s.nr j := by
    change gateEnd.nr j = _
    rw [hGateReg]
    exact hReadReg j h5 h6 h7
  have h25 := hSelectedReg 25 (by decide) (by decide) (by decide)
  have h26 := hSelectedReg 26 (by decide) (by decide) (by decide)
  have hSelNat : selected.nm = s.nm := hGateNat.trans hReadNat
  have hSelReal : selected.rm = s.rm := hGateReal.trans hReadReal
  have hSelected : next^[9] s = selected := by
    rw [show (9 : ℕ) = 2 + 7 by decide, Function.iterate_add_apply, hFirst, hSecond]
  dsimp only
  cases live with
  | false =>
    simp only [expanderScanSlotTicks, Bool.false_eq_true, if_false, Nat.add_zero]
    rw [show (arithmeticStep expanderScanSlotCode)^[9] s = selected from hSelected]
    exact ⟨hSelectedPC, hGateLive, by simpa using h25, by simpa using h26, hSelNat, hSelReal,
      fun j hj => hSelectedReg j (by omega) (by omega) (by omega)⟩
  | true =>
    let tailStart := {selected with pc := 0}
    let tailEnd := (arithmeticStep tail)^[16] tailStart
    have hTail := appendExpanderPhaseRow_correct tailStart rfl hGateLive
    have hMobilize : shiftPC (bits ++ gate.map (relocateBranch 7)).length tailStart = selected :=
      shifted_reset selected 9 hSelectedPC
    have hThird : next^[16] selected = shiftPC 9 tailEnd := by
      rw [← hMobilize]
      exact relocateBranch_liveRun (bits ++ gate.map (relocateBranch 7)) tail [] tailStart 16 hTail.2.1
    have hFinish : (arithmeticStep expanderScanSlotCode)^[25] s = shiftPC 9 tailEnd := by
      change next^[25] s = _
      rw [show (25 : ℕ) = 16 + 9 by decide, Function.iterate_add_apply, hSelected, hThird]
    simp only [expanderScanSlotTicks, if_true]
    rw [hFinish]
    obtain ⟨hEndPC, hEndLive, hEnd25, hEnd26, hEndNat, hEndReal⟩ := hTail
    change tailEnd.pc = _ at hEndPC
    change tailEnd.nm = _ at hEndNat
    change tailEnd.rm = _ at hEndReal
    have h4 := hSelectedReg 4 (by decide) (by decide) (by decide)
    have h107 := hSelectedReg 107 (by decide) (by decide) (by decide)
    have h108 := hSelectedReg 108 (by decide) (by decide) (by decide)
    have h109 := hSelectedReg 109 (by decide) (by decide) (by decide)
    refine ⟨by change 9 + tailEnd.pc = 25; rw [hEndPC], hEndLive,
      by simpa only [shiftPC, tailStart, h25] using hEnd25,
      by simpa only [shiftPC, tailStart, h26] using hEnd26,
      by simpa only [shiftPC, tailStart, h25, h4, h107, h108, h109, hSelNat]
        using hEndNat,
      by simpa only [shiftPC, tailStart, h26, hSelReal] using hEndReal,
      ?_⟩
    intro j hj
    change tailEnd.nr j = s.nr j
    exact (append_keeps_scan_register tailStart j rfl hGateLive hj).trans
      (hSelectedReg j (by omega) (by omega) (by omega))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderScanLoop_exit (s : ArithmeticState)
    (hPC : s.pc = 0) (hActive : s.halted = false) (hDone : s.nr 112 ≤ s.nr 4) :
    arithmeticStep expanderScanLoopCode s = {s with pc := 29} := by
  have hFetch : expanderScanLoopCode[0]? = some (.natBranch 112 4 29 1) := rfl
  simp [arithmeticStep, hPC, hActive, hFetch, hDone]

theorem expanderScanLoop_step (s : ArithmeticState) (live : Bool)
    (hPC : s.pc = 0) (hActive : s.halted = false) (hMore : s.nr 4 < s.nr 112)
    (hBit : s.rm (s.nm (s.nr 151 + s.nm (s.nr 108 + s.nr 4)) + (s.nr 113 + s.nr 4)) =
      if live then 1 else 0) :
    let scanned := (arithmeticStep expanderScanSlotCode)^[expanderScanSlotTicks live] s
    (arithmeticStep expanderScanLoopCode)^[3 + expanderScanSlotTicks live + 1] s =
      {scanned with pc := 0, nr := Function.update (Function.update scanned.nr 16 1) 4 (s.nr 4 + 1)} := by
  let next := arithmeticStep expanderScanLoopCode
  let scanned := (arithmeticStep expanderScanSlotCode)^[expanderScanSlotTicks live] s
  let shifted := shiftPC 1 scanned
  have hSlot := expanderScanSlotCode_correct s live hPC hActive hBit
  have hScannedPC : scanned.pc = 25 := hSlot.1
  have hScannedLive : scanned.halted = false := hSlot.2.1
  have hScannedIndex : scanned.nr 4 = s.nr 4 := hSlot.2.2.2.2.2.2 4 (Or.inl rfl)
  have hFetch : expanderScanLoopCode[0]? = some (.natBranch 112 4 29 1) := rfl
  have hEnter : next s = shiftPC 1 s := by
    simp [next, arithmeticStep, hPC, hActive, hFetch, Nat.not_le_of_gt hMore, shiftPC]
  have hScan : next^[expanderScanSlotTicks live] (shiftPC 1 s) = shifted :=
    relocateBranch_liveRun expanderScanGuard expanderScanSlotCode expanderScanAdvance
      s (expanderScanSlotTicks live) hScannedLive
  have h26 : expanderScanLoopCode[26]? = some (.natConst 16 1) := rfl
  have h27 : expanderScanLoopCode[27]? = some (.natAdd 4 4 16) := rfl
  have h28 : expanderScanLoopCode[28]? = some (.jump 0) := rfl
  have hAdvance : next^[3] shifted =
      {scanned with pc := 0, nr := Function.update (Function.update scanned.nr 16 1) 4 (s.nr 4 + 1)} := by
    simp [next, Function.iterate_succ_apply', arithmeticStep, shifted, shiftPC,
      hScannedPC, hScannedLive, hScannedIndex, h26, h27, h28]
  change next^[3 + expanderScanSlotTicks live + 1] s = _
  rw [Nat.add_assoc, Function.iterate_add_apply, Function.iterate_add_apply,
    Function.iterate_one, hEnter, hScan, hAdvance]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- The immutable sampler data read by the restart scan. Destination
buffers start at or above the respective address limits. -/
structure ExpanderScanSource (s : ArithmeticState) (G : Graph) (live : ℕ → Bool)
    (natLimit realLimit : ℕ) : Prop where
  count : s.nr 112 = G.length
  fields : ∀ j (hj : j < G.length),
    s.nr 107 + j < natLimit ∧ s.nr 108 + j < natLimit ∧ s.nr 109 + j < natLimit ∧
    s.nm (s.nr 107 + j) = G[j].id ∧ s.nm (s.nr 108 + j) = G[j].u ∧
    s.nm (s.nr 109 + j) = G[j].v
  flags : ∀ j, j < G.length →
    let endpoint := s.nm (s.nr 108 + j)
    let ptr := s.nr 151 + endpoint
    let leaf := s.nm ptr + (s.nr 113 + j)
    ptr < natLimit ∧ leaf < realLimit ∧ s.rm leaf = if live j then 1 else 0

theorem ExpanderScanSource.preserve {s t : ArithmeticState} {G : Graph} {live : ℕ → Bool}
    {natLimit realLimit : ℕ} (h : ExpanderScanSource s G live natLimit realLimit)
    (hReg : ∀ j ≥ 100, t.nr j = s.nr j)
    (hNat : ∀ j < natLimit, t.nm j = s.nm j)
    (hReal : ∀ j < realLimit, t.rm j = s.rm j) :
    ExpanderScanSource t G live natLimit realLimit := by
  refine ⟨(hReg 112 (by decide)).trans h.count, ?_, ?_⟩
  · intro j hj
    obtain ⟨hId, hU, hV, id, u, v⟩ := h.fields j hj
    rw [hReg 107 (by decide), hReg 108 (by decide), hReg 109 (by decide)]
    exact ⟨hId, hU, hV, (hNat _ hId).trans id, (hNat _ hU).trans u, (hNat _ hV).trans v⟩
  · intro j hj
    dsimp only
    obtain ⟨_, hU, _, _, _, _⟩ := h.fields j hj
    rw [hReg 108 (by decide), hReg 151 (by decide), hReg 113 (by decide), hNat _ hU]
    obtain ⟨hPtr, hLeaf, hFlag⟩ := h.flags j hj
    rw [hNat _ hPtr]
    exact ⟨hPtr, hLeaf, (hReal _ hLeaf).trans hFlag⟩

theorem expanderScanSource_of_sampledLoop {K n m T : ℕ} {eta : ℝ} {G : Graph}
    {s : InteractionState} {H : List ℕ} {halves : ℕ → List ℕ} {w : ℕ → ℝ} {live : ℕ → Bool}
    {ref : RefreshState n} (hInv : SampledLoopCore K n m T eta G s H halves w live ref)
    (hValid : ValidGraph n G) (hCap : G.length ≤ m) (natLimit realLimit : ℕ)
    (hIdRoom : s.machine.nr 107 + G.length ≤ natLimit)
    (hURoom : s.machine.nr 108 + G.length ≤ natLimit)
    (hVRoom : s.machine.nr 109 + G.length ≤ natLimit)
    (hTableRoom : s.machine.nr 151 + n ≤ natLimit)
    (hForestRoom : s.machine.nr 153 + n * (s.machine.nr 113 * 2) ≤ realLimit) :
    ExpanderScanSource s.machine G live natLimit realLimit := by
  refine ⟨hInv.nr112, ?_, ?_⟩
  · intro j hj
    obtain ⟨hId, hU, hV, _⟩ := hInv.inv.edge_tables j hj
    exact ⟨by omega, by omega, by omega,
      by simpa only [hInv.bases.hedgeId] using hId,
      by simpa only [hInv.bases.hedgeU] using hU,
      by simpa only [hInv.bases.hedgeV] using hV⟩
  · intro j hj
    let endpoint := s.machine.nm (s.machine.nr 108 + j)
    have hEndpoint : endpoint = G[j].u := by
      dsimp only [endpoint]
      rw [hInv.bases.hedgeU]
      exact (hInv.inv.edge_tables j hj).2.1
    have hU : endpoint < n := hEndpoint ▸ (hValid.2 G[j] (List.getElem_mem hj)).1
    have hWidth : m < s.machine.nr 113 := by
      rw [hInv.nr113, Nat.log2_eq_log_two]
      exact (le_max_right 2 m).trans_lt (Nat.lt_pow_succ_log_self (by decide) _)
    have hRow : j < s.machine.nr 113 := (hj.trans_le hCap).trans hWidth
    have hTail := Nat.mul_le_mul_right (s.machine.nr 113 * 2) (Nat.succ_le_of_lt hU)
    have hLeaf : s.machine.nm (s.machine.nr 151 + endpoint) + (s.machine.nr 113 + j) < realLimit := by
      rw [hInv.table_ptrs endpoint hU, vertexTreeBase, ← hInv.nr113]
      rw [Nat.succ_mul] at hTail
      omega
    exact ⟨by omega, hLeaf, sampled_phase_live_leaf hInv hValid hCap j hj⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

def scanRows (G : Graph) (live : ℕ → Bool) (i : ℕ) : Graph :=
  ((List.range i).filter live).map fun j => G.getD j ⟨0, 0, 0, 0⟩

theorem scanRows_succ (G : Graph) (live : ℕ → Bool) (i : ℕ) (hi : i < G.length) :
    scanRows G live (i + 1) = scanRows G live i ++ (if live i then [G[i]] else []) := by
  cases h : live i <;>
    simp [scanRows, List.range_succ, h, List.getD_eq_getElem?_getD, hi]

structure ScanProgress (s : ArithmeticState) (G : Graph) (live : ℕ → Bool)
    (natLimit realLimit a r i : ℕ) : Prop where
  pc : s.pc = 0
  active : s.halted = false
  index : s.nr 4 = i
  source : ExpanderScanSource s G live natLimit realLimit
  naturalCursor : s.nr 25 = a + 3 * (scanRows G live i).length
  realCursor : s.nr 26 = r + (scanRows G live i).length
  written : ExpanderScanBuffer s.nm s.rm a r (scanRows G live i)

theorem ScanProgress.advance (s : ArithmeticState) (G : Graph) (live : ℕ → Bool)
    (natLimit realLimit a r i : ℕ) (hA : natLimit ≤ a) (hR : realLimit ≤ r)
    (hUnit : ∀ e ∈ G, e.weight = 1) (hi : i < G.length)
    (h : ScanProgress s G live natLimit realLimit a r i) :
    let ticks := 3 + expanderScanSlotTicks (live i) + 1
    let t := (arithmeticStep expanderScanLoopCode)^[ticks] s
    ScanProgress t G live natLimit realLimit a r (i + 1) ∧ ∀ j ≥ 100, t.nr j = s.nr j := by
  have hMore : s.nr 4 < s.nr 112 := by simpa [h.index, h.source.count] using hi
  have hBit : s.rm (s.nm (s.nr 151 + s.nm (s.nr 108 + s.nr 4)) + (s.nr 113 + s.nr 4)) =
      if live i then 1 else 0 := by
    rw [h.index]
    exact (h.source.flags i hi).2.2
  let scanned := (arithmeticStep expanderScanSlotCode)^[expanderScanSlotTicks (live i)] s
  let t := { scanned with pc := 0, nr := Function.update (Function.update scanned.nr 16 1) 4 (s.nr 4 + 1) }
  have hStep := expanderScanLoop_step s (live i) h.pc h.active hMore hBit
  dsimp only
  rw [show (arithmeticStep expanderScanLoopCode)^[3 + expanderScanSlotTicks (live i) + 1] s = t from hStep]
  obtain ⟨_, hActive, h25, h26, hNat, hReal, hReg⟩ :=
    expanderScanSlotCode_correct s (live i) h.pc h.active hBit
  have hKeep (j : ℕ) (hj : 100 ≤ j) : t.nr j = s.nr j := by
    simp only [t, Function.update_of_ne (by omega : j ≠ 4), Function.update_of_ne (by omega : j ≠ 16)]
    exact hReg j (Or.inr hj)
  have hCursorA : natLimit ≤ s.nr 25 := by rw [h.naturalCursor]; omega
  have hCursorR : realLimit ≤ s.nr 26 := by rw [h.realCursor]; omega
  have hSource : ExpanderScanSource t G live natLimit realLimit := h.source.preserve hKeep
    (by
      intro j hj
      change scanned.nm j = s.nm j
      rw [hNat]
      cases hLive : live i <;>
        simp [hLive, Function.update_of_ne (by omega : j ≠ s.nr 25),
          Function.update_of_ne (by omega : j ≠ s.nr 25 + 1),
          Function.update_of_ne (by omega : j ≠ s.nr 25 + 2)])
    (by
      intro j hj
      change scanned.rm j = s.rm j
      rw [hReal]
      cases hLive : live i <;> simp [hLive, Function.update_of_ne (by omega : j ≠ s.nr 26)])
  have hDstA : t.nr 25 = scanned.nr 25 := rfl
  have hDstR : t.nr 26 = scanned.nr 26 := rfl
  refine ⟨⟨rfl, hActive, by simp [t, h.index], hSource, ?_, ?_, ?_⟩, hKeep⟩
  · rw [hDstA, h25, h.naturalCursor, scanRows_succ G live i hi]
    cases hLive : live i <;> simp [hLive, Nat.mul_add, Nat.add_assoc]
  · rw [hDstR, h26, h.realCursor, scanRows_succ G live i hi]
    cases hLive : live i <;> simp [hLive, Nat.add_assoc]
  · change ExpanderScanBuffer scanned.nm scanned.rm a r (scanRows G live (i + 1))
    rw [hNat, hReal, scanRows_succ G live i hi]
    cases hLive : live i with
    | false => simpa [hLive] using h.written
    | true =>
        obtain ⟨_, _, _, hId, hU, hV⟩ := h.source.fields i hi
        simp only [hLive, if_true, h.index, h.naturalCursor, h.realCursor, hId, hU, hV]
        simpa [hUnit G[i] (List.getElem_mem hi)] using h.written.append G[i]

/-- In at most 29 instructions per birth slot plus the exit test, the
restart scan writes exactly the live edge rows in their original order. -/
theorem expanderScanLoop_run (s : ArithmeticState) (G : Graph) (live : ℕ → Bool)
    (natLimit realLimit : ℕ) (hPC : s.pc = 0) (hActive : s.halted = false)
    (hIndex : s.nr 4 = 0) (hSource : ExpanderScanSource s G live natLimit realLimit)
    (hA : natLimit ≤ s.nr 25) (hR : realLimit ≤ s.nr 26) (hUnit : ∀ e ∈ G, e.weight = 1) :
    ∃ ticks ≤ 29 * G.length + 1,
      let t := (arithmeticStep expanderScanLoopCode)^[ticks] s
      let rows := ((List.range G.length).filter live).map fun j => G.getD j ⟨0, 0, 0, 0⟩
      t.pc = 29 ∧ t.halted = false ∧ t.nr 25 = s.nr 25 + 3 * rows.length ∧
        t.nr 26 = s.nr 26 + rows.length ∧ ExpanderScanBuffer t.nm t.rm (s.nr 25) (s.nr 26) rows ∧
        (∀ j ≥ 100, t.nr j = s.nr j) := by
  let next := arithmeticStep expanderScanLoopCode
  have progress (i : ℕ) (hi : i ≤ G.length) : ∃ ticks ≤ 29 * i,
      ScanProgress (next^[ticks] s) G live natLimit realLimit (s.nr 25) (s.nr 26) i ∧
        (∀ j ≥ 100, (next^[ticks] s).nr j = s.nr j) := by
    induction i with
    | zero =>
        refine ⟨0, by omega, ⟨hPC, hActive, hIndex, hSource, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
        · simp [scanRows]
        · simp [scanRows]
        · simp [ExpanderScanBuffer, scanRows]
    | succ i ih =>
        obtain ⟨ticks, hTicks, hProgress, hRegs⟩ := ih (by omega)
        let dt := 3 + expanderScanSlotTicks (live i) + 1
        have hdt : dt ≤ 29 := by cases hLive : live i <;> simp [dt, expanderScanSlotTicks, hLive]
        refine ⟨dt + ticks, by omega, ?_⟩
        rw [Function.iterate_add_apply]
        have hAdvance := hProgress.advance (next^[ticks] s) G live natLimit realLimit
          (s.nr 25) (s.nr 26) i hA hR hUnit (by omega)
        exact ⟨hAdvance.1, fun j hj => (hAdvance.2 j hj).trans (hRegs j hj)⟩
  obtain ⟨ticks, hTicks, hProgress, hRegs⟩ := progress G.length le_rfl
  let u := next^[ticks] s
  have hDone : u.nr 112 ≤ u.nr 4 := by rw [hProgress.source.count, hProgress.index]
  have hExit := expanderScanLoop_exit u hProgress.pc hProgress.active hDone
  refine ⟨1 + ticks, by omega, ?_⟩
  change (next^[1 + ticks] s).pc = 29 ∧ _
  rw [Function.iterate_add_apply, Function.iterate_one, show next u = _ from hExit]
  exact ⟨rfl, hProgress.active, hProgress.naturalCursor, hProgress.realCursor, hProgress.written, hRegs⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderScanSource_at_checkpoint {K n m T : ℕ} {eta : ℝ} {G : Graph}
    {s t : InteractionState} {H : List ℕ} {halves : ℕ → List ℕ} {w : ℕ → ℝ} {live : ℕ → Bool}
    {ref : RefreshState n} (hInv : SampledLoopCore K n m T eta G s H halves w live ref)
    (hValid : ValidGraph n G) (hCap : G.length ≤ m)
    (hActive : t.machine.halted = false) (hNat : t.machine.nm = s.machine.nm)
    (hReal : t.machine.rm = s.machine.rm) (hRegs : ∀ j ≥ 100, t.machine.nr j = s.machine.nr j) :
    let alloc := (arithmeticStep expanderScanAllocateCode)^[14] {t.machine with pc := 0}
    ExpanderScanSource t.machine G live (alloc.nr 17) (alloc.nr 18) := by
  let a := (arithmeticStep expanderScanAllocateCode)^[14] {t.machine with pc := 0}
  have allocation := expanderScanAllocateCode_correct {t.machine with pc := 0} rfl hActive
  obtain ⟨_, _, _, _, _, _, _, hIdRoom, hURoom, hVRoom, hTableRoom, hR, _⟩ := allocation
  have number : s.machine.nr 112 = G.length := hInv.nr112
  have labels : s.machine.nr 100 = n := hInv.nr100
  have hForest : s.machine.nr 153 + n * (s.machine.nr 113 * 2) ≤ a.nr 18 := by
    change a.nr 18 = t.machine.nr 156 at hR
    rw [hR, hRegs 156 (by decide), hInv.nr156, hInv.nr135, hInv.nr153, hInv.nr113,
      Nat.mul_comm ((2 : ℕ) ^ ((max 2 m).log2 + 1)) 2]
  have hSource : ExpanderScanSource s.machine G live (a.nr 17) (a.nr 18) := by
    apply expanderScanSource_of_sampledLoop hInv hValid hCap _ _ _ _ _ _ hForest
    · change t.machine.nr 107 + t.machine.nr 112 ≤ a.nr 17 at hIdRoom
      simpa only [hRegs 107 (by decide), hRegs 112 (by decide), number] using hIdRoom
    · change t.machine.nr 108 + t.machine.nr 112 ≤ a.nr 17 at hURoom
      simpa only [hRegs 108 (by decide), hRegs 112 (by decide), number] using hURoom
    · change t.machine.nr 109 + t.machine.nr 112 ≤ a.nr 17 at hVRoom
      simpa only [hRegs 109 (by decide), hRegs 112 (by decide), number] using hVRoom
    · change t.machine.nr 151 + t.machine.nr 100 ≤ a.nr 17 at hTableRoom
      simpa only [hRegs 151 (by decide), hRegs 100 (by decide), labels] using hTableRoom
  exact hSource.preserve hRegs (fun j _ => congrFun hNat j) (fun j _ => congrFun hReal j)

/-- Once its input tables are certified, the restart needs no other
part of the sampled child's loop invariant. -/
theorem expanderRestartScanCode_of_source {G : Graph} {s : InteractionState} {live : ℕ → Bool}
    (hActive : s.machine.halted = false)
    (hPacked : s.G = ((List.range G.length).filter live).map
      (fun j => G.getD j ⟨0, 0, 0, 0⟩))
    (hUnit : ∀ e ∈ G, e.weight = 1)
    (hSource :
      let allocated := (arithmeticStep expanderScanAllocateCode)^[14] {s.machine with pc := 0}
      ExpanderScanSource s.machine G live (allocated.nr 17) (allocated.nr 18)) :
    let start := {s.machine with pc := 0}
    let allocated := (arithmeticStep expanderScanAllocateCode)^[14] start
    ∃ ticks ≤ 29 * G.length + 15,
      let t := (arithmeticStep expanderRestartScanCode)^[ticks] start
      t.pc = 43 ∧ t.halted = false ∧
      t.nr 25 = allocated.nr 17 + 3 + 3 * s.G.length ∧
      t.nr 26 = allocated.nr 18 + 1 + s.G.length ∧
      ExpanderScanBuffer t.nm t.rm (allocated.nr 17 + 3) (allocated.nr 18 + 1) s.G ∧
      (∀ j ≥ 100, t.nr j = s.machine.nr j) := by
  let start := {s.machine with pc := 0}
  let allocated := (arithmeticStep expanderScanAllocateCode)^[14] start
  have hAlloc := expanderScanAllocateCode_correct start rfl hActive
  obtain ⟨hAPC, hALive, hMemN, hMemR, hIndex, hA, hR, _, _, _, _, _, hReg⟩ := hAlloc
  change allocated.nr 25 = allocated.nr 17 + 3 at hA
  change allocated.nr 26 = allocated.nr 18 + 1 at hR
  let reset := {allocated with pc := 0}
  have hSource' : ExpanderScanSource reset G live (allocated.nr 17) (allocated.nr 18) :=
    hSource.preserve hReg (fun j _ => congrFun hMemN j) (fun j _ => congrFun hMemR j)
  have hA' : allocated.nr 17 ≤ reset.nr 25 := by change allocated.nr 17 ≤ allocated.nr 25; rw [hA]; omega
  have hR' : allocated.nr 18 ≤ reset.nr 26 := by change allocated.nr 18 ≤ allocated.nr 26; rw [hR]; omega
  obtain ⟨ticks, hTicks, hScan⟩ := expanderScanLoop_run reset G live _ _ rfl hALive hIndex hSource' hA' hR' hUnit
  let packed := (arithmeticStep expanderScanLoopCode)^[ticks] reset
  let rows := ((List.range G.length).filter live).map fun j => G.getD j ⟨0, 0, 0, 0⟩
  have hRows : s.G = rows := hPacked
  change packed.pc = 29 ∧ packed.halted = false ∧ packed.nr 25 = allocated.nr 25 + 3 * rows.length ∧
    packed.nr 26 = allocated.nr 26 + rows.length ∧
    ExpanderScanBuffer packed.nm packed.rm (allocated.nr 25) (allocated.nr 26) rows ∧
    (∀ j ≥ 100, packed.nr j = allocated.nr j) at hScan
  obtain ⟨hPC, hLive, h25, h26, hBuffer, hKeep⟩ := hScan
  have hFirst : (arithmeticStep expanderRestartScanCode)^[14] start = allocated := by
    have hMap : expanderScanAllocateCode.map (relocateBranch 0) = expanderScanAllocateCode := rfl
    have hShift (p : ArithmeticState) : shiftPC 0 p = p := by simp [shiftPC]
    have hRun := relocateBranch_liveRun [] expanderScanAllocateCode
      (expanderScanLoopCode.map (relocateBranch 14)) start 14 hALive
    simpa only [List.length_nil, List.nil_append, hMap, hShift, expanderRestartScanCode] using hRun
  have hShift : shiftPC 14 reset = allocated := by
    change allocated.pc = 14 at hAPC
    simp [reset, shiftPC, ← hAPC]
  have hSecond : (arithmeticStep expanderRestartScanCode)^[ticks] allocated = shiftPC 14 packed := by
    have hRun := relocateBranch_liveRun expanderScanAllocateCode expanderScanLoopCode [] reset ticks hLive
    simpa only [List.append_nil, show expanderScanAllocateCode.length = 14 from rfl,
      expanderRestartScanCode, hShift, packed] using hRun
  refine ⟨ticks + 14, by omega, ?_⟩
  dsimp only
  rw [Function.iterate_add_apply, hFirst, hSecond]
  refine ⟨by change 14 + packed.pc = 43; rw [hPC], hLive, ?_, ?_, ?_, ?_⟩
  · simpa only [shiftPC, hA, ← hRows] using h25
  · simpa only [shiftPC, hR, ← hRows] using h26
  · simpa only [shiftPC, hA, hR, ← hRows] using hBuffer
  · intro j hj
    exact (hKeep j hj).trans (hReg j hj)

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main

lemma arithmeticAt_pc_zero_eq (off : ℕ) (x : ArithmeticState) (hx : x.pc = off) :
    arithmeticAt off { x with pc := 0 } = x := by
  rcases x with ⟨pc, nr, rr, nm, rm, halted⟩
  simp [arithmeticAt] at hx ⊢
  exact hx.symm

lemma heapInitFront_nil_length (K : ℕ) : (heapInitFront K []).length = 532 := by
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

lemma sampledRefreshProgram_split_tail (K : ℕ) :
    sampledRefreshProgram K = heapInitFront K [] ++ sampledLoopTail := by
  simp [sampledRefreshProgram, RAMImplementation.sampledRefreshProgram, heapInitFront, forestInitFront, heapInitTail,
    forestInitTail, indexedScanFront, sampledScanFront, List.append_assoc]

end AdaptiveRefresh.Main

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderSamplerYieldCode (K : ℕ) : (sampledRefreshProgram K)[1270]? = some .yield := by
  rw [sampledRefreshProgram_split_tail, List.getElem?_append_right (by rw [heapInitFront_nil_length]; decide),
    heapInitFront_nil_length]
  have hRepair : repairSubroutine.length = 726 := repairSubroutine_length
  simp [sampledLoopTail, repairChoiceCode, hRepair, yieldSubroutine]

/-- From an aligned loop state, the final dispatch and jump to a yield
preserve the two memory banks and all registers read by the phase scan. -/
theorem expanderSamplerYieldFrame {K n m T : ℕ} {eta : ℝ} {G : Graph}
    {s : InteractionState} {H : List ℕ} {halves : ℕ → List ℕ} {w : ℕ → ℝ} {live : ℕ → Bool}
    {ref : RefreshState n} (inv : SampledLoopInv K n m T eta G s H halves w live ref)
    (hValid : ValidGraph n G) (dense : n < G.length) (hCap : G.length ≤ m)
    (hCounter : counterChoice (initialMaxDegree n G) false ref = none)
    (hDegree : degreeChoice eta (initialMaxDegree n G) ref = none)
    (S : Strategy) (tape : ℕ → ℝ) :
    ∃ ticks ≤ 8,
      let t := (onlineStep (sampledRefreshProgram K) n m 0 T eta G true S tape)^[ticks] s
      t.machine.pc = 1270 ∧ t.machine.halted = false ∧ t.done = false ∧
        t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
        (∀ j ≥ 100, t.machine.nr j = s.machine.nr j) ∧
        t.G = s.G ∧ t.outputs = s.outputs ∧ t.history = s.history := by
  let P := sampledRefreshProgram K
  let step := onlineStep P n m 0 T eta G true S tape
  let root := (max 2 m).log2 + 1
  have hWidth : n ≤ 2 ^ root := by
    have hM : m < 2 ^ root := (le_max_right 2 m).trans_lt Nat.lt_log2_self
    omega
  have hPos : 0 < n := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (l := G) (by rintro rfl; simp at dense)
    exact Nat.zero_lt_of_lt (hValid.2 e he).1
  obtain ⟨u, hU, hWinnerU, hMaximumU, hMinU⟩ :=
    maxHeapInv_root hPos hWidth inv.est_nonneg inv.counter_heap
  obtain ⟨v, hV, hWinnerV, hMaximumV, hMinV⟩ :=
    maxHeapInv_root hPos hWidth (fun _ => by unfold degreeViolationScore; split_ifs <;> norm_num)
      inv.degree_heap
  let a : ArithmeticState := {s.machine with pc := 0}
  obtain ⟨k, hK, hLive, hNat, hReal, hReg, _, hBranch⟩ :=
    repairChoiceCode_correct ref eta (initialMaxDegree n G) a u v hMaximumU hMinU hMaximumV hMinV
      rfl inv.halted_eq inv.rr140 (inv.nr140.symm ▸ hU) (inv.nr140.symm ▸ hWinnerU)
      (inv.nr141.symm ▸ hV) (inv.nr141.symm ▸ hWinnerV)
  rw [hCounter, hDegree] at hBranch
  let pre := heapInitFront K []
  let suf := [.core (.jump 544), .core (.jump 544), .core (.jump 1270)] ++ repairSubroutine ++ yieldSubroutine
  have hLength : pre.length = 532 := heapInitFront_nil_length K
  have hLayout : placedOnlineBlock pre repairChoiceCode suf = P := by
    simp [placedOnlineBlock, pre, suf, P, sampledRefreshProgram_split_tail,
      sampledLoopTail, List.append_assoc, hLength]
  have hRun := placed_online_iterate pre suf repairChoiceCode n m 0 T k eta G true S tape
    s a inv.done_eq hLive
  rw [hLayout, hLength, arithmeticAt_pc_zero_eq 532 s.machine inv.pc_eq] at hRun
  let mid : InteractionState := {s with
    machine := arithmeticAt 532 ((arithmeticStep repairChoiceCode)^[k] a), work := s.work + k}
  have hMid : step^[k] s = mid := hRun
  have hPC : mid.machine.pc = 543 := by change 532 + _ = 543; rw [hBranch]
  have hFetch : P[543]? = some (.core (.jump 1270)) := by
    dsimp only [P]
    rw [sampledRefreshProgram_split_tail, List.getElem?_append_right (by rw [heapInitFront_nil_length]; decide),
      heapInitFront_nil_length]
    simp [sampledLoopTail, repairChoiceCode]
  have hJump : step mid = {mid with machine := {mid.machine with pc := 1270}, work := mid.work + 1} := by
    have active : mid.machine.halted = false := hLive
    have pending : mid.done = false := inv.done_eq
    simp only [step, onlineStep, active, pending, Bool.false_eq_true, or_self, if_false, hPC, hFetch,
      arithmeticStep, List.getElem?_map, Option.map_some]
  have hEnd : step^[k + 1] s =
      {mid with machine := {mid.machine with pc := 1270}, work := mid.work + 1} := by
    rw [Function.iterate_succ_apply', hMid]
    exact hJump
  change (onlineStep (sampledRefreshProgram K) n m 0 T eta G true S tape)^[k + 1] s = _ at hEnd
  refine ⟨k + 1, by omega, ?_⟩
  dsimp only
  rw [hEnd]
  exact ⟨rfl, hLive, inv.done_eq, hNat, hReal, fun j hj => hReg j (by omega), rfl, rfl, rfl⟩

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main.RAMImplementation

theorem HeaderMatches.choices {n : ℕ} {a b : RefreshState n} (h : HeaderMatches a b) (η Δ : ℝ) :
    counterChoice Δ false a = counterChoice Δ false b ∧ degreeChoice η Δ a = degreeChoice η Δ b := by
  have hp : pairWeights n a.H = pairWeights n b.H := by
    funext u v; exact (h.sampled.map _).sum_eq
  constructor
  · simp only [counterChoice,Bool.false_eq_true,↓reduceIte,h.counters]
  · unfold degreeChoice
    apply congrArg List.head?
    apply List.filter_congr
    intro u _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,degree,hp,h.live]
    exact ⟨fun hh => decide_eq_true hh,fun hh => of_decide_eq_true hh⟩

end AdaptiveRefresh.Main.RAMImplementation

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem onlineStep_yield_outputs (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield) :
    (onlineStep P n m b T ε G dec S ω s).outputs =
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] := by
  simp only [onlineStep,hd,hh,Bool.false_eq_true,or_self,if_false,hfetch]
  split
  · rfl
  · split <;> rfl

theorem onlineStep_outputs_prefix (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    s.outputs <+: (onlineStep P n m b T ε G dec S ω s).outputs := by
  classical
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,inactive]
  · simp only [onlineStep,if_neg inactive]
    cases hf : P[s.machine.pc]? with
    | none => simp
    | some op =>
      cases op <;> simp
      split
      · simp
      · split <;> simp

theorem interaction_outputs_prefix (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    (interaction P n m b T ε G dec S ω i).outputs <+:
      (interaction P n m b T ε G dec S ω j).outputs := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih =>
    unfold interaction
    rw [Function.iterate_succ_apply']
    exact ih.trans (onlineStep_outputs_prefix P n m b T ε G dec S ω _)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

/-- A live yield for the same output index occurs at a unique tick.
Once it runs, all later output prefixes are strictly longer. -/
theorem expanderYieldClock_unique (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (G : Graph) (S : Strategy) (tape : ℕ → ℝ) (i j : ℕ) :
    let r := interaction P n m 0 T eta G true S tape
    (r i).done = false → (r i).machine.halted = false → P[(r i).machine.pc]? = some .yield →
    (r j).done = false → (r j).machine.halted = false → P[(r j).machine.pc]? = some .yield →
    (r i).outputs.length = (r j).outputs.length → i = j := by
  let r := interaction P n m 0 T eta G true S tape
  dsimp only
  intro hIDone hILive hI hJDone hJLive hJ hLength
  change (r i).outputs.length = (r j).outputs.length at hLength
  have increases (a b : ℕ) (hLt : a < b)
      (hDone : (r a).done = false) (hLive : (r a).machine.halted = false)
      (hFetch : P[(r a).machine.pc]? = some .yield) :
      (r a).outputs.length < (r b).outputs.length := by
    have next : r (a + 1) = onlineStep P n m 0 T eta G true S tape (r a) := by
      simp only [r, interaction, Function.iterate_succ_apply']
    have gets := onlineStep_yield_outputs P n m 0 T eta G true S tape (r a) hDone hLive hFetch
    have monotone := (interaction_outputs_prefix P n m 0 T eta G true S tape
      (show a + 1 ≤ b by omega)).length_le
    change (r (a + 1)).outputs.length ≤ (r b).outputs.length at monotone
    rw [next, gets, List.length_append, List.length_singleton] at monotone
    omega
  rcases lt_trichotomy i j with hLt | hEq | hGt
  · have := increases i j hLt hIDone hILive hI
    omega
  · exact hEq
  · have := increases j i hGt hJDone hJLive hJ
    omega

/-- The coupled execution supplies enough information to run the restart
scan at any actual yield, including yields that occur after repairs.
The dispatcher between the aligned node and that yield changes neither
the source tables nor the live graph. -/
theorem expanderSamplerRestartable (e : CoupledInput) (valid : e.Valid)
    (horizon : (e.actual e.horizon).stopped = true) :
    ∃ stop, (e.run stop).done = true ∧
      ∀ i < stop, let s := e.run i
        s.done = false → s.machine.halted = false → e.P[s.machine.pc]? = some .yield →
          s.machine.pc = 1270 ∧
          let start := {s.machine with pc := 0}
          let alloc := (arithmeticStep expanderScanAllocateCode)^[14] start
          ∃ ticks ≤ 29 * e.G.length + 15,
            let t := (arithmeticStep expanderRestartScanCode)^[ticks] start
            t.pc = 43 ∧ t.halted = false ∧
              t.nr 25 = alloc.nr 17 + 3 + 3 * s.G.length ∧
              t.nr 26 = alloc.nr 18 + 1 + s.G.length ∧
              ExpanderScanBuffer t.nm t.rm (alloc.nr 17 + 3) (alloc.nr 18 + 1) s.G := by
  obtain ⟨stop, hDone, nodes⟩ := expanderSamplerYieldNodes e valid horizon
  refine ⟨stop, hDone, ?_⟩
  intro i hI
  dsimp only
  intro pending active fetch
  let s := e.run i
  let o : Snapshot := ⟨s.G, readOutput s.machine, s.work + 1⟩
  have next : e.run (i + 1) = e.step s := by
    simp only [CoupledInput.run, CoupledInput.step, interaction, Function.iterate_succ_apply', s]
  have emits : (e.run (i + 1)).outputs = s.outputs ++ [o] := by
    rw [next]
    exact onlineStep_yield_outputs e.P e.n e.m 0 e.T e.η e.G true e.S e.ram s pending active fetch
  have atNext : (e.run (i + 1)).outputs[s.outputs.length]? = some o := by
    rw [emits, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have listed := interaction_outputs_prefix e.P e.n e.m 0 e.T e.η e.G true e.S e.ram
    (show i + 1 ≤ stop by omega)
  change (e.run (i + 1)).outputs <+: (e.run stop).outputs at listed
  obtain ⟨extra, hStop⟩ := listed
  have present : (e.run stop).outputs[s.outputs.length]? = some o := by
    rw [← hStop, List.getElem?_append_left (by rw [emits]; simp), atNext]
  obtain ⟨a, hAligned, hYield, hCount⟩ := nodes _ o present
  have hChoices := hAligned.alignedFields.choices e.η e.Δ
  have hCounter := hChoices.1.trans hYield.complete.2.1
  have hDegree := hChoices.2.trans hYield.complete.2.2
  obtain ⟨delta, _, hFrame⟩ := expanderSamplerYieldFrame hAligned.inv valid.graph valid.dense
    valid.capacity hCounter hDegree e.S e.ram
  let v := e.run (delta + a.clock)
  rw [← e.run_add] at hFrame
  obtain ⟨vPC, vActive, vPending, vNat, vReal, vRegs, vGraph, vOut, _⟩ := hFrame
  have vFetch : e.P[v.machine.pc]? = some .yield := by
    rw [show v.machine.pc = 1270 from vPC]
    exact expanderSamplerYieldCode e.K
  have hSame := expanderYieldClock_unique e.P e.n e.m e.T e.η e.G e.S e.ram
    (delta + a.clock) i vPending vActive vFetch pending active fetch
    ((congrArg List.length vOut).trans hCount)
  have hSource := expanderScanSource_at_checkpoint hAligned.inv.toSampledLoopCore valid.graph valid.capacity
    (t := v) vActive vNat vReal vRegs
  have hLiveGraph := vGraph.trans (hAligned.inv.live_eq.trans hAligned.inv.live_sub)
  obtain ⟨ticks, hTicks, hScan⟩ := expanderRestartScanCode_of_source vActive hLiveGraph valid.weights hSource
  rw [hSame] at hScan
  have atSampled : (e.run i).machine.pc = 1270 :=
    (congrArg (fun j => (e.run j).machine.pc) hSame).symm.trans vPC
  exact ⟨atSampled, ticks, hTicks, hScan.1, hScan.2.1, hScan.2.2.1, hScan.2.2.2.1, hScan.2.2.2.2.1⟩

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

open MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
namespace ReplayNormalization
private local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

private theorem continuousTapeLaw_ae_unit :
    ∀ᵐ ω ∂continuousTapeLaw, ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have hf := measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure ℝ).restrict (Set.Ico 0 1)) i
  exact hf.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ico)

private theorem unit_tape_transfer (F : (ℕ → ℝ) → (ℕ → ℝ))
    (hF : MeasurePreserving F continuousTapeLaw continuousTapeLaw) (bad : Set (ℕ → ℝ)) :
    ∃ (F' : (ℕ → ℝ) → (ℕ → ℝ)) (bad' : Set (ℕ → ℝ)),
      MeasurePreserving F' continuousTapeLaw continuousTapeLaw ∧
      continuousTapeLaw bad' ≤ continuousTapeLaw bad ∧
      ∀ ω, F' ω ∉ bad' → (∀ i, ω i ∈ Set.Ico (0:ℝ) 1) ∧ F' ω = F ω ∧
        (∀ i, F ω i ∈ Set.Ico (0:ℝ) 1) ∧ F ω ∉ bad := by
  classical
  let U : Set (ℕ → ℝ) := {ω | ∀ i, ω i ∈ Set.Ico 0 1}
  have meas : MeasurableSet U := by
    change MeasurableSet {ω : ℕ → ℝ | ∀ i, ω i ∈ Set.Ico 0 1}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ico
  have aeU : ∀ᵐ ω ∂continuousTapeLaw, ω ∈ U := continuousTapeLaw_ae_unit
  let F' := U.piecewise F id
  have eq : F' =ᵐ[continuousTapeLaw] F := aeU.mono fun ω h => Set.piecewise_eq_of_mem U F id h
  refine ⟨F',bad ∪ Uᶜ,⟨hF.measurable.piecewise meas measurable_id,(Measure.map_congr eq).trans hF.map_eq⟩,?_,?_⟩
  · exact (measure_union_le _ _).trans (by rw [show continuousTapeLaw Uᶜ = 0 from ae_iff.mp aeU,add_zero])
  intro ω h
  have hu : F' ω ∈ U := by by_contra hn; exact h (Or.inr hn)
  have hw : ω ∈ U := by
    by_contra hn
    simpa [F',Set.piecewise,hn] using hu
  have he : F' ω = F ω := Set.piecewise_eq_of_mem U F id hw
  exact ⟨hw,he,he ▸ hu,fun hb => h (Or.inl (he ▸ hb))⟩


end ReplayNormalization

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open MeasureTheory

theorem expanderSampled_failure_of_scanned_matches (K n m T : ℕ) (eta c : ℝ)
    (G : Graph) (S S' : Strategy) (B : ResourceBounds)
    (F : (ℕ → ℝ) → (ℕ → ℝ)) (bad : Set (ℕ → ℝ))
    (hDense : n < G.length) (hRate : budgetSamplingRate K m eta (initialMaxDegree n G) ≠ 1)
    (hF : MeasurePreserving F continuousTapeLaw continuousTapeLaw)
    (hBad : continuousTapeLaw bad ≤ ENNReal.ofReal (budgetFailureHalf m c))
    (hRun : ∀ ω, F ω ∉ bad →
      ω ∈ budgetReferenceGood K n m T eta G S' (fun _ _ => True) →
      RAMImplementation.SampledExecutionMatches K n m T eta G S S' B (F ω) ω ∧
        ExpanderSamplerScans (sampledRefreshProgram K) n m T eta G S (F ω))
    (Q : Graph → Graph → Prop)
    (hPerm : ∀ live live' H H', live.Perm live' → H.Perm H' → Q live H → Q live' H') :
    continuousTapeLaw
      {ω | Successful (sampledRefreshProgram K) B n m 0 T eta G true S Q ω ∧
        ExpanderSamplerScans (sampledRefreshProgram K) n m T eta G S ω}ᶜ ≤
      continuousTapeLaw (budgetReferenceGood K n m T eta G S' Q)ᶜ +
        ENNReal.ofReal (budgetFailureHalf m c) := by
  let good := budgetReferenceGood K n m T eta G S' Q
  let failure : Set (ℕ → ℝ) :=
    {ω | Successful (sampledRefreshProgram K) B n m 0 T eta G true S Q ω ∧
      ExpanderSamplerScans (sampledRefreshProgram K) n m T eta G S ω}ᶜ
  have cover : F ⁻¹' failure ⊆ goodᶜ ∪ F ⁻¹' bad := by
    intro ω hFail
    by_contra away
    have clean : F ω ∉ bad := fun h => away (Or.inr h)
    have reference : ω ∈ good := by by_contra h; exact away (Or.inl h)
    rcases reference with h | h | ⟨stop, checkpoints⟩
    · cases G <;> simp_all
    · exact hRate h
    obtain ⟨⟨k, first, rest, hDone, hOut, hInit, hFrames⟩, hScans⟩ :=
      hRun ω clean (Or.inr (Or.inr ⟨stop, fun i => ⟨(checkpoints i).1, fun _ => trivial⟩⟩))
    apply hFail
    refine ⟨⟨k, hDone, first, rest, hOut, hInit, ?_⟩, hScans⟩
    intro j o ho
    obtain ⟨sub, size, work, i, finished, live, output⟩ := hFrames j o ho
    exact ⟨sub, hPerm _ _ _ _ live output ((checkpoints i).2 finished), size, work⟩
  change continuousTapeLaw failure ≤ _
  calc
    _ = continuousTapeLaw (F ⁻¹' failure) := (tape_outer_measure_preimage hF _).symm
    _ ≤ continuousTapeLaw (goodᶜ ∪ F ⁻¹' bad) := measure_mono cover
    _ ≤ continuousTapeLaw goodᶜ + continuousTapeLaw (F ⁻¹' bad) := measure_union_le _ _
    _ ≤ _ := by rw [tape_outer_measure_preimage hF]; exact add_le_add le_rfl hBad

theorem expanderSampled_restart_transfer_from_scan
    (scan : ∀ e : RAMImplementation.CoupledInput, e.Valid → (e.actual e.horizon).stopped = true →
      ExpanderSamplerScans e.P e.n e.m e.T e.η e.G e.S e.ram)
    (K n m T : ℕ) (c eta : ℝ) (G : Graph)
    (S : Strategy) (hK : 1 ≤ K) (pos : 0 < eta) (small : eta < 1 / 2)
    (valid : ValidGraph n G) (cap : G.length ≤ m) (unit : UnweightedInput G) (hS : Measurable S)
    (dense : n < G.length) (notExact : budgetSamplingRate K m eta (initialMaxDegree n G) ≠ 1) :
    ∃ S' : Strategy, Measurable S' ∧ ∀ Q : Graph → Graph → Prop,
      (∀ live live' H H', live.Perm live' → H.Perm H' → Q live H → Q live' H') →
      continuousTapeLaw
        {ω | Successful (sampledRefreshProgram K) (sampledTransferBounds K c) n m 0 T eta G true S Q ω ∧
          ExpanderSamplerScans (sampledRefreshProgram K) n m T eta G S ω}ᶜ ≤
        continuousTapeLaw (budgetReferenceGood K n m T eta G S' Q)ᶜ +
          ENNReal.ofReal (budgetFailureHalf m c) := by
  let q := 1 - budgetSamplingRate K m eta (initialMaxDegree n G)
  let F := RAMImplementation.replayTape K n m T eta q G S
  let S' := RAMImplementation.replayAdversary K n m T eta q G S
  obtain ⟨hq, hSmallQ, bad, hBad, matchRun⟩ :=
    RAMImplementation.ram_replay_outputs K n m T eta c G S hK pos small valid cap unit dense notExact
  obtain ⟨hMeasurable, hMap⟩ := RAMImplementation.ram_replay_law K n m T eta q G S hS hq hSmallQ
  obtain ⟨F', bad', preserves, badBound, transfer⟩ := ReplayNormalization.unit_tape_transfer F hMap bad
  refine ⟨S', hMeasurable, ?_⟩
  intro Q hPerm
  apply expanderSampled_failure_of_scanned_matches K n m T eta c G S S' _ F' bad'
    dense notExact preserves (badBound.trans hBad) _ Q hPerm
  intro ω clean refGood
  obtain ⟨hRaw, same, hRAM, outside⟩ := transfer ω clean
  have matched := matchRun ω hRaw hRAM outside refGood
  let e : RAMImplementation.CoupledInput := ⟨K, n, m, T, eta, G, S, ω⟩
  have ready : e.Valid := ⟨hK, valid, cap, unit, pos, dense, notExact, hq, hSmallQ, hRaw, hRAM⟩
  rcases refGood with empty | clipped | ⟨stops, _⟩
  · cases G <;> simp_all
  · exact (notExact clipped).elim
  rw [same]
  exact ⟨matched, scan e ready stops⟩

end AdaptiveRefresh.Main.Reduction

open MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution (K n m T : ℕ) (c eta : ℝ) (G : Graph)
    (S : Strategy) (hK : 1 ≤ K) (pos : 0 < eta) (small : eta < 1 / 2)
    (valid : ValidGraph n G) (cap : G.length ≤ m) (unit : UnweightedInput G) (hS : Measurable S)
    (dense : n < G.length) (notExact : budgetSamplingRate K m eta (initialMaxDegree n G) ≠ 1) :
    ∃ S' : Strategy, Measurable S' ∧ ∀ Q : Graph → Graph → Prop,
      (∀ live live' H H', live.Perm live' → H.Perm H' → Q live H → Q live' H') →
      continuousTapeLaw
        {ω | Successful (RAMImplementation.sampledRefreshProgram K) (RAMImplementation.sampledTransferBounds K c) n m 0 T eta G true S Q ω ∧
          ExpanderSamplerScans (RAMImplementation.sampledRefreshProgram K) n m T eta G S ω}ᶜ ≤
        continuousTapeLaw (budgetReferenceGood K n m T eta G S' Q)ᶜ +
          ENNReal.ofReal (budgetFailureHalf m c) :=
  expanderSampled_restart_transfer_from_scan
    (fun e valid stop => e.expanderSamplerRestartable valid stop)
    K n m T c eta G S hK pos small valid cap unit hS dense notExact
