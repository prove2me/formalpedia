-- Prove2me | Definitions.hex_f8.hex_09.Def_LinearSetReconciliation327_Main_B65_13Part1
-- name    : LinearSetReconciliation327_Main_B65_13Part1
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T07:25:26.437777+00:00
-- url     : https://prove2.me/theorems/f809fbc5-9828-572d-9f94-d0192fa655ee
-- title:
--   Theorem 6.5 supporting machine proof B65_13Part1
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_93.hex_b0.Def_LinearSetReconciliation327_Main_B65_13Part1Chunk6116db1b
set_option autoImplicit false

section S_HintEventCount20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

def HintScheduleShape (U L : ℕ) : Node → Prop
  | .store _ | .cr _ _ => True
  | .direct sch _ => sch.N ≤ U ∧ sch.m ≤ U ∧ sch.ℓ ≤ L
  | .recursive sch _ _ _ children =>
      sch.N ≤ U ∧ sch.m ≤ U ∧ sch.ℓ ≤ L ∧ ∀ s, HintScheduleShape U L (children s)

theorem hintRecursiveColumnEvents_length (CR : CRFamily) (payloadOffset : ℕ → ℕ)
    (sch : RowScheme) (children : Fin sch.ℓ → Node) (node seed offset : ℕ) (s : Fin sch.ℓ) :
    (hintRecursiveColumnEvents CR payloadOffset sch children node seed offset s).length =
      2 * sch.m + 2 +
        (hintTreeEvents CR payloadOffset (children s) (hintChildPhysicalIndex children node s)
          (hintChildSchemeIndex children seed s) (payloadOffset (hintChildPhysicalIndex children node s))).length := by
  simp only [hintRecursiveColumnEvents, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  omega

theorem hintTreeEvents_count (CR : CRFamily) (payloadOffset : ℕ → ℕ)
    (U L : ℕ) (T : Node) (hShape : HintScheduleShape U L T) :
    ∀ node seed offset, (hintTreeEvents CR payloadOffset T node seed offset).length ≤
      ((2 * U + 2) * L + 2 * U + 3) * T.nodeCount := by
  let C := (2 * U + 2) * L + 2 * U + 3
  have hC : 1 ≤ C := by dsimp only [C]; omega
  induction T with
  | store N =>
      intro node seed offset
      simpa [hintTreeEvents, Node.nodeCount, C] using hC
  | cr N t =>
      intro node seed offset
      simpa [hintTreeEvents, Node.nodeCount, C] using hC
  | direct sch t =>
      intro node seed offset
      obtain ⟨hN, hm, hL⟩ := hShape
      rw [hintTreeEvents_direct]
      simp only [List.length_append, hintDirectReads_length, List.length_map, List.length_range,
        hintResidualEvents_length, Node.nodeCount, Nat.mul_one]
      have hBig : sch.m * sch.ℓ ≤ (2 * U + 2) * L := Nat.mul_le_mul (by omega) hL
      omega
  | recursive sch t Xs Ys children ih =>
      intro node seed offset
      obtain ⟨hN, hm, hL, hChildren⟩ := hShape
      let q := fun s => (hintTreeEvents CR payloadOffset (children s) (hintChildPhysicalIndex children node s)
        (hintChildSchemeIndex children seed s) (payloadOffset (hintChildPhysicalIndex children node s))).length
      have hKids : (∑ s, q s) ≤ C * ∑ s, (children s).nodeCount := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ => ih s (hChildren s) _ _ _
      have hu : sch.ℓ * (2 * sch.m + 2) ≤ (2 * U + 2) * L := by
        rw [Nat.mul_comm sch.ℓ]
        exact Nat.mul_le_mul (by omega) hL
      have hLocal : (List.ofFn (hintRecursiveColumnEvents CR payloadOffset sch children node seed offset)).flatten.length =
          sch.ℓ * (2 * sch.m + 2) + ∑ s, q s := by
        rw [length_flatten_ofFn]
        calc
          _ = ∑ s, (2 * sch.m + 2 + q s) := Finset.sum_congr rfl fun s _ =>
            hintRecursiveColumnEvents_length CR payloadOffset sch children node seed offset s
          _ = _ := by
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      rw [hintTreeEvents_recursive, List.length_append, List.length_append, hLocal, List.length_map,
        List.length_range, hintResidualEvents_length]
      change _ ≤ C * (1 + ∑ s, (children s).nodeCount)
      rw [Nat.mul_add C 1 (∑ s, (children s).nodeCount), Nat.mul_one]
      dsimp only [C] at *
      omega

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintTreeEvents_count
end S_HintEventCount20261120
section S_HintPhaseBudgetSum20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

theorem hintSumRange_countdown (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f (n - (i + 1))) = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ]
    have hstep (i : ℕ) : n + 1 - (i + 1 + 1) = n - (i + 1) := by omega
    simpa only [Nat.succ_eq_add_one, hstep, Nat.add_sub_cancel] using
      congrArg (fun k : ℕ => k + f n) ih

theorem hintPhaseRunBudget_sum (S : CRSourceBundle) (count N : ℕ) (budget : ℕ → ℕ) :
    hintPhaseRunBudget S count N budget =
      (∑ i ∈ Finset.range count, budget i) + 44 * count + 29 * N + 67 := by
  have hc : (hintNativeActions S).length = 7 := rfl
  unfold hintPhaseRunBudget hintDispatchBudget
  simp only [hc]
  change (∑ i ∈ Finset.range count, (budget (count - (i + 1)) + 44)) + 29 * N + 67 = _
  rw [hintSumRange_countdown (fun i => budget i + 44), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change (∑ i ∈ Finset.range count, budget i) + count * 44 + 29 * N + 67 = _
  rw [Nat.mul_comm count 44]

theorem HintDecoderPhase.append_budget_sum {S : CRSourceBundle} {H : HintParams} {D : HintDecoderTables}
    {E : RAMEnv} {header first n m : ℕ} {A B C : (ℕ → ℕ) → Prop}
    (p : HintDecoderPhase S H D E header first n A B)
    (q : HintDecoderPhase S H D E header (first + n) m B C) :
    (∑ i ∈ Finset.range (n + m), (p.append q).budget i) =
      (∑ i ∈ Finset.range n, p.budget i) + (∑ i ∈ Finset.range m, q.budget i) := by
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    change (if i < n then p.budget i else q.budget (i - n)) = p.budget i
    rw [if_pos h]
  · apply Finset.sum_congr rfl
    intro i _
    change (if n + i < n then p.budget (n + i) else q.budget (n + i - n)) = q.budget i
    rw [if_neg (by omega), Nat.add_sub_cancel_left]

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintPhaseRunBudget_sum
#print axioms LinearSetReconciliation327.Main.HintDecoderPhase.append_budget_sum
end S_HintPhaseBudgetSum20261120
section S_HintEventWorkCount20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

def HintTreeEvent.linearWork : HintTreeEvent → Bool
  | .store .. | .childCopy .. | .residualCopy .. | .recoverColumn .. | .correctEstimate ..
    | .decodeLeaf .. | .decodeResidual .. => true
  | .directBit .. | .predict .. | .finishRow .. | .childToggle .. | .residualToggle .. => false

private theorem hintFilterFlatten (blocks : List (List HintTreeEvent)) :
    blocks.flatten.filter HintTreeEvent.linearWork =
      (blocks.map fun b => b.filter HintTreeEvent.linearWork).flatten := by
  induction blocks with
  | nil => rfl
  | cons b bs ih => simp only [List.flatten_cons, List.filter_append, List.map_cons, ih]

private theorem hintLinearResidual_count (CR : CRFamily) (node offset N t : ℕ) :
    ((hintResidualEvents CR node offset N t).filter HintTreeEvent.linearWork).length = 3 := by
  simp [hintResidualEvents, List.filter_cons, List.filter_append, List.filter_map, Function.comp_def, HintTreeEvent.linearWork]

private theorem hintLinearColumn_count (CR : CRFamily) (offsets : ℕ → ℕ)
    (sch : RowScheme) (children : Fin sch.ℓ → Node) (node seed offset : ℕ) (s : Fin sch.ℓ) :
    ((hintRecursiveColumnEvents CR offsets sch children node seed offset s).filter HintTreeEvent.linearWork).length =
      ((hintTreeEvents CR offsets (children s) (hintChildPhysicalIndex children node s)
        (hintChildSchemeIndex children seed s) (offsets (hintChildPhysicalIndex children node s))).filter
        HintTreeEvent.linearWork).length + 2 := by
  simp [hintRecursiveColumnEvents, List.filter_cons, List.filter_append, List.filter_map, Function.comp_def, HintTreeEvent.linearWork]

theorem hintTreeEvents_linearWork_count (CR : CRFamily) (offsets : ℕ → ℕ) (T : Node) :
    ∀ node seed offset,
      ((hintTreeEvents CR offsets T node seed offset).filter HintTreeEvent.linearWork).length + 2 ≤
        5 * T.nodeCount := by
  induction T with
  | store N => intro node seed offset; simp [hintTreeEvents, List.filter_cons, HintTreeEvent.linearWork, Node.nodeCount]
  | cr N t => intro node seed offset; simp [hintTreeEvents, List.filter_cons, HintTreeEvent.linearWork, Node.nodeCount]
  | direct sch t =>
    intro node seed offset
    rw [hintTreeEvents_direct]
    have hRead : (hintDirectReads sch node offset).filter HintTreeEvent.linearWork = [] := by
      unfold hintDirectReads
      rw [hintFilterFlatten, List.map_ofFn]
      simp [List.filter_map, Function.comp_def, HintTreeEvent.linearWork]
    simp [List.filter_append, hRead, List.filter_map, Function.comp_def, HintTreeEvent.linearWork,
      hintLinearResidual_count, Node.nodeCount]
  | recursive sch t Xs Ys children ih =>
    intro node seed offset
    let cols := hintRecursiveColumnEvents CR offsets sch children node seed offset
    let q := fun s : Fin sch.ℓ =>
      ((hintTreeEvents CR offsets (children s) (hintChildPhysicalIndex children node s)
        (hintChildSchemeIndex children seed s) (offsets (hintChildPhysicalIndex children node s))).filter
        HintTreeEvent.linearWork).length
    have hCols : (((List.ofFn cols).flatten).filter HintTreeEvent.linearWork).length = ∑ s, (q s + 2) := by
      rw [hintFilterFlatten, List.map_ofFn, length_flatten_ofFn]
      exact Finset.sum_congr rfl fun s _ => hintLinearColumn_count CR offsets sch children node seed offset s
    have hBound : (∑ s, (q s + 2)) ≤ 5 * ∑ s, (children s).nodeCount := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => ih s _ _ _
    rw [hintTreeEvents_recursive]
    change (((List.ofFn cols).flatten ++ (List.range sch.m).map (HintTreeEvent.finishRow node seed) ++
      hintResidualEvents CR node (offset + ∑ s, synLen CR (children s)) sch.N t).filter
      HintTreeEvent.linearWork).length + 2 ≤ _
    have hRows : ((List.range sch.m).map (HintTreeEvent.finishRow node seed)).filter HintTreeEvent.linearWork = [] := by
      simp [List.filter_map, Function.comp_def, HintTreeEvent.linearWork]
    simp only [List.filter_append, List.length_append, hCols, hRows, List.length_nil,
      Nat.add_zero, hintLinearResidual_count, Node.nodeCount, Nat.mul_add, Nat.mul_one]
    omega

private theorem hintLinearWork_sum (events : List HintTreeEvent) (base extra : ℕ) :
    (events.map (fun e => base + (if e.linearWork then extra else 0))).sum =
      base * events.length + extra * (events.filter HintTreeEvent.linearWork).length := by
  induction events with
  | nil => simp
  | cons e es ih =>
    cases h : e.linearWork <;>
      simp [List.filter_cons, h, ih, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem hintPhaseRunBudget_split (S : CRSourceBundle) (events : List HintTreeEvent) (N : ℕ)
    (budget : ℕ → ℕ) (base extra : ℕ)
    (hCost : ∀ i : Fin events.length, budget i.val ≤ base + (if (events[i.val]'i.isLt).linearWork then extra else 0)) :
    hintPhaseRunBudget S events.length N budget ≤
      (base + 44) * events.length + extra * (events.filter HintTreeEvent.linearWork).length + 29 * N + 67 := by
  rw [hintPhaseRunBudget_sum]
  have hSum : (∑ i ∈ Finset.range events.length, budget i) ≤
      base * events.length + extra * (events.filter HintTreeEvent.linearWork).length := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ ≤ ∑ i : Fin events.length, (base + (if (events[i.val]'i.isLt).linearWork then extra else 0)) :=
        Finset.sum_le_sum fun i _ => hCost i
      _ = _ := by
        rw [← List.sum_ofFn]
        let cost := fun e : HintTreeEvent => base + (if e.linearWork then extra else 0)
        change (List.ofFn fun i : Fin events.length => cost events[i.val]).sum = _
        have hm := List.ofFn_getElem_eq_map events cost
        exact (congrArg List.sum hm).trans (hintLinearWork_sum events base extra)
  rw [Nat.add_mul]
  omega

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintTreeEvents_linearWork_count
#print axioms LinearSetReconciliation327.Main.hintPhaseRunBudget_split
end S_HintEventWorkCount20261120


