-- Prove2me | Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
-- name    : CVQC_QuantumCircuits_949a55f791
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T01:31:05.752435+00:00
-- url     : https://prove2.me/theorems/fdeb6979-efb1-51f5-81e1-847149f04f64
-- title:
--   Brickwork Cnot Emission
-- statement:
--   - **Brickwork Cnot Emission.** Route the target to the nearest row beside its control and then undo the transport. The center token is the only gate acting on the control.
--   - **Fixed Adjacent Mask Program.** Compute the secret enable bits for the fixed neighboring SWAP schedule in polynomial time from the permutation's unary rank table.
--   - **Fixed Adjacent Position Program.** Each public insertion pass begins at its original row and sweeps toward the last row, starting with the last pass in the rank table.
--   - **Fixed Adjacent Switch Program.** Match each computed enable bit with its original public switch address in chronological order.
--
--   The corresponding formal source files are [Lem_QSampVerif_BrickworkCnotEmission](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkCnotEmission.lean), [Lem_QSampVerif_FixedAdjacentMaskProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FixedAdjacentMaskProgram.lean), [Lem_QSampVerif_FixedAdjacentPositionProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FixedAdjacentPositionProgram.lean), [Lem_QSampVerif_FixedAdjacentSwitchProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FixedAdjacentSwitchProgram.lean), [Lem_QSampVerif_IndexedTapeSegments](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_IndexedTapeSegments.lean), [Lem_QSampVerif_DistillationAdaptiveTree](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationAdaptiveTree.lean), [Lem_QSampVerif_NativeDistillationPadUpdate](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationPadUpdate.lean), [Lem_QSampVerif_NativeDistillationTreeOrder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationTreeOrder.lean), [Lem_QSampVerif_NativeDistillationTreeProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationTreeProgram.lean), [Lem_QSampVerif_NativeDistillationRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationRound.lean), [Lem_QSampVerif_NativeDistillationColumnInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationColumnInput.lean), [Lem_QSampVerif_NativeDistillationTreePlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationTreePlacement.lean), [Lem_QSampVerif_NativeDistillationTreeEval](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationTreeEval.lean), [Lem_QSampVerif_NativeAdaptiveEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveEffect.lean), [Lem_QSampVerif_DistillationHonestNodeTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationHonestNodeTransport.lean), [Lem_QSampVerif_NativeAdaptivePrefixCongruence](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptivePrefixCongruence.lean), [Lem_QSampVerif_NativeAdaptiveResponseKraus](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveResponseKraus.lean), [Lem_QSampVerif_DistillationLiveFrontier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationLiveFrontier.lean), [Lem_QSampVerif_NativeDistillationTreeCount](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationTreeCount.lean), [Lem_QSampVerif_NativeSharedPipelineBounds](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedPipelineBounds.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkCnotEmission.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
import Definitions.hex_d8.hex_a0.Def_CVQC_Protocol_8de5c8fc2b
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0
import Definitions.hex_35.hex_04.Def_CVQC_QuantumCircuits_624fbfab21
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
import Definitions.hex_bd.hex_63.Def_CVQC_StatePreparation_6d29aad93b
import Definitions.hex_8e.hex_e7.Def_CVQC_QuantumCircuits_f0bae81584
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_76.hex_a4.Def_CVQC_QuantumCircuits_87c0491eff
import Definitions.hex_e5.hex_df.Def_CVQC_StatePreparation_fc0af10d2e


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkCnotEmission


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private def cvqcPrivate1_adjacentTarget (control target : ℕ) : ℕ :=
  if control < target then control+1 else control-1

private def cvqcPrivate1_swapStart (control target : ℕ) : ℕ := min (cvqcPrivate1_adjacentTarget control target) target

private def cvqcPrivate1_swapDistance (control target : ℕ) : ℕ :=
  let near := cvqcPrivate1_adjacentTarget control target
  (near-target)+(target-near)

/-- Route the target to the nearest row beside its control and then undo
the transport. The center token is the only gate acting on the control. -/
def brickworkRoutedCnotTokens (control target : ℕ) : List (ℕ × Bool) :=
  let near := cvqcPrivate1_adjacentTarget control target
  let route := (brickworkSwapPositions (cvqcPrivate1_swapStart control target) (cvqcPrivate1_swapDistance control target)).flatMap
    brickworkAdjacentSwapTokens
  route ++ [(min control near,decide (control < near))] ++ route

theorem brickworkRouteCNOT_tokens {n : ℕ} (control target : Fin n) (h : control ≠ target) :
    (brickworkRouteCNOT control target h).map brickworkCnotPosition =
      brickworkRoutedCnotTokens control.val target.val := by
  have hNear : (nearControl control target h).val = cvqcPrivate1_adjacentTarget control.val target.val := by
    by_cases h : control.val < target.val <;> simp [nearControl,cvqcPrivate1_adjacentTarget,h]
  have hRoute :
      (brickworkWireSwap target (nearControl control target h)).map brickworkCnotPosition =
        (brickworkSwapPositions (cvqcPrivate1_swapStart control.val target.val) (cvqcPrivate1_swapDistance control.val target.val)).flatMap
          brickworkAdjacentSwapTokens := by
    unfold brickworkWireSwap
    split
    · rename_i he
      rw [brickworkSwapInterval_tokens]
      simp only [cvqcPrivate1_swapStart,cvqcPrivate1_swapDistance,← hNear,Nat.min_eq_right he,Nat.sub_eq_zero_of_le he,Nat.add_zero]
    · rename_i he
      have hRev : (nearControl control target h).val ≤ target.val := by omega
      rw [brickworkSwapInterval_tokens]
      simp only [cvqcPrivate1_swapStart,cvqcPrivate1_swapDistance,← hNear,Nat.min_eq_left hRev,Nat.sub_eq_zero_of_le hRev,Nat.zero_add]
  simp only [brickworkRouteCNOT,List.map_append,List.map_singleton,hRoute,brickworkCnotPosition,
    hNear,brickworkRoutedCnotTokens]

private theorem cvqcPrivate1_adjacentTarget_program : HasProgram (fun a : Fin 2 → ℕ => cvqcPrivate1_adjacentTarget (a 0) (a 1)) :=
  ifLt (argument 0) (argument 1) (add (argument 0) (constant 1)) (sub (argument 0) (constant 1))

private theorem cvqcPrivate1_cnotRouteArgs_program (i : Fin 2) :
    HasProgram (fun a : Fin 2 → ℕ => (![cvqcPrivate1_swapStart (a 0) (a 1),cvqcPrivate1_swapDistance (a 0) (a 1)] : Fin 2 → ℕ) i) := by
  fin_cases i
  · exact min cvqcPrivate1_adjacentTarget_program (argument 1)
  · exact add (sub cvqcPrivate1_adjacentTarget_program (argument 1)) (sub (argument 1) cvqcPrivate1_adjacentTarget_program)

private theorem cvqcPrivate1_cnotCenter_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ control target,
    f (tup [unary control,unary target]) =
      selfDelim (brickworkCnotTokenCode (min control (cvqcPrivate1_adjacentTarget control target),
        decide (control < cvqcPrivate1_adjacentTarget control target))) := by
  obtain ⟨row,hRow,hr⟩ := min (argument (0 : Fin 2)) cvqcPrivate1_adjacentTarget_program
  obtain ⟨direction,hDirection,hd⟩ := ifLt (argument (0 : Fin 2)) cvqcPrivate1_adjacentTarget_program (constant 1) (constant 0)
  let nonempty (w : Str) := [!(w.isEmpty)]
  have hNonempty : PolyTimeComputable nonempty := by
    have he (w : Str) : w.foldl (fun (_ : Bool) _ => true) false = !w.isEmpty := by
      have hTrue (v : Str) : v.foldl (fun (_ : Bool) _ => true) true = true := by induction v <;> simp_all
      cases w <;> simp [hTrue]
    have hf := FiniteStateReadout.polytime (fun (_ : Bool) (_ : Bool) => true) (fun b => [b]) false
    simpa only [he,nonempty] using hf
  refine ⟨fun w => selfDelim (tup [row w,nonempty (direction w)]),
    StringTransducers.selfDelim_polytime.comp (hRow.tup2 (hNonempty.comp hDirection)),?_⟩
  intro control target
  let w := tup [unary control,unary target]
  change selfDelim (tup [row w,nonempty (direction w)]) = _
  have hAt : row w = unary (min control (cvqcPrivate1_adjacentTarget control target)) := hr ![control,target]
  have hDir : direction w = unary (if control < cvqcPrivate1_adjacentTarget control target then 1 else 0) := hd ![control,target]
  rw [hAt,hDir]
  by_cases h : control < cvqcPrivate1_adjacentTarget control target <;> simp [h,nonempty,brickworkCnotTokenCode,unary]

/-- Emit the literal addressed gates of an arbitrary native CNOT. The
serializer also handles a neighboring CNOT with an empty transport. -/
theorem brickworkRoutedCnotTokens_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ control target,
    f (tup [unary control,unary target]) =
      tup ((brickworkRoutedCnotTokens control target).map brickworkCnotTokenCode) := by
  obtain ⟨args,hArgs,ha⟩ := repack_polytime
    (fun i (a : Fin 2 → ℕ) => (![cvqcPrivate1_swapStart (a 0) (a 1),cvqcPrivate1_swapDistance (a 0) (a 1)] : Fin 2 → ℕ) i)
    cvqcPrivate1_cnotRouteArgs_program
  obtain ⟨swap,hSwap,hs⟩ := brickworkSwapIntervalTokens_polytime
  obtain ⟨center,hCenter,hc⟩ := cvqcPrivate1_cnotCenter_polytime
  let route := swap ∘ args
  have hRoute := hSwap.comp hArgs
  refine ⟨fun w => route w ++ center w ++ route w,(hRoute.append hCenter).append hRoute,?_⟩
  intro control target
  let w := tup [unary control,unary target]
  have haEq : args w = tup [unary (cvqcPrivate1_swapStart control target),unary (cvqcPrivate1_swapDistance control target)] :=
    ha ![control,target]
  change swap (args w) ++ center w ++ swap (args w) = _
  rw [haEq,hs,show center w = _ from hc control target]
  simp [brickworkRoutedCnotTokens,tup,List.append_assoc]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FixedAdjacentMaskProgram


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate2_rankTally (pivot : ℕ) (xs : List ℕ) :
    xs.flatMap (fun x => unary (if x < pivot then 1 else 0)) = unary (xs.filter fun x => decide (x < pivot)).length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons,ih]
    by_cases h : a < pivot <;> simp [h,unary,List.replicate_succ]

private theorem cvqcPrivate2_countLaterRanks_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (ranks : List ℕ) (i : ℕ), i < ranks.length →
      f (tup [tup [tup (ranks.map unary),unary i,unary (ranks.getD i 0)],unary (ranks.length-(i+1))]) =
        unary ((ranks.drop (i+1)).filter fun x => decide (x < ranks.getD i 0)).length := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨offset,hOffset,ho⟩ := add (add (argument (0 : Fin 2)) (constant 1)) (argument 1)
  obtain ⟨less,hLess,hc⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 1) (constant 0)
  choose pair hPair hP using (fun k : Fin 2 => tupField_polytime k)
  choose field hField hF using (fun k : Fin 3 => tupField_polytime k)
  let header (k : Fin 3) := field k ∘ pair 0
  have hHeader (k : Fin 3) : PolyTimeComputable (header k) := (hField k).comp (hPair 0)
  let index (w : Str) := offset (tup [header 1 w,pair 1 w])
  have hIndex : PolyTimeComputable index := hOffset.comp ((hHeader 1).tup2 (hPair 1))
  let value (w : Str) := lookup (tup [index w,header 0 w])
  have hValue : PolyTimeComputable value := hLookup.comp (hIndex.tup2 (hHeader 0))
  let tally (w : Str) := less (tup [value w,header 2 w])
  have hTally : PolyTimeComputable tally := hLess.comp (hValue.tup2 (hHeader 2))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hTally
  refine ⟨f,hf,?_⟩
  intro ranks i hi
  let a : Fin 3 → Str := ![tup (ranks.map unary),unary i,unary (ranks.getD i 0)]
  let pack := tup (List.ofFn a)
  let tail := ranks.drop (i+1)
  let result (x : ℕ) := unary (if x < ranks.getD i 0 then 1 else 0)
  have hLen : tail.length = ranks.length-(i+1) := by simp [tail]
  have hBit (j : ℕ) (hj : j < tail.length) : tally (tup [pack,unary j]) = result (tail.getD j 0) := by
    let w := tup [pack,unary j]
    have hH (k : Fin 3) : header k w = a k := by
      change field k (pair 0 w) = _
      rw [show pair 0 w = pack from hP 0 ![pack,unary j]]
      exact hF k a
    have hAt : index w = unary (i+1+j) := by
      dsimp only [index]
      rw [hH 1,show pair 1 w = unary j from hP 1 ![pack,unary j]]
      exact ho ![i,j]
    have hij : i+1+j < ranks.length := by omega
    have hMap : i+1+j < (ranks.map unary).length := by simpa only [List.length_map] using hij
    have hVal : value w = unary (tail.getD j 0) := by
      dsimp only [value]
      rw [hAt,show header 0 w = tup (ranks.map unary) from hH 0,hl _ _ hMap,List.getElem_map,List.getD_eq_getElem _ _ hj]
      change unary ranks[i+1+j] = unary (ranks.drop (i+1))[j]
      rw [List.getElem_drop]
    change less (tup [value w,header 2 w]) = _
    rw [hVal,hH 2]
    exact hc ![tail.getD j 0,ranks.getD i 0]
  change f (tup [pack,unary (ranks.length-(i+1))]) = _
  rw [← hLen,hs,List.flatMap_congr (fun j hj => hBit j (List.mem_range.mp hj))]
  have hTail : (List.range tail.length).map (fun j => tail.getD j 0) = tail := by
    apply List.ext_getElem
    · simp
    · intro j _ hj
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hj]
  rw [← List.flatMap_map,hTail,cvqcPrivate2_rankTally]

private theorem cvqcPrivate2_adjacentMaskPass_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (ranks : List ℕ) (i : ℕ), i < ranks.length →
      f (tup [tup (ranks.map unary),unary ranks.length,unary i]) = fixedAdjacentMaskPass ranks i := by
  obtain ⟨count,hCount,hc⟩ := cvqcPrivate2_countLaterRanks_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨after,hAfter,ha⟩ := sub (sub (argument (0 : Fin 2)) (argument 1)) (constant 1)
  obtain ⟨subCounts,hSubCounts,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun k : Fin 3 => tupField_polytime k)
  let pivot (w : Str) := lookup (tup [field 2 w,field 0 w])
  have hPivot : PolyTimeComputable pivot := hLookup.comp ((hField 2).tup2 (hField 0))
  let room (w : Str) := after (tup [field 1 w,field 2 w])
  have hRoom : PolyTimeComputable room := hAfter.comp ((hField 1).tup2 (hField 2))
  let header (w : Str) := tup [field 0 w,field 2 w,pivot w]
  have hHeader : PolyTimeComputable header := by
    apply tuple_polytime [field 0,field 2,pivot]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hField 0
    · exact hField 2
    · exact hPivot
  let used (w : Str) := count (tup [header w,room w])
  have hUsed : PolyTimeComputable used := hCount.comp (hHeader.tup2 hRoom)
  let remaining (w : Str) := subCounts (tup [room w,used w])
  have hRemaining : PolyTimeComputable remaining := hSubCounts.comp (hRoom.tup2 hUsed)
  let falseBits := StringTransducers.rewriteBits [] [] (fun _ => [false])
  have hFalse : PolyTimeComputable falseBits := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => used w ++ falseBits (remaining w),hUsed.append (hFalse.comp hRemaining),?_⟩
  intro ranks i hi
  let a : Fin 3 → Str := ![tup (ranks.map unary),unary ranks.length,unary i]
  let w := tup (List.ofFn a)
  let left := ((ranks.drop (i+1)).filter fun x => decide (x < ranks.getD i 0)).length
  have hA (k : Fin 3) : field k w = a k := hF k a
  have hPivotEq : pivot w = unary (ranks.getD i 0) := by
    dsimp only [pivot]
    rw [hA 2,hA 0]
    change lookup (tup [unary i,tup (ranks.map unary)]) = _
    rw [hl _ _ (by simpa only [List.length_map] using hi),List.getElem_map,List.getD_eq_getElem _ _ hi]
  have hRoomEq : room w = unary (ranks.length-(i+1)) := by
    dsimp only [room]
    rw [hA 1,hA 2,show ranks.length-(i+1) = ranks.length-i-1 by omega]
    exact ha ![ranks.length,i]
  have hUsedEq : used w = unary left := by
    dsimp only [used,header]
    rw [hA 0,hA 2,hPivotEq,hRoomEq]
    exact hc ranks i hi
  have hRemainEq : remaining w = unary (ranks.length-(i+1)-left) := by
    dsimp only [remaining]
    rw [hRoomEq,hUsedEq]
    exact hs ![ranks.length-(i+1),left]
  have hBits (length : ℕ) : falseBits (unary length) = List.replicate length false := by
    simp only [falseBits,StringTransducers.rewriteBits,unary,List.nil_append,List.append_nil]
    induction length with
    | zero => rfl
    | succ len ih =>
      rw [List.replicate_succ,List.replicate_succ,List.flatMap_cons,List.singleton_append]
      exact congrArg (false::·) ih
  change used w ++ falseBits (remaining w) = _
  rw [hUsedEq,hRemainEq,hBits]
  simp only [fixedAdjacentMaskPass,List.length_drop,left,unary]

/-- Compute the secret enable bits for the fixed neighboring SWAP
schedule in polynomial time from the permutation's unary rank table. -/
theorem fixedAdjacentMaskWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ ranks : List ℕ, f (tup [tup (ranks.map unary),unary ranks.length]) = fixedAdjacentMaskWord ranks := by
  obtain ⟨pass,hPass,hp⟩ := cvqcPrivate2_adjacentMaskPass_polytime
  obtain ⟨back,hBack,hb⟩ := sub (sub (argument (0 : Fin 2)) (constant 1)) (argument 1)
  choose field hField hF using (fun k : Fin 2 => tupField_polytime k)
  let words := field 0 ∘ field 0
  let size := field 1 ∘ field 0
  have hWords : PolyTimeComputable words := (hField 0).comp (hField 0)
  have hSize : PolyTimeComputable size := (hField 1).comp (hField 0)
  let pos (w : Str) := back (tup [size w,field 1 w])
  have hPos : PolyTimeComputable pos := hBack.comp (hSize.tup2 (hField 1))
  let packet (w : Str) := tup [words w,size w,pos w]
  have hPacket : PolyTimeComputable packet := by
    apply tuple_polytime [words,size,pos]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hWords
    · exact hSize
    · exact hPos
  obtain ⟨stream,hStream,hs⟩ := NativeTemplateStream.indexedRows_polytime (hPass.comp hPacket)
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => stream (tup [identity w,field 1 w]),hStream.comp (hIdentity.tup2 (hField 1)),?_⟩
  intro ranks
  let fields := tup (ranks.map unary)
  let n := ranks.length
  let w := tup [fields,unary n]
  have hId : identity w = w := by simp [identity,StringTransducers.rewriteBits]
  have hCount : field 1 w = unary n := hF 1 ![fields,unary n]
  have hStep (i : ℕ) (hi : i < n) : pass (packet (tup [w,unary i])) = fixedAdjacentMaskPass ranks (n-1-i) := by
    let u := tup [w,unary i]
    have hU : field 0 u = w := hF 0 ![w,unary i]
    have hW : words u = fields := by
      change field 0 (field 0 u) = _
      rw [hU]
      exact hF 0 ![fields,unary n]
    have hN : size u = unary n := by
      change field 1 (field 0 u) = _
      rw [hU,hCount]
    have hIndex : pos u = unary (n-1-i) := by
      dsimp only [pos]
      rw [hN,show field 1 u = unary i from hF 1 ![w,unary i]]
      exact hb ![n,i]
    change pass (tup [words u,size u,pos u]) = _
    rw [hW,hN,hIndex]
    exact hp ranks (n-1-i) (by change n-1-i < n; omega)
  change stream (tup [identity w,field 1 w]) = _
  rw [hId,hCount,hs]
  change (List.range n).flatMap (fun i => pass (packet (tup [w,unary i]))) = _
  rw [List.flatMap_congr (fun i hi => hStep i (List.mem_range.mp hi))]
  have hReverse : (List.range n).map (fun i => n-1-i) = (List.range n).reverse := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_range,List.getElem_reverse,List.length_range]
  rw [← List.flatMap_map,hReverse]
  rfl

private theorem cvqcPrivate2_fixedAdjacentSwitches_map_of_lt {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : ∀ a b, f a < f b ↔ a < b) (xs : List α) :
    fixedAdjacentSwitches (xs.map f) = fixedAdjacentSwitches xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,fixedAdjacentSwitches,ih,List.length_map,List.filter_map,Function.comp_def,hf]

open QAlgorithms in
/-- Compile the exact enable bits for the secret permutation induced by
the fair tape. The same positions apply for every input tape. -/
theorem fixedAdjacentSwitchMaskFromTape_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n width : ℕ) (bits : Qubits (n*width)),
      let π := priorityOrder (priorityTapeEquiv n width bits)
      f (tup [tup [List.ofFn bits,unary 0,unary width],unary n]) =
        (fixedAdjacentSwitches (List.ofFn π)).map Prod.snd := by
  obtain ⟨shuffle,hShuffle,hs⟩ := priorityShuffleFromTape_polytime
  obtain ⟨mask,hMask,hm⟩ := fixedAdjacentMaskWord_polytime
  obtain ⟨size,hSize,hd⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨fun w => mask (tup [shuffle w,size w]),hMask.comp (hShuffle.tup2 hSize),?_⟩
  intro n width bits π
  let header := tup [List.ofFn bits,unary 0,unary width]
  let w := tup [header,unary n]
  let ranks := (List.ofFn π).map Fin.val
  have hW : tup [shuffle w,size w] = tup [tup (ranks.map unary),unary ranks.length] := by
    rw [show size w = unary n from hd ![header,unary n],hs n width bits]
    simp only [ranks,List.length_ofFn,List.map_ofFn,Function.comp_def]
    rfl
  change mask (tup [shuffle w,size w]) = _
  rw [hW,hm,fixedAdjacentMaskWord_eq]
  rw [cvqcPrivate2_fixedAdjacentSwitches_map_of_lt Fin.val (fun _ _ => Iff.rfl) (List.ofFn π)]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FixedAdjacentPositionProgram


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private def cvqcPrivate3_neighboringPositionsPass (n first : ℕ) : List ℕ :=
  (List.range (n-(first+1))).map (first+·)

/-- Each public insertion pass begins at its original row and sweeps
toward the last row, starting with the last pass in the rank table. -/
theorem fixedAdjacentPositions_passes (n : ℕ) :
    fixedAdjacentPositions n = (List.range n).reverse.flatMap (cvqcPrivate3_neighboringPositionsPass n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fixedAdjacentPositions,ih,List.range_succ_eq_map,List.reverse_cons,← List.map_reverse]
    simp only [List.flatMap_append,List.flatMap_map,List.flatMap_singleton,List.map_flatMap]
    have hAt (i : ℕ) : (cvqcPrivate3_neighboringPositionsPass n i).map (·+1) = cvqcPrivate3_neighboringPositionsPass (n+1) i.succ := by
      unfold cvqcPrivate3_neighboringPositionsPass
      rw [List.map_map,show n+1-(i.succ+1) = n-(i+1) by omega]
      congr 1
      funext j
      change (i+j)+1 = i.succ+j
      omega
    have hZero : cvqcPrivate3_neighboringPositionsPass (n+1) 0 = List.range n := by
      simp [cvqcPrivate3_neighboringPositionsPass]
    change ((List.range n).reverse.flatMap fun i => (cvqcPrivate3_neighboringPositionsPass n i).map (·+1)) ++ List.range n =
      ((List.range n).reverse.flatMap fun i => cvqcPrivate3_neighboringPositionsPass (n+1) i.succ) ++ cvqcPrivate3_neighboringPositionsPass (n+1) 0
    rw [hZero,List.flatMap_congr (fun i _ => hAt i)]

private theorem cvqcPrivate3_neighboringPositionsPass_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n first, f (tup [unary n,unary first]) = tup ((cvqcPrivate3_neighboringPositionsPass n first).map unary) := by
  obtain ⟨length,hLength,hl⟩ := sub (argument (0 : Fin 2)) (add (argument 1) (constant 1))
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let start := field 1 ∘ field 0
  have hStart : PolyTimeComputable start := (hField 1).comp (hField 0)
  let emit (w : Str) := selfDelim (start w ++ field 1 w)
  have hEmit : PolyTimeComputable emit :=
    StringTransducers.selfDelim_polytime.comp (hStart.append (hField 1))
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hId : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,length w]),hLoop.comp (hId.tup2 hLength),?_⟩
  intro n first
  let w := tup [unary n,unary first]
  have hEq : ident w = w := by simp [ident,StringTransducers.rewriteBits]
  have hLen : length w = unary (n-(first+1)) := hl ![n,first]
  have hOne (j : ℕ) : emit (tup [w,unary j]) = selfDelim (unary (first+j)) := by
    change selfDelim (field 1 (field 0 (tup [w,unary j])) ++ field 1 (tup [w,unary j])) = _
    rw [show field 0 (tup [w,unary j]) = w from hF 0 ![w,unary j],
      show field 1 (tup [w,unary j]) = unary j from hF 1 ![w,unary j],
      show field 1 w = unary first from hF 1 ![unary n,unary first]]
    exact congrArg selfDelim (List.replicate_add first j true).symm
  change loop (tup [ident w,length w]) = _
  rw [hEq,hLen,h,List.flatMap_congr (fun j _ => hOne j)]
  simp only [cvqcPrivate3_neighboringPositionsPass,tup,List.flatMap_map,List.map_map,Function.comp_def]

/-- Generate the fixed neighboring transposition addresses directly from
the unary wire count. The list contains no private rank data. -/
theorem fixedAdjacentPositions_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n,
      f (unary n) = tup ((fixedAdjacentPositions n).map unary) := by
  obtain ⟨pass,hPass,hp⟩ := cvqcPrivate3_neighboringPositionsPass_polytime
  obtain ⟨back,hBack,hb⟩ := sub (sub (argument (0 : Fin 2)) (constant 1)) (argument 1)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let visit (w : Str) := pass (tup [field 0 w,back w])
  have hVisit : PolyTimeComputable visit := hPass.comp ((hField 0).tup2 hBack)
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hVisit
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,ident w]),hLoop.comp (hIdent.tup2 hIdent),?_⟩
  intro n
  have hId : ident (unary n) = unary n := by simp [ident,StringTransducers.rewriteBits]
  have hAt (i : ℕ) : visit (tup [unary n,unary i]) = tup ((cvqcPrivate3_neighboringPositionsPass n (n-1-i)).map unary) := by
    change pass (tup [field 0 (tup [unary n,unary i]),back (tup [unary n,unary i])]) = _
    rw [show field 0 (tup [unary n,unary i]) = unary n from hF 0 ![unary n,unary i],
      show back (tup [unary n,unary i]) = unary (n-1-i) from hb ![n,i],hp]
  change loop (tup [ident (unary n),ident (unary n)]) = _
  rw [hId,hl,List.flatMap_congr (fun i _ => hAt i),fixedAdjacentPositions_passes]
  have hReverse : (List.range n).map (fun i => n-1-i) = (List.range n).reverse := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_range,List.getElem_reverse,List.length_range]
  rw [← hReverse]
  simp only [List.flatMap_map,tup,List.map_flatMap,List.flatMap_assoc]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FixedAdjacentSwitchProgram


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

def neighboringSwitchCode (s : ℕ × Bool) : Str := tup [unary s.1,[s.2]]

/-- Match each computed enable bit with its original public switch
address in chronological order. -/
theorem fixedAdjacentSwitchRecords_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n : ℕ) (mask : Str),
      mask.length = (fixedAdjacentPositions n).length →
      f (tup [unary n,mask]) = tup (((fixedAdjacentPositions n).zip mask).map neighboringSwitchCode) := by
  obtain ⟨positions,hPositions,hp⟩ := fixedAdjacentPositions_polytime
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let addr := field 1
  let bank := positions ∘ field 0 ∘ field 0
  let mask := field 1 ∘ field 0
  have hBank : PolyTimeComputable bank := hPositions.comp ((hField 0).comp (hField 0))
  have hMask : PolyTimeComputable mask := (hField 1).comp (hField 0)
  let close := StringTransducers.rewriteBits [] (false :: encNat 1) (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  let position (w : Str) := lookup (tup [addr w,bank w])
  have hPosition : PolyTimeComputable position := hLookup.comp ((hField 1).tup2 hBank)
  let enabled (w : Str) := read (close (addr w) ++ mask w)
  have hEnabled : PolyTimeComputable enabled := hRead.comp ((hClose.comp (hField 1)).append hMask)
  let emit (w : Str) := selfDelim (tup [position w,enabled w])
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hPosition.tup2 hEnabled)
  obtain ⟨loop,hLoop,hs⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,unary (field 1 w).length]),
    hLoop.comp (hIdent.tup2 (unaryLength_polytime.comp (hField 1))),?_⟩
  intro n bits hSize
  let input := tup [unary n,bits]
  let switches := (fixedAdjacentPositions n).zip bits
  have hLen : switches.length = bits.length := by simp [switches,hSize]
  have hOne (i : ℕ) (hi : i < bits.length) : emit (tup [input,unary i]) =
      selfDelim (neighboringSwitchCode (switches[i]'(by omega))) := by
    let w := tup [input,unary i]
    have h0 : field 0 w = input := hF 0 ![input,unary i]
    have h1 : field 1 w = unary i := hF 1 ![input,unary i]
    have hMaskEq : mask w = bits := by
      change field 1 (field 0 w) = _
      rw [h0]
      exact hF 1 ![unary n,bits]
    have hBankEq : bank w = tup ((fixedAdjacentPositions n).map unary) := by
      change positions (field 0 (field 0 w)) = _
      rw [h0,show field 0 input = unary n from hF 0 ![unary n,bits],hp]
    have hPos : position w = unary ((fixedAdjacentPositions n)[i]'(by omega)) := by
      change lookup (tup [field 1 w,bank w]) = _
      rw [h1,hBankEq,hl _ _ (by simpa only [List.length_map,← hSize] using hi),List.getElem_map]
    have hZip : switches[i]'(by omega) =
        ((fixedAdjacentPositions n)[i]'(by omega),bits[i]) := by
      simp only [switches,List.getElem_zip]
    have hBit : enabled w = [bits[i]] := by
      change read (close (field 1 w) ++ mask w) = _
      rw [h1,hMaskEq,show close (unary i) = encNat i ++ encNat 1 by
        simp [close,StringTransducers.rewriteBits,encNat,unary,List.append_assoc],List.append_assoc,hr]
      simp only [List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Nat.add_zero]
      rw [List.getD_eq_getElem _ _ hi]
    change selfDelim (tup [position w,enabled w]) = _
    rw [hPos,hBit,hZip]
    rfl
  change loop (tup [ident input,unary (field 1 input).length]) = _
  rw [show ident input = input by simp [ident,StringTransducers.rewriteBits],
    show field 1 input = bits from hF 1 ![unary n,bits],hs]
  have hList : (List.range bits.length).map (fun i => emit (tup [input,unary i])) =
      switches.map (selfDelim ∘ neighboringSwitchCode) := by
    apply List.ext_getElem
    · simp [hLen]
    · intro j hj hk
      rw [List.getElem_map,List.getElem_range,List.getElem_map]
      exact hOne j (by simpa using hj)
  change ((List.range bits.length).map (fun i => emit (tup [input,unary i]))).flatten = _
  rw [hList]
  simp only [tup,List.flatMap,List.map_map,Function.comp_def]
  rfl

/-- The fair tape determines the private enable flags of the fixed
schedule, with all addresses remaining public. -/
theorem fixedAdjacentSwitchRecordsFromTape_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n width : ℕ) (bits : Qubits (n*width)),
      let π := priorityOrder (priorityTapeEquiv n width bits)
      f (tup [tup [List.ofFn bits,unary 0,unary width],unary n]) =
        tup ((fixedAdjacentSwitches (List.ofFn π)).map neighboringSwitchCode) := by
  obtain ⟨flags,hFlags,hf⟩ := fixedAdjacentSwitchMaskFromTape_polytime
  obtain ⟨render,hRender,hr⟩ := fixedAdjacentSwitchRecords_polytime
  obtain ⟨size,hSize,hs⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨fun w => render (tup [size w,flags w]),hRender.comp (hSize.tup2 hFlags),?_⟩
  intro n width bits π
  let header := tup [List.ofFn bits,unary 0,unary width]
  let w := tup [header,unary n]
  let ss := fixedAdjacentSwitches (List.ofFn π)
  have hPos : ss.map Prod.fst = fixedAdjacentPositions n := by
    simpa only [ss,List.length_ofFn] using fixedAdjacentSwitches_positions (List.ofFn π)
  have hLen : (ss.map Prod.snd).length = (fixedAdjacentPositions n).length := by
    rw [← hPos]
    simp
  change render (tup [size w,flags w]) = _
  rw [show size w = unary n from hs ![header,unary n],show flags w = ss.map Prod.snd from hf n width bits,hr _ _ hLen]
  rw [← hPos]
  have hZip : (ss.map Prod.fst).zip (ss.map Prod.snd) = ss := by
    induction ss with
    | nil => rfl
    | cons j jobs ih => cases j; simp [ih]
  rw [hZip]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_IndexedTapeSegments


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- Extract disjoint consecutive slices, preserving each segment's public
width. A short input is filled with zeros at the missing positions. -/
def indexedTapeSegments (first : ℕ) (widths : List ℕ) (tape : Str) : List Str :=
  List.ofFn fun j : Fin widths.length =>
    List.ofFn fun i : Fin widths[j] => tape.getD (first+(widths.take j.val).sum+i.val) false

/-- A complete private interval is a Cartesian product of its consecutive
words, including empty words. Uniform bits give independent uniform words. -/
def indexedTapeSeeds : (widths : List ℕ) →
    Qubits widths.sum ≃ ((i : Fin widths.length) → Qubits widths[i])
  | [] => ⟨fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i,
      fun _ => funext fun i => Fin.elim0 i,fun _ => funext fun i => Fin.elim0 i⟩
  | w::ws => (qubitsAppendEquiv w ws.sum).trans
      (((Equiv.refl (Qubits w)).prodCongr (indexedTapeSeeds ws)).trans
        (Fin.consEquiv (fun i : Fin (w::ws).length => Qubits (w::ws)[i])))

/-- The verifier's literal tape extractor reads the same independently
indexed words after any earlier private tape. -/
theorem indexedTapeSegments_eq_seedWords (widths : List ℕ) (seed : Qubits widths.sum) (earlier : Str) :
    indexedTapeSegments earlier.length widths (earlier ++ List.ofFn seed) =
      List.ofFn (fun i => List.ofFn (indexedTapeSeeds widths seed i)) := by
  induction widths generalizing earlier with
  | nil => rfl
  | cons n ws ih =>
    change Qubits (n+ws.sum) at seed
    let e := qubitsAppendEquiv n ws.sum
    let first := (e seed).1
    let rest := (e seed).2
    have hSeed : seed = Fin.append first rest := (e.symm_apply_apply seed).symm
    have hHead : (List.ofFn fun i : Fin n => (earlier++List.ofFn seed).getD (earlier.length+i.val) false) = List.ofFn first := by
      apply List.ext_getElem
      · simp only [List.length_ofFn]
      · intro i hi hj
        have h : i < n := by simpa only [List.length_ofFn] using hi
        have hIdx : earlier.length+i < (earlier++List.ofFn seed).length := by
          rw [List.length_append,List.length_ofFn]
          omega
        rw [List.getElem_ofFn,List.getElem_ofFn,List.getD_eq_getElem _ _ hIdx,List.getElem_append_right (by omega)]
        have hIndex : earlier.length+i-earlier.length < (List.ofFn seed).length := by
          rw [List.length_ofFn]
          omega
        change (List.ofFn seed)[earlier.length+i-earlier.length]'hIndex = first ⟨i,h⟩
        rw [List.getElem_ofFn]
        exact congrArg seed (Fin.ext (by change earlier.length+i-earlier.length = i; omega))
    have hTail (i : Fin ws.length) (j : Fin ws[i]) :
        (earlier++List.ofFn seed).getD (earlier.length+(n+(ws.take i.val).sum)+j.val) false =
        ((earlier++List.ofFn first)++List.ofFn rest).getD
          ((earlier++List.ofFn first).length+(ws.take i.val).sum+j.val) false := by
      conv_lhs => rw [hSeed,List.ofFn_fin_append,← List.append_assoc]
      rw [List.length_append,List.length_ofFn]
      congr 1
      omega
    unfold indexedTapeSegments
    rw [List.ofFn_succ,List.ofFn_succ]
    have hR : (indexedTapeSeeds (n::ws) seed) =
        Fin.cons (α := fun i : Fin (n::ws).length => Qubits (n::ws)[i]) first (indexedTapeSeeds ws rest) := rfl
    rw [hR]
    change (List.ofFn (fun i : Fin n => (earlier++List.ofFn seed).getD (earlier.length+i.val) false)) :: _ =
      List.ofFn first :: List.ofFn (fun i => List.ofFn (indexedTapeSeeds ws rest i))
    rw [hHead]
    congr 1
    calc
      _ = indexedTapeSegments (earlier++List.ofFn first).length ws ((earlier++List.ofFn first)++List.ofFn rest) := by
        unfold indexedTapeSegments
        congr 1
        funext i
        congr 1
        funext j
        exact hTail i j
      _ = _ := ih rest (earlier++List.ofFn first)

private theorem cvqcPrivate5_unary_sum (numbers : List ℕ) :
    (numbers.map unary).flatten = unary numbers.sum := by
  induction numbers with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.flatten_cons,ih,List.sum_cons]
    exact (List.replicate_add i is.sum true).symm

/-- Split a tape at the sum of the preceding widths in each indexed row.
The same extractor therefore works on the verifier's full private tape. -/
theorem indexedTapeSegments_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ first widths tape,
      f (tup [unary first,tup (widths.map unary),tape,unary widths.length]) =
        tup (indexedTapeSegments first widths tape) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨take,hTake,ht⟩ := tuplePrefix_polytime
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose inner hInner hI using (fun i : Fin 4 => tupField_polytime i)
  let field (j : Fin 4) := inner j ∘ outer 0
  have hField (j : Fin 4) : PolyTimeComputable (field j) := (hInner j).comp (hOuter 0)
  let prefixSize (w : Str) := StringTransducers.unpackTuple (take (tup [field 1 w,outer 1 w]))
  have hPrefix : PolyTimeComputable prefixSize :=
    StringTransducers.unpackTuple_polytime.comp (hTake.comp ((hField 1).tup2 (hOuter 1)))
  let width (w : Str) := lookup (tup [outer 1 w,field 1 w])
  have hWidth : PolyTimeComputable width := hLookup.comp ((hOuter 1).tup2 (hField 1))
  let finish := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hFinish : PolyTimeComputable finish := StringTransducers.rewriteBits_polytime ..
  let emit (w : Str) := selfDelim (read (finish (field 0 w ++ prefixSize w) ++ (finish (width w) ++ field 2 w)))
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp
    (hRead.comp ((hFinish.comp ((hField 0).append hPrefix)).append ((hFinish.comp hWidth).append (hField 2))))
  obtain ⟨map,hMap,hm⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => map (tup [ident w,inner 3 w]),hMap.comp (hIdent.tup2 (hInner 3)),?_⟩
  intro first widths tape
  let bank := tup (widths.map unary)
  let a : Fin 4 → Str := ![unary first,bank,tape,unary widths.length]
  let request := tup (List.ofFn a)
  have hEach (j : Fin widths.length) :
      emit (tup [request,unary j.val]) =
        selfDelim (List.ofFn fun i : Fin widths[j] => tape.getD (first+(widths.take j.val).sum+i.val) false) := by
    let w := tup [request,unary j.val]
    have h0 : outer 0 w = request := hO 0 ![request,unary j.val]
    have h1 : outer 1 w = unary j.val := hO 1 ![request,unary j.val]
    have hF (i : Fin 4) : field i w = a i := by
      change inner i (outer 0 w) = _
      rw [h0]
      exact hI i a
    have hSum : prefixSize w = unary (widths.take j.val).sum := by
      change StringTransducers.unpackTuple (take (tup [field 1 w,outer 1 w])) = _
      rw [show field 1 w = bank from hF 1,h1]
      rw [show bank = tup (widths.map unary) from rfl,ht _ _ (by simpa only [List.length_map] using j.isLt.le),
        StringTransducers.unpackTuple_tup,← List.map_take,cvqcPrivate5_unary_sum]
    have hN : width w = unary widths[j] := by
      change lookup (tup [outer 1 w,field 1 w]) = _
      rw [h1,show field 1 w = bank from hF 1]
      rw [show bank = tup (widths.map unary) from rfl,hl _ _ (by simpa only [List.length_map] using j.isLt),List.getElem_map]
      rfl
    have hClose (n : ℕ) : finish (unary n) = encNat n := by simp [finish,StringTransducers.rewriteBits,encNat,unary]
    have hAddress : finish (field 0 w ++ prefixSize w) = encNat (first+(widths.take j.val).sum) := by
      rw [show field 0 w = unary first from hF 0,hSum,
        show unary first ++ unary (widths.take j.val).sum = unary (first+(widths.take j.val).sum) from
          (List.replicate_add first _ true).symm,hClose]
    change selfDelim (read (finish (field 0 w ++ prefixSize w) ++ (finish (width w) ++ field 2 w))) = _
    rw [hAddress,hN,hClose,show field 2 w = tape from hF 2,hr]
  change map (tup [ident request,inner 3 request]) = _
  rw [show ident request = request by simp [ident,StringTransducers.rewriteBits],
    show inner 3 request = unary widths.length from hI 3 a,hm,← TicketRows.finRange_values,List.flatMap_map]
  rw [List.flatMap_congr (fun j _ => hEach j)]
  simp only [indexedTapeSegments,tup,List.ofFn_eq_map,List.flatMap_map]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationAdaptiveTree


set_option autoImplicit false

namespace QSampVerif.Distillation

private abbrev cvqcPrivate6_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate6_Key (n : ℕ) := cvqcPrivate6_Word n × cvqcPrivate6_Word n
private abbrev cvqcPrivate6_Density (A : Type*) := Matrix A A ℂ

/-- The total number of processed four-copy blocks, in bottom-up order. -/
def distillationRounds : ℕ → ℕ
  | 0 => 0
  | h + 1 => 4 * distillationRounds h + 1

private def cvqcPrivate6_appendPad {α : Type*} (k : ℕ) : ((Fin k → α) × α) ≃ (Fin (k + 1) → α) where
  toFun q := Fin.snoc q.1 q.2
  invFun q := (Fin.init q, q (Fin.last k))
  left_inv q := by
    apply Prod.ext
    · exact Fin.init_snoc (α := fun _ => α) q.2 q.1
    · exact Fin.snoc_last (α := fun _ => α) q.2 q.1
  right_inv := Fin.snoc_init_self

private def cvqcPrivate6_emptyPads (α : Type*) : Unit ≃ (Fin 0 → α) where
  toFun _ := Fin.elim0
  invFun _ := ()
  left_inv _ := rfl
  right_inv q := by funext j; exact Fin.elim0 j

/-- List the consumed pads chronologically: the four subtrees, then their parent. -/
def chronologicalConsumedPads (n : ℕ) :
    (h : ℕ) → ConsumedPads n h ≃ (Fin (distillationRounds h) → cvqcPrivate6_Key (3 * n))
  | 0 => cvqcPrivate6_emptyPads _
  | h + 1 => ((Equiv.piCongrRight (fun _ : Fin 4 => chronologicalConsumedPads n h)).trans
      ((Equiv.curry (Fin 4) (Fin (distillationRounds h)) (cvqcPrivate6_Key (3 * n))).symm.trans
        (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)))).prodCongr (Equiv.refl _) |>.trans (cvqcPrivate6_appendPad _)

/-- Starting with the simultaneous uniform distribution over the actual leaf pads,
the adaptive accepted computation equals its Pauli-history expansion, with the root
pad retained. Each round of the plan may depend on its earlier raw reports. -/
theorem originalLeafPads_eq_adaptiveTwirl {n h : ℕ} {A R B C : Type*} [Fintype A] [Fintype R]
    (pattern : Fin n → Bool) (P : AdaptiveTwirlPlan (3 * n) A R B (distillationRounds h))
    (initial : cvqcPrivate6_Key n → cvqcPrivate6_Density A) (record : cvqcPrivate6_Key n → cvqcPrivate6_Density B →ₗ[ℂ] cvqcPrivate6_Density C) :
    let reindex := distillationTreePadEquiv pattern h
    let run := fun p : LeafPads n h =>
      let root := (reindex p).1
      let consumed := chronologicalConsumedPads n h (reindex p).2
      record root (P.physicalAt consumed (initial root))
    (Fintype.card (LeafPads n h) : ℂ)⁻¹ • (∑ p, run p) =
      (Fintype.card (cvqcPrivate6_Key n) : ℂ)⁻¹ •
        ∑ root : cvqcPrivate6_Key n, record root (P.twirled (initial root)) := by
  dsimp only
  let e := (distillationTreePadEquiv pattern h).trans
    ((Equiv.refl (cvqcPrivate6_Key n)).prodCongr (chronologicalConsumedPads n h))
  let f := fun r : cvqcPrivate6_Key n × (Fin (distillationRounds h) → cvqcPrivate6_Key (3 * n)) =>
    record r.1 (P.physicalAt r.2 (initial r.1))
  let d : ℂ := Fintype.card (cvqcPrivate6_Key (3 * n))
  let dRoot : ℂ := Fintype.card (cvqcPrivate6_Key n)
  have hCard : (Fintype.card (LeafPads n h) : ℂ) = dRoot * d ^ distillationRounds h := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
  change (Fintype.card (LeafPads n h) : ℂ)⁻¹ • (∑ p, f (e p)) = _
  rw [Equiv.sum_comp e f, Fintype.sum_prod_type, hCard, mul_inv_rev, mul_comm, ← smul_smul,
    Finset.smul_sum]
  apply congrArg (dRoot⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro root _
  simp only [f]
  rw [← map_sum, ← map_smul]
  apply congrArg (record root)
  have he := congrArg (fun L : cvqcPrivate6_Density A →ₗ[ℂ] cvqcPrivate6_Density B => L (initial root)) P.explicit_average_eq_twirled
  simpa only [LinearMap.smul_apply, LinearMap.sum_apply] using he

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationPadUpdate


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity

/-- The four X keys and four Z keys at one physical coordinate. The
public direction bit selects the forward or reversed CNOT bank. -/
def distillationPadColumn (rotate : Bool) (x z : Fin 4 → ZMod 2) : Str :=
  rotate :: (wordStr x ++ wordStr z)

private def cvqcPrivate7_digit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem cvqcPrivate7_digit_eq (a : ZMod 2) : cvqcPrivate7_digit (decide (a = 1)) = a := by decide +revert

private theorem cvqcPrivate7_distillationPadColumn_readout (b : Bool) (x z : Fin 4 → ZMod 2) :
    let w := distillationPadColumn b x z
    w.getD 0 false = b ∧
    (fun i : Fin 4 => cvqcPrivate7_digit (w.getD (1+i.val) false)) = x ∧
    (fun i : Fin 4 => cvqcPrivate7_digit (w.getD (5+i.val) false)) = z := by
  intro w
  refine ⟨rfl,?_,?_⟩
  · funext i
    rw [show w = b :: (wordStr x ++ wordStr z) from rfl,Nat.add_comm 1 i.val,List.getD_cons_succ]
    have h : i.val < (wordStr x).length := by simp [wordStr]
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left h,List.getElem?_eq_getElem h]
    simp only [wordStr,List.getElem_ofFn,Option.getD_some]
    exact cvqcPrivate7_digit_eq (x i)
  · funext i
    rw [show w = b :: (wordStr x ++ wordStr z) from rfl,show 5+i.val = (4+i.val)+1 by omega,List.getD_cons_succ]
    have h : (wordStr x).length ≤ 4+i.val := by simp [wordStr]
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right h,show (wordStr x).length = 4 by simp [wordStr],
      Nat.add_sub_cancel_left]
    have hi : i.val < (wordStr z).length := by simp [wordStr]
    rw [List.getElem?_eq_getElem hi]
    simp only [wordStr,List.getElem_ofFn,Option.getD_some]
    exact cvqcPrivate7_digit_eq (z i)

/-- Apply the exact physical Clifford update to one aligned key column. -/
theorem distillationPadColumnUpdate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (b : Bool) (x z : Fin 4 → ZMod 2),
      f (distillationPadColumn b x z) =
        wordStr (if b then propagateZLabels x else propagateXLabels x) ++
        wordStr (if b then propagateXLabels z else propagateZLabels z) := by
  let answer (w : Str) :=
    let b := w.getD 0 false
    let x (i : Fin 4) := cvqcPrivate7_digit (w.getD (1+i.val) false)
    let z (i : Fin 4) := cvqcPrivate7_digit (w.getD (5+i.val) false)
    wordStr (if b then propagateZLabels x else propagateXLabels x) ++
    wordStr (if b then propagateXLabels z else propagateZLabels z)
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 9 answer
  refine ⟨f,hf,?_⟩
  intro b x z
  let w := distillationPadColumn b x z
  have hLen : w.length ≤ 9 := by simp [w,distillationPadColumn,wordStr]
  obtain ⟨hb,hx,hz⟩ := cvqcPrivate7_distillationPadColumn_readout b x z
  change f w = _
  rw [h _ hLen]
  dsimp only [answer]
  rw [hb,hx,hz]

/-- The framed column table of all four physical key pairs. -/
def distillationPadColumnBank {n : ℕ} (pattern : Fin n → Bool) (x z : Fin 4 → Fin n → ZMod 2) : Str :=
  tup (List.ofFn fun j => distillationPadColumn (pattern j) (fun i => x i j) (fun i => z i j))

/-- Update all ciphertext columns in place, with the first output key
remaining live and the other three assigned to the measured copies. -/
theorem distillationPadBankUpdate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n : ℕ} (pattern : Fin n → Bool) (x z : Fin 4 → Fin n → ZMod 2),
      let p := mixedDistillationPadUpdate pattern (x,z)
      f (distillationPadColumnBank pattern x z) =
        tup (List.ofFn fun j => (wordStr (fun i => p.1 i j) ++ wordStr (fun i => p.2 i j))) := by
  obtain ⟨row,hRow,hr⟩ := distillationPadColumnUpdate_polytime
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hRow)
  refine ⟨f,hf,?_⟩
  intro n pattern x z p
  rw [distillationPadColumnBank,h]
  have hAt (j : Fin n) : row (distillationPadColumn (pattern j) (fun i => x i j) (fun i => z i j)) =
      wordStr (fun i => p.1 i j) ++ wordStr (fun i => p.2 i j) := by
    rw [hr]
    have hx : (if pattern j then propagateZLabels (fun i => x i j) else propagateXLabels (fun i => x i j)) =
        fun i => p.1 i j := by
      funext i
      rw [show p.1 i j = _ from mixedDistillationPadUpdate_shift pattern (x,z) i j]
      cases pattern j <;> fin_cases i <;> rfl
    have hz : (if pattern j then propagateXLabels (fun i => z i j) else propagateZLabels (fun i => z i j)) =
        fun i => p.2 i j := by
      funext i
      rw [show p.2 i j = _ from mixedDistillationPadUpdate_phase pattern (x,z) i j]
      cases pattern j <;> fin_cases i <;> rfl
    rw [hx,hz]
  have hBank : (List.ofFn (fun j => distillationPadColumn (pattern j) (fun i => x i j) (fun i => z i j))).map row =
      List.ofFn (fun j => wordStr (fun i => p.1 i j) ++ wordStr (fun i => p.2 i j)) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext hAt)
  change (List.ofFn (fun j => distillationPadColumn (pattern j) (fun i => x i j) (fun i => z i j))).flatMap
    (fun w => selfDelim (row w)) = _
  rw [← List.flatMap_map, hBank]
  rfl

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationTreeOrder


set_option autoImplicit false

namespace QSampVerif.Distillation

/-- Internal nodes indexed by height above the already prepared leaf
bank. Height zero represents the first four-to-one layer. -/
abbrev FourTreeNode (depth : ℕ) := Σ h : Fin depth, Fin (4^(depth-(h.val+1)))

/-- The original address of the active ciphertext of a child is the
first leaf of that child's subtree. -/
def FourTreeNode.childLeaf {depth : ℕ} (node : FourTreeNode depth) : Fin 4 ↪ Fin (4^depth) where
  toFun i := ⟨node.2.val*4^(node.1.val+1)+i.val*4^node.1.val,by
    let a := 4^node.1.val
    let b := 4^(node.1.val+1)
    have hb : b = 4*a := by simp only [a,b,pow_succ']
    have hTerm : i.val*a < b := by rw [hb]; exact Nat.mul_lt_mul_of_pos_right i.isLt (Nat.pow_pos (by decide))
    have hPow : 4^(depth-(node.1.val+1))*b = 4^depth := by
      dsimp only [b]
      rw [← pow_add, Nat.sub_add_cancel node.1.isLt]
    calc
      _ < node.2.val*b + b := Nat.add_lt_add_left hTerm _
      _ = (node.2.val+1)*b := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ 4^(depth-(node.1.val+1))*b := Nat.mul_le_mul_right b node.2.isLt
      _ = 4^depth := hPow⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    change node.2.val*4^(node.1.val+1)+i.val*4^node.1.val =
      node.2.val*4^(node.1.val+1)+j.val*4^node.1.val at he
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) (Nat.add_left_cancel he)

/-- Visit every level from leaves to root, with left-to-right node
positions within a level. -/
def fourTreeNodeOrder (depth : ℕ) : List (FourTreeNode depth) :=
  (List.finRange depth).flatMap fun h => (List.finRange (4^(depth-(h.val+1)))).map (fun i => ⟨h,i⟩)

theorem fourTreeNodeOrder_mem {depth : ℕ} (node : FourTreeNode depth) : node ∈ fourTreeNodeOrder depth := by
  obtain ⟨h,i⟩ := node
  exact List.mem_flatMap.mpr ⟨h,List.mem_finRange h,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩

/-- Moving up a level keeps exactly the previous first-child register
from each of the four subtrees. No output copy is moved or prepared again. -/
theorem fourTreeChild_root {depth : ℕ} (node : FourTreeNode depth) (child : Fin 4)
    (hLevel : 0 < node.1.val) :
    ∃ childNode : FourTreeNode depth, childNode.1.val+1 = node.1.val ∧
      childNode.childLeaf 0 = node.childLeaf child := by
  let h : Fin depth := ⟨node.1.val-1,lt_of_le_of_lt (Nat.sub_le ..) node.1.isLt⟩
  have hh : h.val+1 = node.1.val := Nat.sub_add_cancel hLevel
  have hCount : 4^(depth-(h.val+1)) = 4*4^(depth-(node.1.val+1)) := by
    rw [hh,show depth-node.1.val = depth-(node.1.val+1)+1 by have := node.1.isLt; omega,pow_succ']
  let c : Fin (4^(depth-(h.val+1))) := ⟨4*node.2.val+child.val,by
    rw [hCount]
    calc
      _ < 4*node.2.val+4 := Nat.add_lt_add_left child.isLt _
      _ = 4*(node.2.val+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ ≤ 4*4^(depth-(node.1.val+1)) := Nat.mul_le_mul_left _ node.2.isLt⟩
  refine ⟨⟨h,c⟩,hh,?_⟩
  apply Fin.ext
  change (4*node.2.val+child.val)*4^(h.val+1)+0*4^h.val =
    node.2.val*4^(node.1.val+1)+child.val*4^node.1.val
  rw [hh,pow_succ']
  ring

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationTreeProgram


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.Distillation

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private def cvqcPrivate9_fourChildrenCode (width i : ℕ) : Str :=
  input (fun q : Fin 4 => 4*width*i+q.val*width)

private theorem cvqcPrivate9_fourChildrenCode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ width i, f (tup [unary width,unary i]) = cvqcPrivate9_fourChildrenCode width i := by
  let values (q : Fin 4) (a : Fin 2 → ℕ) := 4*a 0*a 1+q.val*a 0
  have hValues (q : Fin 4) : HasProgram (values q) := add (mul (mul (constant 4) (argument 0)) (argument 1))
    (mul (constant q.val) (argument 0))
  obtain ⟨f,hf,h⟩ := repack_polytime values hValues
  refine ⟨f,hf,?_⟩
  intro width i
  exact h ![width,i]

private theorem cvqcPrivate9_fourValidLayerCount_program : HasProgram (fun a : Fin 3 → ℕ =>
    if a 1 < a 2 then 0 else if a 2 < a 1 then 0 else a 0/(4*a 1)) :=
  ifLt (argument 1) (argument 2) (constant 0) (ifLt (argument 2) (argument 1) (constant 0)
    (UnaryVariableDivision.div (argument 0) (mul (constant 4) (argument 1))))

private theorem cvqcPrivate9_fourDistillationLayerWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n width upper, f (tup [unary n,unary width,unary upper]) =
      if width = upper then tup ((List.range (n/(4*width))).map (cvqcPrivate9_fourChildrenCode width)) else [] := by
  obtain ⟨children,hChildren,hc⟩ := cvqcPrivate9_fourChildrenCode_polytime
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let emit (w : Str) := selfDelim (children (tup [field 1 w,field 3 w]))
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp
    (hChildren.comp ((hField 1).tup2 (hField 3)))
  obtain ⟨f,hf,h⟩ := NativeTemplateStream.indexedTupleRows_polytime hEmit cvqcPrivate9_fourValidLayerCount_program
  refine ⟨f,hf,?_⟩
  intro n width upper
  let a : Fin 3 → ℕ := ![n,width,upper]
  have hRow (i : ℕ) : emit (input (Fin.snoc a i)) = selfDelim (cvqcPrivate9_fourChildrenCode width i) := by
    let b : Fin 4 → ℕ := Fin.snoc a i
    let w := input b
    have hW : field 1 w = unary width := hF 1 (fun j => unary (b j))
    have hI : field 3 w = unary i := hF 3 (fun j => unary (b j))
    change selfDelim (children (tup [field 1 w,field 3 w])) = _
    rw [hW,hI,hc]
  change f (input a) = _
  rw [h]
  change (List.range (if width < upper then 0 else if upper < width then 0 else n/(4*width))).flatMap
    (fun i => emit (input (Fin.snoc a i))) = _
  by_cases he : width = upper
  · rw [he]
    simp only [lt_self_iff_false,if_false,if_true]
    rw [List.flatMap_congr (fun i _ => hRow i)]
    simp only [tup,List.flatMap_map,he]
  · have hn : (if width < upper then 0 else if upper < width then 0 else n/(4*width)) = 0 := by
      by_cases hlt : width < upper
      · exact if_pos hlt
      · rw [if_neg hlt,if_pos (show upper < width by omega)]
    rw [hn,if_neg he]
    rfl

/-- The active child width is a power of four and the layer contains at
least one parent. The increasing order puts the leaf layer first. -/
def basicTreeWidths (n : ℕ) : List ℕ :=
  ((List.range n).map (·+1)).filter (fun w => decide (4^Nat.clog 4 w = w ∧ 4*w ≤ n))

theorem basicTreeWidths_eq (depth : ℕ) :
    basicTreeWidths (4^depth) = (List.finRange depth).map (fun i => 4^i.val) := by
  have hLeft : (basicTreeWidths (4^depth)).Pairwise (· < ·) := by
    unfold basicTreeWidths
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => Nat.add_lt_add_right h 1)
  have hRight : ((List.finRange depth).map (fun i => 4^i.val)).Pairwise (· < ·) := by
    have hd : (List.range depth).Pairwise (· < ·) := List.pairwise_lt_range
    rw [← TicketRows.finRange_values,List.pairwise_map] at hd
    rw [List.pairwise_map]
    exact hd.imp (fun h => Nat.pow_lt_pow_right (by decide : 1 < 4) h)
  apply List.Pairwise.eq_of_mem_iff hLeft hRight
  intro w
  constructor
  · intro hw
    have h := (List.mem_filter.mp hw).2
    obtain ⟨hp,hBound⟩ := of_decide_eq_true h
    have hExponent : Nat.clog 4 w < depth := by
      have hl : 4^(Nat.clog 4 w+1) ≤ 4^depth := by rw [pow_succ',hp]; exact hBound
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp hl
    exact List.mem_map.mpr ⟨⟨Nat.clog 4 w,hExponent⟩,List.mem_finRange _,hp⟩
  · intro hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    have hUpper : 4*4^i.val ≤ 4^depth := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) i.isLt
    have hWidth : 4^i.val ≤ 4^depth := le_trans (by omega) hUpper
    refine List.mem_filter.mpr ⟨?_,?_⟩
    · have hPos : 0 < 4^i.val := Nat.pow_pos (by decide)
      exact List.mem_map.mpr ⟨4^i.val-1,List.mem_range.mpr (by omega),Nat.sub_add_cancel hPos⟩
    · exact decide_eq_true ⟨by rw [Nat.clog_pow 4 i.val (by decide)],hUpper⟩

private theorem cvqcPrivate9_compiledTreeWidths_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n, f (unary n) = (basicTreeWidths n).flatMap (fun w => tup ((List.range (n/(4*w))).map (cvqcPrivate9_fourChildrenCode w))) := by
  obtain ⟨layer,hLayer,hl⟩ := cvqcPrivate9_fourDistillationLayerWord_polytime
  obtain ⟨power,hPower,hp⟩ := UnaryCeilingPower.polytime 4 4 1 (by decide) (by decide) (by decide)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let w := inc ∘ field 1
  have hW : PolyTimeComputable w := hInc.comp (hField 1)
  let args (s : Str) := tup [field 0 s,w s,power (w s)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,w,power ∘ w]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hW
    · exact hPower.comp hW
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime (hLayer.comp hArgs)
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun s => loop (tup [ident s,ident s]),hLoop.comp (hIdent.tup2 hIdent),?_⟩
  intro n
  have hId : ident (unary n) = unary n := by simp [ident,StringTransducers.rewriteBits]
  change loop (tup [ident (unary n),ident (unary n)]) = _
  rw [hId,h]
  change (List.range n).flatMap (fun i => layer (args (tup [unary n,unary i]))) = _
  have hRow (i : ℕ) : layer (args (tup [unary n,unary i])) =
      if i+1 = 4^Nat.clog 4 (i+1) then tup ((List.range (n/(4*(i+1)))).map (cvqcPrivate9_fourChildrenCode (i+1))) else [] := by
    let s := tup [unary n,unary i]
    have hW' : w s = unary (i+1) := by
      change inc (field 1 s) = _
      rw [show field 1 s = unary i from hF 1 ![unary n,unary i]]
      simp [inc,StringTransducers.rewriteBits,unary,List.replicate_succ]
    change layer (tup [field 0 s,w s,power (w s)]) = _
    rw [show field 0 s = unary n from hF 0 ![unary n,unary i],hW',hp,hl]
  rw [List.flatMap_congr (fun i _ => hRow i)]
  let code (w : ℕ) := tup ((List.range (n/(4*w))).map (cvqcPrivate9_fourChildrenCode w))
  have hSeq (is : List ℕ) :
      is.flatMap (fun i => if i+1 = 4^Nat.clog 4 (i+1) then code (i+1) else []) =
        ((is.map (·+1)).filter (fun w => decide (4^Nat.clog 4 w = w ∧ 4*w ≤ n))).flatMap code := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,ih,List.map_cons,List.filter_cons]
      by_cases he : i+1 = 4^Nat.clog 4 (i+1)
      · by_cases hSize : 4*(i+1) ≤ n
        · have hTest : decide (4^Nat.clog 4 (i+1) = i+1 ∧ 4*(i+1) ≤ n) = true :=
            decide_eq_true ⟨he.symm,hSize⟩
          simp only [if_pos he,if_pos hTest,List.flatMap_cons]
        · have hZero : n/(4*(i+1)) = 0 := Nat.div_eq_of_lt (not_le.mp hSize)
          have hCode : code (i+1) = [] := by simp [code,hZero,tup]
          have hTest : ¬ decide (4^Nat.clog 4 (i+1) = i+1 ∧ 4*(i+1) ≤ n) = true :=
            fun h => hSize (of_decide_eq_true h).2
          simp only [if_pos he,hCode,List.nil_append,if_neg hTest]
      · have hTest : ¬ decide (4^Nat.clog 4 (i+1) = i+1 ∧ 4*(i+1) ≤ n) = true :=
          fun h => he (of_decide_eq_true h).1.symm
        simp only [if_neg he,List.nil_append,if_neg hTest]
  exact hSeq (List.range n)

/-- The complete address schedule of a four-to-one tree is generated in
polynomial time from its unary leaf count. Each row lists its four
current child registers as indices into the selected leaf bank. -/
theorem fourTreeNodeOrder_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth, f (unary (4^depth)) = tup ((fourTreeNodeOrder depth).map fun node =>
      input (fun j : Fin 4 => (node.childLeaf j).val)) := by
  obtain ⟨f,hf,h⟩ := cvqcPrivate9_compiledTreeWidths_polytime
  refine ⟨f,hf,?_⟩
  intro depth
  rw [h,basicTreeWidths_eq,List.flatMap_map]
  simp only [fourTreeNodeOrder,tup,List.flatMap_map,List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  have hCount : 4^depth / (4*4^i.val) = 4^(depth-(i.val+1)) := by
    have hProd : 4^(depth-(i.val+1))*(4*4^i.val) = 4^depth := by
      rw [← pow_succ',← pow_add,Nat.sub_add_cancel i.isLt]
    rw [← hProd,Nat.mul_div_cancel _ (by positivity)]
  rw [hCount,← TicketRows.finRange_values,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  apply congrArg selfDelim
  apply congrArg input
  funext q
  change 4*4^i.val*j.val+q.val*4^i.val = j.val*4^(i.val+1)+q.val*4^i.val
  rw [pow_succ']
  ac_rfl

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationRound


set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer HonestSourceEval UnaryTupleArithmetic

/-- Physical placement of copy `j` at an aligned coordinate. -/
def fourCopyColumn {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient) (i : Fin n) : Fin 4 ↪ Fin ambient :=
  ⟨fun j => place (j,i), fun _ _ h => congrArg Prod.fst (place.injective h)⟩

/-- The report contains copies two, three, and four in copy-major order. -/
def fourCopyReadout {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient) : Fin (3*n) ↪ Fin ambient where
  toFun i := let q := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).symm i; place (q.1.succ,q.2)
  inj' := by
    intro a b h
    apply (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).symm.injective
    have he := place.injective h
    exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst he)) (congrArg (fun q : Fin 4 × Fin n => q.2) he)

private def cvqcPrivate10_distillationCNOTTemplate (rotate : Bool) : Layered 4 :=
  [if rotate then reverseControlsWord else word]

private def cvqcPrivate10_distillationReadTemplate (inX : Bool) : Layered 1 :=
  if inX then [[.h 0]] else []

private def cvqcPrivate10_oneWire {ambient : ℕ} (i : Fin ambient) : Fin 1 ↪ Fin ambient :=
  ⟨fun _ => i,fun a b _ => Subsingleton.elim a b⟩

/-- The aligned CNOT gates execute before the Hadamards that implement
X-basis measurements of the consumed copies. The live copy is unmeasured. -/
def nativeDistillationJobs {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient) :
    List (CircuitTemplate ambient) :=
  (List.ofFn fun i => ⟨4,fourCopyColumn place i,cvqcPrivate10_distillationCNOTTemplate (pattern i)⟩) ++
  (List.ofFn fun i => ⟨1,cvqcPrivate10_oneWire (fourCopyReadout place i),cvqcPrivate10_distillationReadTemplate (measuredPattern pattern i)⟩)

def nativeDistillationRound {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient) : RoundStep ambient where
  inW := []
  circ := singletonLayers ((nativeDistillationJobs pattern place).map CircuitTemplate.instantiated).flatten
  outW := List.ofFn (fourCopyReadout place)

theorem nativeDistillationRound_valid {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient) :
    let s := nativeDistillationRound pattern place
    s.inW.Nodup ∧ s.outW.Nodup ∧ ∀ l ∈ s.circ, LayerOk l := by
  intro s
  refine ⟨List.nodup_nil,?_,?_⟩
  · exact List.nodup_ofFn.mpr (fourCopyReadout place).injective
  · intro l hl
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hl
    simp [LayerOk]

private theorem cvqcPrivate10_templateList_gate_bound {ambient : ℕ} (jobs : List (CircuitTemplate ambient)) (k : ℕ)
    (h : ∀ j ∈ jobs, j.instantiated.flatten.length ≤ k) :
    ((jobs.map CircuitTemplate.instantiated).flatten).flatten.length ≤ jobs.length*k := by
  induction jobs with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.flatten_cons,List.flatten_append,List.length_append,List.length_cons,Nat.succ_mul]
    have hj := h j List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    omega

/-- One node uses exactly three transversal CNOTs per coordinate,
with at most one basis rotation per measured wire. -/
theorem nativeDistillationRound_bounds {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient) :
    (nativeDistillationRound pattern place).circ.flatten.length ≤ 6*n ∧
      (nativeDistillationRound pattern place).outW.length = 3*n := by
  let gates := List.ofFn fun i => (⟨4,fourCopyColumn place i,cvqcPrivate10_distillationCNOTTemplate (pattern i)⟩ : CircuitTemplate ambient)
  let reads := List.ofFn fun i => (⟨1,cvqcPrivate10_oneWire (fourCopyReadout place i),cvqcPrivate10_distillationReadTemplate (measuredPattern pattern i)⟩ :
    CircuitTemplate ambient)
  have hg (j : CircuitTemplate ambient) (hj : j ∈ gates) : j.instantiated.flatten.length ≤ 3 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    cases h : pattern i <;> simp [CircuitTemplate.instantiated,Steane.embedCircuit,cvqcPrivate10_distillationCNOTTemplate,word,reverseControlsWord]
  have hr (j : CircuitTemplate ambient) (hj : j ∈ reads) : j.instantiated.flatten.length ≤ 1 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    cases h : measuredPattern pattern i <;> simp [CircuitTemplate.instantiated,Steane.embedCircuit,cvqcPrivate10_distillationReadTemplate]
  refine ⟨?_,List.length_ofFn⟩
  have hGate : ((gates.map CircuitTemplate.instantiated).flatten).flatten.length ≤ n*3 := by
    simpa only [gates,List.length_ofFn] using cvqcPrivate10_templateList_gate_bound gates 3 hg
  have hRead : ((reads.map CircuitTemplate.instantiated).flatten).flatten.length ≤ 3*n*1 := by
    simpa only [reads,List.length_ofFn] using cvqcPrivate10_templateList_gate_bound reads 1 hr
  change (singletonLayers ((((gates++reads).map CircuitTemplate.instantiated).flatten))).flatten.length ≤ _
  rw [show ∀ c : Layered ambient, (singletonLayers c).flatten = c.flatten from fun c => by
    simpa only [singletonLayers,List.flatMap] using List.flatMap_singleton' c.flatten]
  rw [List.map_append,List.flatten_append,List.flatten_append,List.length_append]
  omega

/-- Public operands for the three transversal CNOTs at each coordinate. -/
def distillationGateColumnWord {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient) : Str :=
  tup (List.ofFn fun i => tup [wireList (List.ofFn (fourCopyColumn place i)),[pattern i]])

/-- Public wire and basis records in the chronological report order. -/
def distillationReadColumnWord {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient) : Str :=
  tup (List.ofFn fun i => tup [unary (fourCopyReadout place i).val,[measuredPattern pattern i]])

private theorem cvqcPrivate10_distillationTemplateChoice_polytime (c : Bool → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ b : Bool, f [b] = c b := by
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => c (w.getD 0 false))
  refine ⟨f,hf,?_⟩
  intro b
  rw [h _ (by simp)]
  rfl

private theorem cvqcPrivate10_gateTemplateRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient),
      f (distillationGateColumnWord pattern place) = tup (List.ofFn fun i =>
        CircuitTemplate.input (⟨4,fourCopyColumn place i,cvqcPrivate10_distillationCNOTTemplate (pattern i)⟩ : CircuitTemplate ambient)) := by
  obtain ⟨pick,hPick,hp⟩ := cvqcPrivate10_distillationTemplateChoice_polytime (encCirc ∘ cvqcPrivate10_distillationCNOTTemplate)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let job (w : Str) := tup [field 0 w,pick (field 1 w)]
  have hJob : PolyTimeComputable job := (hField 0).tup2 (hPick.comp (hField 1))
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hJob)
  refine ⟨f,hf,?_⟩
  intro n ambient pattern place
  let code (i : Fin n) := tup [wireList (List.ofFn (fourCopyColumn place i)),[pattern i]]
  let result (i : Fin n) := CircuitTemplate.input
    (⟨4,fourCopyColumn place i,cvqcPrivate10_distillationCNOTTemplate (pattern i)⟩ : CircuitTemplate ambient)
  have hRow (i : Fin n) : job (code i) = result i := by
    let wires := wireList (List.ofFn (fourCopyColumn place i))
    change tup [field 0 (code i),pick (field 1 (code i))] = _
    rw [show field 0 (code i) = wires from hF 0 ![wires,[pattern i]],
      show field 1 (code i) = [pattern i] from hF 1 ![wires,[pattern i]],hp]
    rfl
  change f (tup (List.ofFn code)) = tup (List.ofFn result)
  rw [h]
  change (List.ofFn code).flatMap (fun w => selfDelim (job w)) = _
  rw [← List.flatMap_map, List.map_ofFn, show job ∘ code = result from funext hRow]
  rfl

private theorem cvqcPrivate10_readTemplateRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient),
      f (distillationReadColumnWord pattern place) = tup (List.ofFn fun i =>
        CircuitTemplate.input (⟨1,cvqcPrivate10_oneWire (fourCopyReadout place i),cvqcPrivate10_distillationReadTemplate (measuredPattern pattern i)⟩ :
          CircuitTemplate ambient)) := by
  obtain ⟨pick,hPick,hp⟩ := cvqcPrivate10_distillationTemplateChoice_polytime (encCirc ∘ cvqcPrivate10_distillationReadTemplate)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let job (w : Str) := tup [selfDelim (field 0 w),pick (field 1 w)]
  have hJob : PolyTimeComputable job := (StringTransducers.selfDelim_polytime.comp (hField 0)).tup2 (hPick.comp (hField 1))
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hJob)
  refine ⟨f,hf,?_⟩
  intro n ambient pattern place
  let code (i : Fin (3*n)) := tup [unary (fourCopyReadout place i).val,[measuredPattern pattern i]]
  let result (i : Fin (3*n)) := CircuitTemplate.input
    (⟨1,cvqcPrivate10_oneWire (fourCopyReadout place i),cvqcPrivate10_distillationReadTemplate (measuredPattern pattern i)⟩ : CircuitTemplate ambient)
  have hRow (i : Fin (3*n)) : job (code i) = result i := by
    let wire := unary (fourCopyReadout place i).val
    let bits := [measuredPattern pattern i]
    change tup [selfDelim (field 0 (code i)),pick (field 1 (code i))] = _
    rw [show field 0 (code i) = wire from hF 0 ![wire,bits],show field 1 (code i) = bits from hF 1 ![wire,bits],hp]
    simp only [result,CircuitTemplate.input,wireList,List.ofFn_succ,List.ofFn_zero,cvqcPrivate10_oneWire,
      Function.comp_def,tup,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  change f (tup (List.ofFn code)) = tup (List.ofFn result)
  rw [h]
  change (List.ofFn code).flatMap (fun w => selfDelim (job w)) = _
  rw [← List.flatMap_map,List.map_ofFn,show job ∘ code = result from funext hRow]
  rfl

/-- Compile the native four-to-one measurement circuit from the same
public column and basis tables that determine its consumed coordinates. -/
theorem nativeDistillationRoundCircuit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient),
      f (tup [distillationGateColumnWord pattern place,distillationReadColumnWord pattern place]) =
        encCirc (nativeDistillationRound pattern place).circ := by
  obtain ⟨gate,hGate,hg⟩ := cvqcPrivate10_gateTemplateRows_polytime
  obtain ⟨read,hRead,hr⟩ := cvqcPrivate10_readTemplateRows_polytime
  obtain ⟨render,hRender,h⟩ := instantiateCircuitTemplates_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  refine ⟨fun w => render (gate (field 0 w) ++ read (field 1 w)),hRender.comp ((hGate.comp (hField 0)).append (hRead.comp (hField 1))),?_⟩
  intro n ambient pattern place
  let a : Fin 2 → Str := ![distillationGateColumnWord pattern place,distillationReadColumnWord pattern place]
  let w := tup (List.ofFn a)
  have h0 : field 0 w = distillationGateColumnWord pattern place := hF 0 a
  have h1 : field 1 w = distillationReadColumnWord pattern place := hF 1 a
  change render (gate (field 0 w) ++ read (field 1 w)) = _
  rw [h0,h1,hg,hr]
  have hWord : tup ((nativeDistillationJobs pattern place).map CircuitTemplate.input) =
      tup (List.ofFn fun i => CircuitTemplate.input
        (⟨4,fourCopyColumn place i,cvqcPrivate10_distillationCNOTTemplate (pattern i)⟩ : CircuitTemplate ambient)) ++
      tup (List.ofFn fun i => CircuitTemplate.input
        (⟨1,cvqcPrivate10_oneWire (fourCopyReadout place i),cvqcPrivate10_distillationReadTemplate (measuredPattern pattern i)⟩ : CircuitTemplate ambient)) := by
    simp only [nativeDistillationJobs,List.map_append,List.map_ofFn,tup,List.flatMap_append,Function.comp_def]
  rw [← hWord,h]
  rfl

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationColumnInput


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.Distillation

open QAlgorithms.Complexity NativeRoundSerializer HonestSourceEval UnaryTupleArithmetic

/-- The public orientation and four physical wire lists used by one
node. The addresses are in the coordinate order of each child register. -/
def distillationColumnInput {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) : Str :=
  tup [unary n,tup (List.ofFn fun i => [pattern i]),
    tup (List.ofFn fun j : Fin 4 => wireList (List.ofFn fun i : Fin n => place (j,i)))]

private theorem cvqcPrivate11_gateColumnsFromInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient),
      f (distillationColumnInput pattern place) = distillationGateColumnWord pattern place := by
  obtain ⟨look,hLook,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose row hRow hR using (fun j : Fin 4 => tupField_polytime j)
  let address (j : Fin 4) (w : Str) := look (tup [pair 1 w,row j (field 2 (pair 0 w))])
  have hAddress (j : Fin 4) : PolyTimeComputable (address j) :=
    hLook.comp ((hPair 1).tup2 ((hRow j).comp ((hField 2).comp (hPair 0))))
  let addresses (w : Str) := tup (List.ofFn fun j => address j w)
  have hAddresses : PolyTimeComputable addresses := by
    have h := tuple_polytime (List.ofFn address) (fun f hf => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      exact hAddress j)
    simpa only [addresses,List.map_ofFn,Function.comp_def] using h
  let basis (w : Str) := look (tup [pair 1 w,field 1 (pair 0 w)])
  have hBasis : PolyTimeComputable basis := hLook.comp ((hPair 1).tup2 ((hField 1).comp (hPair 0)))
  let emit (w : Str) := selfDelim (tup [addresses w,basis w])
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hAddresses.tup2 hBasis)
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let idWord := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hId : PolyTimeComputable idWord := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [idWord w,field 0 w]),hLoop.comp (hId.tup2 (hField 0)),?_⟩
  intro n ambient pattern place
  let choices := List.ofFn (fun i : Fin n => [pattern i])
  let wireRows := List.ofFn fun j : Fin 4 => wireList (List.ofFn fun i : Fin n => place (j,i))
  let a : Fin 3 → Str := ![unary n,tup choices,tup wireRows]
  let inputWord := tup (List.ofFn a)
  have hId' : idWord inputWord = inputWord := by simp [idWord,StringTransducers.rewriteBits]
  have hN : field 0 inputWord = unary n := hF 0 a
  let result (i : Fin n) := tup [wireList (List.ofFn (fourCopyColumn place i)),[pattern i]]
  have he (i : Fin n) : emit (tup [inputWord,unary i.val]) = selfDelim (result i) := by
    let w := tup [inputWord,unary i.val]
    have h0 : pair 0 w = inputWord := hP 0 ![inputWord,unary i.val]
    have h1 : pair 1 w = unary i.val := hP 1 ![inputWord,unary i.val]
    have hChoice : basis w = [pattern i] := by
      change look (tup [pair 1 w,field 1 (pair 0 w)]) = _
      rw [h0,h1,show field 1 inputWord = tup choices from hF 1 a,hl _ _ (by simp [choices])]
      simp [choices]
    have hAddress' (j : Fin 4) : address j w = unary (place (j,i)).val := by
      change look (tup [pair 1 w,row j (field 2 (pair 0 w))]) = _
      rw [h0,h1,show field 2 inputWord = tup wireRows from hF 2 a]
      let wires := ((List.ofFn fun k : Fin n => place (j,k)).map fun k => unary k.val)
      have hw : row j (tup wireRows) = tup wires := hR j (fun k => wireList (List.ofFn fun l : Fin n => place (k,l)))
      rw [hw,hl _ _ (by simp [wires])]
      simp [wires]
    change selfDelim (tup [addresses w,basis w]) = _
    rw [hChoice]
    have hAddr : addresses w = wireList (List.ofFn (fourCopyColumn place i)) := by
      change tup (List.ofFn fun j => address j w) = tup ((List.ofFn (fourCopyColumn place i)).map fun k => unary k.val)
      rw [List.map_ofFn]
      exact congrArg (tup ∘ List.ofFn) (funext hAddress')
    rw [hAddr]
  change loop (tup [idWord inputWord,field 0 inputWord]) = tup (List.ofFn result)
  rw [hId',hN,h,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange n).flatMap (fun i => emit (tup [inputWord,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => he i)]
  simp only [tup,List.ofFn_eq_map,List.flatMap_map]

private theorem cvqcPrivate11_readIndex_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ width i, f (input (![width,i] : Fin 2 → ℕ)) =
      tup [unary (i%width),unary (i/width+1),unary (if i/width = 1 then 1 else 0)] := by
  let q (a : Fin 2 → ℕ) := a 1/a 0
  have hq : HasProgram q := UnaryVariableDivision.div (argument 1) (argument 0)
  let values : Fin 3 → (Fin 2 → ℕ) → ℕ :=
    ![fun a => a 1-(a 0*q a),fun a => q a+1,fun a => if q a < 1 then 0 else if 1 < q a then 0 else 1]
  have hv (j : Fin 3) : HasProgram (values j) := by
    fin_cases j
    · exact sub (argument 1) (mul (argument 0) hq)
    · exact add hq (constant 1)
    · exact ifLt hq (constant 1) (constant 0) (ifLt (constant 1) hq (constant 0) (constant 1))
  obtain ⟨f,hf,h⟩ := repack_polytime values hv
  refine ⟨f,hf,?_⟩
  intro width i
  have hR : i-(width*(i/width)) = i%width := by
    have ht := Nat.mod_add_div i width
    omega
  have hF : (if i/width < 1 then 0 else if 1 < i/width then 0 else 1) = (if i/width = 1 then 1 else 0) := by
    by_cases hEq : i/width = 1
    · simp [hEq]
    · rw [if_neg hEq]
      by_cases hlt : i/width < 1
      · rw [if_pos hlt]
      · rw [if_neg hlt,if_pos (show 1 < i/width by omega)]
  rw [h]
  change tup [unary (i-(width*(i/width))),unary (i/width+1),
    unary (if i/width < 1 then 0 else if 1 < i/width then 0 else 1)] = _
  rw [hR,hF]

private theorem cvqcPrivate11_readColumnsFromGate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient),
      f (tup [unary n,distillationGateColumnWord pattern place]) = distillationReadColumnWord pattern place := by
  obtain ⟨look,hLook,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨index,hIndex,hi⟩ := cvqcPrivate11_readIndex_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose col hCol hC using (fun j : Fin 3 => tupField_polytime j)
  let select (w : Str) := index (tup [pair 0 (pair 0 w),pair 1 w])
  have hSelect : PolyTimeComputable select := hIndex.comp (((hPair 0).comp (hPair 0)).tup2 (hPair 1))
  let column (w : Str) := look (tup [col 0 (select w),pair 1 (pair 0 w)])
  have hColumn : PolyTimeComputable column := hLook.comp (((hCol 0).comp hSelect).tup2 ((hPair 1).comp (hPair 0)))
  let wire (w : Str) := look (tup [col 1 (select w),pair 0 (column w)])
  have hWire : PolyTimeComputable wire := hLook.comp (((hCol 1).comp hSelect).tup2 ((hPair 0).comp hColumn))
  let flip (s : Str) : Str := [if s.length = 2 then !(s.getD 1 false) else s.getD 0 false]
  obtain ⟨basis,hBasis,hb⟩ := FiniteStateReadout.bounded_polytime 2 flip
  let bits (w : Str) := basis (col 2 (select w) ++ pair 1 (column w))
  have hBits : PolyTimeComputable bits := hBasis.comp (((hCol 2).comp hSelect).append ((hPair 1).comp hColumn))
  let emit (w : Str) := selfDelim (tup [wire w,bits w])
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hWire.tup2 hBits)
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let idWord := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hId : PolyTimeComputable idWord := StringTransducers.rewriteBits_polytime ..
  let triple := StringTransducers.rewriteBits [] [] (fun b => [b,b,b])
  have hTriple : PolyTimeComputable triple := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [idWord w,triple (pair 0 w)]),hLoop.comp (hId.tup2 (hTriple.comp (hPair 0))),?_⟩
  intro n ambient pattern place
  let cols := List.ofFn fun i : Fin n => tup [wireList (List.ofFn (fourCopyColumn place i)),[pattern i]]
  let hdr := tup [unary n,tup cols]
  have hId' : idWord hdr = hdr := by simp [idWord,StringTransducers.rewriteBits]
  have hThree : triple (pair 0 hdr) = unary (3*n) := by
    rw [show pair 0 hdr = unary n from hP 0 ![unary n,tup cols]]
    simp only [triple,StringTransducers.rewriteBits,List.nil_append,List.append_nil]
    have hRep (k : ℕ) : (unary k).flatMap (fun b => [b,b,b]) = unary (3*k) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show unary (k+1) = true :: unary k from List.replicate_succ,
          List.flatMap_cons, ih, Nat.mul_succ]
        rfl
    exact hRep n
  let result (i : Fin (3*n)) := tup [unary (fourCopyReadout place i).val,[measuredPattern pattern i]]
  have he (i : Fin (3*n)) : emit (tup [hdr,unary i.val]) = selfDelim (result i) := by
    let w := tup [hdr,unary i.val]
    let q := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).symm i
    let flags : Fin 3 → Str := ![unary q.2.val,unary q.1.succ.val,unary (if q.1 = 1 then 1 else 0)]
    have h0 : pair 0 w = hdr := hP 0 ![hdr,unary i.val]
    have h1 : pair 1 w = unary i.val := hP 1 ![hdr,unary i.val]
    have hSelect' : select w = tup (List.ofFn flags) := by
      change index (tup [pair 0 (pair 0 w),pair 1 w]) = _
      rw [h0,h1,show pair 0 hdr = unary n from hP 0 ![unary n,tup cols]]
      change index (input (![n,i.val] : Fin 2 → ℕ)) = _
      rw [hi]
      have hMid : i.val/n = 1 ↔ q.1 = 1 := by
        change q.1.val = 1 ↔ q.1 = 1
        exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
      change tup [unary q.2.val,unary q.1.succ.val,unary (if i.val/n = 1 then 1 else 0)] =
        tup [unary q.2.val,unary q.1.succ.val,unary (if q.1 = 1 then 1 else 0)]
      by_cases hq : q.1 = 1
      · rw [if_pos (hMid.mpr hq),if_pos hq]
      · rw [if_neg (fun e => hq (hMid.mp e)),if_neg hq]
    have hFlag (j : Fin 3) : col j (select w) = flags j := (congrArg (col j) hSelect').trans (hC j flags)
    let wires := (List.ofFn (fourCopyColumn place q.2)).map (fun a => unary a.val)
    have hColumn' : column w = tup [tup wires,[pattern q.2]] := by
      change look (tup [col 0 (select w),pair 1 (pair 0 w)]) = _
      rw [h0,show col 0 (select w) = unary q.2.val from hFlag 0,
        show pair 1 hdr = tup cols from hP 1 ![unary n,tup cols],hl _ _ (by simp [cols])]
      simp only [cols,List.getElem_ofFn]
      rfl
    have hw : wire w = unary (fourCopyReadout place i).val := by
      change look (tup [col 1 (select w),pair 0 (column w)]) = _
      rw [show col 1 (select w) = unary q.1.succ.val from hFlag 1,hColumn',
        show pair 0 (tup [tup wires,[pattern q.2]]) = tup wires from hP 0 ![tup wires,[pattern q.2]],
        hl _ _ (by simpa [wires] using q.1.succ.isLt)]
      simp only [wires,List.getElem_map,List.getElem_ofFn]
      rfl
    have hBits' : bits w = [measuredPattern pattern i] := by
      change basis (col 2 (select w) ++ pair 1 (column w)) = _
      rw [show col 2 (select w) = unary (if q.1 = 1 then 1 else 0) from hFlag 2,hColumn',
        show pair 1 (tup [tup wires,[pattern q.2]]) = [pattern q.2] from hP 1 ![tup wires,[pattern q.2]]]
      change basis (unary (if q.1 = 1 then 1 else 0) ++ [pattern q.2]) =
        [if q.1 = 1 then !pattern q.2 else pattern q.2]
      by_cases hq : q.1 = 1
      · rw [if_pos hq,if_pos hq,hb _ (by simp [unary])]
        rfl
      · rw [if_neg hq,if_neg hq,hb _ (by simp [unary])]
        rfl
    change selfDelim (tup [wire w,bits w]) = _
    rw [hw,hBits']
  change loop (tup [idWord hdr,triple (pair 0 hdr)]) = tup (List.ofFn result)
  rw [hId',hThree,h,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange (3*n)).flatMap (fun i => emit (tup [hdr,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => he i)]
  simp only [tup,List.ofFn_eq_map,List.flatMap_map]

/-- Compile the circuit and consumed wire list directly from the public
ordered child registers and per-coordinate CNOT orientation. -/
theorem nativeDistillationEvalCircuit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient),
      f (tup [unary ambient,distillationColumnInput pattern place]) =
        (⟨ambient,(nativeDistillationRound pattern place).circ,(nativeDistillationRound pattern place).outW⟩ :
          EvalCircuit).encode := by
  obtain ⟨gate,hGate,hg⟩ := cvqcPrivate11_gateColumnsFromInput_polytime
  obtain ⟨read,hRead,hr⟩ := cvqcPrivate11_readColumnsFromGate_polytime
  obtain ⟨circuit,hCircuit,hc⟩ := nativeDistillationRoundCircuit_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨width,hWidth,hw⟩ := tupField_polytime (0 : Fin 3)
  let gateWord := gate ∘ pair 1
  have hGateWord : PolyTimeComputable gateWord := hGate.comp (hPair 1)
  let readWord (w : Str) := read (tup [width (pair 1 w),gateWord w])
  have hReadWord : PolyTimeComputable readWord := hRead.comp (((hWidth.comp (hPair 1))).tup2 hGateWord)
  let circ (w : Str) := circuit (tup [gateWord w,readWord w])
  have hCirc : PolyTimeComputable circ := hCircuit.comp (hGateWord.tup2 hReadWord)
  obtain ⟨reports,hReports,hRep⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp (hPair 0))
  let outs := reports ∘ readWord
  have hOuts : PolyTimeComputable outs := hReports.comp hReadWord
  refine ⟨fun w => tup [pair 0 w,circ w,outs w],?_,?_⟩
  · apply tuple_polytime [pair 0,circ,outs]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hPair 0
    · exact hCirc
    · exact hOuts
  intro n ambient pattern place
  let cols := distillationColumnInput pattern place
  let w := tup [unary ambient,cols]
  have h1 : pair 1 w = cols := hP 1 ![unary ambient,cols]
  have hGate' : gateWord w = distillationGateColumnWord pattern place := by
    change gate (pair 1 w) = _
    rw [h1,hg]
  have hRead' : readWord w = distillationReadColumnWord pattern place := by
    change read (tup [width (pair 1 w),gateWord w]) = _
    rw [h1,hGate',show width cols = unary n from hw ![unary n,
      tup (List.ofFn fun i : Fin n => [pattern i]),
      tup (List.ofFn fun j : Fin 4 => wireList (List.ofFn fun i : Fin n => place (j,i)))],hr]
  have hCirc' : circ w = encCirc (nativeDistillationRound pattern place).circ := by
    change circuit (tup [gateWord w,readWord w]) = _
    rw [hGate',hRead',hc]
  have hOut : outs w = wireList (nativeDistillationRound pattern place).outW := by
    let rows (i : Fin (3*n)) := tup [unary (fourCopyReadout place i).val,[measuredPattern pattern i]]
    change reports (readWord w) = _
    rw [hRead']
    change reports (tup (List.ofFn rows)) = _
    rw [hRep]
    change (List.ofFn rows).flatMap (fun r => selfDelim (pair 0 r)) =
      tup ((List.ofFn (fourCopyReadout place)).map fun a => unary a.val)
    have hp (i : Fin (3*n)) : pair 0 (rows i) = unary (fourCopyReadout place i).val :=
      hP 0 ![unary (fourCopyReadout place i).val,[measuredPattern pattern i]]
    simp only [List.ofFn_eq_map,List.flatMap_map,List.map_map,tup,Function.comp_def,hp]
  change tup [pair 0 w,circ w,outs w] = _
  rw [show pair 0 w = unary ambient from hP 0 ![unary ambient,cols],hCirc',hOut]
  rfl

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationTreePlacement


set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms.Complexity

/-- The authenticated leaf addressing plan places all live and consumed
registers directly on their original selected physical wires. -/
def FourTreeNode.placement {depth width ambient : ℕ} (node : FourTreeNode depth)
    (leaves : Fin (4^depth) × Fin width ↪ Fin ambient) : Fin 4 × Fin width ↪ Fin ambient where
  toFun q := leaves (node.childLeaf q.1,q.2)
  inj' := by
    intro a b he
    have h := leaves.injective he
    exact Prod.ext (node.childLeaf.injective (congrArg Prod.fst h))
      (congrArg (fun q : Fin (4^depth) × Fin width => q.2) h)

/-- The physical base round for one node takes its four children from the
correct active subtrees, without allocating new quantum registers. -/
def FourTreeNode.roundStep {depth width ambient : ℕ} (node : FourTreeNode depth)
    (pattern : Fin width → Bool) (leaves : Fin (4^depth) × Fin width ↪ Fin ambient) : RoundStep ambient :=
  nativeDistillationRound pattern (node.placement leaves)

theorem FourTreeNode.roundStep_valid {depth width ambient : ℕ} (node : FourTreeNode depth)
    (pattern : Fin width → Bool) (leaves : Fin (4^depth) × Fin width ↪ Fin ambient) :
    let s := node.roundStep pattern leaves
    s.inW.Nodup ∧ s.outW.Nodup ∧ ∀ l ∈ s.circ,LayerOk l :=
  nativeDistillationRound_valid pattern (node.placement leaves)

/-- Every physical word consumed at a higher node is exactly a surviving
word of an earlier node at the immediately preceding height. -/
theorem FourTreeNode.childPlacement_root {depth width ambient : ℕ} (node : FourTreeNode depth)
    (leaves : Fin (4^depth) × Fin width ↪ Fin ambient) (child : Fin 4) (hLevel : 0 < node.1.val) :
    ∃ prior : FourTreeNode depth, prior.1.val+1 = node.1.val ∧
      ∀ i : Fin width, prior.placement leaves (0,i) = node.placement leaves (child,i) := by
  obtain ⟨prior,hh,he⟩ := fourTreeChild_root node child hLevel
  refine ⟨prior,hh,fun i => ?_⟩
  exact congrArg (fun leaf => leaves (leaf,i)) he

/-- The root, when it exists, keeps the very first selected leaf. -/
theorem FourTreeNode.root_leaf_zero {depth : ℕ} (node : FourTreeNode depth) (hRoot : node.1.val+1 = depth) :
    (node.childLeaf 0).val = 0 := by
  have hCount : 4^(depth-(node.1.val+1)) = 1 := by rw [hRoot,Nat.sub_self,pow_zero]
  have hBound : node.2.val < 1 := node.2.isLt.trans_le hCount.le
  have hNode : node.2.val = 0 := by omega
  change node.2.val*4^(node.1.val+1)+0*4^node.1.val = _
  simp [hNode]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationTreeEval


set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.Distillation

open QAlgorithms.Complexity NativeRoundSerializer HonestSourceEval UnaryTupleArithmetic

/-- The ordered wire bank and public measurement orientation of the original
selected leaves. Only the public wire table is used to build the commands. -/
def distillationTreeEvalInput {depth n ambient : ℕ} (pattern : Fin n → Bool)
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) : Str :=
  tup [unary ambient,unary n,unary (4^depth),tup (List.ofFn fun i => [pattern i]),
    tup (List.ofFn fun j : Fin (4^depth) => wireList (List.ofFn fun i : Fin n => leaves (j,i)))]

def FourTreeNode.evalCircuit {depth n ambient : ℕ} (node : FourTreeNode depth)
    (pattern : Fin n → Bool) (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) : EvalCircuit :=
  ⟨ambient,(node.roundStep pattern leaves).circ,(node.roundStep pattern leaves).outW⟩

private theorem cvqcPrivate13_distillationTreeEvalNode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth n ambient : ℕ} (pattern : Fin n → Bool) (leaves : Fin (4^depth) × Fin n ↪ Fin ambient)
      (node : FourTreeNode depth),
      f (tup [distillationTreeEvalInput pattern leaves,input (fun j : Fin 4 => (node.childLeaf j).val)]) =
        (node.evalCircuit pattern leaves).encode := by
  obtain ⟨compile,hCompile,hc⟩ := nativeDistillationEvalCircuit_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose child hChild hC using (fun j : Fin 4 => tupField_polytime j)
  let wires (j : Fin 4) (w : Str) := lookup (tup [child j (pair 1 w),field 4 (pair 0 w)])
  have hWires (j : Fin 4) : PolyTimeComputable (wires j) :=
    hLookup.comp (((hChild j).comp (hPair 1)).tup2 ((hField 4).comp (hPair 0)))
  let children (w : Str) := tup (List.ofFn fun j => wires j w)
  have hChildren : PolyTimeComputable children := by
    have h := tuple_polytime (List.ofFn wires) (fun f hf => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      exact hWires j)
    simpa only [children,List.map_ofFn,Function.comp_def] using h
  let width := field 1 ∘ pair 0
  let orientation := field 3 ∘ pair 0
  let args (w : Str) := tup [width w,orientation w,children w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [width,orientation,children]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hField 1).comp (hPair 0)
    · exact (hField 3).comp (hPair 0)
    · exact hChildren
  refine ⟨fun w => compile (tup [field 0 (pair 0 w),args w]),
    hCompile.comp (((hField 0).comp (hPair 0)).tup2 hArgs),?_⟩
  intro depth n ambient pattern leaves node
  let cols := tup (List.ofFn fun i : Fin n => [pattern i])
  let rows := List.ofFn fun j : Fin (4^depth) => wireList (List.ofFn fun i : Fin n => leaves (j,i))
  let a : Fin 5 → Str := ![unary ambient,unary n,unary (4^depth),cols,tup rows]
  let hdr := tup (List.ofFn a)
  let indexes := fun j : Fin 4 => unary (node.childLeaf j).val
  let query := tup (List.ofFn indexes)
  let w := tup [hdr,query]
  have h0 : pair 0 w = hdr := hP 0 ![hdr,query]
  have h1 : pair 1 w = query := hP 1 ![hdr,query]
  have hWire (j : Fin 4) : wires j w = wireList (List.ofFn fun i : Fin n => node.placement leaves (j,i)) := by
    change lookup (tup [child j (pair 1 w),field 4 (pair 0 w)]) = _
    have hBound : (node.childLeaf j).val < rows.length := by simp [rows]
    rw [h0,h1,show field 4 hdr = tup rows from hF 4 a,
      show child j query = unary (node.childLeaf j).val from hC j indexes,
      hl _ _ hBound]
    change (List.ofFn fun j : Fin (4^depth) => wireList (List.ofFn fun i : Fin n => leaves (j,i)))[_] = _
    rw [List.getElem_ofFn]
    rfl
  have hWidths : width w = unary n := (congrArg (field 1) h0).trans (hF 1 a)
  have hOrientation : orientation w = cols := (congrArg (field 3) h0).trans (hF 3 a)
  have hArgs' : args w = distillationColumnInput pattern (node.placement leaves) := by
    change tup [width w,orientation w,tup (List.ofFn fun j => wires j w)] = _
    rw [hWidths,hOrientation,show (fun j => wires j w) =
      (fun j => wireList (List.ofFn fun i : Fin n => node.placement leaves (j,i))) from funext hWire]
    rfl
  change compile (tup [field 0 (pair 0 w),args w]) = _
  rw [h0,show field 0 hdr = unary ambient from hF 0 a,hArgs',hc]
  rfl

/-- Generate the full chronological table of physical circuits for a
complete four-to-one tree. -/
theorem nativeDistillationTreeEvals_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth n ambient : ℕ} (pattern : Fin n → Bool) (leaves : Fin (4^depth) × Fin n ↪ Fin ambient),
      f (distillationTreeEvalInput pattern leaves) =
        tup ((fourTreeNodeOrder depth).map fun node => (node.evalCircuit pattern leaves).encode) := by
  obtain ⟨one,hOne,ho⟩ := cvqcPrivate13_distillationTreeEvalNode_polytime
  obtain ⟨order,hOrder,hs⟩ := fourTreeNodeOrder_polytime
  obtain ⟨count,hCount,hn⟩ := tupField_polytime (2 : Fin 5)
  obtain ⟨share,hShare,hb⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨emit,hEmit,he⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hOne)
  have hID : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => emit (share (selfDelim w ++ order (count w))),hEmit.comp
    (hShare.comp ((StringTransducers.selfDelim_polytime.comp hID).append (hOrder.comp hCount))),?_⟩
  intro depth n ambient pattern leaves
  let w := distillationTreeEvalInput pattern leaves
  let nodes := fourTreeNodeOrder depth
  let query (node : FourTreeNode depth) := input (fun j : Fin 4 => (node.childLeaf j).val)
  have hw : count w = unary (4^depth) := hn ![unary ambient,unary n,unary (4^depth),
    tup (List.ofFn fun i : Fin n => [pattern i]),
    tup (List.ofFn fun j : Fin (4^depth) => wireList (List.ofFn fun i : Fin n => leaves (j,i)))]
  change emit (share (selfDelim w ++ order (count w))) = _
  rw [hw,hs,hb,he,List.flatMap_map,List.flatMap_map]
  change nodes.flatMap (fun node => selfDelim (one (tup [w,query node]))) = _
  rw [List.flatMap_congr (fun node _ => congrArg selfDelim (ho pattern leaves node))]
  simp only [nodes,tup,List.flatMap_map]

/-- Fixed-width interpreter bytes carrying one exact physical tree node. -/
def FourTreeNode.program {depth n ambient : ℕ} (node : FourTreeNode depth)
    (pattern : Fin n → Bool) (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (gates reports : ℕ) : Str :=
  NativeProgramEncoding.evalProgram ambient gates reports (node.evalCircuit pattern leaves) (Nat.le_refl ambient)

/-- Convert the chronological table into padded public gate and report
programs on the full original core. Every report wire appears in the same
position as in the strict verifier's raw report input. -/
theorem nativeDistillationTreeEvalPrograms_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth n ambient : ℕ} (pattern : Fin n → Bool) (leaves : Fin (4^depth) × Fin n ↪ Fin ambient)
      (gates reports : ℕ), 6*n ≤ gates → 3*n ≤ reports →
      f (tup [unary gates,unary reports,distillationTreeEvalInput pattern leaves]) =
        tup ((fourTreeNodeOrder depth).map fun node => node.program pattern leaves gates reports) := by
  obtain ⟨evals,hEvals,he⟩ := nativeDistillationTreeEvals_polytime
  obtain ⟨encode,hEncode,hn⟩ := NativeProgramEncoding.evalProgram_polytime
  obtain ⟨share,hShare,hb⟩ := TupleSharedHeader.prependHeader_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  obtain ⟨ambient,hAmbient,ha⟩ := tupField_polytime (0 : Fin 5)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let code (w : Str) := encode (pair 0 w ++ selfDelim (pair 1 w))
  have hCode : PolyTimeComputable code :=
    hEncode.comp ((hPair 0).append (StringTransducers.selfDelim_polytime.comp (hPair 1)))
  obtain ⟨compile,hCompile,hc⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hCode)
  let header (w : Str) := tup [ambient (field 2 w),field 0 w,field 1 w]
  have hHdr : PolyTimeComputable header := by
    apply tuple_polytime [ambient ∘ field 2,field 0,field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hAmbient.comp (hField 2)
    · exact hField 0
    · exact hField 1
  refine ⟨fun w => compile (share (selfDelim (header w) ++ evals (field 2 w))),
    hCompile.comp (hShare.comp ((StringTransducers.selfDelim_polytime.comp hHdr).append
      (hEvals.comp (hField 2)))),?_⟩
  intro depth n capacity pattern leaves gates reports hGate hRead
  let table := distillationTreeEvalInput pattern leaves
  let w := tup [unary gates,unary reports,table]
  let hdr := tup [unary capacity,unary gates,unary reports]
  let nodes := fourTreeNodeOrder depth
  have hTable : field 2 w = table := hF 2 ![unary gates,unary reports,table]
  have hAmbient' : ambient table = unary capacity := ha ![unary capacity,unary n,unary (4^depth),
    tup (List.ofFn fun i : Fin n => [pattern i]),
    tup (List.ofFn fun j : Fin (4^depth) => wireList (List.ofFn fun i : Fin n => leaves (j,i)))]
  have hh : header w = hdr := by
    change tup [ambient (field 2 w),field 0 w,field 1 w] = _
    rw [hTable,hAmbient',show field 0 w = unary gates from hF 0 ![unary gates,unary reports,table],
      show field 1 w = unary reports from hF 1 ![unary gates,unary reports,table]]
  have hAt (node : FourTreeNode depth) : code (tup [hdr,(node.evalCircuit pattern leaves).encode]) =
      node.program pattern leaves gates reports := by
    let E := node.evalCircuit pattern leaves
    let p := tup [hdr,E.encode]
    change encode (pair 0 p ++ selfDelim (pair 1 p)) = _
    rw [show pair 0 p = hdr from hP 0 ![hdr,E.encode],show pair 1 p = E.encode from hP 1 ![hdr,E.encode]]
    have hArgs : hdr ++ selfDelim E.encode = tup [unary capacity,unary gates,unary reports,E.encode] := by
      simp [hdr,tup,List.append_assoc]
    rw [hArgs]
    exact hn capacity gates reports E (Nat.le_refl capacity)
      ((nativeDistillationRound_bounds pattern (node.placement leaves)).1.trans hGate)
      ((nativeDistillationRound_bounds pattern (node.placement leaves)).2.le.trans hRead)
  change compile (share (selfDelim (header w) ++ evals (field 2 w))) = _
  rw [hh,hTable,he,hb,hc,List.flatMap_map,List.flatMap_map]
  change nodes.flatMap (fun node => selfDelim (code (tup [hdr,(node.evalCircuit pattern leaves).encode]))) = _
  rw [List.flatMap_congr (fun node _ => congrArg selfDelim (hAt node))]
  simp only [nodes,tup,List.flatMap_map]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveEffect


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix ComplexOrder MatrixOrder

noncomputable section

private def cvqcPrivate14_classicalIdentity (I : Type*) : Matrix I I ℂ :=
  letI : DecidableEq I := Classical.decEq I
  1

/-- The literal native response projected onto one original raw reply. -/
def answerOperator {n : ℕ} (s : RoundStep n) (msg : Str) (a : Qubits s.outW.length) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  reportRows (s.responseMatrix msg) (fun x => decide ((fun i => x (s.outW.get i)) = a))

theorem answerOperator_apply {n : ℕ} (s : RoundStep n) (msg : Str) (a : Qubits s.outW.length)
    (ψ : QState n) :
    answerOperator s msg a *ᵥ ψ = project s.outW a (runLayered s.circ (loadX s.inW (padEnc msg) ψ)) := by
  funext x
  unfold answerOperator
  rw [reportRows_mulVec, s.responseMatrix_mulVec]
  simp only [decide_eq_true_eq, project]
  apply if_congr _ rfl rfl
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

private theorem cvqcPrivate14_answerOperator_complete {n : ℕ} (s : RoundStep n) (msg : Str) :
    (∑ a, (answerOperator s msg a)ᴴ * answerOperator s msg a) = cvqcPrivate14_classicalIdentity (Qubits n) := by
  have hu : (s.responseMatrix msg)ᴴ * s.responseMatrix msg = cvqcPrivate14_classicalIdentity (Qubits n) := by
    rw [s.responseMatrix_unitary msg]
    ext x y
    by_cases h : x = y <;> simp [cvqcPrivate14_classicalIdentity, Matrix.one_apply, h]
  rw [← hu]
  ext u v
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  let a : Qubits s.outW.length := fun i => x (s.outW.get i)
  rw [Finset.sum_eq_single a]
  · simp [answerOperator, reportRows, a]
  · intro b _ hb
    have hb' : (fun i => x (s.outW.get i)) ≠ b := Ne.symm hb
    simp only [answerOperator, reportRows, Matrix.of_apply, hb', decide_false, Bool.false_eq_true,
      if_false, star_zero, zero_mul]
  · simp

/-- Summing all raw reply effects preserves the incoming mass. -/
theorem answerOperator_gram {n : ℕ} (s : RoundStep n) (msg : Str) :
    (∑ a, (answerOperator s msg a)ᴴ * answerOperator s msg a) =
      (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
  rw [cvqcPrivate14_answerOperator_complete]
  ext x y
  by_cases h : x = y <;> simp [cvqcPrivate14_classicalIdentity, Matrix.one_apply,h]

/-- Pull the final Boolean judgment of an adaptive native continuation back
to its incoming data register. Each summand must use the same literal
report that updates the classical transcript. -/
def adaptiveEffect (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool) :
    ℕ → ℕ → Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ
  | _, 0, tr => if accept tr then cvqcPrivate14_classicalIdentity (Qubits P.n) else 0
  | i, k + 1, tr =>
      let msg := next tr
      match P.steps[i]? with
      | none => adaptiveEffect P next accept (i + 1) k (tr ++ [(msg, [])])
      | some s => ∑ a : Qubits s.outW.length,
          (answerOperator s msg a)ᴴ *
            adaptiveEffect P next accept (i + 1) k (tr ++ [(msg, List.ofFn a)]) * answerOperator s msg a

theorem adaptiveEffect_bounded (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) : IndependentEnsembleHybrid.IsEffect (adaptiveEffect P next accept i k tr) := by
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  induction k generalizing i tr with
  | zero =>
    cases h : accept tr with
    | false =>
      simp only [adaptiveEffect, h, Bool.false_eq_true, if_false]
      exact ⟨Matrix.PosSemidef.zero, by simpa only [sub_zero] using Matrix.PosSemidef.one⟩
    | true =>
      simp only [adaptiveEffect, h, if_true]
      change IndependentEnsembleHybrid.IsEffect (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)
      exact ⟨Matrix.PosSemidef.one, by simpa only [sub_self] using Matrix.PosSemidef.zero⟩
  | succ k ih =>
    rw [adaptiveEffect]
    cases hs : P.steps[i]? with
    | none => exact ih _ _
    | some s =>
      let msg := next tr
      let E (a : Qubits s.outW.length) := adaptiveEffect P next accept (i + 1) k (tr ++ [(msg, List.ofFn a)])
      let K := answerOperator s msg
      have hE (a : Qubits s.outW.length) : IndependentEnsembleHybrid.IsEffect (E a) := ih _ _
      change IndependentEnsembleHybrid.IsEffect (∑ a, (K a)ᴴ * E a * K a)
      refine ⟨Matrix.posSemidef_sum _ fun a _ => (hE a).1.conjTranspose_mul_mul_same _, ?_⟩
      have hEq : cvqcPrivate14_classicalIdentity (Qubits P.n) - (∑ a, (K a)ᴴ * E a * K a) =
          ∑ a, ((K a)ᴴ * K a - (K a)ᴴ * E a * K a) := by
        rw [Finset.sum_sub_distrib]
        exact congrArg (fun T => T - _) (cvqcPrivate14_answerOperator_complete s msg).symm
      change (cvqcPrivate14_classicalIdentity (Qubits P.n) - (∑ a, (K a)ᴴ * E a * K a)).PosSemidef
      rw [hEq]
      apply Matrix.posSemidef_sum
      intro a _
      have ha := (hE a).2.conjTranspose_mul_mul_same (K a)
      change ((K a)ᴴ * ((1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) - E a) * K a).PosSemidef at ha
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at ha
      exact ha

private theorem cvqcPrivate14_quad_pullback {I : Type*} [Fintype I] (K E : Matrix I I ℂ) (ψ : I → ℂ) :
    quad (Kᴴ * E * K) ψ = quad E (K *ᵥ ψ) := by
  unfold quad
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

private theorem cvqcPrivate14_quad_sum_real {I R : Type*} [Fintype I] [Fintype R]
    (E : R → Matrix I I ℂ) (ψ : I → ℂ) :
    (quad (∑ a, E a) ψ).re = ∑ a, (quad (E a) ψ).re := by
  simp only [quad, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

private theorem cvqcPrivate14_quad_one_real {I : Type*} [Fintype I] [DecidableEq I] (ψ : I → ℂ) :
    (quad 1 ψ).re = bornWeight ψ := by
  simp only [quad, Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum, bornWeight,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

private theorem cvqcPrivate14_zero_coin_sum (w : ℝ) : (∑ _ : Qubits 0, w) = w := by simp

/-- The continuation effect agrees with the actual adaptive sequential
prover, without dephasing any quantum data beyond the literal reports. -/
theorem runFrom_eq_adaptiveEffect (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (party next accept) P (some [true]) i k tr ψ =
      (quad (adaptiveEffect P next accept i k tr) ψ).re := by
  induction k generalizing i tr ψ with
  | zero =>
    cases h : accept tr with
    | false => simp [runFrom, adaptiveEffect, party, h, quad]
    | true =>
      let _ : DecidableEq (Qubits P.n) := Classical.decEq _
      simpa only [runFrom, adaptiveEffect, party, h, if_true, mul_one, bornWeight, cvqcPrivate14_classicalIdentity] using
        (cvqcPrivate14_quad_one_real ψ).symm
  | succ k ih =>
    let f (w : Str) (φ : QState P.n) :=
      runFrom (party next accept) P (some [true]) (i + 1) k (tr ++ [(next tr, w)]) φ
    change ((2 : ℝ) ^ (0 : ℕ))⁻¹ * (∑ _ : Qubits 0, match P.steps[i]? with
      | none => f [] ψ
      | some s => ∑ a : Qubits s.outW.length, f (List.ofFn a)
          (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) ψ)))) = _
    simp only [pow_zero, inv_one, one_mul, cvqcPrivate14_zero_coin_sum, adaptiveEffect]
    cases hs : P.steps[i]? with
    | none => exact ih _ _ _
    | some s =>
      rw [cvqcPrivate14_quad_sum_real]
      apply Finset.sum_congr rfl
      intro a _
      rw [cvqcPrivate14_quad_pullback, answerOperator_apply]
      exact ih _ _ _

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationHonestNodeTransport


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker

private abbrev cvqcPrivate15_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate15_Copies (n : ℕ) := Fin 4 → cvqcPrivate15_Word n
private abbrev cvqcPrivate15_Key (n : ℕ) := cvqcPrivate15_Word n × cvqcPrivate15_Word n
private abbrev cvqcPrivate15_WMat (n : ℕ) := Matrix (cvqcPrivate15_Word n) (cvqcPrivate15_Word n) ℂ

private def cvqcPrivate15_ordinaryControlEquiv (n : ℕ) : Equiv.Perm (cvqcPrivate15_Copies n) where
  toFun := transversalBackward
  invFun := propagateXLabels
  left_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackward, propagateXLabels] <;> ring_nf
    all_goals simp [show (2 : ZMod 2) = 0 by decide]
  right_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackward, propagateXLabels] <;> ring_nf
    all_goals simp [show (2 : ZMod 2) = 0 by decide]

theorem wordHadamard_adjoint (n : ℕ) : (wordHadamard n)ᴴ = wordHadamard n := by
  ext x y
  change star (plusTrapAmplitude n * PauliBinary.sign (y ⬝ᵥ x)) =
    plusTrapAmplitude n * PauliBinary.sign (x ⬝ᵥ y)
  rw [dotProduct_comm y x, star_mul]
  obtain h | h := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (x ⬝ᵥ y)
  all_goals simp [h, plusTrapAmplitude]

theorem measurementBank_adjoint {n : ℕ} (A : Fin 4 → cvqcPrivate15_WMat n) :
    (measurementBank A)ᴴ = measurementBank fun j => (A j)ᴴ := by
  ext x y
  change star (∏ j, A j (y j) (x j)) = ∏ j, star (A j (y j) (x j))
  exact map_prod (starRingEnd ℂ) _ _

theorem measurementBank_id {n : ℕ} :
    measurementBank (fun _ : Fin 4 => (1 : cvqcPrivate15_WMat n)) = 1 := by
  ext x y
  change (∏ j : Fin 4, (1 : cvqcPrivate15_WMat n) (x j) (y j)) = (1 : Matrix (cvqcPrivate15_Copies n) (cvqcPrivate15_Copies n) ℂ) x y
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one,
    Finset.mem_univ]
  exact if_congr (show (∀ j, True → x j = y j) ↔ x = y from
    ⟨fun h => funext fun j => h j trivial, fun h j _ => congrFun h j⟩) rfl rfl

private noncomputable def cvqcPrivate15_commonMeasurement (n : ℕ) : Matrix (cvqcPrivate15_Copies n) (cvqcPrivate15_Copies n) ℂ :=
  measurementBank ![1, 1, wordHadamard n, 1]

private theorem cvqcPrivate15_commonMeasurement_isometry (n : ℕ) :
    (cvqcPrivate15_commonMeasurement n)ᴴ * cvqcPrivate15_commonMeasurement n = 1 := by
  unfold cvqcPrivate15_commonMeasurement
  rw [measurementBank_adjoint, measurementBank_mul, ← measurementBank_id]
  congr 1
  funext j
  fin_cases j <;> simp [wordHadamard_adjoint, wordHadamard_sq]

noncomputable def commonNodeBank (n : ℕ) : Matrix (cvqcPrivate15_Copies n) (cvqcPrivate15_Copies n) ℂ :=
  cvqcPrivate15_commonMeasurement n * (cvqcPrivate15_ordinaryControlEquiv n).permMatrix ℂ

theorem commonNodeBank_isometry (n : ℕ) :
    (commonNodeBank n)ᴴ * commonNodeBank n = 1 := by
  let C := (cvqcPrivate15_ordinaryControlEquiv n).permMatrix ℂ
  change (cvqcPrivate15_commonMeasurement n * C)ᴴ * (cvqcPrivate15_commonMeasurement n * C) = _
  calc
    _ = Cᴴ * ((cvqcPrivate15_commonMeasurement n)ᴴ * cvqcPrivate15_commonMeasurement n) * C := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [cvqcPrivate15_commonMeasurement_isometry, Matrix.mul_one]
      change ((cvqcPrivate15_ordinaryControlEquiv n).permMatrix ℂ)ᴴ * (cvqcPrivate15_ordinaryControlEquiv n).permMatrix ℂ = _
      rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private theorem cvqcPrivate15_trapJoin_inverse {n : ℕ} (x : cvqcPrivate15_Word (3 * n)) : trapJoin (trapBlock x) = x := by
  funext i
  change x (finProdFinEquiv (finProdFinEquiv.symm i)) = x i
  rw [Equiv.apply_symm_apply]

/-- Exact basis split of the three measured copies, survivor, and arbitrary
spectator system for one ordinary CSS-frame node. -/
def commonNodeCoordinates (n : ℕ) (S : Type*) : cvqcPrivate15_Word (3 * n) × (cvqcPrivate15_Word n × S) ≃ cvqcPrivate15_Copies n × S where
  toFun x := (Fin.cons x.2.1 (trapBlock x.1), x.2.2)
  invFun x := (trapJoin (Fin.tail x.1), (x.1 0, x.2))
  left_inv x := by
    apply Prod.ext
    · exact cvqcPrivate15_trapJoin_inverse x.1
    · rfl
  right_inv x := by
    apply Prod.ext
    · change Fin.cons (x.1 0) (trapBlock (trapJoin (Fin.tail x.1))) = x.1
      have h : trapBlock (trapJoin (Fin.tail x.1)) = Fin.tail x.1 :=
        funext (trapBlock_trapJoin (Fin.tail x.1))
      rw [h, Fin.cons_self_tail]
    · rfl

/-- Honest CNOTs and physical basis changes before projection, in measured-word
first order. This matrix acts trivially on the entire spectator register. -/
noncomputable def commonNodeTransport (n : ℕ) (S : Type*) [DecidableEq S] :
    Matrix (cvqcPrivate15_Word (3 * n) × (cvqcPrivate15_Word n × S)) (cvqcPrivate15_Copies n × S) ℂ :=
  (commonNodeBank n ⊗ₖ (1 : Matrix S S ℂ)).submatrix (commonNodeCoordinates n S) id

theorem commonNodeTransport_isometry (n : ℕ) (S : Type*) [DecidableEq S] [Fintype S] :
    (commonNodeTransport n S)ᴴ * commonNodeTransport n S = 1 := by
  let A := commonNodeBank n ⊗ₖ (1 : Matrix S S ℂ)
  let e := commonNodeCoordinates n S
  change (A.submatrix e id)ᴴ * A.submatrix e id = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ id e id]
  dsimp only [A]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    commonNodeBank_isometry, Matrix.one_mul, Matrix.one_kronecker_one]
  rfl

/-- The honest matrix evaluates to the raw physical CSS measurement amplitude
even when the four active copies are entangled with the untouched system. -/
theorem commonNodeTransport_apply {n : ℕ} {S : Type*} [DecidableEq S] [Fintype S]
    (ψ : cvqcPrivate15_Copies n × S → ℂ) (r : cvqcPrivate15_Word (3 * n)) (u : cvqcPrivate15_Word n) (s : S) :
    (commonNodeTransport n S *ᵥ ψ) (r, (u, s)) =
      rawCSSBasis (fun x => ψ (transversalBackward x, s)) u (trapBlock r) := by
  change (∑ x : cvqcPrivate15_Copies n × S, commonNodeBank n (Fin.cons u (trapBlock r)) x.1 *
      ((1 : Matrix S S ℂ) s x.2) * ψ x) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Fintype.sum_ite_eq]
  change (commonNodeBank n *ᵥ (fun x => ψ (x, s))) (Fin.cons u (trapBlock r)) = _
  unfold commonNodeBank
  rw [← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  exact measurementBank_second_report _ u (trapBlock r)

/-- Extract the consumed pad coordinates in the actual Z/X/Z word basis. -/
def commonMeasuredKey {n : ℕ} (k : cvqcPrivate15_Copies n × cvqcPrivate15_Copies n) : cvqcPrivate15_Key (3 * n) :=
  (trapJoin ![k.1 1, k.2 2, k.1 3], trapJoin ![k.2 1, k.1 2, k.2 3])

private theorem cvqcPrivate15_rawCSSBasis_scale {n : ℕ} (ψ : cvqcPrivate15_Copies n → ℂ) (c : ℂ)
    (u : cvqcPrivate15_Word n) (r : Fin 3 → cvqcPrivate15_Word n) :
    rawCSSBasis (fun x => c * ψ x) u r = c * rawCSSBasis ψ u r := by
  unfold rawCSSBasis binaryWalsh
  have h (x : cvqcPrivate15_Word n) :
      PauliBinary.sign (r 1 ⬝ᵥ x) * (c * ψ (Fin.cons u (Function.update r 1 x))) =
        c * (PauliBinary.sign (r 1 ⬝ᵥ x) * ψ (Fin.cons u (Function.update r 1 x))) := by ring
  simp only [h, ← Finset.mul_sum]
  ring

/-- The full incoming pad separates into the outgoing uniform live pad and
the actual measured-basis word pad. The scalar is precisely the Hadamard
conjugation sign due to the fixed order of the two Pauli factors. -/
theorem rawCSSBasis_full_pad {n : ℕ} (k : cvqcPrivate15_Copies n × cvqcPrivate15_Copies n) (ψ : cvqcPrivate15_Copies n → ℂ)
    (u : cvqcPrivate15_Word n) (r : Fin 3 → cvqcPrivate15_Word n) :
    let q := commonMeasuredKey k
    rawCSSBasis (pauliCopies k.1 k.2 ψ) u r =
      measuredPauliFrameSign q *
        (PauliBinary.sign (q.2 ⬝ᵥ (trapJoin r + q.1)) *
          (PauliBinary.sign (k.2 0 ⬝ᵥ (u + k.1 0)) *
            rawCSSBasis ψ (u + k.1 0) (trapBlock (trapJoin r + q.1)))) := by
  dsimp only
  let q := commonMeasuredKey k
  let P := measuredPaulisOfReport q
  let c := PauliBinary.sign (k.2 0 ⬝ᵥ (u + k.1 0))
  have hx : P.x = Fin.cons 0 (Fin.tail k.1) := by
    funext j
    fin_cases j <;> simp [P, q, commonMeasuredKey, measuredPaulisOfReport, Fin.tail]
    all_goals rfl
  have hz : P.z = Fin.cons 0 (Fin.tail k.2) := by
    funext j
    fin_cases j <;> simp [P, q, commonMeasuredKey, measuredPaulisOfReport, Fin.tail]
    all_goals rfl
  have hInput (y : cvqcPrivate15_Word n) :
      pauliCopies k.1 k.2 ψ (Fin.cons u (Function.update r 1 y)) =
        c * pauliCopies P.x P.z ψ (Fin.cons (u + k.1 0) (Function.update r 1 y)) := by
    have hShift : Fin.cons u (Function.update r 1 y) + k.1 =
        Fin.cons (u + k.1 0) (Function.update r 1 y) + P.x := by
      rw [hx]
      funext j
      refine Fin.cases ?_ (fun a => ?_) j
      · simp only [Pi.add_apply, Fin.cons_zero, add_zero]
      · rfl
    have hAt (j : Fin 4) :
        (Fin.cons u (Function.update r 1 y) : cvqcPrivate15_Copies n) j + k.1 j =
          (Fin.cons (u + k.1 0) (Function.update r 1 y) : cvqcPrivate15_Copies n) j + P.x j :=
      congrFun hShift j
    let x := Fin.cons (u + k.1 0) (Function.update r 1 y) + P.x
    have h0 : x 0 = u + k.1 0 := by
      simp only [x, Pi.add_apply, Fin.cons_zero, P.x_survivor, add_zero]
    have hzTail (i : Fin 3) : P.z i.succ = k.2 i.succ := by rw [hz]; rfl
    have hProd : (∏ j : Fin 4, PauliBinary.sign (k.2 j ⬝ᵥ x j)) =
        c * ∏ j : Fin 4, PauliBinary.sign (P.z j ⬝ᵥ x j) := by
      rw [Fin.prod_univ_succ (fun j : Fin 4 => PauliBinary.sign (k.2 j ⬝ᵥ x j)),
        Fin.prod_univ_succ (fun j : Fin 4 => PauliBinary.sign (P.z j ⬝ᵥ x j))]
      simp only [h0, P.z_survivor, zero_dotProduct, PauliBinary.sign_zero, one_mul, hzTail, c]
    simp only [pauliCopies, hAt, hShift]
    change (∏ j : Fin 4, PauliBinary.sign (k.2 j ⬝ᵥ x j)) * ψ x =
      c * ((∏ j : Fin 4, PauliBinary.sign (P.z j ⬝ᵥ x j)) * ψ x)
    rw [hProd, mul_assoc]
  change binaryWalsh (fun y => pauliCopies k.1 k.2 ψ (Fin.cons u (Function.update r 1 y))) (r 1) = _
  simp_rw [hInput]
  have hW :
      binaryWalsh (fun y => c * pauliCopies P.x P.z ψ (Fin.cons (u + k.1 0) (Function.update r 1 y))) (r 1) =
        c * rawCSSBasis (pauliCopies P.x P.z ψ) (u + k.1 0) r :=
    cvqcPrivate15_rawCSSBasis_scale (pauliCopies P.x P.z ψ) c (u + k.1 0) r
  rw [hW, rawCSSBasis_measuredPauli q]
  dsimp only [c, q]
  ring

/-- The actual honest matrix proves the preparation condition for a full
physical input pad, up to the explicit harmless Pauli-order sign. -/
theorem commonNodeTransport_padded {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (children : Fin 4 → cvqcPrivate15_Word n → ℂ) (aux : S → ℂ) (k : cvqcPrivate15_Copies n × cvqcPrivate15_Copies n) :
    let k' := distillationPadUpdate n k
    let p := (k'.1 0, k'.2 0)
    let q := commonMeasuredKey k'
    let plain := fun x : cvqcPrivate15_Copies n => ∏ j : Fin 4, children j (x j)
    let input := fun x : cvqcPrivate15_Copies n × S => pauliCopies k.1 k.2 plain x.1 * aux x.2
    commonNodeTransport n S *ᵥ input =
      measuredPauliFrameSign q • measuredBasisPad q (preparedPaddedCSSNode children aux p) := by
  dsimp only
  funext x
  obtain ⟨y, u, a⟩ := x
  rw [commonNodeTransport_apply]
  let plain := fun x : cvqcPrivate15_Copies n => ∏ j : Fin 4, children j (x j)
  let k' := distillationPadUpdate n k
  let p : cvqcPrivate15_Key n := (k'.1 0, k'.2 0)
  let q := commonMeasuredKey k'
  have he : (fun z : cvqcPrivate15_Copies n => pauliCopies k.1 k.2 plain (transversalBackward z) * aux a) =
      fun z : cvqcPrivate15_Copies n => aux a * pauliCopies k'.1 k'.2 (plain ∘ transversalBackward) z := by
    funext z
    rw [mul_comm]
    exact congrArg (aux a * ·) (congrFun (pauliCopies_distillationPadUpdate k plain) z)
  rw [he, cvqcPrivate15_rawCSSBasis_scale, rawCSSBasis_full_pad k']
  change _ = measuredPauliFrameSign q *
    (PauliBinary.sign (q.2 ⬝ᵥ (y + q.1)) *
      (PauliBinary.sign (p.2 ⬝ᵥ (u + p.1)) *
        (rawCSSBasis (plain ∘ transversalBackward) (u + p.1) (trapBlock (y + q.1)) * aux a)))
  rw [cvqcPrivate15_trapJoin_inverse]
  ring

private def cvqcPrivate15_splitUpdatedCommonNodeKey (n : ℕ) : (cvqcPrivate15_Copies n × cvqcPrivate15_Copies n) ≃ cvqcPrivate15_Key n × cvqcPrivate15_Key (3 * n) where
  toFun k := ((k.1 0, k.2 0), commonMeasuredKey k)
  invFun p :=
    let P := measuredPaulisOfReport p.2
    (Fin.cons p.1.1 (Fin.tail P.x), Fin.cons p.1.2 (Fin.tail P.z))
  left_inv k := by
    apply Prod.ext <;> funext j <;> fin_cases j
    all_goals simp [commonMeasuredKey, measuredPaulisOfReport]
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change trapJoin ![trapBlock p.2.1 0, trapBlock p.2.1 1, trapBlock p.2.1 2] = p.2.1
        have he : (![trapBlock p.2.1 0, trapBlock p.2.1 1, trapBlock p.2.1 2] : Fin 3 → cvqcPrivate15_Word n) =
            trapBlock p.2.1 := by funext j; fin_cases j <;> rfl
        rw [he, cvqcPrivate15_trapJoin_inverse]
      · change trapJoin ![trapBlock p.2.2 0, trapBlock p.2.2 1, trapBlock p.2.2 2] = p.2.2
        have he : (![trapBlock p.2.2 0, trapBlock p.2.2 1, trapBlock p.2.2 2] : Fin 3 → cvqcPrivate15_Word n) =
            trapBlock p.2.2 := by funext j; fin_cases j <;> rfl
        rw [he, cvqcPrivate15_trapJoin_inverse]

/-- The original four independently uniform pads are equivalent to the live
and consumed measurement-basis pads that actually reach the node. -/
def commonNodeKeySplit (n : ℕ) : (cvqcPrivate15_Copies n × cvqcPrivate15_Copies n) ≃ cvqcPrivate15_Key n × cvqcPrivate15_Key (3 * n) :=
  (distillationPadUpdate n).trans (cvqcPrivate15_splitUpdatedCommonNodeKey n)

/-- Original four-copy physical input with its individually applied leaf or
child pads. The spectator amplitudes are carried unchanged. -/
def commonNodePhysicalSeed {n : ℕ} {S : Type*} (children : Fin 4 → cvqcPrivate15_Word n → ℂ)
    (aux : S → ℂ) (k : cvqcPrivate15_Copies n × cvqcPrivate15_Copies n) : cvqcPrivate15_Copies n × S → ℂ :=
  fun x => pauliCopies k.1 k.2 (fun y => ∏ j : Fin 4, children j (y j)) x.1 * aux x.2

theorem commonNodeTransport_splitPad {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (children : Fin 4 → cvqcPrivate15_Word n → ℂ) (aux : S → ℂ) (p : cvqcPrivate15_Key n) (q : cvqcPrivate15_Key (3 * n)) :
    commonNodeTransport n S *ᵥ commonNodePhysicalSeed children aux ((commonNodeKeySplit n).symm (p, q)) =
      measuredPauliFrameSign q • measuredBasisPad q (preparedPaddedCSSNode children aux p) := by
  let k := (commonNodeKeySplit n).symm (p, q)
  have ht := commonNodeTransport_padded children aux k
  change commonNodeTransport n S *ᵥ commonNodePhysicalSeed children aux k =
    measuredPauliFrameSign (commonNodeKeySplit n k).2 •
      measuredBasisPad (commonNodeKeySplit n k).2 (preparedPaddedCSSNode children aux (commonNodeKeySplit n k).1) at ht
  rw [show commonNodeKeySplit n k = (p, q) from (commonNodeKeySplit n).apply_symm_apply (p, q)] at ht
  exact ht

open Classical in
/-- Actual common-frame round. No pad-transport hypothesis is needed. The
original four independent pads are reconstructed from the selected live pad
and the independently averaged consumed pad. -/
theorem commonNodePhysical_framed_twirl {n : ℕ} {R S B : Type*} [Fintype S]
    (G : Matrix (cvqcPrivate15_Copies n × S) (cvqcPrivate15_Copies n × S) ℂ)
    (M : Matrix (cvqcPrivate15_Word (3 * n) × (R × B)) (cvqcPrivate15_Word (3 * n) × (cvqcPrivate15_Word n × S)) ℂ)
    (V : AddSubgroup (cvqcPrivate15_Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → cvqcPrivate15_Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S → ℂ) (p : cvqcPrivate15_Key n) (report : R) (r : Fin 3 → cvqcPrivate15_Word n)
    (hAccept : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) :
    let W := commonNodeTransport n S
    let J := M * (W * G * Wᴴ)
    (Fintype.card (cvqcPrivate15_Key (3 * n)) : ℂ)⁻¹ • (∑ pad : cvqcPrivate15_Key (3 * n),
      amplitudeDensity (physicalNodeRead W G M (trapJoin r) pad report
        (commonNodePhysicalSeed children aux ((commonNodeKeySplit n).symm (p, pad))))) =
      ∑ q : cvqcPrivate15_Key (3 * n), amplitudeDensity
        (framedNodeResidual bad J q report *ᵥ rootPad p (fun x : cvqcPrivate15_Word n × S =>
          framedNode V s (measuredPaulisOfReport q) bad children r x.1 * aux x.2)) := by
  dsimp only
  let W := commonNodeTransport n S
  let input := fun pad => commonNodePhysicalSeed children aux ((commonNodeKeySplit n).symm (p, pad))
  let seed := fun pad => measuredPauliFrameSign pad • input pad
  have hPrep (pad : cvqcPrivate15_Key (3 * n)) : W *ᵥ seed pad = measuredBasisPad pad (preparedPaddedCSSNode children aux p) := by
    change W *ᵥ (measuredPauliFrameSign pad • input pad) = _
    rw [Matrix.mulVec_smul, show W *ᵥ input pad =
      measuredPauliFrameSign pad • measuredBasisPad pad (preparedPaddedCSSNode children aux p) from
        commonNodeTransport_splitPad children aux p pad, smul_smul]
    unfold measuredPauliFrameSign
    rw [← PauliBinary.sign_add, (by decide : ∀ c : ZMod 2, c + c = 0), PauliBinary.sign_zero, one_smul]
  have he := physicalCSSNodeRead_framed_twirl W (commonNodeTransport_isometry n S) G M V s hs bad
    children hClean aux p report r seed hPrep hAccept
  have hf (pad : cvqcPrivate15_Key (3 * n)) : amplitudeDensity (physicalNodeRead W G M (trapJoin r) pad report (seed pad)) =
      amplitudeDensity (physicalNodeRead W G M (trapJoin r) pad report (input pad)) := by
    have hvec : physicalNodeRead W G M (trapJoin r) pad report (seed pad) =
        measuredPauliFrameSign pad • physicalNodeRead W G M (trapJoin r) pad report (input pad) := by
      funext b
      unfold physicalNodeRead
      simp only [seed, Matrix.mulVec_smul, Pi.smul_apply]
    rw [hvec, measuredPauliFrameSign, amplitudeDensity_sign]
  dsimp only at he
  simpa only [hf] using he

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptivePrefixCongruence


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

theorem adaptivePath_sharedSuffix (P : Prover) (A B : Transcript → Str) (i k : ℕ)
    (p q : Transcript) (a : Path P i k) (ψ : QState P.n)
    (hSend : ∀ tail : Transcript, tail.length < k → A (p ++ tail) = B (q ++ tail)) :
    ∃ tail : Transcript, ∃ φ : QState P.n, tail.length = k ∧
      adaptivePath P A i k a p ψ = (p ++ tail,φ) ∧ adaptivePath P B i k a q ψ = (q ++ tail,φ) := by
  induction k generalizing i p q ψ with
  | zero => exact ⟨[],ψ,rfl,by simp [adaptivePath],by simp [adaptivePath]⟩
  | succ k ih =>
    obtain ⟨a,rest⟩ := a
    have hWord : A p = B q := by simpa only [List.append_nil] using hSend [] (Nat.zero_lt_succ k)
    let s := P.steps[i]?
    let row := (A p,reply s a)
    have hTail (tail : Transcript) (h : tail.length < k) :
        A ((p ++ [row]) ++ tail) = B ((q ++ [row]) ++ tail) := by
      simpa only [List.append_assoc] using hSend ([row] ++ tail) (by simp only [List.length_append,List.length_singleton]; omega)
    obtain ⟨tail,φ,hLen,hA,hB⟩ := ih (i+1) (p ++ [row]) (q ++ [row]) rest (response s (A p) ψ a) hTail
    refine ⟨row :: tail,φ,by simp [hLen],?_,?_⟩
    · simpa only [adaptivePath,s,row,List.append_assoc,List.singleton_append] using hA
    · simpa only [adaptivePath,s,row,hWord,List.append_assoc,List.singleton_append] using hB

/-- Changing an earlier transcript prefix leaves the remaining native
experiment identical when both controllers agree on every appended
message/report sequence. This holds for an arbitrary incoming vector. -/
theorem runFrom_congr_prefix (P : Prover) (A B : Transcript → Str) (okA okB : Transcript → Option Str)
    (z : Option Str) (i k : ℕ) (p q : Transcript) (ψ : QState P.n)
    (hSend : ∀ tail : Transcript, tail.length < k → A (p ++ tail) = B (q ++ tail))
    (hAccept : ∀ tail : Transcript, tail.length = k → okA (p ++ tail) = okB (q ++ tail)) :
    runFrom (adaptiveParty A okA) P z i k p ψ = runFrom (adaptiveParty B okB) P z i k q ψ := by
  rw [runFrom_eq_adaptivePaths,runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨tail,φ,hLen,hA,hB⟩ := adaptivePath_sharedSuffix P A B i k p q a ψ hSend
  simp only [hA,hB,hAccept tail hLen]

/-- Prefix congruence is equality of adaptive native effects, hence it
also holds on mixed states and on the marginals of entangled states. -/
theorem adaptiveEffect_congr_prefix (P : Prover) (A B : Transcript → Str) (okA okB : Transcript → Bool)
    (i k : ℕ) (p q : Transcript)
    (hSend : ∀ tail : Transcript, tail.length < k → A (p ++ tail) = B (q ++ tail))
    (hAccept : ∀ tail : Transcript, tail.length = k → okA (p ++ tail) = okB (q ++ tail)) :
    adaptiveEffect P A okA i k p = adaptiveEffect P B okB i k q := by
  induction k generalizing i p q with
  | zero =>
    have h : okA p = okB q := by simpa only [List.append_nil] using hAccept [] rfl
    simp only [adaptiveEffect,h]
  | succ k ih =>
    have hWord : A p = B q := by simpa only [List.append_nil] using hSend [] (Nat.zero_lt_succ k)
    have hRest (raw : Str) : adaptiveEffect P A okA (i+1) k (p ++ [(A p,raw)]) =
        adaptiveEffect P B okB (i+1) k (q ++ [(B q,raw)]) := by
      rw [← hWord]
      apply ih
      · intro tail h
        simpa only [List.append_assoc] using hSend ([(A p,raw)] ++ tail) (by simp only [List.length_append,List.length_singleton]; omega)
      · intro tail h
        simpa only [List.append_assoc] using hAccept ([(A p,raw)] ++ tail) (by simp only [List.length_append,List.length_singleton]; omega)
    rw [adaptiveEffect,adaptiveEffect]
    cases hStep : P.steps[i]? with
    | none => exact hRest []
    | some s =>
      apply Finset.sum_congr rfl
      intro a _
      rw [hRest (List.ofFn a),hWord]

theorem adaptiveEffect_zero_of_terminal_rejection (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (p : Transcript) (h : ∀ tail : Transcript, tail.length = k → accept (p ++ tail) = false) :
    adaptiveEffect P next accept i k p = 0 := by
  induction k generalizing i p with
  | zero =>
    have h₀ : accept p = false := by simpa only [List.append_nil] using h [] rfl
    simp only [adaptiveEffect,h₀,Bool.false_eq_true,if_false]
  | succ k ih =>
    have hRest (raw : Str) : adaptiveEffect P next accept (i+1) k (p ++ [(next p,raw)]) = 0 := by
      apply ih
      intro tail hLen
      simpa only [List.append_assoc] using h ([(next p,raw)] ++ tail) (by simp only [List.length_append,List.length_singleton]; omega)
    rw [adaptiveEffect]
    cases hStep : P.steps[i]? with
    | none => exact hRest []
    | some s => simp only [hRest,Matrix.mul_zero,Matrix.zero_mul,Finset.sum_const_zero]

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveResponseKraus


set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder ComplexOrder Classical

noncomputable section

/-- Each literal selected prover reply is a single contraction, even
when the round is measured on an entangled state. -/
theorem answerOperator_isKrausContraction {n : ℕ} (s : RoundStep n) (msg : Str) (a : Qubits s.outW.length) :
    IsKrausContraction (answerOperator s msg a) := by
  apply Matrix.le_iff.mpr
  let K := answerOperator s msg
  let gram (w : Qubits s.outW.length) := (K w)ᴴ * K w
  have hTotal : ∑ w, gram w = 1 := answerOperator_gram s msg
  have hSplit := Finset.sum_erase_add (s := Finset.univ) (a := a) gram (Finset.mem_univ a)
  change ((1 : Matrix (Qubits n) (Qubits n) ℂ) - gram a).PosSemidef
  rw [← hTotal,← hSplit,add_sub_cancel_right]
  exact Matrix.posSemidef_sum _ (fun w _ => Matrix.posSemidef_conjTranspose_mul_self (K w))

/-- The Kraus step of the same literal interaction, including an absent
prover round with its sole empty reply. -/
def responseKraus {n : ℕ} : (s : Option (RoundStep n)) → Str → Outcome s → Matrix (Qubits n) (Qubits n) ℂ
  | none, _, _ => 1
  | some s, msg, a => answerOperator s msg a

theorem responseKraus_apply {n : ℕ} (s : Option (RoundStep n)) (msg : Str) (a : Outcome s) (ψ : QState n) :
    responseKraus s msg a *ᵥ ψ = response s msg ψ a := by
  cases s with
  | none => exact Matrix.one_mulVec ψ
  | some s => exact answerOperator_apply s msg a ψ

theorem responseKraus_isKrausContraction {n : ℕ} (s : Option (RoundStep n)) (msg : Str) (a : Outcome s) :
    IsKrausContraction (responseKraus s msg a) := by
  cases s with
  | none => simp [responseKraus,IsKrausContraction]
  | some s => exact answerOperator_isKrausContraction s msg a

/-- Every original raw response is included in the complete instrument. -/
theorem responseKraus_gram {n : ℕ} (s : Option (RoundStep n)) (msg : Str) :
    (∑ a : Outcome s, (responseKraus s msg a)ᴴ * responseKraus s msg a) = 1 := by
  cases s with
  | none =>
    change (∑ _ : Unit, (1 : Matrix (Qubits n) (Qubits n) ℂ)ᴴ * 1) = 1
    simp
  | some s => exact answerOperator_gram s msg

/-- Insert a public unitary layer before an arbitrary prover response.
The compensating contraction depends on the public command and actual
response. The literal Kraus operator, including its report, is unchanged. -/
theorem responseKraus_factorPublicUnitary {n : ℕ} (s : Option (RoundStep n)) (msg : Str) (a : Outcome s)
    (U : Matrix (Qubits n) (Qubits n) ℂ) (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) :
    let K := responseKraus s msg a * Uᴴ
    IsKrausContraction K ∧ K * U = responseKraus s msg a := by
  intro K
  have hAdj : IsKrausContraction Uᴴ := by
    unfold IsKrausContraction
    rw [Matrix.conjTranspose_conjTranspose,hU]
  refine ⟨IsKrausContraction.mul _ _ (responseKraus_isKrausContraction s msg a) hAdj,?_⟩
  change (responseKraus s msg a * Uᴴ) * U = _
  rw [Matrix.mul_assoc,hU',Matrix.mul_one]

/-- All raw report operators share the same public unitary. The compensated
family preserves the entire incoming reference mass before selection. -/
theorem responseKraus_factorPublicFamily {n : ℕ} (s : Option (RoundStep n)) (msg : Str)
    (U : Matrix (Qubits n) (Qubits n) ℂ) (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) :
    let K := fun a : Outcome s => responseKraus s msg a * Uᴴ
    (∑ a, (K a)ᴴ * K a) = 1 ∧ ∀ a, K a * U = responseKraus s msg a := by
  intro K
  refine ⟨?_,fun a => (responseKraus_factorPublicUnitary s msg a U hU hU').2⟩
  calc
    _ = U * (∑ a : Outcome s, (responseKraus s msg a)ᴴ * responseKraus s msg a) * Uᴴ := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [K,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    _ = _ := by rw [responseKraus_gram,Matrix.mul_one,hU]

/-- The adaptive Kraus product uses the same clipped message policy and
chronological raw report cells as the original projected path. -/
def adaptivePathKraus (P : Prover) (next : Transcript → Str) :
    (start count : ℕ) → Path P start count → Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ
  | _, 0, _, _ => 1
  | start, k+1, (a, tail), history =>
    let s := P.steps[start]?
    let msg := next history
    adaptivePathKraus P next (start+1) k tail (history++[(msg,reply s a)]) * responseKraus s msg a

theorem adaptivePathKraus_apply (P : Prover) (next : Transcript → Str) (start count : ℕ)
    (path : Path P start count) (history : Transcript) (ψ : QState P.n) :
    adaptivePathKraus P next start count path history *ᵥ ψ = (adaptivePath P next start count path history ψ).2 := by
  induction count generalizing start history ψ with
  | zero => exact Matrix.one_mulVec ψ
  | succ k ih =>
    obtain ⟨a,tail⟩ := path
    simp only [adaptivePathKraus,adaptivePath,← Matrix.mulVec_mulVec,responseKraus_apply,ih]

theorem adaptivePathKraus_isKrausContraction (P : Prover) (next : Transcript → Str) (start count : ℕ)
    (path : Path P start count) (history : Transcript) : IsKrausContraction (adaptivePathKraus P next start count path history) := by
  induction count generalizing start history with
  | zero => simp [adaptivePathKraus,IsKrausContraction]
  | succ k ih =>
    obtain ⟨a,tail⟩ := path
    exact IsKrausContraction.mul _ _ (ih _ tail _) (responseKraus_isKrausContraction _ _ a)

/-- The full adaptive Gram sum is normalized even when the next public
message depends on all earlier raw reports. -/
theorem adaptivePathKraus_gram (P : Prover) (next : Transcript → Str) (start count : ℕ) (history : Transcript) :
    (∑ a : Path P start count, (adaptivePathKraus P next start count a history)ᴴ *
      adaptivePathKraus P next start count a history) = 1 := by
  induction count generalizing start history with
  | zero =>
    change (∑ _ : Unit, (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)ᴴ * 1) = 1
    simp
  | succ k ih =>
    let s := P.steps[start]?
    let K := responseKraus s (next history)
    let tail (a : Outcome s) (rest : Path P (start+1) k) :=
      adaptivePathKraus P next (start+1) k rest (history++[(next history,reply s a)])
    change (∑ a : Outcome s × Path P (start+1) k, (tail a.1 a.2 * K a.1)ᴴ * (tail a.1 a.2 * K a.1)) = 1
    rw [Fintype.sum_prod_type,← responseKraus_gram s (next history)]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = (K a)ᴴ * (∑ rest, (tail a rest)ᴴ * tail a rest) * K a := by
        rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro rest _
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [show (∑ rest, (tail a rest)ᴴ * tail a rest) = 1 from ih _ _,Matrix.mul_one]

/-- Store the original adaptive branch in an orthogonal classical record.
The construction includes absent steps and repeated report wires. -/
def adaptivePathRecorder (P : Prover) (next : Transcript → Str) (start count : ℕ) (history : Transcript) :
    Matrix (Path P start count × Qubits P.n) (Qubits P.n) ℂ :=
  Matrix.of fun (a,x) y => adaptivePathKraus P next start count a history x y

theorem adaptivePathRecorder_isometry (P : Prover) (next : Transcript → Str) (start count : ℕ) (history : Transcript) :
    let R := adaptivePathRecorder P next start count history
    Rᴴ * R = 1 := by
  intro R
  ext x y
  rw [← adaptivePathKraus_gram P next start count history]
  simp only [R,adaptivePathRecorder,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.sum_apply]
  exact Fintype.sum_prod_type _

theorem adaptivePathRecorder_mulVec (P : Prover) (next : Transcript → Str) (start count : ℕ) (history : Transcript)
    (ψ : QState P.n) (a : Path P start count) (x : Qubits P.n) :
    (adaptivePathRecorder P next start count history *ᵥ ψ) (a,x) =
      (adaptivePath P next start count a history ψ).2 x := by
  rw [← adaptivePathKraus_apply]
  rfl

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationLiveFrontier


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker

/-- Addresses are independent of the secret and of all plaintext and raw reports. -/
abbrev TreeAddress := List (Fin 4)

private def cvqcPrivate18_childAddress (p : TreeAddress) (j : Fin 4) : TreeAddress := p ++ [j]

inductive FrontierInstruction where
  | openLeaf (p : TreeAddress)
  | merge (p : TreeAddress)
deriving DecidableEq

def FrontierInstruction.isMerge : FrontierInstruction → Bool
  | .openLeaf _ => false
  | .merge _ => true

/-- Original leaf wires, laid out by the usual left-to-right packing of blocks. -/
def frontierLeaves : ℕ → TreeAddress → List TreeAddress
  | 0, p => [p]
  | h + 1, p =>
    frontierLeaves h (cvqcPrivate18_childAddress p 0) ++ frontierLeaves h (cvqcPrivate18_childAddress p 1) ++
      frontierLeaves h (cvqcPrivate18_childAddress p 2) ++ frontierLeaves h (cvqcPrivate18_childAddress p 3)

/-- Public postorder schedule of the complete four-to-one tree. -/
def frontierProgram : ℕ → TreeAddress → List FrontierInstruction
  | 0, p => [.openLeaf p]
  | h + 1, p =>
    frontierProgram h (cvqcPrivate18_childAddress p 0) ++ frontierProgram h (cvqcPrivate18_childAddress p 1) ++
      frontierProgram h (cvqcPrivate18_childAddress p 2) ++ frontierProgram h (cvqcPrivate18_childAddress p 3) ++ [.merge p]

/-- The live wires are the stack followed by every as-yet unused leaf. Opening
a leaf only permutes a wire. Merging removes three wires from the live system. -/
structure DistillationFrontier where
  stack : List TreeAddress
  unused : List TreeAddress
deriving DecidableEq

def DistillationFrontier.wireCount (s : DistillationFrontier) : ℕ :=
  s.stack.length + s.unused.length

def FrontierInstruction.execute (s : DistillationFrontier) : FrontierInstruction → Option DistillationFrontier
  | .openLeaf p =>
    match s.unused with
    | [] => none
    | x :: rest =>
      if x = p then some ⟨p :: s.stack, rest⟩ else none
  | .merge p =>
    match s.stack with
    | a :: b :: c :: d :: tail =>
      if a = cvqcPrivate18_childAddress p 3 ∧ b = cvqcPrivate18_childAddress p 2 ∧ c = cvqcPrivate18_childAddress p 1 ∧ d = cvqcPrivate18_childAddress p 0 then
        some ⟨p :: tail, s.unused⟩
      else none
    | _ => none

def executeFrontier : List FrontierInstruction → DistillationFrontier → Option DistillationFrontier
  | [], s => some s
  | x :: next, s => (x.execute s).bind (executeFrontier next)

private theorem cvqcPrivate18_executeFrontier_append (a b : List FrontierInstruction) (s : DistillationFrontier) :
    executeFrontier (a ++ b) s = (executeFrontier a s).bind (executeFrontier b) := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, executeFrontier, executeFrontier, Option.bind_assoc]
    congr 1
    funext y
    exact ih y

/-- Every merge in the public traversal consumes the four proper live children.
The proof allows arbitrary untouched live wires and future leaves. -/
theorem executeFrontier_program (h : ℕ) (p : TreeAddress) (stack unused : List TreeAddress) :
    executeFrontier (frontierProgram h p) ⟨stack, frontierLeaves h p ++ unused⟩ =
      some ⟨p :: stack, unused⟩ := by
  induction h generalizing p stack unused with
  | zero => simp [frontierProgram, frontierLeaves, executeFrontier, FrontierInstruction.execute]
  | succ h ih =>
    simp only [frontierProgram, frontierLeaves, List.append_assoc, cvqcPrivate18_executeFrontier_append]
    rw [ih, Option.bind_some, ih, Option.bind_some, ih, Option.bind_some, ih, Option.bind_some]
    simp [executeFrontier, FrontierInstruction.execute]

theorem frontierLeaves_count (h : ℕ) (p : TreeAddress) : (frontierLeaves h p).length = 4 ^ h := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih =>
    simp only [frontierLeaves, List.length_append, ih, pow_succ]
    omega

theorem frontierProgram_merge_count (h : ℕ) (p : TreeAddress) :
    ((frontierProgram h p).filter FrontierInstruction.isMerge).length = distillationRounds h := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih =>
    have hLast : ([FrontierInstruction.merge p].filter FrontierInstruction.isMerge).length = 1 := rfl
    simp [frontierProgram, List.filter_append, ih, distillationRounds, hLast]
    omega

theorem distillationRounds_size (h : ℕ) : 3 * distillationRounds h + 1 = 4 ^ h := by
  induction h with
  | zero => decide
  | succ h ih =>
    simp only [distillationRounds, pow_succ]
    omega

private theorem cvqcPrivate18_instruction_wireCount (i : FrontierInstruction) (s t : DistillationFrontier)
    (he : i.execute s = some t) :
    t.wireCount + (if i.isMerge then 3 else 0) = s.wireCount := by
  rcases s with ⟨stack, unused⟩
  cases i with
  | openLeaf p =>
    cases unused with
    | nil => simp [FrontierInstruction.execute] at he
    | cons x remainder =>
      by_cases h : x = p
      · simp [FrontierInstruction.execute, h] at he
        subst t
        simp [DistillationFrontier.wireCount, FrontierInstruction.isMerge]
        omega
      · simp [FrontierInstruction.execute, h] at he
  | merge p =>
    simp only [FrontierInstruction.execute] at he
    split at he
    · rename_i a b c d tail hstack
      split at he
      · simp only [Option.some.injEq] at he
        subst t
        simp [DistillationFrontier.wireCount, FrontierInstruction.isMerge]
        omega
      · simp at he
    · simp at he

/-- Each physical prefix retains exactly the right number of live coordinates
for the next joint operator, even across leaf-reordering instructions. -/
theorem executeFrontier_wireCount (program : List FrontierInstruction) (s t : DistillationFrontier)
    (he : executeFrontier program s = some t) :
    t.wireCount + 3 * (program.filter FrontierInstruction.isMerge).length = s.wireCount := by
  induction program generalizing s with
  | nil =>
    simp only [executeFrontier, Option.some.injEq] at he
    subst t
    simp
  | cons i rest ih =>
    simp only [executeFrontier] at he
    cases hNext : i.execute s with
    | none => simp [hNext] at he
    | some u =>
      have hCount := cvqcPrivate18_instruction_wireCount i s u hNext
      simp only [hNext, Option.bind_some] at he
      have hTail := ih u he
      cases hMerge : i.isMerge <;> simp [hMerge] at ⊢ hCount <;> omega

private theorem cvqcPrivate18_merge_step_ready (p : TreeAddress) (s t : DistillationFrontier)
    (he : (FrontierInstruction.merge p).execute s = some t) :
    ∃ stack, s.stack = [cvqcPrivate18_childAddress p 3, cvqcPrivate18_childAddress p 2, cvqcPrivate18_childAddress p 1, cvqcPrivate18_childAddress p 0] ++ stack ∧
      t = ⟨p :: stack, s.unused⟩ := by
  rcases s with ⟨stack,unused⟩
  simp only [FrontierInstruction.execute] at he
  split at he
  · rename_i _ a b c d tail
    split at he
    · rename_i h
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      simp only [Option.some.injEq] at he
      exact ⟨tail,rfl,he.symm⟩
    · simp at he
  · simp at he

/-- Each scheduled merge is reached with the required four physical child
addresses at the top of the live stack. -/
theorem frontierProgram_merge_ready (h : ℕ) (p next : TreeAddress)
    (before after : List FrontierInstruction)
    (hSplit : frontierProgram h p = before ++ FrontierInstruction.merge next :: after) :
    ∃ stack unused,
      executeFrontier before ⟨[], frontierLeaves h p⟩ =
        some ⟨[cvqcPrivate18_childAddress next 3, cvqcPrivate18_childAddress next 2, cvqcPrivate18_childAddress next 1, cvqcPrivate18_childAddress next 0] ++ stack, unused⟩ ∧
      executeFrontier (FrontierInstruction.merge next :: after)
        ⟨[cvqcPrivate18_childAddress next 3, cvqcPrivate18_childAddress next 2, cvqcPrivate18_childAddress next 1, cvqcPrivate18_childAddress next 0] ++ stack, unused⟩ =
        some ⟨[p],[]⟩ := by
  let init : DistillationFrontier := ⟨[], frontierLeaves h p⟩
  have hFull : executeFrontier (frontierProgram h p) init = some ⟨[p],[]⟩ := by
    simpa only [List.append_nil] using executeFrontier_program h p [] []
  rw [hSplit, cvqcPrivate18_executeFrontier_append] at hFull
  cases hBefore : executeFrontier before init with
  | none => simp [hBefore] at hFull
  | some u =>
    simp only [hBefore, Option.bind_some] at hFull
    have he := hFull
    simp only [executeFrontier] at he
    cases hs : (FrontierInstruction.merge next).execute u with
    | none => simp [hs] at he
    | some z =>
      obtain ⟨stack,hStack,_⟩ := cvqcPrivate18_merge_step_ready next u z hs
      refine ⟨stack,u.unused,?_,?_⟩
      · rw [← hStack]
      · rw [← hStack]
        exact hFull

/-- A prefix containing r merges keeps exactly 3*(rounds-r)+1 physical
words live, including all untouched leaves in the original input. -/
theorem frontierProgram_prefix_size (h : ℕ) (p : TreeAddress) (before : List FrontierInstruction)
    (u : DistillationFrontier)
    (hRun : executeFrontier before ⟨[],frontierLeaves h p⟩ = some u) :
    u.wireCount = 3 * (distillationRounds h - (before.filter FrontierInstruction.isMerge).length) + 1 := by
  have he := executeFrontier_wireCount _ _ _ hRun
  have hInit : (⟨[], frontierLeaves h p⟩ : DistillationFrontier).wireCount = (frontierLeaves h p).length := by
    simp [DistillationFrontier.wireCount]
  rw [hInit, frontierLeaves_count, ← distillationRounds_size] at he
  omega

private abbrev cvqcPrivate18_Word (n : ℕ) := Fin n → ZMod 2

/-- Separate the four selected live words in child order and leave every
untouched live word in its original order. The stack places child 3 first. -/
def splitFrontierWords (n k : ℕ) :
    (Fin (4 + k) → cvqcPrivate18_Word n) ≃ ((Fin 4 → cvqcPrivate18_Word n) × (Fin k → cvqcPrivate18_Word n)) :=
  (Equiv.arrowCongr (finSumFinEquiv : Fin 4 ⊕ Fin k ≃ Fin (4 + k)).symm (Equiv.refl (cvqcPrivate18_Word n))).trans
    ((Equiv.sumArrowEquivProdArrow (Fin 4) (Fin k) (cvqcPrivate18_Word n)).trans
      ((Equiv.arrowCongr Fin.revPerm (Equiv.refl (cvqcPrivate18_Word n))).prodCongr (Equiv.refl _)))

/-- The explicit live-coordinate split used for the normalized reference after
an ordinary common-frame reduction. -/
def splitFrontierMeasuredWords (n k : ℕ) :
    (Fin (4 + k) → cvqcPrivate18_Word n) ≃ cvqcPrivate18_Word (3 * n) × (cvqcPrivate18_Word n × (Fin k → cvqcPrivate18_Word n)) :=
  (splitFrontierWords n k).trans (commonNodeCoordinates n (Fin k → cvqcPrivate18_Word n)).symm

private abbrev cvqcPrivate18_LiveWords (n k : ℕ) := Fin k → cvqcPrivate18_Word n
private abbrev cvqcPrivate18_NextWords (n k : ℕ) := cvqcPrivate18_Word n × cvqcPrivate18_LiveWords n k

/-- Lift the actual four-child circuit to the live stack, leaving all other
live physical words unchanged. -/
noncomputable def frontierNodeUnitary (n k : ℕ) : Matrix (cvqcPrivate18_LiveWords n (4 + k)) (cvqcPrivate18_LiveWords n (4 + k)) ℂ :=
  (commonNodeBank n ⊗ₖ (1 : Matrix (cvqcPrivate18_LiveWords n k) (cvqcPrivate18_LiveWords n k) ℂ)).submatrix
    (splitFrontierWords n k) (splitFrontierWords n k)

theorem frontierNodeUnitary_isometry (n k : ℕ) :
    (frontierNodeUnitary n k)ᴴ * frontierNodeUnitary n k = 1 := by
  let B := commonNodeBank n ⊗ₖ (1 : Matrix (cvqcPrivate18_LiveWords n k) (cvqcPrivate18_LiveWords n k) ℂ)
  let e := splitFrontierWords n k
  change (B.submatrix e e)ᴴ * B.submatrix e e = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ e e e]
  dsimp only [B]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    commonNodeBank_isometry, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The correct chronological node on live physical words and arbitrary memory.
The consumed reports, survivor, untouched words, and memory have explicit indices. -/
noncomputable def frontierNodeTransport (n k : ℕ) (S : Type*) [Fintype S] [DecidableEq S] :
    Matrix (cvqcPrivate18_Word (3 * n) × (cvqcPrivate18_NextWords n k × S)) (cvqcPrivate18_LiveWords n (4 + k) × S) ℂ :=
  liveTransport (splitFrontierMeasuredWords n k) (frontierNodeUnitary n k)

theorem frontierNodeTransport_isometry (n k : ℕ) (S : Type*) [Fintype S] [DecidableEq S] :
    (frontierNodeTransport n k S)ᴴ * frontierNodeTransport n k S = 1 :=
  liveTransport_isometry (splitFrontierMeasuredWords n k) (frontierNodeUnitary n k)
    (frontierNodeUnitary_isometry n k)

/-- The exact physical node supplies the joint replay's reference transport
condition with no assumption about the auxiliary reference. -/
theorem frontierNodeTransport_reference (n k : ℕ) {S : Type*} [Fintype S] [DecidableEq S]
    (Ω : Matrix S S ℂ) :
    frontierNodeTransport n k S * liveReference (cvqcPrivate18_LiveWords n (4 + k)) Ω * (frontierNodeTransport n k S)ᴴ =
      extendMeasuredReference (3 * n) (liveReference (cvqcPrivate18_NextWords n k) Ω) :=
  liveTransport_reference (splitFrontierMeasuredWords n k) (frontierNodeUnitary n k)
    (mul_eq_one_comm.mp (frontierNodeUnitary_isometry n k)) Ω

/-- The same live transport is the actual common node acting on the top four
words and their arbitrary joint spectators, with only public basis reindexing. -/
theorem frontierNodeTransport_eq_common (n k : ℕ) (S : Type*) [Fintype S] [DecidableEq S] :
    let aux := cvqcPrivate18_LiveWords n k × S
    frontierNodeTransport n k S =
      (commonNodeTransport n aux).submatrix
        (fun y => (y.1, (y.2.1.1, (y.2.1.2,y.2.2))))
        (fun x => ((splitFrontierWords n k x.1).1, ((splitFrontierWords n k x.1).2,x.2))) := by
  dsimp only
  let e := splitFrontierWords n k
  let W := splitFrontierMeasuredWords n k
  let A : Matrix (cvqcPrivate18_LiveWords n (4 + k) × S) (cvqcPrivate18_LiveWords n (4 + k) × S) ℂ :=
    frontierNodeUnitary n k ⊗ₖ (1 : Matrix S S ℂ)
  have hTransport : frontierNodeTransport n k S = A.submatrix (liveBasisSplit W) id :=
    PEquiv.toMatrix_toPEquiv_mul (liveBasisSplit W) A
  rw [hTransport]
  ext y x
  have h : e (W.symm (y.1, y.2.1)) =
      (Fin.cons y.2.1.1 (trapBlock y.1), y.2.1.2) := by
    change e (e.symm (commonNodeCoordinates n (cvqcPrivate18_LiveWords n k) (y.1,y.2.1))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hI : (1 : Matrix (cvqcPrivate18_LiveWords n k × S) (cvqcPrivate18_LiveWords n k × S) ℂ) =
      (1 : Matrix (cvqcPrivate18_LiveWords n k) (cvqcPrivate18_LiveWords n k) ℂ) ⊗ₖ (1 : Matrix S S ℂ) :=
    Matrix.one_kronecker_one.symm
  simp only [A, frontierNodeUnitary, commonNodeTransport, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id_eq]
  change commonNodeBank n (e (W.symm (y.1,y.2.1))).1 (e x.1).1 *
      (1 : Matrix (cvqcPrivate18_LiveWords n k) (cvqcPrivate18_LiveWords n k) ℂ) (e (W.symm (y.1,y.2.1))).2 (e x.1).2 *
      (1 : Matrix S S ℂ) y.2.2 x.2 =
    commonNodeBank n (Fin.cons y.2.1.1 (trapBlock y.1)) (e x.1).1 *
      (1 : Matrix (cvqcPrivate18_LiveWords n k × S) (cvqcPrivate18_LiveWords n k × S) ℂ) (y.2.1.2,y.2.2) ((e x.1).2,x.2)
  rw [h, hI, Matrix.kroneckerMap_apply, mul_assoc]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationTreeCount


set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.Distillation

open QAlgorithms.Complexity UnaryTupleArithmetic

private theorem cvqcPrivate19_fourTreeNode_count_sum (depth : ℕ) :
    3*(∑ i : Fin depth, 4^(depth-(i.val+1)))+1 = 4^depth := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    rw [Fin.sum_univ_succ]
    change 3*(4^depth + ∑ i : Fin depth, 4^(depth+1-(i.val+1+1)))+1 = 4^(depth+1)
    have h : (∑ i : Fin depth, 4^(depth+1-(i.val+1+1))) =
        ∑ i : Fin depth, 4^(depth-(i.val+1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show depth+1-(i.val+1+1) = depth-(i.val+1) by omega]
    rw [h,pow_succ]
    omega

/-- The bottom-up implementation processes exactly the paper's number of
internal nodes. This count does not depend on addresses or raw reports. -/
theorem fourTreeNodeOrder_length (depth : ℕ) : (fourTreeNodeOrder depth).length = distillationRounds depth := by
  have hLen : (fourTreeNodeOrder depth).length = ∑ i : Fin depth, 4^(depth-(i.val+1)) := by
    simp only [fourTreeNodeOrder,List.length_flatMap,List.length_map,List.length_finRange]
    rw [← List.ofFn_eq_map,List.sum_ofFn]
  have hSemantic := distillationRounds_size depth
  have hNative := cvqcPrivate19_fourTreeNode_count_sum depth
  omega

/-- Compute the actual fixed native tree horizon from its unary leaf count. -/
theorem distillationRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth, f (unary (4^depth)) = unary (distillationRounds depth) := by
  obtain ⟨divide,hDivide,hd⟩ := UnaryVariableDivision.div
    (sub (argument (0 : Fin 1)) (constant 1)) (constant 3)
  let copy := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hCopy : PolyTimeComputable copy := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => divide (selfDelim (copy w)),hDivide.comp (StringTransducers.selfDelim_polytime.comp hCopy),?_⟩
  intro depth
  have hCap : selfDelim (copy (unary (4^depth))) = input (![4^depth] : Fin 1 → ℕ) := by
    simp [copy,StringTransducers.rewriteBits,input,tup]
  change divide (selfDelim (copy (unary (4^depth)))) = _
  rw [hCap,hd]
  have h := distillationRounds_size depth
  apply congrArg unary
  change (4^depth-1)/3 = distillationRounds depth
  omega

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedPipelineBounds


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open NativeProgramEncoding UnaryTupleArithmetic

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The fixed decoder can be compiled using finite stack alphabets and still
returns exactly the ordinary gate and readout records in order. -/
theorem evalProgramDecoder_normalized :
    ∃ (f : Str → Str) (M : TM2ComputableInPolyTime (id : Str → Str) id f),
      Nonempty (∀ k, Fintype (M.tm.Γ k)) ∧
      ∀ (n gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
        f (evalProgram n gates reports E hFit) = rawEvalProgram n gates reports E hFit := by
  obtain ⟨f,⟨M⟩,hDecode⟩ := evalProgramDecoder_exists
  exact ⟨f,FiniteStackAlphabet.normalize M,⟨FiniteStackAlphabet.normalizeAlphabet M⟩,hDecode⟩

/-- Both self-delimiting fields have public fixed length. -/
def sharedEvalInputSize (n gates reports : ℕ) : ℕ :=
  2*(gates*NativeProgramCode.recordWidth n+reports*n)+2

/-- Reserve the compiler's entire clock, enough stack for every instruction,
and enough output positions for both fixed record banks. -/
def sharedEvalBounds {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    (n gates reports : ℕ) : PipelineBounds :=
  let size := sharedEvalInputSize n gates reports
  let time := M.time.eval size
  let cap := size+time*pushMax M.tm.m+(gates*NativeProgramCode.recordWidth n+reports*n)
  ⟨cap,time,n,gates,reports,Nat.le_add_left ..⟩

/-- No key-dependent width or clock is needed once the literal Eval record
banks have been padded to their public gate and report sizes. -/
theorem sharedEvalBounds_compiler_fits {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    (n gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n) :
    let d := sharedEvalBounds M n gates reports
    let msg := evalProgram n gates reports E hFit
    M.time.eval msg.length ≤ d.time ∧ msg.length+d.time*pushMax M.tm.m ≤ d.cap := by
  dsimp only
  rw [evalProgram_inputLength]
  exact ⟨le_rfl,Nat.le_add_right ..⟩

/-- The exact public clock, stack cap, and round arguments are computable
from the core width and the public record and round counts in unary. -/
theorem sharedEvalBounds_polytime {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) :
    ∃ encode : Str → Str, PolyTimeComputable encode ∧ ∀ n gates reports rounds : ℕ,
      encode (input ![n,gates,reports,rounds]) =
        input (appendPipelineArgs (sharedEvalBounds M n gates reports) rounds) := by
  let n (a : Fin 4 → ℕ) := a 0
  let gates (a : Fin 4 → ℕ) := a 1
  let reports (a : Fin 4 → ℕ) := a 2
  let bank (a : Fin 4 → ℕ) := gates a*NativeProgramCode.recordWidth (n a)+reports a*n a
  let size (a : Fin 4 → ℕ) := sharedEvalInputSize (n a) (gates a) (reports a)
  let time (a : Fin 4 → ℕ) := M.time.eval (size a)
  let cap (a : Fin 4 → ℕ) := size a+time a*pushMax M.tm.m+bank a
  have hN : HasProgram n := argument 0
  have hGates : HasProgram gates := argument 1
  have hReports : HasProgram reports := argument 2
  have hBank : HasProgram bank :=
    add (mul hGates (add (constant 5) (add hN hN))) (mul hReports hN)
  have hSize : HasProgram size := add (mul (constant 2) hBank) (constant 2)
  have hTime : HasProgram time := Padded.polynomial_hasProgram hSize M.time
  have hCap : HasProgram cap := add (add hSize (mul hTime (constant (pushMax M.tm.m)))) hBank
  let out (i : Fin 6) (a : Fin 4 → ℕ) : ℕ :=
    (![cap a,time a,n a,gates a,reports a,a 3] : Fin 6 → ℕ) i
  have hOut (i : Fin 6) : HasProgram (out i) := by
    fin_cases i
    · exact hCap
    · exact hTime
    · exact hN
    · exact hGates
    · exact hReports
    · exact argument 3
  obtain ⟨encode,hEncode,he⟩ := repack_polytime out hOut
  refine ⟨encode,hEncode,fun n gates reports rounds => ?_⟩
  rw [he]
  rfl

/-- Append the public number of Eval rounds to any QPT prefix whose core
width and public record counts have the given unary parameter compiler. -/
theorem appendSharedEvalPipeline_qpt {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ k, Fintype (M.tm.Γ k)] (P : ℕ → TargetCircuit → Prover) (hP : IsQPTProver P)
    (gates reports rounds : ℕ → TargetCircuit → ℕ)
    (hSizes : ∃ sizes : Str → Str, PolyTimeComputable sizes ∧ ∀ lam C,
      sizes (commonInput lam C) = input ![(P lam C).n,gates lam C,reports lam C,rounds lam C]) :
    IsQPTProver (fun lam C => appendSharedPipeline M.toTM2ComputableAux (P lam C)
      (sharedEvalBounds M (P lam C).n (gates lam C) (reports lam C)) rfl (rounds lam C)) := by
  obtain ⟨sizes,hSizes,hs⟩ := hSizes
  obtain ⟨bounds,hBounds,hb⟩ := sharedEvalBounds_polytime M
  refine appendSharedPipeline_qpt M.toTM2ComputableAux P hP
    (fun lam C => sharedEvalBounds M (P lam C).n (gates lam C) (reports lam C)) rounds
    (fun _ _ => rfl) ⟨bounds ∘ sizes,hBounds.comp hSizes,?_⟩
  intro lam C
  change bounds (sizes (commonInput lam C)) = _
  rw [hs,hb]

end

end QSampVerif.NativeEvalProgram

end


