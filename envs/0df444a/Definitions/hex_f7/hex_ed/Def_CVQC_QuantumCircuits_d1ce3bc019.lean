-- Prove2me | Definitions.hex_f7.hex_ed.Def_CVQC_QuantumCircuits_d1ce3bc019
-- name    : CVQC_QuantumCircuits_d1ce3bc019
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:07:51.168778+00:00
-- url     : https://prove2.me/theorems/f7eddabf-b82f-5c4c-8536-f703ebf355b4
-- title:
--   Authenticated Physical Rows
-- statement:
--   - **Authenticated Physical Rows.** Read the original physical row label in the selected trap block chart.
--   - **Distillation Survivor Offsets.** A live pad uses precisely the leaves whose base-four address has only zero digits or the chosen one-step survivor stride. The scan retains their original order, so it is also an exact list arithmetic implementation.
--   - **Distillation Survivor Scan.** Check exactly the base-four digits that contribute to a replayed live pad. Both lengths passed to the runtime are unary public tree sizes.
--   - **Distillation Survivor Sum.** Read a full unary-width table of leaf bits and sum exactly the bits that propagate to the survivor. The runtime does not iterate a growing quantum or verifier state.
--
--   The corresponding formal source files are [Lem_QSampVerif_AuthenticatedPhysicalRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AuthenticatedPhysicalRows.lean), [Lem_QSampVerif_NativeDistillationSurvivorOffsets](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationSurvivorOffsets.lean), [Lem_QSampVerif_NativeDistillationSurvivorScan](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationSurvivorScan.lean), [Lem_QSampVerif_NativeDistillationSurvivorSum](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationSurvivorSum.lean), [Lem_QSampVerif_NativeDistillationRoundAction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationRoundAction.lean), [Lem_QSampVerif_HonestMixedDistillationTree](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestMixedDistillationTree.lean), [Lem_QSampVerif_NativeDistillationMixedBasis](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationMixedBasis.lean), [Lem_QSampVerif_NativeDistillationHonestNode](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationHonestNode.lean), [Lem_QSampVerif_NativeFourTreeLeafReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourTreeLeafReplay.lean), [Lem_QSampVerif_NativeFourTreeFrontier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourTreeFrontier.lean), [Lem_QSampVerif_HonestBasicHadamardTree](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestBasicHadamardTree.lean), [Lem_QSampVerif_NativeFourOriginalLive](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalLive.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AuthenticatedPhysicalRows.lean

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

import Definitions.hex_4b.hex_6b.Def_CVQC_QuantumCircuits_6f0b53bf15
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_8b.hex_82.Def_CVQC_Cryptography_2682625586
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c
import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_AuthenticatedPhysicalRows


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private abbrev cvqcPrivate1_BlockSize (v : ℕ) := 3 * 7 ^ v

/-- Read the original physical row label in the selected trap block chart. -/
def physicalRowReport {v rows physical : ℕ} (locate : Fin rows × Fin (cvqcPrivate1_BlockSize v) ≃ Fin physical)
    (x : Qubits physical) : RegisterBasis v rows :=
  fun i => trapBankRowChart locate x i ∘ (finProdFinEquiv : Positions v ≃ Fin (cvqcPrivate1_BlockSize v))

/-- Lift the exact authenticated physical masks into the row keys used by the
literal native raw-report interpreter. -/
def physicalRegisterKey {v rows physical : ℕ} (locate : Fin rows × Fin (cvqcPrivate1_BlockSize v) ≃ Fin physical)
    (k : RegisterKeys v rows) : Fin physical → RealCopyWireKey :=
  selectedTrapRowKey locate (Function.Embedding.refl (Fin rows))
    (fun i => (flatTrapReport (k i).x, flatTrapReport (k i).z))

/-- Encode all retained logical data in the public physical row chart. -/
noncomputable def physicalRegisterEncoding {v rows physical : ℕ}
    (locate : Fin rows × Fin (cvqcPrivate1_BlockSize v) ≃ Fin physical) (π : Equiv.Perm (Positions v)) :
    Matrix (Qubits physical) (Qubits rows) ℂ :=
  (rowTensor (fun _ : Fin rows => trapBlockEncodingMatrix v (flatTrapPermutation π))).submatrix
    (trapBankRowChart locate) id

private theorem cvqcPrivate1_cipherBasis_as_matrix (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (b : Bool) (a : Report v) :
    cipherBasis v π k b a =
      (Distillation.wordPadMatrix (flatTrapReport k.x,flatTrapReport k.z) *
        trapBlockEncodingMatrix v (flatTrapPermutation π)) (flatTrapReport a) b := by
  unfold cipherBasis
  rw [encrypt_encodeWithTraps_flat, Matrix.mulVec_mulVec]
  change (∑ c : Bool, _ * (if c = b then 1 else 0)) = _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The logical instruction model and the native physical row adapter use
the same authenticated encoding for every logical state and reference basis
entry. In particular this applies after arbitrary prior accepted reports. -/
theorem encodeRegister_physical_rows {Ref : Type*} {v rows physical : ℕ}
    (locate : Fin rows × Fin (cvqcPrivate1_BlockSize v) ≃ Fin physical) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v rows) (ψ : Qubits rows → Ref → ℂ) (r : Ref) :
    (fun x => encodeRegister v rows π k ψ (physicalRowReport locate x) r) =
      realCopyRowPad (physicalRegisterKey locate k) *ᵥ (physicalRegisterEncoding locate π *ᵥ fun y => ψ y r) := by
  let chart := trapBankRowChart locate
  let P (i : Fin rows) := Distillation.wordPadMatrix (flatTrapReport (k i).x, flatTrapReport (k i).z)
  let E := trapBlockEncodingMatrix v (flatTrapPermutation π)
  have hPad : realCopyRowPad (physicalRegisterKey locate k) = (rowTensor P).submatrix chart chart := by
    exact selectedTrapRowKey_matrix locate (Function.Embedding.refl (Fin rows)) _
  rw [hPad, Matrix.mulVec_mulVec, physicalRegisterEncoding, Matrix.submatrix_mul_equiv, rowTensor_mul]
  funext x
  have hChart (i : Fin rows) : flatTrapReport (physicalRowReport locate x i) = chart x i := by
    funext j
    let e : Positions v ≃ Fin (cvqcPrivate1_BlockSize v) := finProdFinEquiv
    change chart x i (e (e.symm j)) = chart x i j
    rw [Equiv.apply_symm_apply]
  unfold encodeRegister
  simp only [cvqcPrivate1_cipherBasis_as_matrix, hChart]
  rfl

/-- An arbitrary authenticated logical branch may be fed directly to the
literal native physical-layer theorem, retaining its original pad keys. -/
theorem encodeRegister_compiled_readout {v rows n : ℕ}
    (locate : Fin rows × Fin (cvqcPrivate1_BlockSize v) ≃ Fin (n+2)) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v rows) (ψ : Qubits rows → ℂ) (c : Layered n) (slots : ℕ)
    (hSlots : (brickworkCompiledStrips c).length ≤ slots)
    (reports : ℕ → RealCopyColumnRecord (n+2)) (raw : Qubits (n+2)) :
    let run := runRealCopyCompiled c slots (physicalRegisterKey locate k) reports
    let input := fun x => encodeRegister v rows π k (fun y (_ : Unit) => ψ y) (physicalRowReport locate x) ()
    ‖(run.2 *ᵥ input) raw‖ ^ 2 =
      ((2 : ℝ) ^ (n+2))⁻¹ ^ (8 * slots) *
        ‖runLayered (brickworkPaddedCircuit c) (physicalRegisterEncoding locate π *ᵥ ψ)
          (realCopyDecodeOutput run.1 raw)‖ ^ 2 := by
  dsimp only
  rw [encodeRegister_physical_rows]
  exact runRealCopyCompiled_readout c slots hSlots (physicalRegisterKey locate k) reports
    (physicalRegisterEncoding locate π *ᵥ ψ) raw

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationSurvivorOffsets


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.Distillation

private def cvqcPrivate2_base4Digit (i level : ℕ) : ℕ := i/4^level%4

private theorem cvqcPrivate2_lower_base4Digit (i height : ℕ) (level : Fin height) :
    cvqcPrivate2_base4Digit i level.val = cvqcPrivate2_base4Digit (i%4^height) level.val := by
  let t := 4^level.val
  let q := i/4^height
  let r := i%4^height
  have ht : 0 < t := Nat.pow_pos (by decide)
  have hh : height = level.val+(height-(level.val+1))+1 := by have := level.isLt; omega
  have hMultiple : 4^height*q = t*(4*(4^(height-(level.val+1))*q)) := by
    have hPow : 4^height = (4^level.val*4^(height-(level.val+1)))*4 := by
      rw [← pow_add,← pow_succ,← hh]
    rw [hPow]
    dsimp only [t]
    ac_rfl
  have hi : r+4^height*q = i := Nat.mod_add_div i (4^height)
  change i/t%4 = r/t%4
  calc
    _ = (r+t*(4*(4^(height-(level.val+1))*q)))/t%4 := by rw [← hMultiple,hi]
    _ = _ := by rw [Nat.add_mul_div_left _ _ ht,Nat.add_mul_mod_self_left]

private theorem cvqcPrivate2_survivorOffsets_bound (stride height : ℕ) (hs : stride < 4) (i : ℕ)
    (hi : i ∈ distillationSurvivorOffsets stride height) : i < 4^height := by
  induction height generalizing i with
  | zero =>
    have h : i = 0 := by simpa [distillationSurvivorOffsets] using hi
    simp [h]
  | succ height ih =>
    rw [distillationSurvivorOffsets,List.mem_append] at hi
    rcases hi with h | h
    · exact (ih i h).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      calc
        _ < stride*4^height+4^height := Nat.add_lt_add_left (ih j hj) _
        _ = (stride+1)*4^height := by rw [Nat.succ_mul]
        _ ≤ 4^(height+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hs

private theorem cvqcPrivate2_survivorOffsets_order (stride height : ℕ) (h0 : 0 < stride) (h4 : stride < 4) :
    (distillationSurvivorOffsets stride height).Pairwise (· < ·) := by
  induction height with
  | zero => simp [distillationSurvivorOffsets]
  | succ height ih =>
    rw [distillationSurvivorOffsets,List.pairwise_append,List.pairwise_map]
    refine ⟨ih,ih.imp (fun h => Nat.add_lt_add_left h _),?_⟩
    intro a ha b hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    have hA := cvqcPrivate2_survivorOffsets_bound stride height h4 a ha
    have hUpper : 4^height ≤ stride*4^height :=
      Nat.le_mul_of_pos_left (4^height) h0
    omega

private theorem cvqcPrivate2_survivorOffsets_digits (stride height : ℕ) (h4 : stride < 4) (i : ℕ) :
    i ∈ distillationSurvivorOffsets stride height ↔
      i < 4^height ∧ ∀ level : Fin height, cvqcPrivate2_base4Digit i level.val = 0 ∨ cvqcPrivate2_base4Digit i level.val = stride := by
  induction height generalizing i with
  | zero => simp [distillationSurvivorOffsets]
  | succ height ih =>
    let w := 4^height
    let q := i/w
    let r := i%w
    have hw : 0 < w := Nat.pow_pos (by decide)
    have hr : r < w := Nat.mod_lt _ hw
    have hi : r+w*q = i := Nat.mod_add_div i w
    have hTop : i < 4^(height+1) → cvqcPrivate2_base4Digit i height = q := by
      intro h
      have hq : q < 4 := (Nat.div_lt_iff_lt_mul hw).2 (by simpa only [pow_succ',w] using h)
      exact Nat.mod_eq_of_lt hq
    constructor
    · intro hMem
      have hBound := cvqcPrivate2_survivorOffsets_bound stride (height+1) h4 i hMem
      refine ⟨hBound,?_⟩
      rw [distillationSurvivorOffsets,List.mem_append] at hMem
      have hChild : r ∈ distillationSurvivorOffsets stride height ∧ (q = 0 ∨ q = stride) := by
        rcases hMem with h | h
        · have hlt := cvqcPrivate2_survivorOffsets_bound stride height h4 i h
          have hr' : r = i := Nat.mod_eq_of_lt hlt
          exact ⟨hr'.symm ▸ h,Or.inl (Nat.div_eq_of_lt hlt)⟩
        · obtain ⟨j,hj,he⟩ := List.mem_map.mp h
          have hj' : j < w := cvqcPrivate2_survivorOffsets_bound stride height h4 j hj
          have hEq : i = j+w*stride := by rw [← he]; ac_rfl
          have hrj : r = j := by
            change i%w = j
            rw [hEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj']
          have hqj : q = stride := by
            change i/w = stride
            rw [hEq,Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hj',Nat.zero_add]
          exact ⟨hrj.symm ▸ hj,Or.inr hqj⟩
      intro level
      by_cases hLevel : level.val < height
      · let l : Fin height := ⟨level.val,hLevel⟩
        have hLow : cvqcPrivate2_base4Digit i level.val = cvqcPrivate2_base4Digit r l.val := cvqcPrivate2_lower_base4Digit i height l
        rw [hLow]
        exact ((ih r).mp hChild.1).2 l
      · have he : level.val = height := by have := level.isLt; omega
        rw [he,hTop hBound]
        exact hChild.2
    · rintro ⟨hBound,hChecks⟩
      have hq : q = 0 ∨ q = stride := by
        have h := hChecks (Fin.last height)
        change cvqcPrivate2_base4Digit i height = 0 ∨ cvqcPrivate2_base4Digit i height = stride at h
        rwa [hTop hBound] at h
      have hChild : r ∈ distillationSurvivorOffsets stride height := (ih r).mpr ⟨hr,fun level => by
        have hLow : cvqcPrivate2_base4Digit i level.val = cvqcPrivate2_base4Digit r level.val := cvqcPrivate2_lower_base4Digit i height level
        have h := hChecks level.castSucc
        change cvqcPrivate2_base4Digit i level.val = 0 ∨ cvqcPrivate2_base4Digit i level.val = stride at h
        rwa [hLow] at h⟩
      rw [distillationSurvivorOffsets,List.mem_append]
      rcases hq with hq | hq
      · have he : r = i := by rwa [hq,Nat.mul_zero,Nat.add_zero] at hi
        exact Or.inl (he ▸ hChild)
      · apply Or.inr
        refine List.mem_map.mpr ⟨r,hChild,?_⟩
        calc
          _ = r+w*q := by rw [hq]; ac_rfl
          _ = i := hi

/-- A live pad uses precisely the leaves whose base-four address has only
zero digits or the chosen one-step survivor stride. The scan retains their
original order, so it is also an exact list arithmetic implementation. -/
theorem distillationSurvivorOffsets_eq_scan (stride height : ℕ) (h0 : 0 < stride) (h4 : stride < 4) :
    distillationSurvivorOffsets stride height =
      (List.range (4^height)).filter (fun i => decide (∀ level : Fin height,
        i/4^level.val%4 = 0 ∨ i/4^level.val%4 = stride)) := by
  apply List.Pairwise.eq_of_mem_iff (cvqcPrivate2_survivorOffsets_order stride height h0 h4)
    (List.pairwise_lt_range.filter _)
  intro i
  rw [cvqcPrivate2_survivorOffsets_digits stride height h4 i,List.mem_filter,List.mem_range,decide_eq_true_eq]
  rfl

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationSurvivorScan


set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open Classical QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private abbrev cvqcPrivate3_highDigitOK (stride offset width : ℕ) : Prop :=
  offset/width%4 = 0 ∨ offset/width%4 = stride

private theorem cvqcPrivate3_badDigit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ size stride offset width upper,
      f (input (![size,stride,offset,width,upper] : Fin 5 → ℕ)) =
        if width = upper ∧ 4*width ≤ size ∧ ¬cvqcPrivate3_highDigitOK stride offset width then [true] else [] := by
  let q (a : Fin 5 → ℕ) := a 2/a 3
  have hq : HasProgram q := UnaryVariableDivision.div (argument 2) (argument 3)
  let d (a : Fin 5 → ℕ) := q a-4*(q a/4)
  have hd : HasProgram d := sub hq (mul (constant 4) (UnaryVariableDivision.div hq (constant 4)))
  let count (a : Fin 5 → ℕ) :=
    if a 3 < a 4 then 0 else if a 4 < a 3 then 0 else if a 0 < 4*a 3 then 0 else
      if d a < 1 then 0 else if d a < a 1 then 1 else if a 1 < d a then 1 else 0
  have hCount : HasProgram count :=
    ifLt (argument 3) (argument 4) (constant 0) (ifLt (argument 4) (argument 3) (constant 0)
      (ifLt (argument 0) (mul (constant 4) (argument 3)) (constant 0)
        (ifLt hd (constant 1) (constant 0) (ifLt hd (argument 1) (constant 1)
          (ifLt (argument 1) hd (constant 1) (constant 0))))))
  obtain ⟨f,hf,h⟩ := hCount
  refine ⟨f,hf,?_⟩
  intro size stride offset width upper
  rw [h]
  have hDigit : offset/width-4*((offset/width)/4) = offset/width%4 := by
    have he := Nat.mod_add_div (offset/width) 4
    omega
  change unary (if width < upper then 0 else if upper < width then 0 else if size < 4*width then 0 else
    if offset/width-4*((offset/width)/4) < 1 then 0 else if offset/width-4*((offset/width)/4) < stride then 1 else
      if stride < offset/width-4*((offset/width)/4) then 1 else 0) = _
  rw [hDigit]
  rcases lt_trichotomy width upper with hLT | hEQ | hGT
  · simp [hLT,Nat.ne_of_lt hLT,unary]
  · subst upper
    by_cases hSize : 4*width ≤ size
    · rcases lt_trichotomy (offset/width%4) stride with hLow | hSame | hHigh
      · by_cases hZero : offset/width%4 = 0
        · simp [cvqcPrivate3_highDigitOK,hSize,Nat.not_lt_of_ge hSize,hZero,unary]
        · simp [cvqcPrivate3_highDigitOK,hSize,Nat.not_lt_of_ge hSize,hZero,hLow,Nat.ne_of_lt hLow,unary]
      · simp [cvqcPrivate3_highDigitOK,hSize,Nat.not_lt_of_ge hSize,hSame,unary]
      · have hZero : offset/width%4 ≠ 0 := by omega
        simp [cvqcPrivate3_highDigitOK,hSize,Nat.not_lt_of_ge hSize,hZero,hHigh,Nat.ne_of_gt hHigh,unary]
    · simp [hSize,Nat.lt_of_not_ge hSize,unary]
  · simp [hGT,Nat.not_lt_of_ge hGT.le,Nat.ne_of_gt hGT,unary]

private theorem cvqcPrivate3_nilFold_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ w, f w = [w.isEmpty] := by
  let advance (_ _ : Bool) := false
  refine ⟨fun w => [w.foldl advance true],FiniteStateReadout.polytime advance (fun b => [b]) true,?_⟩
  intro w
  have he (l : Str) : l.foldl advance false = false := by
    induction l with
    | nil => rfl
    | cons b bs ih => exact ih
  cases w with
  | nil => rfl
  | cons b bs => exact congrArg (fun a => [a]) (he bs)

private theorem cvqcPrivate3_survivorScanBit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ size stride offset,
      f (input (![size,stride,offset] : Fin 3 → ℕ)) =
        [decide (∀ w ∈ basicTreeWidths size, cvqcPrivate3_highDigitOK stride offset w)] := by
  obtain ⟨bad,hBad,hb⟩ := cvqcPrivate3_badDigit_polytime
  obtain ⟨power,hPower,hp⟩ := UnaryCeilingPower.polytime 4 4 1 (by decide) (by decide) (by decide)
  obtain ⟨noBad,hNoBad,hn⟩ := cvqcPrivate3_nilFold_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let size := field 0 ∘ pair 0
  let stride := field 1 ∘ pair 0
  let offset := field 2 ∘ pair 0
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let width := inc ∘ pair 1
  have hWidth : PolyTimeComputable width := hInc.comp (hPair 1)
  let args (w : Str) := tup [size w,stride w,offset w,width w,power (width w)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [size,stride,offset,width,power ∘ width]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (hField 0).comp (hPair 0)
    · exact (hField 1).comp (hPair 0)
    · exact (hField 2).comp (hPair 0)
    · exact hWidth
    · exact hPower.comp hWidth
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime (hBad.comp hArgs)
  let same := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hSame : PolyTimeComputable same := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => noBad (loop (tup [same w,field 0 w])),hNoBad.comp (hLoop.comp (hSame.tup2 (hField 0))),?_⟩
  intro n s o
  let hdr := input (![n,s,o] : Fin 3 → ℕ)
  have hSize : field 0 hdr = unary n := hF 0 ![unary n,unary s,unary o]
  have hSame' : same hdr = hdr := by simp [same,StringTransducers.rewriteBits]
  have hAt (i : ℕ) : (bad ∘ args) (tup [hdr,unary i]) =
      if i+1 = 4^Nat.clog 4 (i+1) ∧ 4*(i+1) ≤ n ∧ ¬cvqcPrivate3_highDigitOK s o (i+1) then [true] else [] := by
    let w := tup [hdr,unary i]
    have h0 : pair 0 w = hdr := hP 0 ![hdr,unary i]
    have h1 : pair 1 w = unary i := hP 1 ![hdr,unary i]
    have hN : size w = unary n := (congrArg (field 0) h0).trans hSize
    have hS : stride w = unary s := (congrArg (field 1) h0).trans (hF 1 ![unary n,unary s,unary o])
    have hO : offset w = unary o := (congrArg (field 2) h0).trans (hF 2 ![unary n,unary s,unary o])
    have hW : width w = unary (i+1) := by
      change inc (pair 1 w) = _
      rw [h1]
      simp [inc,StringTransducers.rewriteBits,unary,List.replicate_succ]
    change bad (tup [size w,stride w,offset w,width w,power (width w)]) = _
    rw [hN,hS,hO,hW,hp]
    exact hb n s o (i+1) (4^Nat.clog 4 (i+1))
  change noBad (loop (tup [same hdr,field 0 hdr])) = _
  rw [hSame',hSize,h,List.flatMap_congr (fun i _ => hAt i),hn]
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  simp only [List.isEmpty_iff,List.flatMap_eq_nil_iff,decide_eq_true_eq]
  constructor
  · intro hOK w hw
    obtain ⟨hm,hFilter⟩ := List.mem_filter.mp hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hPow,hBound⟩ := of_decide_eq_true hFilter
    by_contra hNo
    have hFail := hOK i hi
    rw [if_pos ⟨hPow.symm,hBound,hNo⟩] at hFail
    contradiction
  · intro hOK i hi
    by_cases he : i+1 = 4^Nat.clog 4 (i+1) ∧ 4*(i+1) ≤ n ∧ ¬cvqcPrivate3_highDigitOK s o (i+1)
    · have hMem : i+1 ∈ basicTreeWidths n :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i,hi,rfl⟩,decide_eq_true ⟨he.1.symm,he.2.1⟩⟩
      exact False.elim (he.2.2 (hOK _ hMem))
    · exact if_neg he

/-- Check exactly the base-four digits that contribute to a replayed live
pad. Both lengths passed to the runtime are unary public tree sizes. -/
theorem distillationSurvivorHit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ height stride offset, 0 < stride → stride < 4 → offset < 4^height →
      f (input (![4^height,stride,offset] : Fin 3 → ℕ)) =
        [decide (offset ∈ distillationSurvivorOffsets stride height)] := by
  obtain ⟨f,hf,h⟩ := cvqcPrivate3_survivorScanBit_polytime
  refine ⟨f,hf,?_⟩
  intro height stride offset h0 h4 ho
  rw [h,basicTreeWidths_eq,distillationSurvivorOffsets_eq_scan _ _ h0 h4]
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.mem_filter,List.mem_range,ho,true_and]
  constructor
  · intro hAll l
    exact hAll (4^l.val) (List.mem_map.mpr ⟨l,List.mem_finRange _,rfl⟩)
  · intro hAll w hw
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hw
    exact hAll l

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationSurvivorSum


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.Distillation

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate4_parity_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ w : List (ZMod 2), f (w.map (fun b => decide (b = 1))) = [decide (w.sum = 1)] := by
  let out (b : Bool) := [b]
  refine ⟨fun w => out (w.foldl Bool.xor false),FiniteStateReadout.polytime Bool.xor out false,?_⟩
  have hAdd (a b : ZMod 2) : Bool.xor (decide (a = 1)) (decide (b = 1)) = decide (a+b = 1) := by decide +revert
  have h (w : List (ZMod 2)) (a : ZMod 2) :
      (w.map (fun b => decide (b = 1))).foldl Bool.xor (decide (a = 1)) = decide (a+w.sum = 1) := by
    induction w generalizing a with
    | nil => simp
    | cons b bs ih => rw [List.map_cons,List.foldl_cons,hAdd,ih,List.sum_cons,add_assoc]
  intro w
  change out ((w.map (fun b => decide (b = 1))).foldl Bool.xor false) = _
  rw [show false = decide ((0 : ZMod 2) = 1) by decide,h]
  simp [out]

private theorem cvqcPrivate4_survivorBitMask_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (selected bit : Bool), f [selected,bit] = [selected && bit] := by
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 2 (fun w => [w.getD 0 false && w.getD 1 false])
  refine ⟨f,hf,fun inc b => ?_⟩
  rw [h _ (by simp)]
  rfl

open Classical in
/-- Read a full unary-width table of leaf bits and sum exactly the bits
that propagate to the survivor. The runtime does not iterate a growing
quantum or verifier state. -/
theorem distillationSurvivorSum_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ height stride (value : ℕ → ZMod 2), 0 < stride → stride < 4 →
      f (tup [unary (4^height),unary stride,
        tup ((List.range (4^height)).map fun i => [decide (value i = 1)])]) =
        [decide (((distillationSurvivorOffsets stride height).map value).sum = 1)] := by
  obtain ⟨hit,hHit,hh⟩ := distillationSurvivorHit_polytime
  obtain ⟨look,hLook,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨keep,hKeep,hk⟩ := cvqcPrivate4_survivorBitMask_polytime
  obtain ⟨parity,hParity,hp⟩ := cvqcPrivate4_parity_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let args (w : Str) := tup [field 0 (pair 0 w),field 1 (pair 0 w),pair 1 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0 ∘ pair 0,field 1 ∘ pair 0,pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hField 0).comp (hPair 0)
    · exact (hField 1).comp (hPair 0)
    · exact hPair 1
  let bit (w : Str) := look (tup [pair 1 w,field 2 (pair 0 w)])
  have hBit : PolyTimeComputable bit := hLook.comp ((hPair 1).tup2 ((hField 2).comp (hPair 0)))
  let emit (w : Str) := keep (hit (args w) ++ bit w)
  have hEmit : PolyTimeComputable emit := hKeep.comp ((hHit.comp hArgs).append hBit)
  obtain ⟨scan,hScan,hs⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let same := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hSame : PolyTimeComputable same := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => parity (scan (tup [same w,field 0 w])),hParity.comp (hScan.comp (hSame.tup2 (hField 0))),?_⟩
  intro depth stride value h0 h4
  let size := 4^depth
  let bytes := (List.range size).map fun i => [decide (value i = 1)]
  let hdr := tup [unary size,unary stride,tup bytes]
  let good := distillationSurvivorOffsets stride depth
  let masked (i : ℕ) := if i ∈ good then value i else 0
  have hSame' : same hdr = hdr := by simp [same,StringTransducers.rewriteBits]
  have hSize : field 0 hdr = unary size := hF 0 ![unary size,unary stride,tup bytes]
  have hRow (i : ℕ) (hi : i < size) : emit (tup [hdr,unary i]) = [decide (masked i = 1)] := by
    let w := tup [hdr,unary i]
    have hHdr : pair 0 w = hdr := hP 0 ![hdr,unary i]
    have hIndex : pair 1 w = unary i := hP 1 ![hdr,unary i]
    have hArgs' : args w = input (![size,stride,i] : Fin 3 → ℕ) := by
      change tup [field 0 (pair 0 w),field 1 (pair 0 w),pair 1 w] = _
      rw [hHdr,hIndex,hSize,show field 1 hdr = unary stride from hF 1 ![unary size,unary stride,tup bytes]]
      rfl
    have hBit' : bit w = [decide (value i = 1)] := by
      change look (tup [pair 1 w,field 2 (pair 0 w)]) = _
      rw [hHdr,hIndex,show field 2 hdr = tup bytes from hF 2 ![unary size,unary stride,tup bytes],
        hl _ _ (by simpa [bytes] using hi)]
      simp [bytes]
    change keep (hit (args w) ++ bit w) = _
    rw [hArgs',hBit',hh depth stride i h0 h4 hi]
    change keep [decide (i ∈ good),decide (value i = 1)] = _
    rw [hk]
    by_cases hMem : i ∈ good <;> simp [hMem,masked]
  have hSum : ((List.range size).map masked).sum = (good.map value).sum := by
    let pred := fun i => decide (i ∈ good)
    have hFilter : (List.range size).filter pred = good := by
      apply List.Pairwise.eq_of_mem_iff (List.pairwise_lt_range.filter _)
      · rw [show good = distillationSurvivorOffsets stride depth from rfl,
          distillationSurvivorOffsets_eq_scan _ _ h0 h4]
        exact List.pairwise_lt_range.filter _
      · intro i
        simp only [List.mem_filter,List.mem_range,pred,decide_eq_true_eq]
        exact ⟨And.right,fun hMem => ⟨by
          rw [show good = distillationSurvivorOffsets stride depth from rfl,
            distillationSurvivorOffsets_eq_scan _ _ h0 h4] at hMem
          exact List.mem_range.mp (List.mem_filter.mp hMem).1,hMem⟩⟩
    rw [← hFilter]
    have hMasked (xs : List ℕ) : (xs.map masked).sum = ((xs.filter pred).map value).sum := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        by_cases he : x ∈ good <;> simp [pred,masked,he,ih]
    exact hMasked _
  change parity (scan (tup [same hdr,field 0 hdr])) = _
  rw [hSame',hSize,hs,List.flatMap_congr (fun i hi => hRow i (List.mem_range.mp hi))]
  have hBits :
      (List.range size).flatMap (fun i => [decide (masked i = 1)]) =
        ((List.range size).map masked).map (fun b => decide (b = 1)) := by
    simpa only [List.flatMap_map,List.map_map,Function.comp_def] using
      List.flatMap_singleton' ((List.range size).map fun i => decide (masked i = 1))
  rw [hBits,hp,hSum]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationRoundAction


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer
open scoped Classical Matrix

noncomputable section

/-- The literal CNOT pullback of one aligned four-copy coordinate. -/
def distillationColumnBasis (reverse : Bool) (x : Qubits 4) : Qubits 4 :=
  if reverse then backwardReverseControls x else backward x

private def cvqcPrivate5_placedColumnBasis {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (i : Fin n) (x : Qubits ambient) : Qubits ambient :=
  Steane.replaceBits (fourCopyColumn place i) x (distillationColumnBasis (pattern i) (x ∘ fourCopyColumn place i))

private theorem cvqcPrivate5_placedColumnBasis_on {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (i : Fin n) (x : Qubits ambient) (j : Fin 4) :
    cvqcPrivate5_placedColumnBasis pattern place i x (place (j,i)) =
      distillationColumnBasis (pattern i) (x ∘ fourCopyColumn place i) j :=
  Steane.replaceBits_inside (fourCopyColumn place i) x _ j

private theorem cvqcPrivate5_placedColumnBasis_off {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (i : Fin n) (x : Qubits ambient) (j : Fin ambient)
    (h : j ∉ Set.range (fourCopyColumn place i)) : cvqcPrivate5_placedColumnBasis pattern place i x j = x j :=
  Steane.replaceBits_outside (fourCopyColumn place i) x _ j h

/-- Pull back all aligned columns of the native distillation word. -/
def distillationNodeBasis {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (x : Qubits ambient) : Qubits ambient :=
  (List.finRange n).foldr (cvqcPrivate5_placedColumnBasis pattern place) x

/-- Every physical column follows its specified ordinary or reversed
three-CNOT word. The other columns leave both its copy labels and wire
ordering intact. -/
theorem distillationNodeBasis_at {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (x : Qubits ambient) (j : Fin 4) (i : Fin n) :
    distillationNodeBasis pattern place x (place (j,i)) =
      distillationColumnBasis (pattern i) (x ∘ fourCopyColumn place i) j := by
  have hFold (order : List (Fin n)) (hDistinct : order.Nodup) (j : Fin 4) :
      order.foldr (cvqcPrivate5_placedColumnBasis pattern place) x (place (j,i)) =
        if i ∈ order then distillationColumnBasis (pattern i) (x ∘ fourCopyColumn place i) j else x (place (j,i)) := by
    induction order generalizing j with
    | nil => simp
    | cons t rest ih =>
      obtain ⟨hFresh,hRest⟩ := List.nodup_cons.mp hDistinct
      rw [List.foldr_cons]
      by_cases he : t = i
      · subst t
        rw [cvqcPrivate5_placedColumnBasis_on]
        have hCol : rest.foldr (cvqcPrivate5_placedColumnBasis pattern place) x ∘ fourCopyColumn place i =
            x ∘ fourCopyColumn place i := by
          funext u
          change rest.foldr (cvqcPrivate5_placedColumnBasis pattern place) x (place (u,i)) = x (place (u,i))
          rw [ih hRest u,if_neg hFresh]
        rw [hCol]
        simp
      · have hOff : place (j,i) ∉ Set.range (fourCopyColumn place t) := by
          rintro ⟨u,hu⟩
          exact he (congrArg Prod.snd (place.injective hu))
        rw [cvqcPrivate5_placedColumnBasis_off _ _ _ _ _ hOff,ih hRest]
        simp [Ne.symm he]
  simpa only [distillationNodeBasis,List.mem_finRange,if_true] using hFold _ (List.nodup_finRange n) j

theorem distillationNodeBasis_outside {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (x : Qubits ambient) (i : Fin ambient) (hi : i ∉ Set.range place) :
    distillationNodeBasis pattern place x i = x i := by
  unfold distillationNodeBasis
  induction List.finRange n with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldr_cons,cvqcPrivate5_placedColumnBasis_off,ih]
    rintro ⟨k,hk⟩
    exact hi ⟨(k,j),hk⟩

private def cvqcPrivate5_columnWord {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (i : Fin n) : List (Instr ambient) :=
  (if pattern i then reverseControlsWord else word).map (Steane.embedInstr (fourCopyColumn place i))

private theorem cvqcPrivate5_run_columnWord {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (i : Fin n) (ψ : QState ambient) (x : Qubits ambient) :
    runLayer (cvqcPrivate5_columnWord pattern place i) ψ x = ψ (cvqcPrivate5_placedColumnBasis pattern place i x) := by
  let e := fourCopyColumn place i
  let w := if pattern i then reverseControlsWord else word
  change runLayered (Steane.embedCircuit e [w]) ψ x = _
  rw [Steane.runEmbedded_apply]
  change runLayer w (fun y => ψ (Steane.replaceBits e x y)) (x ∘ e) = _
  cases h : pattern i with
  | false =>
    simpa [w,h,cvqcPrivate5_placedColumnBasis,distillationColumnBasis,e] using
      run_word_apply (fun y => ψ (Steane.replaceBits e x y)) (x ∘ e)
  | true =>
    simpa [w,h,cvqcPrivate5_placedColumnBasis,distillationColumnBasis,e] using
      run_reverseControlsWord_apply (fun y => ψ (Steane.replaceBits e x y)) (x ∘ e)

private theorem cvqcPrivate5_run_columnWords {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (order : List (Fin n)) (ψ : QState ambient) (x : Qubits ambient) :
    runLayer (order.flatMap (cvqcPrivate5_columnWord pattern place)) ψ x =
      ψ (order.foldr (cvqcPrivate5_placedColumnBasis pattern place) x) := by
  induction order generalizing ψ with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons]
    change ((cvqcPrivate5_columnWord pattern place i ++ rest.flatMap (cvqcPrivate5_columnWord pattern place)).foldl _ ψ) x = _
    rw [List.foldl_append]
    exact (ih (runLayer (cvqcPrivate5_columnWord pattern place i) ψ)).trans (cvqcPrivate5_run_columnWord pattern place i ψ _)

/-- Hadamards on the marked measured coordinates and identity elsewhere.
The matrix is indexed by the actual ambient wires and retains arbitrary
spectator entanglement. -/
def distillationReadMatrix {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (j : Fin ambient) : Matrix Bool Bool ℂ :=
  if ∃ i, fourCopyReadout place i = j ∧ measuredPattern pattern i = true then hMat else 1

theorem distillationReadMatrix_at {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (i : Fin (3*n)) :
    distillationReadMatrix pattern place (fourCopyReadout place i) = if measuredPattern pattern i then hMat else 1 := by
  unfold distillationReadMatrix
  have h : (∃ j, fourCopyReadout place j = fourCopyReadout place i ∧ measuredPattern pattern j = true) ↔
      measuredPattern pattern i = true :=
    ⟨fun ⟨j,hj,h⟩ => (fourCopyReadout place).injective hj ▸ h, fun h => ⟨i,rfl,h⟩⟩
  exact if_congr h rfl rfl

private def cvqcPrivate5_readWord {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (i : Fin (3*n)) : List (Instr ambient) :=
  if measuredPattern pattern i then [.h (fourCopyReadout place i)] else []

private theorem cvqcPrivate5_run_readWords {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (order : List (Fin (3*n))) (ψ : QState ambient) :
    runLayer (order.flatMap (cvqcPrivate5_readWord pattern place)) ψ =
      (order.map (fourCopyReadout place)).foldl (fun φ j => apply1 (distillationReadMatrix pattern place j) j φ) ψ := by
  induction order generalizing ψ with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons,List.map_cons,List.foldl_cons]
    change (cvqcPrivate5_readWord pattern place i ++ rest.flatMap (cvqcPrivate5_readWord pattern place)).foldl _ ψ = _
    rw [List.foldl_append]
    have hOne : runLayer (cvqcPrivate5_readWord pattern place i) ψ =
        apply1 (distillationReadMatrix pattern place (fourCopyReadout place i)) (fourCopyReadout place i) ψ := by
      rw [distillationReadMatrix_at]
      cases h : measuredPattern pattern i
      · simp only [cvqcPrivate5_readWord,h,Bool.false_eq_true,if_false,runLayer,List.foldl_nil]
        funext x
        simp [apply1,Matrix.one_apply]
      · simp only [cvqcPrivate5_readWord,h,if_true,runLayer,List.foldl_cons,List.foldl_nil,Instr.apply]
    change runLayer (rest.flatMap _) (runLayer (cvqcPrivate5_readWord pattern place i) ψ) = _
    rw [hOne,ih]

private theorem cvqcPrivate5_nativeDistillationRound_flatten {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) :
    (nativeDistillationRound pattern place).circ.flatten =
      (List.finRange n).flatMap (cvqcPrivate5_columnWord pattern place) ++
        (List.finRange (3*n)).flatMap (cvqcPrivate5_readWord pattern place) := by
  change (singletonLayers ((nativeDistillationJobs pattern place).map CircuitTemplate.instantiated).flatten).flatten = _
  rw [show ∀ c : Layered ambient, (singletonLayers c).flatten = c.flatten from fun c => by
    simpa only [singletonLayers,List.flatMap] using List.flatMap_singleton' c.flatten]
  unfold nativeDistillationJobs
  rw [List.map_append,List.flatten_append,List.flatten_append]
  have hFlat {ι α : Type} (xs : List ι) (f : ι → List (List α)) :
      ((xs.map f).flatten).flatten = xs.flatMap (fun i => (f i).flatten) := by
    induction xs with
    | nil => rfl
    | cons i rest ih => simp only [List.map_cons,List.flatten_cons,List.flatten_append,List.flatMap_cons,ih]
  congr 1
  · simp only [List.ofFn_eq_map,List.map_map,Function.comp_def,hFlat]
    apply List.flatMap_congr (fun i _ => ?_)
    change ([(if pattern i then reverseControlsWord else word).map
      (Steane.embedInstr (fourCopyColumn place i))]).flatten = _
    simp [cvqcPrivate5_columnWord]
  · simp only [List.ofFn_eq_map,List.map_map,Function.comp_def,hFlat]
    apply List.flatMap_congr (fun i _ => ?_)
    change (Steane.embedCircuit _ (if measuredPattern pattern i then [[.h 0]] else [])).flatten = _
    cases h : measuredPattern pattern i <;> simp only [cvqcPrivate5_readWord,h,Bool.false_eq_true,if_false,if_true] <;> rfl

/-- The exact native mixed-basis round on the original ambient state.
First apply the coordinatewise CNOT pullback, then the tensor of the
actual measured-wire basis rotations. -/
theorem nativeDistillationRound_action {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (ψ : QState ambient) :
    runLayered (nativeDistillationRound pattern place).circ ψ =
      rowTensor (distillationReadMatrix pattern place) *ᵥ (fun x => ψ (distillationNodeBasis pattern place x)) := by
  rw [runLayered_eq_runLayer_flatten,cvqcPrivate5_nativeDistillationRound_flatten]
  rw [show ∀ a b : List (Instr ambient), runLayer (a ++ b) ψ = runLayer b (runLayer a ψ) from
    fun _ _ => List.foldl_append]
  rw [show runLayer ((List.finRange n).flatMap (cvqcPrivate5_columnWord pattern place)) ψ =
    (fun x => ψ (distillationNodeBasis pattern place x)) from funext (cvqcPrivate5_run_columnWords pattern place _ ψ)]
  rw [cvqcPrivate5_run_readWords,rowSweep_eq_rowTensor _ _ ((List.nodup_finRange _).map (fourCopyReadout place).injective)]
  congr 2
  funext j
  by_cases h : j ∈ (List.finRange (3*n)).map (fourCopyReadout place)
  · rw [if_pos h]
  · rw [if_neg h]
    symm
    unfold distillationReadMatrix
    rw [if_neg]
    rintro ⟨i,hi,_⟩
    exact h (hi ▸ List.mem_map_of_mem (List.mem_finRange i))

end

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestMixedDistillationTree


set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.Distillation

open scoped Matrix Classical

private abbrev cvqcPrivate6_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate6_Key (n : ℕ) := cvqcPrivate6_Word n × cvqcPrivate6_Word n
private abbrev cvqcPrivate6_Copies (n : ℕ) := Fin 4 → cvqcPrivate6_Word n
private abbrev cvqcPrivate6_Reports (n : ℕ) := Fin 3 → cvqcPrivate6_Word n

/-- Execute the actual physical mixed-control tree with its original leaf pads
and per-node strict checks. The first copy remains quantum at each node. -/
noncomputable def honestMixedDistillationTree {w : ℕ} (pattern : Fin w → Bool) (check : cvqcPrivate6_Reports w → Prop)
    (physical : cvqcPrivate6_Word w → ℂ) : (h : ℕ) → LeafPads w h → TreeReports w h → cvqcPrivate6_Word w → ℂ
  | 0, k, _ => wordPadMatrix k *ᵥ physical
  | h+1, k, r =>
    let children := fun j : Fin 4 => (distillationTreePadEquiv pattern h (k j)).1
    let seed := fun x : cvqcPrivate6_Copies w => ∏ j, honestMixedDistillationTree pattern check physical h (k j) (r.1 j) (x j)
    acceptedDistillationPadded pattern check children seed r.2

theorem acceptedDistillationPadded_smul {w : ℕ} (p : Fin w → Bool) (check : cvqcPrivate6_Reports w → Prop)
    (k : Fin 4 → cvqcPrivate6_Key w) (c : ℂ) (seed : cvqcPrivate6_Copies w → ℂ) (r : cvqcPrivate6_Reports w) :
    acceptedDistillationPadded p check k (c • seed) r = c • acceptedDistillationPadded p check k seed r := by
  unfold acceptedDistillationPadded
  dsimp only
  split
  · funext u
    have h : (c • seed) ∘ mixedControlBackward (publicFrameSplit p) =
        c • (seed ∘ mixedControlBackward (publicFrameSplit p)) := rfl
    rw [h,Matrix.mulVec_smul]
    rfl
  · simp

private theorem cvqcPrivate6_honestMixedNode_decode {w : ℕ} (p : Fin w → Bool) (check : cvqcPrivate6_Reports w → Prop)
    (V : AddSubgroup (cvqcPrivate6_Word w)) (s : ℂ) (physical : cvqcPrivate6_Word w → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V s)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (r : cvqcPrivate6_Reports w) :
    acceptedDistillationBasis p check
      ((fun x : cvqcPrivate6_Copies w => ∏ j : Fin 4, physical (x j)) ∘ mixedControlBackward (publicFrameSplit p)) r =
        honestReportAmplitude V s r • physical := by
  let e := publicFrameSplit p
  let ψ : cvqcPrivate6_Copies w → ℂ := fun x => ∏ j : Fin 4, physical (x j)
  let out := acceptedDistillationBasis p check (ψ ∘ mixedControlBackward e) r
  have hRot : mixedSingleWalsh e out =
      honestReportAmplitude V s r • mixedSingleWalsh e physical := by
    rw [hFrame]
    have hCov : mixedFourWalsh e (ψ ∘ mixedControlBackward e) =
        (fun x : cvqcPrivate6_Copies w => ∏ j : Fin 4, cssAmplitudes V s (x j)) ∘ transversalBackward := by
      funext x
      rw [mixedFourWalsh_control_covariance]
      exact (mixedFourWalsh_product e (fun _ => physical) (transversalBackward x)).trans
        (Finset.prod_congr rfl (fun _ _ => congrFun hFrame _))
    have hNode : mixedSingleWalsh e out =
        acceptedNode V (noMeasuredPaulis w) (fun _ => cssAmplitudes V s) r := by
      funext x
      unfold out acceptedDistillationBasis acceptedNode acceptedPhysicalCSS
      have hNo (f : cvqcPrivate6_Copies w → ℂ) : pauliCopies (noMeasuredPaulis w).x (noMeasuredPaulis w).z f = f := by
        funext u
        simp [noMeasuredPaulis,pauliCopies]
      rw [hNo]
      by_cases hc : check r
      · rw [if_pos hc, if_pos ((hCheck r).mp hc),rawMixedMeasurement_frame e (publicSplit_dot p),hCov]
      · rw [if_neg hc, if_neg (fun hv => hc ((hCheck r).mpr hv))]
        simp [mixedSingleWalsh,binaryWalsh]
    rw [hNode]
    funext x
    simpa only [mul_one,Finset.prod_const_one,one_mul,Pi.smul_apply,smul_eq_mul,mul_comm] using
      acceptedHonestNode V s (fun _ => 1) r x
  change out = _
  rw [← mixedSingleWalsh_involutive e out,hRot,mixedSingleWalsh_smul,mixedSingleWalsh_involutive]

/-- Each checked mixed-basis node returns the same intended ciphertext,
with its propagated survivor key and the amplitude of its decoded report. -/
theorem honestMixedNode_factor {w : ℕ} (p : Fin w → Bool) (check : cvqcPrivate6_Reports w → Prop)
    (V : AddSubgroup (cvqcPrivate6_Word w)) (s : ℂ) (physical : cvqcPrivate6_Word w → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V s)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (k : Fin 4 → cvqcPrivate6_Key w) (r : cvqcPrivate6_Reports w) :
    let updated := distillationMixedKeySplit p k
    let d := decodeGadgetReport updated.2 r
    let seed := fun x : cvqcPrivate6_Copies w => ∏ j, (wordPadMatrix (k j) *ᵥ physical) (x j)
    ∃ c : ℂ, ‖c‖ = 1 ∧ acceptedDistillationPadded p check k seed r =
      (c * honestReportAmplitude V s d) • (wordPadMatrix updated.1 *ᵥ physical) := by
  dsimp only
  let seed := fun x : cvqcPrivate6_Copies w => ∏ j : Fin 4, physical (x j)
  have hk := product_pad (fun _ : Fin 4 => physical) k (fun _ => (1 : ℂ))
  simp only [one_smul,Finset.prod_const_one] at hk
  rw [hk]
  obtain ⟨c,hc,hA⟩ := acceptedDistillationPadded_factor p check k seed r
  refine ⟨c,hc,?_⟩
  rw [hA,cvqcPrivate6_honestMixedNode_decode p check V s physical hFrame hCheck,Matrix.mulVec_smul,smul_smul]

/-- Every original report branch gives the same root ciphertext with the
expected accepted CSS report amplitude and a unit pad-conjugation phase. -/
theorem honestMixedDistillationTree_factor {w : ℕ} (p : Fin w → Bool) (check : cvqcPrivate6_Reports w → Prop)
    (V : AddSubgroup (cvqcPrivate6_Word w)) (s : ℂ) (physical : cvqcPrivate6_Word w → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V s)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (h : ℕ) (k : LeafPads w h) (r : TreeReports w h) :
    let keys := distillationTreePadEquiv p h k
    let d := decodeTreeGadgetReports h keys.2 r
    ∃ c : ℂ, ‖c‖ = 1 ∧ honestMixedDistillationTree p check physical h k r =
      (c * honestTreeReportAmplitude V s h d) • (wordPadMatrix keys.1 *ᵥ physical) := by
  induction h with
  | zero =>
    refine ⟨1,norm_one,?_⟩
    change (wordPadMatrix k *ᵥ physical) = ((1 : ℂ) * 1) • (wordPadMatrix k *ᵥ physical)
    simp only [one_mul,one_smul]
  | succ h ih =>
    let keys := fun j : Fin 4 => distillationTreePadEquiv p h (k j)
    let live := fun j => (keys j).1
    let update := distillationMixedKeySplit p live
    let decoded := fun j : Fin 4 => decodeTreeGadgetReports h (keys j).2 (r.1 j)
    let d := decodeGadgetReport update.2 r.2
    let a := fun j => honestTreeReportAmplitude V s h (decoded j)
    choose c hc he using (fun j : Fin 4 => ih (k j) (r.1 j))
    obtain ⟨z,hz,hNode⟩ := honestMixedNode_factor p check V s physical hFrame hCheck live r.2
    refine ⟨(∏ j,c j) * z,by simp only [norm_mul,norm_prod,hc,hz,Finset.prod_const_one,mul_one],?_⟩
    have hChild : (fun x : cvqcPrivate6_Copies w => ∏ j, honestMixedDistillationTree p check physical h (k j) (r.1 j) (x j)) =
        (∏ j,c j * a j) • (fun x : cvqcPrivate6_Copies w => ∏ j, (wordPadMatrix (live j) *ᵥ physical) (x j)) := by
      funext x
      simp only [he,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
      rfl
    change acceptedDistillationPadded p check live _ r.2 =
      (((∏ j,c j) * z) * ((∏ j,a j) * honestReportAmplitude V s d)) • (wordPadMatrix update.1 *ᵥ physical)
    rw [hChild,acceptedDistillationPadded_smul,hNode,smul_smul]
    congr 1
    rw [Finset.prod_mul_distrib]
    ring

/-- The physical mixed-basis trial accepts with probability one and its
reported root pad encrypts exactly the original intended resource. -/
theorem honestMixedDistillationTree_output {w : ℕ} (p : Fin w → Bool) (check : cvqcPrivate6_Reports w → Prop)
    (V : AddSubgroup (cvqcPrivate6_Word w)) (s : ℂ) (physical : cvqcPrivate6_Word w → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V s)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (hNorm : vectorWeight physical = 1) (h : ℕ) (k : LeafPads w h) :
    let keys := distillationTreePadEquiv p h k
    let out := honestMixedDistillationTree p check physical h k
    let target := wordPadMatrix keys.1 *ᵥ physical
    (∑ r, vectorWeight (out r)) = 1 ∧
      ∀ a b, (∑ r, out r a * star (out r b)) = target a * star (target b) := by
  dsimp only
  let keys := distillationTreePadEquiv p h k
  let d := decodeTreeGadgetReports h keys.2
  let A := honestTreeReportAmplitude V s h
  let out := honestMixedDistillationTree p check physical h k
  let target := wordPadMatrix keys.1 *ᵥ physical
  have hCss : vectorWeight (cssAmplitudes V s) = 1 := by
    rw [← hFrame,mixedSingleWalsh_weight,hNorm]
  have hA : (∑ r, ‖A (d r)‖ ^ 2) = 1 := by
    rw [Equiv.sum_comp d (fun r => ‖A r‖ ^ 2)]
    exact honestTreeReportAmplitude_weight V s hCss h
  choose c hc he using (fun r => honestMixedDistillationTree_factor p check V s physical hFrame hCheck h k r)
  have hFactor (r : TreeReports w h) : out r = (c r * A (d r)) • target := he r
  constructor
  · change (∑ r, vectorWeight (out r)) = 1
    have hOne : vectorWeight target = 1 := (wordPad_weight _ _).trans hNorm
    simp only [hFactor,vectorWeight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,hc,one_mul,
      ← Finset.mul_sum,show (∑ x, ‖target x‖ ^ 2) = 1 from hOne,mul_one,hA]
  · intro a b
    change (∑ r, out r a * star (out r b)) = target a * star (target b)
    have hDyad (r : TreeReports w h) : out r a * star (out r b) =
        ((‖A (d r)‖ ^ 2 : ℝ) : ℂ) * (target a * star (target b)) := by
      let z := c r * A (d r)
      have hZ : z * star z = ((‖A (d r)‖ ^ 2 : ℝ) : ℂ) := by
        calc
          _ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.sq_norm]; exact Complex.mul_conj _
          _ = _ := by simp only [z,norm_mul,hc,one_mul]
      rw [hFactor]
      change z * target a * star (z * target b) = _
      rw [← hZ,star_mul]
      ring
    simp only [hDyad, ← Finset.sum_mul,← Complex.ofReal_sum,hA,Complex.ofReal_one,one_mul]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationMixedBasis


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity PauliBinary NativeFixedTranscript
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev cvqcPrivate7_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate7_Copies (n : ℕ) := Fin 4 → cvqcPrivate7_Word n

/-- The wires outside a native distillation node are retained in their
original computational basis. -/
abbrev DistillationReference {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient) :=
  {q : Fin ambient // q ∉ Set.range place} → Bool

private def cvqcPrivate7_distillationWireOrder {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient) :
    ((Fin 4 × Fin n) ⊕ {q : Fin ambient // q ∉ Set.range place}) ≃ Fin ambient :=
  ((Equiv.ofInjective place place.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)

/-- Change coordinates from the full prover basis to the four aligned
binary words and the unmodified reference wires. -/
def distillationBasisChart {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient) :
    Qubits ambient ≃ cvqcPrivate7_Copies n × DistillationReference place :=
  let wires := cvqcPrivate7_distillationWireOrder place
  let chart := (Equiv.arrowCongr wires.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  let copies := (Equiv.curry (Fin 4) (Fin n) Bool).trans (Equiv.piCongrRight fun _ : Fin 4 => (bitsEquiv n).symm)
  chart.trans (copies.prodCongr (Equiv.refl _))

theorem distillationBasisChart_copy {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient)
    (x : Qubits ambient) (j : Fin 4) :
    bitsEquiv n ((distillationBasisChart place x).1 j) = fun i => x (place (j,i)) := by
  change bitsEquiv n ((bitsEquiv n).symm (fun i => x (place (j,i)))) = _
  exact (bitsEquiv n).apply_symm_apply _

theorem distillationBasisChart_reference {n ambient : ℕ} (place : Fin 4 × Fin n ↪ Fin ambient)
    (x : Qubits ambient) (q : {q : Fin ambient // q ∉ Set.range place}) :
    (distillationBasisChart place x).2 q = x q.val := rfl

private theorem cvqcPrivate7_distillationBasisChart_pullback {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (x : Qubits ambient) :
    distillationBasisChart place (distillationNodeBasis pattern place x) =
      (mixedControlBackward (publicFrameSplit pattern) (distillationBasisChart place x).1,
        (distillationBasisChart place x).2) := by
  apply Prod.ext
  · funext j
    apply (bitsEquiv n).injective
    funext i
    rw [distillationBasisChart_copy]
    dsimp only
    rw [distillationNodeBasis_at]
    change _ = decide (mixedControlBackward (publicFrameSplit pattern) (distillationBasisChart place x).1 j i = 1)
    rw [mixedControlBackward_publicFrame_coordinate]
    cases pattern i with
    | false =>
      simp only [distillationColumnBasis,Bool.false_eq_true,if_false,transversalBackward_coordinate]
      congr 1
      funext k
      exact (congrFun (distillationBasisChart_copy place x k) i).symm
    | true =>
      simp only [distillationColumnBasis,if_true,transversalBackwardReverse_coordinate]
      congr 1
      funext k
      exact (congrFun (distillationBasisChart_copy place x k) i).symm
  · funext q
    rw [distillationBasisChart_reference,distillationBasisChart_reference,distillationNodeBasis_outside _ _ _ _ q.property]

private theorem cvqcPrivate7_bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private theorem cvqcPrivate7_hMat_wordEntry (a b : ZMod 2) :
    hMat (decide (a = 1)) (decide (b = 1)) = ((Real.sqrt 2)⁻¹ : ℝ) * sign (a*b) := by
  rcases cvqcPrivate7_bit_cases a with ha | ha <;> rcases cvqcPrivate7_bit_cases b with hb | hb <;> simp [ha,hb,hMat,sign]

private theorem cvqcPrivate7_identity_wordEntry (a b : ZMod 2) :
    (1 : Matrix Bool Bool ℂ) (decide (a = 1)) (decide (b = 1)) = if a = b then 1 else 0 := by
  rcases cvqcPrivate7_bit_cases a with ha | ha <;> rcases cvqcPrivate7_bit_cases b with hb | hb <;> simp [ha,hb,Matrix.one_apply]

private theorem cvqcPrivate7_wordHadamard_product {n : ℕ} (x y : cvqcPrivate7_Word n) :
    (∏ i : Fin n, hMat (bitsEquiv n x i) (bitsEquiv n y i)) = wordHadamard n x y := by
  change (∏ i : Fin n, hMat (decide (x i = 1)) (decide (y i = 1))) = _
  simp only [cvqcPrivate7_hMat_wordEntry,Finset.prod_mul_distrib,← sign_sum,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,wordHadamard,Matrix.of_apply,plusTrapAmplitude,dotProduct]

private theorem cvqcPrivate7_wordIdentity_product {n : ℕ} (x y : cvqcPrivate7_Word n) :
    (∏ i : Fin n, (1 : Matrix Bool Bool ℂ) (bitsEquiv n x i) (bitsEquiv n y i)) = (1 : Matrix (cvqcPrivate7_Word n) (cvqcPrivate7_Word n) ℂ) x y := by
  change (∏ i : Fin n, (1 : Matrix Bool Bool ℂ) (decide (x i = 1)) (decide (y i = 1))) = _
  simp only [cvqcPrivate7_identity_wordEntry]
  simp only [Finset.prod_ite_zero,Finset.mem_univ,true_implies,funext_iff,
    Matrix.one_apply,Finset.prod_const,one_pow]

private def cvqcPrivate7_patternWires {n : ℕ} (pattern : Fin n → Bool) :
    Fin (Fintype.card {i // pattern i = false}) ⊕ Fin (Fintype.card {i // pattern i = true}) ≃ Fin n :=
  let q := Equiv.subtypeEquivRight (fun j : Fin n => show pattern j = true ↔ ¬ pattern j = false by cases pattern j <;> simp)
  let a := (Fintype.equivFin {i // pattern i = false}).symm
  let b := (Fintype.equivFin {i // pattern i = true}).symm.trans q
  (a.sumCongr b).trans (Equiv.sumCompl (fun i => pattern i = false))

private theorem cvqcPrivate7_patternMeasurement_product {n : ℕ} (pattern : Fin n → Bool) (x y : cvqcPrivate7_Word n) :
    (∏ i : Fin n, (if pattern i then hMat else 1) (bitsEquiv n x i) (bitsEquiv n y i)) =
      basisRotate (publicFrameSplit pattern) x y ∧
    (∏ i : Fin n, (if pattern i then 1 else hMat) (bitsEquiv n x i) (bitsEquiv n y i)) =
      basisComplement (publicFrameSplit pattern) x y := by
  let E := cvqcPrivate7_patternWires pattern
  let p := publicFrameSplit pattern
  let hx (i : Fin n) := bitsEquiv n x i
  let hy (i : Fin n) := bitsEquiv n y i
  have ha (i : Fin (Fintype.card {i // pattern i = false})) :
      pattern (E (.inl i)) = false :=
    ((Fintype.equivFin {i // pattern i = false}).symm i).property
  have hb (i : Fin (Fintype.card {i // pattern i = true})) :
      pattern (E (.inr i)) = true :=
    ((Fintype.equivFin {i // pattern i = true}).symm i).property
  have ha' (w : cvqcPrivate7_Word n) (i : Fin (Fintype.card {i // pattern i = false})) :
      bitsEquiv n w (E (.inl i)) = bitsEquiv _ (p w).1 i := rfl
  have hb' (w : cvqcPrivate7_Word n) (i : Fin (Fintype.card {i // pattern i = true})) :
      bitsEquiv n w (E (.inr i)) = bitsEquiv _ (p w).2 i := rfl
  constructor
  · rw [← E.prod_comp (fun i => (if pattern i then hMat else 1) (hx i) (hy i)),Fintype.prod_sum_type]
    simp only [ha,hb,Bool.false_eq_true,if_false,if_true,hx,hy,ha',hb',cvqcPrivate7_wordIdentity_product,cvqcPrivate7_wordHadamard_product,
      basisRotate,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,p]
  · rw [← E.prod_comp (fun i => (if pattern i then 1 else hMat) (hx i) (hy i)),Fintype.prod_sum_type]
    simp only [ha,hb,Bool.false_eq_true,if_false,if_true,hx,hy,ha',hb',cvqcPrivate7_wordIdentity_product,cvqcPrivate7_wordHadamard_product,
      basisComplement,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,p]

/-- Pulling back the wire coordinates pulls back the public partial
Hadamard pattern on exactly the same wires. -/
theorem mixedSingleWalsh_wireReindex {n m : ℕ} (e : Fin n ≃ Fin m) (p : Fin m → Bool)
    (ψ : cvqcPrivate7_Word n → ℂ) (x : cvqcPrivate7_Word m) :
    mixedSingleWalsh (publicFrameSplit p) (fun y => ψ (y ∘ e)) x =
      mixedSingleWalsh (publicFrameSplit (p ∘ e)) ψ (x ∘ e) := by
  have hEntry (y : cvqcPrivate7_Word m) :
      basisRotate (publicFrameSplit p) x y = basisRotate (publicFrameSplit (p ∘ e)) (x ∘ e) (y ∘ e) := by
    rw [← (cvqcPrivate7_patternMeasurement_product p x y).1,← (cvqcPrivate7_patternMeasurement_product (p ∘ e) (x ∘ e) (y ∘ e)).1]
    exact (Equiv.prod_comp e (fun i => (if p i then hMat else 1) (bitsEquiv m x i) (bitsEquiv m y i))).symm
  rw [← productSplit_word,← productSplit_word]
  simp only [Matrix.mulVec,dotProduct,hEntry]
  let E : cvqcPrivate7_Word m ≃ cvqcPrivate7_Word n := Equiv.arrowCongr e.symm (Equiv.refl _)
  exact Equiv.sum_comp E (fun y => basisRotate (publicFrameSplit (p ∘ e)) (x ∘ e) y * ψ y)

theorem mixedSingleWalsh_allFalse {n : ℕ} (ψ : cvqcPrivate7_Word n → ℂ) :
    mixedSingleWalsh (publicFrameSplit (fun _ : Fin n => false)) ψ = ψ := by
  have h : basisRotate (publicFrameSplit (fun _ : Fin n => false)) = 1 := by
    ext x y
    rw [← (cvqcPrivate7_patternMeasurement_product (fun _ : Fin n => false) x y).1]
    exact cvqcPrivate7_wordIdentity_product x y
  funext x
  rw [← productSplit_word,h,Matrix.one_mulVec]

theorem mixedSingleWalsh_allTrue {n : ℕ} (ψ : cvqcPrivate7_Word n → ℂ) :
    mixedSingleWalsh (publicFrameSplit (fun _ : Fin n => true)) ψ = binaryWalsh ψ := by
  have h : basisRotate (publicFrameSplit (fun _ : Fin n => true)) = wordHadamard n := by
    ext x y
    rw [← (cvqcPrivate7_patternMeasurement_product (fun _ : Fin n => true) x y).1]
    exact cvqcPrivate7_wordHadamard_product x y
  funext x
  rw [← productSplit_word,h,wordHadamard_apply]

private theorem cvqcPrivate7_distillationReadMatrix_outside {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (q : Fin ambient) (h : q ∉ Set.range place) :
    distillationReadMatrix pattern place q = 1 := by
  unfold distillationReadMatrix
  rw [if_neg]
  rintro ⟨i,hi,_⟩
  exact h ⟨_,hi⟩

private theorem cvqcPrivate7_distillationReadMatrix_survivor {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (i : Fin n) :
    distillationReadMatrix pattern place (place (0,i)) = 1 := by
  unfold distillationReadMatrix
  rw [if_neg]
  rintro ⟨j,hj,_⟩
  have he := congrArg Prod.fst (place.injective hj)
  exact (Fin.succ_ne_zero _) he

private theorem cvqcPrivate7_distillationReadMatrix_report {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (j : Fin 3) (i : Fin n) :
    distillationReadMatrix pattern place (place (j.succ,i)) =
      if (if j = 1 then !pattern i else pattern i) then hMat else 1 := by
  have h : fourCopyReadout place (finProdFinEquiv (j,i)) = place (j.succ,i) :=
    congrArg (fun p : Fin 3 × Fin n => place (p.1.succ,p.2)) (finProdFinEquiv.symm_apply_apply (j,i))
  rw [← h,distillationReadMatrix_at]
  simp only [measuredPattern,Equiv.symm_apply_apply]

private theorem cvqcPrivate7_distillationReadBank_product {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (x y : Qubits ambient) :
    (∏ j : Fin 4, ∏ i : Fin n, distillationReadMatrix pattern place (place (j,i))
      (x (place (j,i))) (y (place (j,i)))) =
      mixedPhysicalMeasurement (publicFrameSplit pattern)
        (distillationBasisChart place x).1 (distillationBasisChart place y).1 := by
  let a := (distillationBasisChart place x).1
  let b := (distillationBasisChart place y).1
  simp only [mixedPhysicalMeasurement,measurementBank,Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro j _
  have hX (i : Fin n) : x (place (j,i)) = bitsEquiv n (a j) i :=
    (congrFun (distillationBasisChart_copy place x j) i).symm
  have hY (i : Fin n) : y (place (j,i)) = bitsEquiv n (b j) i :=
    (congrFun (distillationBasisChart_copy place y j) i).symm
  simp only [hX,hY]
  fin_cases j
  · change (∏ i : Fin n, distillationReadMatrix pattern place (place (0,i))
        (bitsEquiv n (a 0) i) (bitsEquiv n (b 0) i)) = (1 : Matrix (cvqcPrivate7_Word n) (cvqcPrivate7_Word n) ℂ) (a 0) (b 0)
    simpa only [cvqcPrivate7_distillationReadMatrix_survivor] using cvqcPrivate7_wordIdentity_product (a 0) (b 0)
  · change (∏ i : Fin n, distillationReadMatrix pattern place (place ((0 : Fin 3).succ,i))
        (bitsEquiv n (a 1) i) (bitsEquiv n (b 1) i)) = basisRotate (publicFrameSplit pattern) (a 1) (b 1)
    simpa only [cvqcPrivate7_distillationReadMatrix_report,show (0 : Fin 3) ≠ 1 by decide,if_false] using
      (cvqcPrivate7_patternMeasurement_product pattern (a 1) (b 1)).1
  · change (∏ i : Fin n, distillationReadMatrix pattern place (place ((1 : Fin 3).succ,i))
        (bitsEquiv n (a 2) i) (bitsEquiv n (b 2) i)) = basisComplement (publicFrameSplit pattern) (a 2) (b 2)
    simp only [cvqcPrivate7_distillationReadMatrix_report,if_true]
    have h (c : Bool) : (if !c then hMat else 1) = if c then 1 else hMat := by cases c <;> rfl
    simpa only [h] using (cvqcPrivate7_patternMeasurement_product pattern (a 2) (b 2)).2
  · change (∏ i : Fin n, distillationReadMatrix pattern place (place ((2 : Fin 3).succ,i))
        (bitsEquiv n (a 3) i) (bitsEquiv n (b 3) i)) = basisRotate (publicFrameSplit pattern) (a 3) (b 3)
    simpa only [cvqcPrivate7_distillationReadMatrix_report,show (2 : Fin 3) ≠ 1 by decide,if_false] using
      (cvqcPrivate7_patternMeasurement_product pattern (a 3) (b 3)).1

private theorem cvqcPrivate7_distillationReadMatrix_fiber {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (x y : Qubits ambient) :
    rowTensor (distillationReadMatrix pattern place) x y =
      if (distillationBasisChart place x).2 = (distillationBasisChart place y).2 then
        mixedPhysicalMeasurement (publicFrameSplit pattern)
          (distillationBasisChart place x).1 (distillationBasisChart place y).1
      else 0 := by
  let E := cvqcPrivate7_distillationWireOrder place
  let f q := distillationReadMatrix pattern place q (x q) (y q)
  change (∏ q, f q) = _
  rw [← E.prod_comp f,Fintype.prod_sum_type]
  change ((∏ p : Fin 4 × Fin n, f (place p)) *
    ∏ q : {q : Fin ambient // q ∉ Set.range place}, f q.val) = _
  rw [Fintype.prod_prod_type]
  change ((∏ j : Fin 4, ∏ i : Fin n, distillationReadMatrix pattern place (place (j,i))
    (x (place (j,i))) (y (place (j,i)))) *
      ∏ q : {q : Fin ambient // q ∉ Set.range place}, f q.val) = _
  rw [cvqcPrivate7_distillationReadBank_product]
  have hAt (q : {q : Fin ambient // q ∉ Set.range place}) :
      distillationReadMatrix pattern place q.val = 1 := cvqcPrivate7_distillationReadMatrix_outside pattern place q.val q.property
  have hRef : (∏ q : {q : Fin ambient // q ∉ Set.range place}, f q.val) =
      if (distillationBasisChart place x).2 = (distillationBasisChart place y).2 then 1 else 0 := by
    simp only [f,hAt,Matrix.one_apply,Finset.prod_ite_zero,
      Finset.mem_univ,true_implies,Finset.prod_const,one_pow,funext_iff,distillationBasisChart_reference]
  rw [hRef]
  split <;> simp

/-- The literal distillation circuit applies the mixed CSS measurement
bank after the specified CNOT pullback in each unchanged reference fiber. -/
theorem nativeDistillationRound_mixedBasis {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (ψ : QState ambient) (x : Qubits ambient) :
    runLayered (nativeDistillationRound pattern place).circ ψ x =
      let C := distillationBasisChart place
      (mixedPhysicalMeasurement (publicFrameSplit pattern) *ᵥ
        (fun y => ψ (C.symm (mixedControlBackward (publicFrameSplit pattern) y,(C x).2)))) (C x).1 := by
  let C := distillationBasisChart place
  rw [nativeDistillationRound_action]
  simp only [Matrix.mulVec,dotProduct,cvqcPrivate7_distillationReadMatrix_fiber]
  let f (y : Qubits ambient) :=
    (if (C x).2 = (C y).2 then mixedPhysicalMeasurement (publicFrameSplit pattern) (C x).1 (C y).1 else 0) *
      ψ (distillationNodeBasis pattern place y)
  change (∑ y, f y) = _
  rw [← C.symm.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  have hPullback (s : DistillationReference place) :
      distillationNodeBasis pattern place (C.symm (y,s)) =
        C.symm (mixedControlBackward (publicFrameSplit pattern) y,s) := by
    apply C.injective
    simpa only [C,Equiv.apply_symm_apply] using cvqcPrivate7_distillationBasisChart_pullback pattern place (C.symm (y,s))
  simp only [f,Equiv.apply_symm_apply,hPullback,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

/-- Read the actual three measured words in the original wire order. -/
def distillationRawBits {n : ℕ} (r : Fin 3 → cvqcPrivate7_Word n) : Qubits (3*n) := fun i =>
  let p := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).symm i
  bitsEquiv n (r p.1) p.2

/-- Encode the actual three measured words as the native reply string. -/
def distillationRawReport {n : ℕ} (r : Fin 3 → cvqcPrivate7_Word n) : Str := List.ofFn (distillationRawBits r)

/-- The measured three-copy words enumerate each native report once. -/
def distillationRawEquiv (n : ℕ) : (Fin 3 → cvqcPrivate7_Word n) ≃ Qubits (3*n) :=
  (Equiv.piCongrRight (fun _ : Fin 3 => bitsEquiv n)).trans
    ((Equiv.curry (Fin 3) (Fin n) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)))

theorem distillationRawEquiv_apply {n : ℕ} (r : Fin 3 → cvqcPrivate7_Word n) :
    distillationRawEquiv n r = distillationRawBits r := rfl

theorem distillationRawReport_injective {n : ℕ} : Function.Injective (@distillationRawReport n) := by
  intro a b h
  funext j
  apply (bitsEquiv n).injective
  funext i
  have he := congrFun (List.ofFn_injective h) (finProdFinEquiv (j,i))
  simpa only [distillationRawBits,Equiv.symm_apply_apply] using he

/-- The native prover reports copies two through four from the exact
same physical basis chart as the mixed measurement. -/
theorem nativeDistillationRound_readout {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (x : Qubits ambient) :
    (nativeDistillationRound pattern place).outW.map x =
      distillationRawReport (fun j => (distillationBasisChart place x).1 j.succ) := by
  change (List.ofFn (fourCopyReadout place)).map x = _
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  let p := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).symm i
  exact (congrFun (distillationBasisChart_copy place x p.1.succ) p.2).symm

/-- A literal reported native branch is a projection onto its three
measured words, with the compatible amplitudes given by the same mixed
measurement on the untouched reference fiber. -/
theorem nativeDistillationRound_rawMixedBasis {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (r : Fin 3 → cvqcPrivate7_Word n) (ψ : QState ambient)
    (msg : Str) (x : Qubits ambient) :
    rawResponse (some (nativeDistillationRound pattern place)) msg (distillationRawReport r) ψ x =
      let C := distillationBasisChart place
      if (fun j : Fin 3 => (C x).1 j.succ) = r then
        (mixedPhysicalMeasurement (publicFrameSplit pattern) *ᵥ
          (fun y => ψ (C.symm (mixedControlBackward (publicFrameSplit pattern) y,(C x).2)))) (C x).1
      else 0 := by
  simp only [rawResponse,nativeDistillationRound_readout,distillationRawReport_injective.eq_iff]
  have hLoad : loadX (nativeDistillationRound pattern place).inW (padEnc msg) ψ = ψ := by
    unfold loadX
    have hm (j : Fin ambient) : xmask (nativeDistillationRound pattern place).inW (padEnc msg) j = false := rfl
    simp only [hm,Bool.xor_false]
  rw [hLoad,nativeDistillationRound_mixedBasis]

end

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationHonestNode


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CSS
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate8_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate8_Key (n : ℕ) := cvqcPrivate8_Word n × cvqcPrivate8_Word n
private abbrev cvqcPrivate8_Copies (n : ℕ) := Fin 4 → cvqcPrivate8_Word n
private abbrev cvqcPrivate8_Reports (n : ℕ) := Fin 3 → cvqcPrivate8_Word n

/-- The checked physical report branch in the original ambient basis.
The check uses the exact consumed shift mask computed from the four
original child keys. -/
def nativeDistillationAccepted {n ambient : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (check : cvqcPrivate8_Reports n → Prop)
    (key : Fin 4 → cvqcPrivate8_Key n) (r : cvqcPrivate8_Reports n) (msg : Str) (ψ : QState ambient) : QState ambient :=
  if check (decodeGadgetReport (distillationMixedKeySplit p key).2 r) then
    rawResponse (some (nativeDistillationRound p place)) msg (distillationRawReport r) ψ
  else 0

private theorem cvqcPrivate8_copies_cons_read {n : ℕ} (a : cvqcPrivate8_Copies n) (r : cvqcPrivate8_Reports n)
    (h : (fun j : Fin 3 => a j.succ) = r) : a = Fin.cons (a 0) r := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact congrFun h j

/-- The original reported node computes the accepted abstract padded
node in each unchanged reference fiber, with the original report
register still present and projected onto its actual raw value. -/
theorem nativeDistillationAccepted_fiber {n ambient : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (check : cvqcPrivate8_Reports n → Prop) (key : Fin 4 → cvqcPrivate8_Key n)
    (r : cvqcPrivate8_Reports n) (msg : Str) (ψ : QState ambient) (x : Qubits ambient) :
    nativeDistillationAccepted p place check key r msg ψ x =
      let C := distillationBasisChart place
      if (fun j : Fin 3 => (C x).1 j.succ) = r then
        acceptedDistillationPadded p check key (fun y => ψ (C.symm (y,(C x).2))) r ((C x).1 0)
      else 0 := by
  let C := distillationBasisChart place
  by_cases hCheck : check (decodeGadgetReport (distillationMixedKeySplit p key).2 r)
  · rw [nativeDistillationAccepted,if_pos hCheck,nativeDistillationRound_rawMixedBasis]
    change (if (fun j : Fin 3 => (C x).1 j.succ) = r then _ else 0) =
      (if (fun j : Fin 3 => (C x).1 j.succ) = r then _ else 0)
    by_cases hRead : (fun j : Fin 3 => (C x).1 j.succ) = r
    · simp only [if_pos hRead,acceptedDistillationPadded,if_pos hCheck]
      exact congrArg _ (cvqcPrivate8_copies_cons_read _ _ hRead)
    · simp only [if_neg hRead]
  · rw [nativeDistillationAccepted,if_neg hCheck]
    simp [acceptedDistillationPadded,hCheck]

/-- For honest product ciphertext inputs, every checked physical
branch factors exactly into its decoded report amplitude, its updated
live ciphertext, and its unchanged external reference. -/
theorem nativeDistillationAccepted_honestFactor {n ambient : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (check : cvqcPrivate8_Reports n → Prop) (key : Fin 4 → cvqcPrivate8_Key n)
    (V : AddSubgroup (cvqcPrivate8_Word n)) (a : ℂ) (physical : cvqcPrivate8_Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (ref : DistillationReference place → ℂ) (ψ : QState ambient)
    (hInput : ∀ x, ψ x = (∏ j : Fin 4, (wordPadMatrix (key j) *ᵥ physical) ((distillationBasisChart place x).1 j)) *
      ref (distillationBasisChart place x).2)
    (r : cvqcPrivate8_Reports n) (msg : Str) :
    let update := distillationMixedKeySplit p key
    let decoded := decodeGadgetReport update.2 r
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x,
      nativeDistillationAccepted p place check key r msg ψ x =
        let C := distillationBasisChart place
        if (fun j : Fin 3 => (C x).1 j.succ) = r then
          (c * honestReportAmplitude V a decoded) *
            (wordPadMatrix update.1 *ᵥ physical) ((C x).1 0) * ref (C x).2
        else 0 := by
  intro update decoded
  obtain ⟨c,hc,hFactor⟩ := honestMixedNode_factor p check V a physical hFrame hCheck key r
  refine ⟨c,hc,fun x => ?_⟩
  let C := distillationBasisChart place
  rw [nativeDistillationAccepted_fiber]
  by_cases hRead : (fun j : Fin 3 => (C x).1 j.succ) = r
  · change (if (fun j : Fin 3 => (C x).1 j.succ) = r then _ else 0) =
      (if (fun j : Fin 3 => (C x).1 j.succ) = r then _ else 0)
    rw [if_pos hRead,if_pos hRead]
    let bank (y : cvqcPrivate8_Copies n) := ∏ j : Fin 4, (wordPadMatrix (key j) *ᵥ physical) (y j)
    have hFiber : (fun y => ψ (C.symm (y,(C x).2))) = ref (C x).2 • bank := by
      funext y
      rw [hInput]
      have hChart : distillationBasisChart place (C.symm (y,(C x).2)) = (y,(C x).2) := C.apply_symm_apply _
      rw [hChart]
      simp only [bank,Pi.smul_apply,smul_eq_mul]
      exact mul_comm _ _
    rw [hFiber,acceptedDistillationPadded_smul,hFactor]
    simp only [Pi.smul_apply,smul_eq_mul,update,decoded]
    ring
  · change (if (fun j : Fin 3 => (C x).1 j.succ) = r then _ else 0) =
      (if (fun j : Fin 3 => (C x).1 j.succ) = r then _ else 0)
    simp only [if_neg hRead]

/-- For normalized child ciphertexts the accepted physical branch has
exactly the reported CSS Born weight times the input reference mass. -/
theorem nativeDistillationAccepted_honestWeight {n ambient : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (check : cvqcPrivate8_Reports n → Prop) (key : Fin 4 → cvqcPrivate8_Key n)
    (V : AddSubgroup (cvqcPrivate8_Word n)) (a : ℂ) (physical : cvqcPrivate8_Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (hNorm : vectorWeight physical = 1)
    (ref : DistillationReference place → ℂ) (ψ : QState ambient)
    (hInput : ∀ x, ψ x = (∏ j : Fin 4, (wordPadMatrix (key j) *ᵥ physical) ((distillationBasisChart place x).1 j)) *
      ref (distillationBasisChart place x).2)
    (r : cvqcPrivate8_Reports n) (msg : Str) :
    let update := distillationMixedKeySplit p key
    let decoded := decodeGadgetReport update.2 r
    bornWeight (nativeDistillationAccepted p place check key r msg ψ) =
      ‖honestReportAmplitude V a decoded‖ ^ 2 * bornWeight ref := by
  intro update decoded
  obtain ⟨c,hc,hFactor⟩ := nativeDistillationAccepted_honestFactor p place check key V a physical
    hFrame hCheck ref ψ hInput r msg
  let C := distillationBasisChart place
  let L := wordPadMatrix update.1 *ᵥ physical
  let A := honestReportAmplitude V a decoded
  let e := ((Fin.consEquiv (fun _ : Fin 4 => cvqcPrivate8_Word n)).prodCongr (Equiv.refl _)).trans C.symm
  let f (x : Qubits ambient) := ‖nativeDistillationAccepted p place check key r msg ψ x‖ ^ 2
  change (∑ x, f x) = ‖A‖ ^ 2 * bornWeight ref
  rw [← e.sum_comp f,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have hEntry (u : cvqcPrivate8_Word n) (q : cvqcPrivate8_Reports n) (t : DistillationReference place) :
      f (e ((u,q),t)) = if q = r then ‖A‖ ^ 2 * ‖L u‖ ^ 2 * ‖ref t‖ ^ 2 else 0 := by
    have hCoordinates : C (e ((u,q),t)) = (Fin.cons u q,t) := C.apply_symm_apply _
    change ‖nativeDistillationAccepted p place check key r msg ψ (e ((u,q),t))‖ ^ 2 = _
    rw [hFactor]
    change ‖(if (fun j : Fin 3 => (C (e ((u,q),t))).1 j.succ) = r then
      (c * A) * L ((C (e ((u,q),t))).1 0) * ref (C (e ((u,q),t))).2 else 0)‖ ^ 2 = _
    rw [hCoordinates]
    by_cases h : q = r
    · simp only [Fin.cons_succ,Fin.cons_zero,if_pos h,norm_mul,mul_pow,hc,one_mul]
    · simp only [Fin.cons_succ,if_neg h,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hSum (u : cvqcPrivate8_Word n) : ∑ q : cvqcPrivate8_Reports n, ∑ t : DistillationReference place, f (e ((u,q),t)) =
      ‖A‖ ^ 2 * ‖L u‖ ^ 2 * bornWeight ref := by
    simp only [hEntry]
    rw [Finset.sum_eq_single r]
    · simp only [if_true,← Finset.mul_sum,bornWeight]
    · intro q _ h
      simp [h]
    · simp
  simp only [hSum,mul_assoc,← Finset.mul_sum]
  have hLive : (∑ u, ‖L u‖ ^ 2) = 1 := (wordPad_weight _ _).trans hNorm
  rw [← Finset.sum_mul,hLive,one_mul]

/-- Summing once over every native report gives the full reference mass.
The equality tracks the unnormalized reference through the node. -/
theorem nativeDistillationAccepted_honestMass {n ambient : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (check : cvqcPrivate8_Reports n → Prop) (key : Fin 4 → cvqcPrivate8_Key n)
    (V : AddSubgroup (cvqcPrivate8_Word n)) (a : ℂ) (physical : cvqcPrivate8_Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (hNorm : vectorWeight physical = 1)
    (ref : DistillationReference place → ℂ) (ψ : QState ambient)
    (hInput : ∀ x, ψ x = (∏ j : Fin 4, (wordPadMatrix (key j) *ᵥ physical) ((distillationBasisChart place x).1 j)) *
      ref (distillationBasisChart place x).2) (msg : Str) :
    (∑ r : Qubits (3*n), bornWeight
      (nativeDistillationAccepted p place check key ((distillationRawEquiv n).symm r) msg ψ)) =
      bornWeight ref := by
  let update := distillationMixedKeySplit p key
  let decode := decodeGadgetReport update.2
  have hWeight (r : cvqcPrivate8_Reports n) :
      bornWeight (nativeDistillationAccepted p place check key r msg ψ) =
        ‖honestReportAmplitude V a (decode r)‖ ^ 2 * bornWeight ref :=
    nativeDistillationAccepted_honestWeight p place check key V a physical hFrame hCheck hNorm ref ψ hInput r msg
  have hCss : vectorWeight (cssAmplitudes V a) = 1 := by
    rw [← hFrame,mixedSingleWalsh_weight,hNorm]
  rw [← (distillationRawEquiv n).sum_comp
    (fun r => bornWeight (nativeDistillationAccepted p place check key ((distillationRawEquiv n).symm r) msg ψ))]
  simp only [Equiv.symm_apply_apply,hWeight,← Finset.sum_mul]
  rw [Equiv.sum_comp decode (fun r => ‖honestReportAmplitude V a r‖ ^ 2),honestReportAmplitude_weight V a hCss,one_mul]

/-- The original strict node passes the full incoming Born mass when
its four live columns are the honest ciphertexts. -/
theorem nativeDistillationAccepted_preservesMass {n ambient : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (check : cvqcPrivate8_Reports n → Prop) (key : Fin 4 → cvqcPrivate8_Key n)
    (V : AddSubgroup (cvqcPrivate8_Word n)) (a : ℂ) (physical : cvqcPrivate8_Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (hNorm : vectorWeight physical = 1)
    (ref : DistillationReference place → ℂ) (ψ : QState ambient)
    (hInput : ∀ x, ψ x = (∏ j : Fin 4, (wordPadMatrix (key j) *ᵥ physical) ((distillationBasisChart place x).1 j)) *
      ref (distillationBasisChart place x).2) (msg : Str) :
    (∑ r : Qubits (3*n), bornWeight
      (nativeDistillationAccepted p place check key ((distillationRawEquiv n).symm r) msg ψ)) =
      bornWeight ψ := by
  rw [nativeDistillationAccepted_honestMass p place check key V a physical hFrame hCheck hNorm ref ψ hInput]
  let C := distillationBasisChart place
  let w (j : Fin 4) (u : cvqcPrivate8_Word n) := ‖(wordPadMatrix (key j) *ᵥ physical) u‖ ^ 2
  have hColumn (j : Fin 4) : ∑ u, w j u = 1 := (wordPad_weight _ _).trans hNorm
  have hProduct : (∑ u : cvqcPrivate8_Copies n, ∏ j, w j (u j)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hColumn]
  have hTerm (u : cvqcPrivate8_Copies n) (t : DistillationReference place) :
      ‖ψ (C.symm (u,t))‖ ^ 2 = (∏ j, w j (u j)) * ‖ref t‖ ^ 2 := by
    rw [hInput]
    change ‖(∏ j : Fin 4, _) * ref (C (C.symm (u,t))).2‖ ^ 2 = _
    simp only [C,Equiv.apply_symm_apply,norm_mul,mul_pow,norm_prod,← Finset.prod_pow,w]
  change bornWeight ref = ∑ x, ‖ψ x‖ ^ 2
  rw [← Equiv.sum_comp C.symm (fun x => ‖ψ x‖ ^ 2),Fintype.sum_prod_type]
  simp only [hTerm,← Finset.mul_sum]
  rw [← Finset.sum_mul,hProduct,one_mul]
  rfl

end

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourTreeLeafReplay


set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity PauliBinary NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate9_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate9_Key (n : ℕ) := cvqcPrivate9_Word n × cvqcPrivate9_Word n
private abbrev cvqcPrivate9_Copies (n : ℕ) := Fin 4 → cvqcPrivate9_Word n
private abbrev cvqcPrivate9_Reports (n : ℕ) := Fin 3 → cvqcPrivate9_Word n

/-- The ordered binary word on a selected leaf's original physical wires. -/
def fourLeafWord {depth n ambient : ℕ} (leaves : Fin (4^depth) × Fin n ↪ Fin ambient)
    (x : Qubits ambient) (l : Fin (4^depth)) : cvqcPrivate9_Word n :=
  (bitsEquiv n).symm (fun i => x (leaves (l,i)))

/-- A physical product over the original leaf bank, with the unused
ambient wires allowed to contain an arbitrary joint amplitude. -/
def fourLeafBankState {depth n ambient : ℕ} (leaves : Fin (4^depth) × Fin n ↪ Fin ambient)
    (columns : Fin (4^depth) → cvqcPrivate9_Word n → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ) : QState ambient :=
  fun x => (∏ l, columns l (fourLeafWord leaves x l)) * ref (fun j => x j.val)

theorem FourTreeNode.chart_leafWord {depth n ambient : ℕ} (node : FourTreeNode depth)
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (x : Qubits ambient) (j : Fin 4) :
    (distillationBasisChart (node.placement leaves) x).1 j = fourLeafWord leaves x (node.childLeaf j) := by
  apply (bitsEquiv n).injective
  rw [distillationBasisChart_copy]
  exact ((bitsEquiv n).apply_symm_apply _).symm

private theorem cvqcPrivate9_fourLeafProduct_split {depth : ℕ} (node : FourTreeNode depth) (f : Fin (4^depth) → ℂ) :
    (∏ l, f l) = (∏ l ∈ Finset.univ \ Finset.univ.map node.childLeaf, f l) * ∏ j, f (node.childLeaf j) := by
  rw [← Finset.prod_map]
  exact (Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map node.childLeaf))).symm

private theorem cvqcPrivate9_fourLeafComplement_dependsOff {depth n ambient : ℕ} (node : FourTreeNode depth)
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (columns : Fin (4^depth) → cvqcPrivate9_Word n → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ)
    {x y : Qubits ambient}
    (h : (distillationBasisChart (node.placement leaves) x).2 = (distillationBasisChart (node.placement leaves) y).2) :
    let other := Finset.univ \ Finset.univ.map node.childLeaf
    (∏ l ∈ other, columns l (fourLeafWord leaves x l)) * ref (fun j => x j.val) =
      (∏ l ∈ other, columns l (fourLeafWord leaves y l)) * ref (fun j => y j.val) := by
  intro other
  have hWire {i : Fin ambient} (hi : i ∉ Set.range (node.placement leaves)) : x i = y i := congrFun h ⟨i,hi⟩
  have hLeaf (l : Fin (4^depth)) (hl : l ∈ other) : fourLeafWord leaves x l = fourLeafWord leaves y l := by
    unfold fourLeafWord
    apply congrArg (bitsEquiv n).symm
    funext i
    apply hWire
    rintro ⟨⟨j,q⟩,he⟩
    have hChild : node.childLeaf j = l := congrArg Prod.fst (leaves.injective he)
    exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_map.mpr ⟨j,Finset.mem_univ j,hChild⟩)
  congr 1
  · exact Finset.prod_congr rfl (fun l hl => congrArg (columns l) (hLeaf l hl))
  · apply congrArg ref
    funext i
    apply hWire
    rintro ⟨⟨j,q⟩,he⟩
    exact i.property ⟨(node.childLeaf j,q),he⟩

/-- Split a physical leaf product into the four currently addressed
child columns and the unchanged joint spectator amplitude. -/
theorem FourTreeNode.leafBank_fiberFactor {depth n ambient : ℕ} (node : FourTreeNode depth)
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (columns : Fin (4^depth) → cvqcPrivate9_Word n → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ) :
    let C := distillationBasisChart (node.placement leaves)
    ∃ background : DistillationReference (node.placement leaves) → ℂ,
      ∀ x, fourLeafBankState leaves columns ref x =
        (∏ j : Fin 4, columns (node.childLeaf j) ((C x).1 j)) * background (C x).2 := by
  intro C
  let other := Finset.univ \ Finset.univ.map node.childLeaf
  let part (x : Qubits ambient) := (∏ l ∈ other, columns l (fourLeafWord leaves x l)) * ref (fun j => x j.val)
  let rest (s : DistillationReference (node.placement leaves)) := part (C.symm (0,s))
  refine ⟨rest,fun x => ?_⟩
  have he : (C (C.symm (0,(C x).2))).2 = (C x).2 := by rw [Equiv.apply_symm_apply]
  have hPart : rest (C x).2 = part x := cvqcPrivate9_fourLeafComplement_dependsOff node leaves columns ref he
  rw [hPart]
  unfold fourLeafBankState part
  rw [cvqcPrivate9_fourLeafProduct_split node]
  simp only [C,FourTreeNode.chart_leafWord]
  ac_rfl

/-- Replace the four aligned child columns with the surviving amplitude
and three basis indicators, leaving all other leaf columns intact. -/
def FourTreeNode.updateColumns {depth n : ℕ} (node : FourTreeNode depth)
    (p : Fin n → Bool) (check : cvqcPrivate9_Reports n → Prop) (keys : Fin 4 → cvqcPrivate9_Key n)
    (r : cvqcPrivate9_Reports n) (columns : Fin (4^depth) → cvqcPrivate9_Word n → ℂ) :
    Fin (4^depth) → cvqcPrivate9_Word n → ℂ :=
  let seed (x : cvqcPrivate9_Copies n) := ∏ j, columns (node.childLeaf j) (x j)
  let next := Fin.cons (acceptedDistillationPadded p check keys seed r) (fun j x => if x = r j then 1 else 0)
  Function.extend node.childLeaf next columns

/-- Each physical node updates only its four original leaf registers.
The retained column and all three report indicators match the exact
abstract mixed-basis node on the same ordered child columns. -/
theorem FourTreeNode.acceptedLeafBank {depth n ambient : ℕ} (node : FourTreeNode depth)
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (p : Fin n → Bool)
    (check : cvqcPrivate9_Reports n → Prop) (keys : Fin 4 → cvqcPrivate9_Key n) (r : cvqcPrivate9_Reports n) (msg : Str)
    (columns : Fin (4^depth) → cvqcPrivate9_Word n → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ) :
    nativeDistillationAccepted p (node.placement leaves) check keys r msg (fourLeafBankState leaves columns ref) =
      fourLeafBankState leaves (node.updateColumns p check keys r columns) ref := by
  let C := distillationBasisChart (node.placement leaves)
  let children : Finset (Fin (4^depth)) := Finset.univ.map node.childLeaf
  let other := Finset.univ \ children
  let seed (a : cvqcPrivate9_Copies n) := ∏ j, columns (node.childLeaf j) (a j)
  let next : Fin 4 → cvqcPrivate9_Word n → ℂ :=
    Fin.cons (acceptedDistillationPadded p check keys seed r) (fun j x => if x = r j then 1 else 0)
  let remainder (x : Qubits ambient) := (∏ l ∈ other, columns l (fourLeafWord leaves x l)) * ref (fun j => x j.val)
  have hChart (x : Qubits ambient) (j : Fin 4) : (C x).1 j = fourLeafWord leaves x (node.childLeaf j) :=
    node.chart_leafWord leaves x j
  have hOutside {x y : Qubits ambient} (h : (C x).2 = (C y).2) : remainder x = remainder y :=
    cvqcPrivate9_fourLeafComplement_dependsOff node leaves columns ref h
  have hSplit (f : Fin (4^depth) → ℂ) : (∏ l, f l) = (∏ l ∈ other, f l) * ∏ j, f (node.childLeaf j) :=
    cvqcPrivate9_fourLeafProduct_split node f
  have hBefore (x : Qubits ambient) :
      fourLeafBankState leaves columns ref x = remainder x * seed (C x).1 := by
    unfold fourLeafBankState
    rw [hSplit]
    simp only [seed,hChart,remainder]
    ac_rfl
  funext x
  rw [nativeDistillationAccepted_fiber]
  change (if (fun j : Fin 3 => (C x).1 j.succ) = r then
    acceptedDistillationPadded p check keys (fun y => fourLeafBankState leaves columns ref (C.symm (y,(C x).2)))
      r ((C x).1 0) else 0) = _
  have hFiber : (fun y => fourLeafBankState leaves columns ref (C.symm (y,(C x).2))) = remainder x • seed := by
    funext y
    rw [hBefore]
    have he := C.apply_symm_apply (y,(C x).2)
    have hSame : (C (C.symm (y,(C x).2))).2 = (C x).2 := by rw [he]
    rw [he,hOutside hSame]
    rfl
  have hAfter : fourLeafBankState leaves (node.updateColumns p check keys r columns) ref x =
      remainder x * ∏ j : Fin 4, next j ((C x).1 j) := by
    change (∏ l, Function.extend node.childLeaf next columns l (fourLeafWord leaves x l)) *
      ref (fun j => x j.val) = _
    rw [hSplit]
    have hUnchanged (l : Fin (4^depth)) (hl : l ∈ other) : Function.extend node.childLeaf next columns l = columns l := by
      apply Function.extend_apply'
      rintro ⟨j,hj⟩
      exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_map.mpr ⟨j,Finset.mem_univ j,hj⟩)
    rw [Finset.prod_congr rfl (fun l hl => congrFun (hUnchanged l hl) _)]
    simp only [Function.Injective.extend_apply node.childLeaf.injective,← hChart,remainder]
    ac_rfl
  rw [hFiber,acceptedDistillationPadded_smul,hAfter,Fin.prod_univ_succ]
  have hReports :
      (∏ j : Fin 3, next j.succ ((C x).1 j.succ)) = if (fun j : Fin 3 => (C x).1 j.succ) = r then 1 else 0 := by
    change (∏ j : Fin 3, if (C x).1 j.succ = r j then 1 else 0) = _
    simp only [Finset.prod_ite_zero,Finset.mem_univ,true_implies,funext_iff,Finset.prod_const,one_pow]
  rw [hReports]
  change (if (fun j : Fin 3 => (C x).1 j.succ) = r then
    remainder x * acceptedDistillationPadded p check keys seed r ((C x).1 0) else 0) = _
  split <;> simp [next]

/-- Folding the native checked rounds through any chronological report
prefix is exactly the corresponding fold on the original leaf bank.
Each round uses the verifier's own child-key replay. -/
theorem fourTreeLeafReplay {depth n ambient : ℕ}
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (p : Fin n → Bool) (check : cvqcPrivate9_Reports n → Prop)
    (keys : ℕ → cvqcPrivate9_Key n) (records : List (FourTreeNode depth × (Str × cvqcPrivate9_Reports n)))
    (columns : Fin (4^depth) → cvqcPrivate9_Word n → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ) :
    let physical (ψ : QState ambient) (row : FourTreeNode depth × (Str × cvqcPrivate9_Reports n)) :=
      nativeDistillationAccepted p (row.1.placement leaves) check (row.1.replayedKeys p keys)
        row.2.2 row.2.1 ψ
    let update (bank : Fin (4^depth) → cvqcPrivate9_Word n → ℂ) (row : FourTreeNode depth × (Str × cvqcPrivate9_Reports n)) :=
      row.1.updateColumns p check (row.1.replayedKeys p keys) row.2.2 bank
    records.foldl physical (fourLeafBankState leaves columns ref) =
      fourLeafBankState leaves (records.foldl update columns) ref := by
  dsimp only
  induction records generalizing columns with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.foldl_cons]
    rw [row.1.acceptedLeafBank leaves p check (row.1.replayedKeys p keys) row.2.2 row.2.1 columns ref]
    exact ih _

end

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourTreeFrontier


set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity
open CSS
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate10_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate10_Key (n : ℕ) := cvqcPrivate10_Word n × cvqcPrivate10_Word n
private abbrev cvqcPrivate10_Reports (n : ℕ) := Fin 3 → cvqcPrivate10_Word n

private theorem cvqcPrivate10_fourTreeLevel_mem_height {depth : ℕ} {h : Fin depth} {p : FourTreeNode depth}
    (hp : p ∈ (List.finRange (4^(depth-(h.val+1)))).map (fun i => ⟨h,i⟩)) : p.1 = h := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  rfl

/-- The native order visits each node once and never returns to a
completed height. -/
theorem fourTreeNodeOrder_pairwise {depth : ℕ} :
    (fourTreeNodeOrder depth).Pairwise (fun a b => a ≠ b ∧ a.1 ≤ b.1) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro h _
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange (4^(depth-(h.val+1)))).imp (fun {a b} hab => ⟨
      fun he => hab (Fin.ext (congrArg (fun p : FourTreeNode depth => p.2.val) he)),le_rfl⟩)
  · apply (List.pairwise_lt_finRange depth).imp
    intro a b hab x hx y hy
    have hX := cvqcPrivate10_fourTreeLevel_mem_height hx
    have hY := cvqcPrivate10_fourTreeLevel_mem_height hy
    refine ⟨fun he => hab.ne (hX.symm.trans ((congrArg Sigma.fst he).trans hY)),?_⟩
    rw [hX,hY]
    exact hab.le

/-- Different nodes at a fixed height share no physical child word. -/
theorem FourTreeNode.childLeaf_disjoint_level {depth : ℕ} {a b : FourTreeNode depth}
    (hLevel : a.1 = b.1) (hNe : a ≠ b) : Disjoint (Set.range a.childLeaf) (Set.range b.childLeaf) := by
  rcases a with ⟨a,j⟩
  rcases b with ⟨b,k⟩
  change a = b at hLevel
  subst b
  rw [Set.disjoint_left]
  rintro u ⟨i,hi⟩ ⟨s,hs⟩
  have h : (j.val*4+i.val)*4^a.val = (k.val*4+s.val)*4^a.val := by
    have he := congrArg Fin.val (hi.trans hs.symm)
    change j.val*4^(a.val+1)+i.val*4^a.val = k.val*4^(a.val+1)+s.val*4^a.val at he
    rw [pow_succ',← Nat.mul_assoc,← Nat.add_mul,← Nat.mul_assoc,← Nat.add_mul] at he
    exact he
  have hIndex := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) h
  have hEqual : j = k := Fin.ext (by have := i.isLt; have := s.isLt; omega)
  exact hNe (congrArg (Sigma.mk a) hEqual)

/-- After a node reports a child word, no higher node touches it.
The sole possible intersection is the lower node's first child. -/
theorem FourTreeNode.childLeaf_survivor_of_higher {depth : ℕ} {a b : FourTreeNode depth}
    (hHeight : a.1 < b.1) (i j : Fin 4) (he : a.childLeaf i = b.childLeaf j) : i = 0 := by
  have hMul : (a.childLeaf i).val = (a.2.val*4+i.val)*4^a.1.val := by
    change a.2.val*4^(a.1.val+1)+i.val*4^a.1.val = _
    rw [pow_succ',← Nat.mul_assoc,← Nat.add_mul]
  have hDvd : 4^b.1.val ∣ (b.childLeaf j).val := by
    change 4^b.1.val ∣ b.2.val*4^(b.1.val+1)+j.val*4^b.1.val
    rw [pow_succ',← Nat.mul_assoc,← Nat.add_mul]
    exact dvd_mul_left _ _
  have hHeight' : a.1.val+1 ≤ b.1.val := hHeight
  obtain ⟨c,hc⟩ := (Nat.pow_dvd_pow 4 hHeight').trans hDvd
  rw [← he,hMul,pow_succ'] at hc
  have hCancel : a.2.val*4+i.val = 4*c :=
    Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 4)) (hc.trans (by ac_rfl))
  exact Fin.ext (by have := i.isLt; omega)

/-- At the end of a node its first leaf carries exactly the verifier's
one-level-higher replayed key. -/
theorem FourTreeNode.updateColumns_liveKey {depth n : ℕ} (node : FourTreeNode depth)
    (p : Fin n → Bool) (leaves : ℕ → cvqcPrivate10_Key n) :
    (distillationMixedKeySplit p (node.replayedKeys p leaves)).1 =
      distillationReplayKey p leaves (node.childLeaf 0).val (node.1.val+1) :=
  node.replayedKeys_merge p leaves

/-- A leaf column outside a node is unchanged by its classical replay
on the exact physical wire bank. -/
theorem FourTreeNode.updateColumns_other {depth n : ℕ} (node : FourTreeNode depth)
    (p : Fin n → Bool) (check : cvqcPrivate10_Reports n → Prop) (keys : Fin 4 → cvqcPrivate10_Key n) (r : cvqcPrivate10_Reports n)
    (columns : Fin (4^depth) → cvqcPrivate10_Word n → ℂ) (l : Fin (4^depth))
    (h : l ∉ Set.range node.childLeaf) : node.updateColumns p check keys r columns l = columns l := by
  unfold FourTreeNode.updateColumns
  exact Function.extend_apply' _ _ _ h

/-- The surviving original leaf is the accepted mixed-basis ciphertext,
including its unnormalized report amplitude. -/
theorem FourTreeNode.updateColumns_survivor {depth n : ℕ} (node : FourTreeNode depth)
    (p : Fin n → Bool) (check : cvqcPrivate10_Reports n → Prop) (keys : Fin 4 → cvqcPrivate10_Key n) (r : cvqcPrivate10_Reports n)
    (columns : Fin (4^depth) → cvqcPrivate10_Word n → ℂ) :
    node.updateColumns p check keys r columns (node.childLeaf 0) =
      acceptedDistillationPadded p check keys (fun x => ∏ j, columns (node.childLeaf j) (x j)) r := by
  unfold FourTreeNode.updateColumns
  rw [node.childLeaf.injective.extend_apply]
  rfl

/-- The column replay at a boundary of the literal bottom-up schedule. -/
def fourTreeColumns {depth n : ℕ} (p : Fin n → Bool) (check : cvqcPrivate10_Reports n → Prop)
    (keys : ℕ → cvqcPrivate10_Key n) (report : FourTreeNode depth → cvqcPrivate10_Reports n)
    (done : List (FourTreeNode depth)) (columns : Fin (4^depth) → cvqcPrivate10_Word n → ℂ) :
    Fin (4^depth) → cvqcPrivate10_Word n → ℂ :=
  done.foldl (fun bank node => node.updateColumns p check (node.replayedKeys p keys) (report node) bank) columns

theorem fourTreeColumns_append {depth n : ℕ} (p : Fin n → Bool) (check : cvqcPrivate10_Reports n → Prop)
    (keys : ℕ → cvqcPrivate10_Key n) (report : FourTreeNode depth → cvqcPrivate10_Reports n)
    (a b : List (FourTreeNode depth)) (columns : Fin (4^depth) → cvqcPrivate10_Word n → ℂ) :
    fourTreeColumns p check keys report (a++b) columns =
      fourTreeColumns p check keys report b (fourTreeColumns p check keys report a columns) := List.foldl_append

theorem fourTreeColumns_other {depth n : ℕ} (p : Fin n → Bool) (check : cvqcPrivate10_Reports n → Prop)
    (keys : ℕ → cvqcPrivate10_Key n) (report : FourTreeNode depth → cvqcPrivate10_Reports n)
    (done : List (FourTreeNode depth)) (columns : Fin (4^depth) → cvqcPrivate10_Word n → ℂ) (l : Fin (4^depth))
    (h : ∀ node ∈ done, l ∉ Set.range node.childLeaf) :
    fourTreeColumns p check keys report done columns l = columns l := by
  induction done generalizing columns with
  | nil => rfl
  | cons node rest ih =>
    change fourTreeColumns p check keys report rest
      (node.updateColumns p check (node.replayedKeys p keys) (report node) columns) l = columns l
    rw [ih _ (fun t ht => h t (List.mem_cons_of_mem _ ht)),
      node.updateColumns_other _ _ _ _ _ _ (h node List.mem_cons_self)]

/-- The immediate prior owner of an internal child occurs earlier in
the original order, and the intervening nodes leave that word intact. -/
theorem fourTreeChild_previous {depth : ℕ} {done future : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = done ++ node::future)
    (j : Fin 4) (hLevel : 0 < node.1.val) :
    ∃ before between : List (FourTreeNode depth), ∃ prior : FourTreeNode depth,
      done = before ++ prior::between ∧ prior.1.val+1 = node.1.val ∧
      prior.childLeaf 0 = node.childLeaf j ∧
      ∀ other ∈ between, node.childLeaf j ∉ Set.range other.childLeaf := by
  obtain ⟨prior,hHeight,hLeaf⟩ := fourTreeChild_root node j hLevel
  have hPair := List.pairwise_append.mp (hOrder ▸ (fourTreeNodeOrder_pairwise (depth := depth)))
  have hMem := fourTreeNodeOrder_mem prior
  rw [hOrder,List.mem_append,List.mem_cons] at hMem
  have hDone : prior ∈ done := by
    rcases hMem with h | h | h
    · exact h
    · subst prior
      omega
    · have hAfter : node.1 ≤ prior.1 := ((List.pairwise_cons.mp hPair.2.1).1 prior h).2
      change node.1.val ≤ prior.1.val at hAfter
      omega
  obtain ⟨a,b,hDone⟩ := List.mem_iff_append.mp hDone
  refine ⟨a,b,prior,hDone,hHeight,hLeaf,?_⟩
  have hBetween := List.pairwise_cons.mp (List.pairwise_append.mp (hDone ▸ hPair.1)).2.1
  intro other hOther hRange
  have hp := hBetween.1 other hOther
  have ho := hPair.2.2 other (hDone.symm ▸ List.mem_append_right a (List.mem_cons_of_mem _ hOther)) node (by simp)
  have hEither : other.1 = prior.1 ∨ other.1 = node.1 := by
    have hLow : prior.1.val ≤ other.1.val := hp.2
    have hHigh : other.1.val ≤ node.1.val := ho.2
    by_cases h : other.1.val = prior.1.val
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by omega))
  rcases hEither with h | h
  · exact Set.disjoint_left.mp (FourTreeNode.childLeaf_disjoint_level h.symm hp.1) ⟨0,hLeaf⟩ hRange
  · exact Set.disjoint_left.mp (FourTreeNode.childLeaf_disjoint_level h ho.1) hRange ⟨j,rfl⟩

/-- At every literal node boundary, the original child columns and the
updated survivor carry their exact ciphertexts, up to their accumulated
raw subtree amplitudes. -/
theorem fourTreeColumns_honestBoundary {depth n : ℕ} (p : Fin n → Bool) (check : cvqcPrivate10_Reports n → Prop)
    (keys : ℕ → cvqcPrivate10_Key n) (report : FourTreeNode depth → cvqcPrivate10_Reports n)
    (V : AddSubgroup (cvqcPrivate10_Word n)) (a : ℂ) (physical : cvqcPrivate10_Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    {done future : List (FourTreeNode depth)} {node : FourTreeNode depth}
    (hOrder : fourTreeNodeOrder depth = done ++ node::future) :
    let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
    (∀ j : Fin 4, ∃ d : ℂ, fourTreeColumns p check keys report done initial (node.childLeaf j) =
      d • (wordPadMatrix (node.replayedKeys p keys j) *ᵥ physical)) ∧ ∃ c : ℂ,
      fourTreeColumns p check keys report (done ++ [node]) initial (node.childLeaf 0) =
        c • (wordPadMatrix (distillationReplayKey p keys (node.childLeaf 0).val (node.1.val+1)) *ᵥ physical) := by
  let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
  suffices hAll : ∀ k (done future : List (FourTreeNode depth)) (node : FourTreeNode depth),
      done.length = k → fourTreeNodeOrder depth = done ++ node::future →
      (∀ j : Fin 4, ∃ d : ℂ, fourTreeColumns p check keys report done initial (node.childLeaf j) =
        d • (wordPadMatrix (node.replayedKeys p keys j) *ᵥ physical)) ∧
      ∃ c : ℂ, fourTreeColumns p check keys report (done ++ [node]) initial (node.childLeaf 0) =
        c • (wordPadMatrix (distillationReplayKey p keys (node.childLeaf 0).val (node.1.val+1)) *ᵥ physical) by
    exact hAll done.length done future node rfl hOrder
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro done future node hLen hOrder
    let columns := fourTreeColumns p check keys report done initial
    let live := node.replayedKeys p keys
    have hChild (j : Fin 4) : ∃ d : ℂ, columns (node.childLeaf j) =
        d • (wordPadMatrix (live j) *ᵥ physical) := by
      by_cases hPositive : 0 < node.1.val
      · obtain ⟨before,between,prior,hBefore,hHeight,hLeaf,hBetween⟩ :=
          fourTreeChild_previous hOrder j hPositive
        have hShort : before.length < k := by
          rw [← hLen,hBefore,List.length_append,List.length_cons]
          omega
        have hPrior : fourTreeNodeOrder depth = before ++ prior::(between ++ node::future) := by
          rw [hOrder,hBefore,List.append_assoc,List.cons_append]
        obtain ⟨d,hd⟩ := (ih before.length hShort before (between ++ node::future) prior rfl hPrior).2
        refine ⟨d,?_⟩
        have hReplay : columns (node.childLeaf j) =
            fourTreeColumns p check keys report (before ++ [prior]) initial (prior.childLeaf 0) := by
          change fourTreeColumns p check keys report done initial (node.childLeaf j) = _
          rw [show done = (before ++ [prior]) ++ between by rw [hBefore,List.append_assoc]; rfl,
            fourTreeColumns_append]
          rw [fourTreeColumns_other p check keys report between _ (node.childLeaf j) hBetween,hLeaf]
        rw [hReplay,hd,hHeight,hLeaf]
        rfl
      · have hZero : node.1.val = 0 := by omega
        have hPair := List.pairwise_append.mp (hOrder ▸ (fourTreeNodeOrder_pairwise (depth := depth)))
        have hUntouched (other : FourTreeNode depth) (hOther : other ∈ done) :
            node.childLeaf j ∉ Set.range other.childLeaf := by
          obtain ⟨hNe,hHeight⟩ := hPair.2.2 other hOther node (by simp)
          have hSame : other.1 = node.1 := Fin.ext (by change other.1.val ≤ node.1.val at hHeight; omega)
          intro hRange
          exact Set.disjoint_left.mp (FourTreeNode.childLeaf_disjoint_level hSame hNe) hRange ⟨j,rfl⟩
        refine ⟨1,?_⟩
        change fourTreeColumns p check keys report done initial (node.childLeaf j) =
          (1 : ℂ) • (wordPadMatrix (distillationReplayKey p keys (node.childLeaf j).val node.1.val) *ᵥ physical)
        rw [fourTreeColumns_other p check keys report done _ _ hUntouched,one_smul,hZero,distillationReplayKey_leaf]
    refine ⟨hChild,?_⟩
    choose d hd using hChild
    let seed (x : Fin 4 → cvqcPrivate10_Word n) := ∏ j : Fin 4, (wordPadMatrix (live j) *ᵥ physical) (x j)
    have hSeed : (fun x : Fin 4 → cvqcPrivate10_Word n => ∏ j : Fin 4, columns (node.childLeaf j) (x j)) =
        (∏ j, d j) • seed := by
      funext x
      simp only [hd,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,seed]
    obtain ⟨c,_,hc⟩ := honestMixedNode_factor p check V a physical hFrame hCheck live (report node)
    refine ⟨(∏ j,d j) * (c * honestReportAmplitude V a
      (decodeGadgetReport (distillationMixedKeySplit p live).2 (report node))),?_⟩
    rw [fourTreeColumns_append]
    change node.updateColumns p check live (report node) columns (node.childLeaf 0) = _
    rw [node.updateColumns_survivor,hSeed,acceptedDistillationPadded_smul,hc,smul_smul]
    rw [node.updateColumns_liveKey p keys]

/-- At every native node boundary the original live first leaf carries
the intended pure ciphertext with the verifier's replayed survivor key.
The complex coefficient includes the entire accepted raw subtree. -/
theorem fourTreeColumns_honestSurvivor {depth n : ℕ} (p : Fin n → Bool) (check : cvqcPrivate10_Reports n → Prop)
    (keys : ℕ → cvqcPrivate10_Key n) (report : FourTreeNode depth → cvqcPrivate10_Reports n)
    (V : AddSubgroup (cvqcPrivate10_Word n)) (a : ℂ) (physical : cvqcPrivate10_Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    {done future : List (FourTreeNode depth)} {node : FourTreeNode depth}
    (hOrder : fourTreeNodeOrder depth = done ++ node::future) :
    let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
    ∃ c : ℂ,
      fourTreeColumns p check keys report (done ++ [node]) initial (node.childLeaf 0) =
        c • (wordPadMatrix (distillationReplayKey p keys (node.childLeaf 0).val (node.1.val+1)) *ᵥ physical) :=
  (fourTreeColumns_honestBoundary p check keys report V a physical hFrame hCheck hOrder).2

/-- The last native node retains the first original selected leaf. -/
theorem fourTreeColumns_honestRoot {depth n : ℕ} (p : Fin n → Bool) (check : cvqcPrivate10_Reports n → Prop)
    (keys : ℕ → cvqcPrivate10_Key n) (report : FourTreeNode depth → cvqcPrivate10_Reports n)
    (V : AddSubgroup (cvqcPrivate10_Word n)) (a : ℂ) (physical : cvqcPrivate10_Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) :
    let first : Fin (4^depth) := ⟨0,Nat.pow_pos (by decide)⟩
    let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
    ∃ c : ℂ, fourTreeColumns p check keys report (fourTreeNodeOrder depth) initial first =
      c • (wordPadMatrix (distillationReplayKey p keys 0 depth) *ᵥ physical) := by
  intro first initial
  cases depth with
  | zero =>
    refine ⟨1,?_⟩
    change initial first = _
    rw [distillationReplayKey_leaf,one_smul]
  | succ d =>
    let level : Fin (d+1) := ⟨d,Nat.lt_succ_self d⟩
    let root : FourTreeNode (d+1) := ⟨level,⟨0,Nat.pow_pos (by decide)⟩⟩
    have hRoot : root.1.val+1 = d+1 := rfl
    obtain ⟨done,future,hOrder⟩ := List.mem_iff_append.mp (fourTreeNodeOrder_mem root)
    have hLast : future = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q hq
      have hPair := List.pairwise_append.mp (hOrder ▸ (fourTreeNodeOrder_pairwise (depth := d+1)))
      have hq' := (List.pairwise_cons.mp hPair.2.1).1 q hq
      have hLevel : q.1 = root.1 := Fin.ext (by
        have hGe : root.1.val ≤ q.1.val := hq'.2
        have := q.1.isLt
        omega)
      apply hq'.1
      rcases q with ⟨l,j⟩
      dsimp only at hLevel
      subst l
      have hj : j.val < 1 := by simpa [root,level] using j.isLt
      exact congrArg (Sigma.mk level) (Fin.ext (by change 0 = j.val; omega))
    obtain ⟨c,hc⟩ := fourTreeColumns_honestSurvivor p check keys report V a physical hFrame hCheck hOrder
    have hFirst : root.childLeaf 0 = first := Fin.ext (root.root_leaf_zero hRoot)
    refine ⟨c,?_⟩
    rw [hLast] at hOrder
    rw [hOrder]
    simpa only [hFirst,hRoot] using hc

end

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestBasicHadamardTree


set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.Distillation

open TrapCode PauliBinary
open scoped Classical Matrix

private abbrev cvqcPrivate11_Block (v : ℕ) := 3 * 7 ^ v
private abbrev cvqcPrivate11_Word (w : ℕ) := Fin w → ZMod 2

/-- The basic Hadamard pair distillation reverses physical controls and
measurement bases just on its original second encoded block. -/
def basicHadamardPattern (v : ℕ) (i : Fin (2 * cvqcPrivate11_Block v)) : Bool :=
  decide (((finProdFinEquiv : Fin 2 × Fin (cvqcPrivate11_Block v) ≃ Fin (2 * cvqcPrivate11_Block v)).symm i).1 = 1)

private def cvqcPrivate11_activePairCoordinates (v : ℕ) : {i // basicHadamardPattern v i = true} ≃ Fin (cvqcPrivate11_Block v) where
  toFun i := ((finProdFinEquiv : Fin 2 × Fin (cvqcPrivate11_Block v) ≃ Fin (2 * cvqcPrivate11_Block v)).symm i.1).2
  invFun i := ⟨finProdFinEquiv (1,i),by simp [basicHadamardPattern]⟩
  left_inv i := by
    apply Subtype.ext
    let e : Fin 2 × Fin (cvqcPrivate11_Block v) ≃ Fin (2 * cvqcPrivate11_Block v) := finProdFinEquiv
    have h : (e.symm i.1).1 = 1 := of_decide_eq_true i.2
    change e (1,(e.symm i.1).2) = i.1
    rw [← h,Prod.eta,Equiv.apply_symm_apply]
  right_inv i := by simp

private noncomputable def cvqcPrivate11_activePairIndex (v : ℕ) :
    Fin (Fintype.card {i // basicHadamardPattern v i = true}) ≃ Fin (cvqcPrivate11_Block v) :=
  (Fintype.equivFin _).symm.trans (cvqcPrivate11_activePairCoordinates v)

private theorem cvqcPrivate11_basicHadamard_second (v : ℕ) (x : cvqcPrivate11_Word (2 * cvqcPrivate11_Block v)) :
    (publicFrameSplit (basicHadamardPattern v) x).2 = pairBlock x 1 ∘ cvqcPrivate11_activePairIndex v := by
  funext i
  let p := basicHadamardPattern v
  let z := (Fintype.equivFin {j // p j = true}).symm i
  let e : Fin 2 × Fin (cvqcPrivate11_Block v) ≃ Fin (2 * cvqcPrivate11_Block v) := finProdFinEquiv
  have h : (e.symm z.1).1 = 1 := of_decide_eq_true z.2
  change x z.1 = x (e (1,(e.symm z.1).2))
  rw [← h,Prod.eta,Equiv.apply_symm_apply]

private theorem cvqcPrivate11_basicHadamard_replaceSecond (v : ℕ) (x : cvqcPrivate11_Word (2 * cvqcPrivate11_Block v)) (y : cvqcPrivate11_Word (cvqcPrivate11_Block v)) :
    let e := publicFrameSplit (basicHadamardPattern v)
    e.symm ((e x).1,y ∘ cvqcPrivate11_activePairIndex v) = pairJoin ![pairBlock x 0,y] := by
  dsimp only
  funext k
  let f : Fin 2 × Fin (cvqcPrivate11_Block v) ≃ Fin (2 * cvqcPrivate11_Block v) := finProdFinEquiv
  obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective k
  let e := publicFrameSplit (basicHadamardPattern v)
  have h := congrFun (pairBlock_pairJoin (![pairBlock x 0,y] : Fin 2 → cvqcPrivate11_Word (cvqcPrivate11_Block v)) i) j
  change e.symm ((e x).1,y ∘ cvqcPrivate11_activePairIndex v) (f (i,j)) = pairBlock (pairJoin ![pairBlock x 0,y]) i j
  rw [h]
  fin_cases i
  · have hp : basicHadamardPattern v (f (0,j)) = false := by simp [basicHadamardPattern,f]
    simp [e,publicFrameSplit,hp,pairBlock,f]
  · have hp : basicHadamardPattern v (f (1,j)) = true := by simp [basicHadamardPattern,f]
    simp [e,publicFrameSplit,hp,cvqcPrivate11_activePairIndex,cvqcPrivate11_activePairCoordinates,f]
    change y (f.symm (f (1,j))).2 = y j
    rw [Equiv.symm_apply_apply]

/-- The public physical mixed basis for one actual H pair is the previously
checked two-half CSS frame, at the exact standalone endpoint addresses. -/
theorem basicHadamard_to_commonFrame (v : ℕ) :
    mixedSingleWalsh (publicFrameSplit (basicHadamardPattern v)) (trapHadamardAmplitudes v) =
      trapHadamardCommonFrame v := by
  funext x
  let p := basicHadamardPattern v
  let e := publicFrameSplit p
  let I := Fintype.card {j // p j = true}
  let J := cvqcPrivate11_Block v
  let F := cvqcPrivate11_activePairIndex v
  let R : cvqcPrivate11_Word J ≃ cvqcPrivate11_Word I := Equiv.arrowCongr F.symm (Equiv.refl (ZMod 2))
  unfold mixedSingleWalsh trapHadamardCommonFrame binaryWalsh
  change plusTrapAmplitude I * (∑ y : cvqcPrivate11_Word I, sign ((e x).2 ⬝ᵥ y) * trapHadamardAmplitudes v (e.symm ((e x).1,y))) = _
  rw [← Equiv.sum_comp R (fun y => sign ((e x).2 ⬝ᵥ y) * trapHadamardAmplitudes v (e.symm ((e x).1,y)))]
  have hCard : I = J := by simpa only [Fintype.card_fin] using Fintype.card_congr F
  rw [show plusTrapAmplitude I = plusTrapAmplitude J from congrArg plusTrapAmplitude hCard]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  have hR : R y = y ∘ F := rfl
  rw [hR,show (e x).2 = pairBlock x 1 ∘ F from cvqcPrivate11_basicHadamard_second v x,show F = cvqcPrivate11_activePairIndex v from rfl,
    show e.symm ((e x).1,y ∘ cvqcPrivate11_activePairIndex v) = pairJoin ![pairBlock x 0,y] from cvqcPrivate11_basicHadamard_replaceSecond v x y]
  have hDot : (pairBlock x 1 ∘ F) ⬝ᵥ (y ∘ F) = pairBlock x 1 ⬝ᵥ y :=
    Equiv.sum_comp F (fun j => pairBlock x 1 j * y j)
  rw [hDot]

/-- The original three strict checks of the basic H pair. -/
def basicHadamardAccept (v : ℕ) (r : Fin 3 → cvqcPrivate11_Word (2 * cvqcPrivate11_Block v)) : Prop :=
  trapPairAccept v true false (r 0) ∧ trapPairAccept v true true (r 1) ∧ trapPairAccept v true false (r 2)

/-- The physically prepared basic Hadamard pair, in one standalone four-ary
resource tree with the original strict reports and root pads. -/
noncomputable def honestBasicHadamardTree (v h : ℕ) (k : LeafPads (2 * cvqcPrivate11_Block v) h) :
    TreeReports (2 * cvqcPrivate11_Block v) h → cvqcPrivate11_Word (2 * cvqcPrivate11_Block v) → ℂ :=
  honestMixedDistillationTree (basicHadamardPattern v) (basicHadamardAccept v) (trapHadamardAmplitudes v) h k

/-- Each basic physical H tree accepts surely and outputs the intended
trap-code-masked Hadamard magic pair. -/
theorem honestBasicHadamardTree_output (v h : ℕ) (k : LeafPads (2 * cvqcPrivate11_Block v) h) :
    let key := (distillationTreePadEquiv (basicHadamardPattern v) h k).1
    let out := honestBasicHadamardTree v h k
    let target := wordPadMatrix key *ᵥ trapHadamardAmplitudes v
    (∑ r, vectorWeight (out r)) = 1 ∧
      ∀ x y, (∑ r, out r x * star (out r y)) = target x * star (target y) := by
  refine honestMixedDistillationTree_output (basicHadamardPattern v) (basicHadamardAccept v)
    (trapPairSpace v true) (trapHadamardCommonScale v) (trapHadamardAmplitudes v) ?_ ?_ ?_ h k
  · exact (basicHadamard_to_commonFrame v).trans (trapHadamardCommonFrame_css v)
  · intro r
    simp only [basicHadamardAccept,trapPairAcceptZ_iff,trapPairAcceptX_iff]
  · exact gadgetSlotPhysical_normalized v true

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalLive


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace QSampVerif.Distillation

open scoped Classical

/-- A live leaf of the original bottom-up order is a selected physical
word not already measured by any completed node. The indices stay in
the original disclosed leaf order. -/
def FourOriginalLiveLeaf {depth : ℕ} (done : List (FourTreeNode depth)) :=
  {l : Fin (4^depth) // ∀ a ∈ done, ∀ j : Fin 3, a.childLeaf j.succ ≠ l}

theorem fourOriginalLiveLeaf_node {depth : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) (i : Fin 4) :
    ∀ a ∈ before, ∀ j : Fin 3, a.childLeaf j.succ ≠ node.childLeaf i := by
  intro a ha j he
  have hPair := List.pairwise_append.mp (hOrder ▸ (fourTreeNodeOrder_pairwise (depth := depth)))
  have hEarlier := hPair.2.2 a ha node List.mem_cons_self
  rcases lt_or_eq_of_le hEarlier.2 with hlt | heq
  · exact Fin.succ_ne_zero j (FourTreeNode.childLeaf_survivor_of_higher hlt j.succ i he)
  · exact Set.disjoint_left.mp (FourTreeNode.childLeaf_disjoint_level heq hEarlier.1) ⟨j.succ,he⟩ ⟨i,rfl⟩

/-- The actual next child words in the original order are still live
at the physical cut. -/
def fourOriginalNodeLiveEmbedding {depth : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) :
    Fin 4 ↪ FourOriginalLiveLeaf before where
  toFun i := ⟨node.childLeaf i,fourOriginalLiveLeaf_node hOrder i⟩
  inj' _a _b h := node.childLeaf.injective (congrArg Subtype.val h)

/-- Remove one original measured packet without renumbering any other
selected leaf. The surviving child and every previously untouched
reference coordinate remain at their original indices. -/
def fourOriginalLiveLeaf_after {depth : ℕ} (before : List (FourTreeNode depth)) (node : FourTreeNode depth) :
    FourOriginalLiveLeaf (before ++ [node]) ≃
      {l : FourOriginalLiveLeaf before // ∀ j : Fin 3, node.childLeaf j.succ ≠ l.val} where
  toFun l := ⟨⟨l.val,fun a ha => l.property a (List.mem_append_left _ ha)⟩,
    l.property node (List.mem_append_right _ List.mem_cons_self)⟩
  invFun l := ⟨l.val.val,fun a ha => by
    rcases List.mem_append.mp ha with h | h
    · exact l.val.property a h
    · rw [List.mem_singleton.mp h]
      exact l.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem cvqcPrivate12_fourOriginalLeaf_zero_notMeasured {depth : ℕ} (node : FourTreeNode depth) (j : Fin 3) :
    node.childLeaf j.succ ≠ 0 := by
  intro h
  have h := congrArg Fin.val h
  change node.2.val*4^(node.1.val+1)+(j.val+1)*4^node.1.val = 0 at h
  have hPos : 0 < (j.val+1)*4^node.1.val := Nat.mul_pos (Nat.zero_lt_succ _) (by positivity)
  omega

private theorem cvqcPrivate12_fourOriginalLeaf_nonzero_measured {depth : ℕ} (l : Fin (4^depth)) (hl : l ≠ 0) :
    ∃ node : FourTreeNode depth, ∃ j : Fin 3, node.childLeaf j.succ = l := by
  induction depth with
  | zero =>
    have h : l.val < 1 := by simpa only [pow_zero] using l.isLt
    exact (hl (Fin.ext (show l.val = 0 from by omega))).elim
  | succ k ih =>
    have hBound : l.val < 4^k*4 := by simpa only [pow_succ] using l.isLt
    let u : Fin (4^k) := ⟨l.val/4,(Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr hBound⟩
    have hSplit := Nat.mod_add_div l.val 4
    by_cases h : l.val%4 = 0
    · have hu : u ≠ 0 := by
        intro hZero
        have hVal := congrArg Fin.val hZero
        change l.val/4 = 0 at hVal
        apply hl
        apply Fin.ext
        change l.val = 0
        omega
      obtain ⟨a,j,hChild⟩ := ih u hu
      let height : Fin (k+1) := a.1.succ
      have hHeight : k+1-(height.val+1) = k-(a.1.val+1) := by
        change k+1-(a.1.val+1+1) = k-(a.1.val+1)
        omega
      let lifted : FourTreeNode (k+1) := ⟨height,Fin.cast (congrArg (4^·) hHeight.symm) a.2⟩
      refine ⟨lifted,j,Fin.ext ?_⟩
      have hU := congrArg Fin.val hChild
      change a.2.val*4^(a.1.val+1)+(j.val+1)*4^a.1.val = l.val/4 at hU
      change a.2.val*4^(a.1.val+1+1)+(j.val+1)*4^(a.1.val+1) = l.val
      calc
        _ = (a.2.val*4^(a.1.val+1)+(j.val+1)*4^a.1.val)*4 := by
          rw [pow_succ (4 : ℕ) (a.1.val+1),pow_succ (4 : ℕ) a.1.val]
          ring
        _ = _ := by rw [hU]; omega
    · let digit : Fin 3 := ⟨l.val%4-1,by have hm := Nat.mod_lt l.val (by decide : 0 < 4); omega⟩
      let first : Fin (k+1) := 0
      let node : FourTreeNode (k+1) := ⟨first,Fin.cast (by simp [first]) u⟩
      refine ⟨node,digit,Fin.ext ?_⟩
      change (l.val/4)*4^(0+1)+(l.val%4-1+1)*4^0 = l.val
      simp only [Nat.zero_add,pow_one,pow_zero,Nat.mul_one]
      omega

/-- The completed original schedule leaves exactly the originally
selected first leaf, including at depth zero. -/
def fourOriginalLiveLeaf_done (depth : ℕ) : FourOriginalLiveLeaf (fourTreeNodeOrder depth) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨0,fun a _ j => cvqcPrivate12_fourOriginalLeaf_zero_notMeasured a j⟩
  left_inv l := by
    apply Subtype.ext
    by_contra h
    obtain ⟨a,j,he⟩ := cvqcPrivate12_fourOriginalLeaf_nonzero_measured l.val (Ne.symm h)
    exact l.property a (fourTreeNodeOrder_mem a) j he
  right_inv _ := rfl

/-- Other live words are unchanged at the actual original cut. -/
abbrev FourOriginalUntouched {depth : ℕ} (before : List (FourTreeNode depth)) (node : FourTreeNode depth) :=
  {l : FourOriginalLiveLeaf before // l.val ∉ Set.range node.childLeaf}

/-- The live words at the original cut split into the literal four
ordered children and the carried spectator words. -/
noncomputable def fourOriginalBeforeSplit {depth : ℕ} {before after : List (FourTreeNode depth)} {node : FourTreeNode depth}
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) :
    FourOriginalLiveLeaf before ≃ Fin 4 ⊕ FourOriginalUntouched before node :=
  let E := fourOriginalNodeLiveEmbedding hOrder
  let first : Fin 4 ≃ {l : FourOriginalLiveLeaf before // l.val ∈ Set.range node.childLeaf} :=
    { toFun := fun i => ⟨E i,⟨i,rfl⟩⟩
      invFun := fun x => x.property.choose
      left_inv := fun i => node.childLeaf.injective (show node.childLeaf (⟨i,rfl⟩ : (E i).val ∈ Set.range node.childLeaf).choose =
        node.childLeaf i from (⟨i,rfl⟩ : (E i).val ∈ Set.range node.childLeaf).choose_spec)
      right_inv := fun l => Subtype.ext (Subtype.ext l.property.choose_spec) }
  (Equiv.sumCompl (fun l : FourOriginalLiveLeaf before => l.val ∈ Set.range node.childLeaf)).symm.trans
    (first.symm.sumCongr (Equiv.refl _))

/-- The survivor and every uninvolved live word keep their original
addresses through this cut. -/
noncomputable def fourOriginalAfterSplit {depth : ℕ} {before after : List (FourTreeNode depth)} {node : FourTreeNode depth}
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) :
    (Unit ⊕ FourOriginalUntouched before node) ≃ FourOriginalLiveLeaf (before ++ [node]) := by
  let E := fourOriginalNodeLiveEmbedding hOrder
  let enter (l : FourOriginalLiveLeaf before) (h : ∀ j : Fin 3, node.childLeaf j.succ ≠ l.val) :
      FourOriginalLiveLeaf (before ++ [node]) :=
    (fourOriginalLiveLeaf_after before node).symm ⟨l,h⟩
  let f : Unit ⊕ FourOriginalUntouched before node → FourOriginalLiveLeaf (before ++ [node]) :=
    Sum.elim (fun _ => enter (E 0) (fun j h => Fin.succ_ne_zero j (node.childLeaf.injective h)))
      (fun l => enter l.val (fun j h => l.property ⟨j.succ,h⟩))
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    have hv := congrArg Subtype.val he
    cases a with
    | inl a =>
      cases b with
      | inl b => rfl
      | inr b =>
        exact False.elim (b.property ⟨0,hv⟩)
    | inr a =>
      cases b with
      | inl b =>
        exact False.elim (a.property ⟨0,hv.symm⟩)
      | inr b =>
        exact congrArg Sum.inr (Subtype.ext (Subtype.ext hv))
  · intro l
    let beforeLeaf := ((fourOriginalLiveLeaf_after before node) l).val
    by_cases h : l.val ∈ Set.range node.childLeaf
    · obtain ⟨i,hi⟩ := h
      have hZero : i = 0 := by
        refine Fin.cases (motive := fun t => node.childLeaf t = l.val → t = 0)
          (fun _ => rfl) (fun j hj => ?_) i hi
        exact False.elim (l.property node (List.mem_append_right _ List.mem_cons_self) j hj)
      refine ⟨.inl (),Subtype.ext ?_⟩
      exact (congrArg node.childLeaf hZero).symm.trans hi
    · exact ⟨.inr ⟨beforeLeaf,h⟩,rfl⟩

end QSampVerif.Distillation

end


