-- Prove2me | Definitions.hex_ae.hex_40.Def_CVQC_GraphState_638aee9bad
-- name    : CVQC_GraphState_638aee9bad
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:03:12.262111+00:00
-- url     : https://prove2.me/theorems/ae4013a9-8b26-5400-b31a-45aa2c091c96
-- title:
--   MBQC Original Copy Budget
-- statement:
--   - **MBQC Original Copy Budget.** The original last-column coordinate survives every graph round and all terminal pad conversions.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalCopyBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCopyBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCopyBudget.lean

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

import Definitions.hex_c3.hex_33.Def_CVQC_GraphState_270b30585d
import Definitions.hex_cb.hex_fd.Def_CVQC_Authentication_f32d006b1a



set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical MatrixOrder ComplexOrder

private abbrev At (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

/-- The original last-column coordinate survives every graph round and
all terminal pad conversions. -/
def mbqcOriginalTerminalEndpoint {rows cols : ℕ} (k : ℕ) (hCols : 0 < cols) (row : Fin rows) :
    At rows cols k :=
  ⟨(row,⟨cols-1,by omega⟩),fun h => by
    have hGrid := brickworkEdges_inGrid rows cols (List.mem_of_mem_take h)
    have hCol := hGrid.2.2.2
    change cols-1+1 < cols at hCol
    omega⟩

private abbrev TerminalRest {rows cols : ℕ} (k : ℕ) (hCols : 0 < cols) (row : Fin rows) (S : Type*) :=
  ({v : At rows cols k // v ≠ mbqcOriginalTerminalEndpoint k hCols row} → Bool) × S

attribute [-instance] Fintype.decidablePiFintype in
/-- The native terminal correction is placed on the original retained
row with every other copy, cipher and reference register unchanged. -/
noncomputable def mbqcOriginalTerminalPlacedUndo {rows cols : ℕ}
    (k : ℕ) (hCols : 0 < cols) (row : Fin rows) (S : Type*) [DecidableEq S] (τ : ZMod 4) :
    Matrix (MBQCOriginalCopyBasis rows cols S k) (MBQCOriginalCopyBasis rows cols S k) ℂ :=
  let E := ((Equiv.funSplitAt (mbqcOriginalTerminalEndpoint k hCols row) Bool).prodCongr (Equiv.refl S)).trans
    (Equiv.prodAssoc _ _ _)
  ((gateT ^ (-(τ.val : ZMod 8)).val) ⊗ₖ
    (1 : Matrix (TerminalRest k hCols row S) (TerminalRest k hCols row S) ℂ)).submatrix E E

private theorem gateT_lGram : gateTᴴ * gateT = 1 := by
  have hT : gateT * gateTᴴ = 1 := by
    have h : eighthRoot * star eighthRoot = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,eighthRoot_norm,one_pow,Complex.ofReal_one]
    dsimp only [eighthRoot] at h
    ext x y
    cases x <;> cases y <;> simp [gateT,Matrix.mul_apply]
    exact h
  exact mul_eq_one_comm.mp hT

theorem mbqcGateTPower_isometry (j : ℕ) : (gateT^j)ᴴ * gateT^j = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc gateTᴴ,ih,Matrix.mul_one,gateT_lGram]

attribute [-instance] Fintype.decidablePiFintype in
/-- The original terminal correction is an isometry on the entire
surviving encrypted register. -/
theorem mbqcOriginalTerminalPlacedUndo_isometry {rows cols : ℕ}
    (k : ℕ) (hCols : 0 < cols) (row : Fin rows) (S : Type*) [Fintype S] [DecidableEq S] (τ : ZMod 4) :
    (mbqcOriginalTerminalPlacedUndo k hCols row S τ)ᴴ * mbqcOriginalTerminalPlacedUndo k hCols row S τ = 1 := by
  let R := TerminalRest k hCols row S
  let _ : Fintype R := Fintype.ofFinite _
  let E := ((Equiv.funSplitAt (mbqcOriginalTerminalEndpoint k hCols row) Bool).prodCongr (Equiv.refl S)).trans
    (Equiv.prodAssoc _ _ _)
  let A := gateT ^ (-(τ.val : ZMod 8)).val
  let M : Matrix (Bool × R) (Bool × R) ℂ := A ⊗ₖ (1 : Matrix R R ℂ)
  change (M.submatrix E E)ᴴ * M.submatrix E E = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have hM : Mᴴ * M = 1 := by
    simp only [M,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      show Aᴴ * A = 1 from mbqcGateTPower_isometry _,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [hM,Matrix.submatrix_one_equiv]

attribute [-instance] Fintype.decidablePiFintype in
/-- The sequence of original physical inverses selected by public
horizontal angles and terminal correction bytes. -/
noncomputable def mbqcOriginalCopyPlacedUndo (rows cols : ℕ) (S : Type*) [DecidableEq S]
    (angle : ℕ → ZMod 8) (correction : Fin rows → ZMod 4) (k : ℕ) :
    Matrix (MBQCOriginalCopyBasis rows cols S k) (MBQCOriginalCopyBasis rows cols S k) ℂ :=
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal _r _c) => mbqcOriginalHorizontalPlacedUndo h S (angle k)
  | some (.vertical _r _c) => mbqcOriginalVerticalPlacedUndo h S
  | none => if hRow : k-(brickworkEdges rows cols).length < rows ∧ 0 < cols then
      let row : Fin rows := ⟨k-(brickworkEdges rows cols).length,hRow.1⟩
      mbqcOriginalTerminalPlacedUndo k hRow.2 row S (correction row)
    else 1

attribute [-instance] Fintype.decidablePiFintype in
/-- Every inverse in the original graph and terminal clock is an
isometry on the corresponding actual live basis. -/
theorem mbqcOriginalCopyPlacedUndo_isometry (rows cols : ℕ) (S : Type*) [Fintype S] [DecidableEq S]
    (angle : ℕ → ZMod 8) (correction : Fin rows → ZMod 4) (k : ℕ) :
    (mbqcOriginalCopyPlacedUndo rows cols S angle correction k)ᴴ *
      mbqcOriginalCopyPlacedUndo rows cols S angle correction k = 1 := by
  unfold mbqcOriginalCopyPlacedUndo
  split
  · exact mbqcOriginalHorizontalPlacedUndo_isometry _ S _
  · exact mbqcOriginalVerticalPlacedUndo_isometry _ S
  · split
    · exact mbqcOriginalTerminalPlacedUndo_isometry k _ _ S _
    · simp

attribute [-instance] Fintype.decidablePiFintype in
/-- With a fixed public instruction tape, the chronological original
copy coefficients contract the joint register in Kraus order. This
includes all raw replies and the original Pauli label of each measured
edge, even for omitted prover steps. -/
theorem mbqcOriginalCopy_jointKraus {J : Type*} [Fintype J] (P : Prover) (start cap rows cols : ℕ)
    (S : Type*) [Fintype S] [DecidableEq S] (angle : ℕ → ZMod 8) (correction : Fin rows → ZMod 4)
    (k : ℕ) (next : J → Transcript → Str) (history : J → Transcript)
    (initial : J → Matrix (Qubits P.n) (MBQCOriginalCopyBasis rows cols S 0) ℂ)
    (hInitial : (∑ j, (initial j)ᴴ * initial j) ≤ 1) :
    let step (i : ℕ) := nativePacketProverStep P (start+i)
    let layout := mbqcOriginalCopyReferenceLayout rows cols S
    let undo := mbqcOriginalCopyPlacedUndo rows cols S angle correction
    let K j := nativeMBQCInterleavedDirectOperator step cap layout (next j) (history j) (fun i _ => undo i) (initial j) k
    (∑ j : J, ∑ h : NativeMBQCInterleavedHistory step layout k, (K j h)ᴴ * K j h) ≤ 1 :=
  nativeMBQCInterleavedDirectOperator_jointKraus _ cap _ _ (mbqcOriginalCopyPlacedUndo_isometry rows cols S angle correction)
    k next history initial hInitial

end QSampVerif


