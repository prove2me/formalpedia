-- Prove2me | Definitions.hex_00.hex_b5.Def_CVQC_GraphState_db19dbc7b5
-- name    : CVQC_GraphState_db19dbc7b5
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:50:10.879384+00:00
-- url     : https://prove2.me/theorems/00b566b1-4cea-5645-85fb-bfa7a79daebf
-- title:
--   MBQC Native Terminal Bank
-- statement:
--   - **MBQC Native Terminal Bank.** All literal native downgrade rounds apply the product terminal phase operation on the final column, with the actual classical workspace bits.
--   - **MBQC Real Column.** A physical vertical matching acts only on the current live block.
--   - **MBQC Real Vertical Matrix.** The native column's vertical schedule equals the abstract strip matching in the original row order, also on entangled inputs.
--   - **MBQC Real Trajectory.** The actual edge operations for one real column, including all literal raw reports. The active register, next Pauli-X/T pad, and still-unused physical workspaces are all identified.
--
--   The corresponding formal source files are [Lem_QSampVerif_MBQCNativeTerminalBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCNativeTerminalBank.lean), [Lem_QSampVerif_MBQCRealColumn](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCRealColumn.lean), [Lem_QSampVerif_MBQCRealVerticalMatrix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCRealVerticalMatrix.lean), [Lem_QSampVerif_MBQCRealTrajectory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCRealTrajectory.lean), [Lem_QSampVerif_MBQCCompiledNativeOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCCompiledNativeOutput.lean), [Lem_QSampVerif_MBQCRecordedCopy](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCRecordedCopy.lean), [Lem_QSampVerif_MBQCCopyBanks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCCopyBanks.lean), [Lem_QSampVerif_MBQCSharedRecords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCSharedRecords.lean), [Lem_QSampVerif_MBQCNativeOutputFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCNativeOutputFactor.lean), [Lem_QSampVerif_MBQCSharedRecordIndices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCSharedRecordIndices.lean), [Lem_QSampVerif_MBQCCopyStart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCCopyStart.lean), [Lem_QSampVerif_MBQCRealCopyResult](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCRealCopyResult.lean), [Lem_QSampVerif_MBQCCopyOutputMarginal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCCopyOutputMarginal.lean), [Lem_QSampVerif_MBQCRealPauliChronology](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCRealPauliChronology.lean), [Lem_QSampVerif_MBQCReducedOutputProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCReducedOutputProduct.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCNativeTerminalBank.lean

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

import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c
import Definitions.hex_01.hex_af.Def_CVQC_StatePreparation_e71d9faf9f
import Definitions.hex_f3.hex_53.Def_CVQC_GraphState_a477dbf934
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_1d.hex_69.Def_CVQC_QuantumCircuits_f7c50dca3e
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_5c.hex_5f.Def_CVQC_StatePreparation_f7ccdb0102
import Definitions.hex_9c.hex_e1.Def_CVQC_GraphState_d8709bdef0
import Definitions.hex_b1.hex_62.Def_CVQC_GraphState_f82d5645bd


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCNativeTerminalBank


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Matrix HNTest.NativeMeasurement
open scoped Classical

noncomputable section

namespace MBQCNativeTerminal

variable {rows cols n : ℕ}

def address (L : MBQCQuantumGrid rows cols n) (c : Fin cols) : Fin rows ↪ Fin n :=
  ⟨fun r => L.data (r,c),fun _ _ h => congrArg Prod.fst (L.data.injective h)⟩

def phase (keys : Fin rows → RealCopyWireKey) (r : Fin rows) : ZMod 4 :=
  downgradeCommand (keys r).1 (keys r).2

def packet (keys : Fin rows → RealCopyWireKey) (r : Fin rows) : Str :=
  List.ofFn (MBQCDowngradePorts.correctionBits (phase keys r))

def updateKets (L : MBQCQuantumGrid rows cols n) (c : Fin cols)
    (keys : Fin rows → RealCopyWireKey) (ket : Fin n → Bool → ℂ) (r : Fin rows) : Fin n → Bool → ℂ :=
  TrapCopy.loadKets (L.downgradePorts r c).step.inW (packet keys r) ket

def response (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (keys : Fin rows → RealCopyWireKey)
    (ψ : QState n) (r : Fin rows) : QState n :=
  let s := (L.downgradePorts r c).step
  runLayered s.circ (loadX s.inW (padEnc (packet keys r)) ψ)

private theorem cvqcPrivate1_ready_update (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (keys : Fin rows → RealCopyWireKey)
    (ket : Fin n → Bool → ℂ) {i j : Fin rows} (hne : i ≠ j) (hFresh : ∀ k : Fin 7,
      ket (L.work ((i,c),k)) = Pi.single false (1 : ℂ)) :
    ∀ k : Fin 7, updateKets L c keys ket j (L.work ((i,c),k)) = Pi.single false (1 : ℂ) := by
  intro k
  refine (TrapCopy.loadKets_outside _ _ _ ?_).trans (hFresh k)
  change L.work ((i,c),k) ∉ List.ofFn _
  rw [List.mem_ofFn]
  exact fun ⟨v,he⟩ => hne ((congrArg (fun u => u.1.1) (L.work.injective he)).symm)

private theorem cvqcPrivate1_response_row (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (keys : Fin rows → RealCopyWireKey)
    (ket : Fin n → Bool → ℂ) (u : QState rows) (r : Fin rows) (hFresh : ∀ k : Fin 7,
      ket (L.work ((r,c),k)) = Pi.single false (1 : ℂ)) :
    response L c keys (MBQCRegister.state (address L c) u ket) r =
      MBQCRegister.state (address L c) (apply1 (gateT ^ (phase keys r).val) r u) (updateKets L c keys ket r) := by
  let A := address L c
  let s := (L.downgradePorts r c).step
  have hReady (x : Qubits n) (hx : MBQCRegister.state A u ket x ≠ 0) (k : Fin 7) :
      x (L.work ((r,c),k)) = false := by
    refine MBQCRegister.zero_of_basisFactor A u ket x _ ?_ (hFresh k) hx
    rw [MBQCRegister.mem_outside]
    exact fun ⟨j,he⟩ => L.separate _ _ he
  have hOutside (i : Fin rows) : A i ∉ s.inW := by
    change A i ∉ List.ofFn _
    rw [List.mem_ofFn]
    exact fun ⟨j,he⟩ => L.separate _ _ he.symm
  have hNative := L.downgrade_run_full r c (phase keys r) (MBQCRegister.state A u ket) hReady
  change runLayered s.circ (loadX s.inW (padEnc (packet keys r)) (MBQCRegister.state A u ket)) = _
  refine hNative.trans ?_
  change apply1 (gateT ^ (phase keys r).val) (A r) (loadX s.inW (padEnc (packet keys r)) (MBQCRegister.state A u ket)) = _
  rw [MBQCRegister.loadX_state A u ket s.inW (packet keys r) hOutside]
  exact MBQCRegister.apply1_state A r _ u _

private theorem cvqcPrivate1_rowSweep_state (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (keys : Fin rows → RealCopyWireKey)
    (rs : List (Fin rows)) (hn : rs.Nodup) (ket : Fin n → Bool → ℂ) (u : QState rows)
    (hFresh : ∀ r ∈ rs, ∀ j : Fin 7, ket (L.work ((r,c),j)) = Pi.single false (1 : ℂ)) :
    rs.foldl (response L c keys) (MBQCRegister.state (address L c) u ket) =
      MBQCRegister.state (address L c) (rs.foldl (fun φ r => apply1 (gateT ^ (phase keys r).val) r φ) u)
        (rs.foldl (updateKets L c keys) ket) := by
  induction rs generalizing ket u with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    rw [cvqcPrivate1_response_row L c keys ket u r (hFresh r List.mem_cons_self)]
    exact ih (List.nodup_cons.mp hn).2 _ _ (fun j hj =>
      cvqcPrivate1_ready_update L c keys ket (fun he => (List.nodup_cons.mp hn).1 (he ▸ hj))
        (hFresh j (List.mem_cons_of_mem _ hj)))

/-- All literal native downgrade rounds apply the product terminal phase
operation on the final column, with the actual classical workspace bits. -/
theorem run_state (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (keys : Fin rows → RealCopyWireKey)
    (ket : Fin n → Bool → ℂ) (u : QState rows) (hFresh : ∀ r j,
      ket (L.work ((r,c),j)) = Pi.single false (1 : ℂ)) :
    (List.finRange rows).foldl (response L c keys) (MBQCRegister.state (address L c) u ket) =
      MBQCRegister.state (address L c) (terminalPhase keys *ᵥ u)
        ((List.finRange rows).foldl (updateKets L c keys) ket) := by
  rw [cvqcPrivate1_rowSweep_state L c keys _ (List.nodup_finRange _) ket u (fun r _ j => hFresh r j), allRows_eq_rowTensor]
  rfl

theorem terminalPauli_bornWeight (keys : Fin rows → RealCopyWireKey) (ψ : QState rows) :
    bornWeight (terminalPauli keys *ᵥ ψ) = bornWeight ψ := by
  have hX : pauliXᴴ * pauliX = 1 := by
    ext i j
    cases i <;> cases j <;> simp [pauliX,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have hZ : pauliZᴴ * pauliZ = 1 := by
    ext i j
    cases i <;> cases j <;> simp [pauliZ,Matrix.mul_apply]
  have hUnit {U W : Matrix Bool Bool ℂ} (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) :
      (U * W)ᴴ * (U * W) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul, hW]
  have hPow (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) (k : ℕ) : (U ^ k)ᴴ * U ^ k = 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; exact hUnit ih hU
  let M (i : Fin rows) := pauliX ^ (keys i).1.val * pauliZ ^ (downgradePhase (keys i).1 (keys i).2).val
  have hAdj : (terminalPauli keys)ᴴ = rowTensor (fun i => (M i)ᴴ) := by
    ext x y
    simp only [terminalPauli, rowTensor, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod, M]
  apply bornWeight_isometry
  rw [hAdj, terminalPauli, show (fun i => pauliX ^ (keys i).1.val * pauliZ ^ (downgradePhase (keys i).1 (keys i).2).val) = M from rfl,
    rowTensor_mul]
  have hm (i : Fin rows) : (M i)ᴴ * M i = 1 := hUnit (hPow _ hX _) (hPow _ hZ _)
  simp only [hm, rowTensor_one]

/-- The actual terminal rounds leave the ordered Pauli-encrypted data
dyad, multiplied by the original branch mass. The scalar from the
previous MBQC reports and all transcript work stay in the trace-out. -/
theorem run_outputMarginal (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (keys : Fin rows → RealCopyWireKey)
    (ket : Fin n → Bool → ℂ) (plain : QState rows) (hNorm : bornWeight plain = 1) (branch : ℂ)
    (hFresh : ∀ r j, ket (L.work ((r,c),j)) = Pi.single false (1 : ℂ)) :
    let ψ := (List.finRange rows).foldl (response L c keys)
      (MBQCRegister.state (address L c) (branch • (realCopyRowPad keys *ᵥ plain)) ket)
    let result := terminalPauli keys *ᵥ plain
    referenceMarginal (address L c) (Matrix.vecMulVec ψ (star ψ)) =
      (bornWeight ψ : ℂ) • Matrix.vecMulVec result (star result) := by
  let e := address L c
  let finalKets := (List.finRange rows).foldl (updateKets L c keys) ket
  let result := terminalPauli keys *ᵥ plain
  let ψ := (List.finRange rows).foldl (response L c keys)
    (MBQCRegister.state e (branch • (realCopyRowPad keys *ᵥ plain)) ket)
  obtain ⟨z,_,h⟩ := terminalPhase_transport keys
  let rest (x : Qubits n) := (branch * z) * ∏ q ∈ MBQCRegister.outside e, finalKets q (x q)
  have hFactor (x : Qubits n) : ψ x = result (x ∘ e) * rest x := by
    unfold ψ
    rw [run_state L c keys ket _ hFresh, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, smul_smul]
    change (branch * z) * result (x ∘ e) * (∏ q ∈ MBQCRegister.outside e, finalKets q (x q)) = _
    unfold rest
    ring
  have hRest (x : Qubits n) (i : Fin rows) (b : Bool) : rest (Function.update x (e i) b) = rest x := by
    unfold rest
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [Function.update_of_ne (fun he => (MBQCRegister.mem_outside _ _).mp hq ⟨i,he.symm⟩)]
  exact referenceMarginal_of_product e result rest ψ hFactor hRest ((terminalPauli_bornWeight _ _).trans hNorm)

/-- An output placement whose grid data are the specified consecutive
column-major bank uses the verifier's ordered terminal readout wires. -/
theorem address_eq_outputWire (p : MBQCVerifierCopy) (base : ℕ) (hCols : 0 < p.layout.columns)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n)
    (L : MBQCQuantumGrid p.layout.rows p.layout.columns n)
    (hPlace : ∀ r c, (L.data (r,c)).val = base + p.layout.firstVertex + c.val*p.layout.rows + r.val) :
    address L ⟨p.layout.columns-1,by omega⟩ = mbqcOutputWire base p hCols hFit := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  exact hPlace i _

end MBQCNativeTerminal

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCRealColumn


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Classical

noncomputable section

namespace MBQCRealColumn

open TrapCopy
open MBQCNativeTerminal (address)

variable {rows cols n : ℕ}

private theorem cvqcPrivate2_address_empty (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (h : column.val+1 < cols) :
    MBQCRealHorizontal.address L column h ∅ = address L column := by
  apply Function.Embedding.ext
  intro r
  change L.data (r,if r ∈ (∅ : Finset (Fin rows)) then HorizontalSweep.successor column h else column) = _
  rw [if_neg (Finset.notMem_empty r)]
  rfl

private theorem cvqcPrivate2_all_rows (rows : ℕ) : (List.finRange rows).toFinset = Finset.univ := by ext r; simp

private theorem cvqcPrivate2_address_full (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (h : column.val+1 < cols) :
    MBQCRealHorizontal.address L column h Finset.univ = address L (HorizontalSweep.successor column h) := by
  apply Function.Embedding.ext
  intro r
  change L.data (r,if r ∈ (Finset.univ : Finset (Fin rows)) then HorizontalSweep.successor column h else column) = _
  rw [if_pos (Finset.mem_univ r)]
  rfl

private theorem cvqcPrivate2_adjacent_ne {c : ℕ} (p : VerticalSweep.Pair rows c) : VerticalSweep.upper p ≠ VerticalSweep.lower p := by
  intro h
  have hv : p.val = p.val+1 := congrArg Fin.val h
  omega

def verticalRow (column : Fin cols) (u : QState rows) (p : VerticalSweep.Pair rows column.val) : QState rows :=
  runLayered (mbqcVerticalRound (VerticalSweep.upper p) (VerticalSweep.lower p) (cvqcPrivate2_adjacent_ne p)).circ u

def vertical (column : Fin cols) (u : QState rows) : QState rows :=
  (Column.pairs rows column.val).foldl (verticalRow column) u

private theorem cvqcPrivate2_vertical_state (L : MBQCQuantumGrid rows cols n) (column : Fin cols)
    (ps : List (VerticalSweep.Pair rows column.val)) (ket : Fin n → Bool → ℂ) (u : QState rows) :
    ps.foldl (VerticalSweep.response L column) (MBQCRegister.state (address L column) u ket) =
      MBQCRegister.state (address L column) (ps.foldl (verticalRow column) u) ket := by
  induction ps generalizing u with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have h := MBQCRegister.vertical_state (address L column) (VerticalSweep.upper p) (VerticalSweep.lower p)
      (cvqcPrivate2_adjacent_ne p) u ket
    change VerticalSweep.response L column (MBQCRegister.state (address L column) u ket) p =
      MBQCRegister.state (address L column) (verticalRow column u p) ket at h
    rw [h, ih]

/-- A physical vertical matching acts only on the current live block. -/
theorem run_vertical (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (ket : Fin n → Bool → ℂ) (u : QState rows) :
    Column.verticalState L column (MBQCRegister.state (address L column) u ket) =
      MBQCRegister.state (address L column) (vertical column u) ket :=
  cvqcPrivate2_vertical_state L column _ ket u

def horizontalKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (h : column.val+1 < cols) (ket : Fin n → Bool → ℂ) : Fin n → Bool → ℂ :=
  (List.finRange rows).foldl (MBQCRealHorizontal.updateKets L B column h) ket

theorem horizontalKets_untouched (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (h : column.val+1 < cols) (q : Fin n) (ket : Fin n → Bool → ℂ)
    (hData : ∀ r, q ≠ L.data (r,column)) (hWork : ∀ (r : Fin rows) j, q ≠ L.work ((r,column),j)) :
    horizontalKets L B column h ket q = ket q := by
  have hFold (rs : List (Fin rows)) (ket : Fin n → Bool → ℂ) :
      rs.foldl (MBQCRealHorizontal.updateKets L B column h) ket q = ket q := by
    induction rs generalizing ket with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldl_cons, ih]
      refine MBQCRealHorizontal.updateKets_untouched L B column h ket r q (hData r) ?_
      change q ∉ List.ofFn _
      rw [List.mem_ofFn]
      exact fun ⟨j,he⟩ => hWork r (Fin.castLE (by decide : 6 ≤ 7) j) he.symm
  exact hFold _ _

/-- The literal native horizontal sweep is the existing exact ciphertext
column matrix applied to the whole current live register. -/
theorem run_horizontal (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8)
    (hChoice : B.choice = .real angle) (column : Fin cols) (h : column.val+1 < cols)
    (ket : Fin n → Bool → ℂ) (u : QState rows)
    (hReady : ∀ r, MBQCRealHorizontal.Ready L B angle column h ket r) :
    (List.finRange rows).foldl (HorizontalSweep.response L B column h) (MBQCRegister.state (address L column) u ket) =
      MBQCRegister.state (address L (HorizontalSweep.successor column h))
        (realCopyColumnCiphertext (MBQCRealHorizontal.site B angle column) *ᵥ u)
        (horizontalKets L B column h ket) := by
  have hMove := MBQCRealHorizontal.run L B angle hChoice column h (List.finRange rows) (List.nodup_finRange _)
    ∅ (fun _ _ => Finset.notMem_empty _) u ket (fun r _ => hReady r)
  rw [cvqcPrivate2_address_empty, cvqcPrivate2_all_rows, Finset.empty_union, cvqcPrivate2_address_full, allRows_eq_rowTensor] at hMove
  simpa only [realCopyColumnCiphertext, rowTensor_mul, RealTeleportSite.ciphertextBranch, horizontalKets] using hMove

private theorem cvqcPrivate2_successor_key (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8) (hChoice : B.choice = .real angle)
    (column : Fin cols) (r : Fin rows) :
    (MBQCRealHorizontal.site B angle column r).outgoingPad =
      realCopyWirePad (B.enteringKey r.val (column.val+1)) := by
  rw [B.enteringKey_horizontal,hChoice]
  rfl

/-- The native horizontal stage transports the incoming row pad to the
literal verifier keys of the next live column, with the fixed report
probability and logical angle operation. -/
theorem run_horizontal_transport (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (angle : ℕ → ℕ → ZMod 8) (hChoice : B.choice = .real angle) (column : Fin cols) (h : column.val+1 < cols)
    (ket : Fin n → Bool → ℂ) (u : QState rows)
    (hReady : ∀ r, MBQCRealHorizontal.Ready L B angle column h ket r) :
    let current (r : Fin rows) := B.horizontalKey r.val column.val
    let upcoming (r : Fin rows) := B.enteringKey r.val (column.val+1)
    ∃ z : ℂ, ‖z‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ∧
    (List.finRange rows).foldl (HorizontalSweep.response L B column h)
        (MBQCRegister.state (address L column) (realCopyRowPad current *ᵥ u) ket) =
      MBQCRegister.state (address L (HorizontalSweep.successor column h))
        (z • ((realCopyRowPad upcoming * realCopyLogicalHorizontal (fun r => angle r.val column.val)) *ᵥ u))
        (horizontalKets L B column h ket) := by
  let site : Fin rows → RealTeleportSite := MBQCRealHorizontal.site B angle column
  obtain ⟨z,hz,hM⟩ := realCopyColumnCiphertext_transport site
  refine ⟨z,by simpa only [Fintype.card_fin] using hz,?_⟩
  rw [run_horizontal L B angle hChoice column h ket _ hReady, Matrix.mulVec_mulVec]
  have hi : rowTensor (fun r => (site r).incomingPad) = realCopyRowPad (fun r => B.horizontalKey r.val column.val) := rfl
  have hOp : realCopyColumn_logical site =
      realCopyRowPad (fun r => B.enteringKey r.val (column.val+1)) *
        realCopyLogicalHorizontal (fun r => angle r.val column.val) := by
    simp only [realCopyColumn_logical, realCopyRowPad, realCopyLogicalHorizontal, rowTensor_mul]
    congr 1
    funext r
    exact congrArg (fun M => M * (site r).logicalGate) (cvqcPrivate2_successor_key B angle hChoice column r)
  rw [hi, rowTensor_mul] at hM
  change _ = z • realCopyColumn_logical site at hM
  rw [hOp] at hM
  rw [hM,Matrix.smul_mulVec]

end MBQCRealColumn

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCRealVerticalMatrix


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open TrapCopy MBQCCopyReplay
open scoped Matrix Kronecker Classical

noncomputable section

namespace MBQCRealColumn

private def cvqcPrivate3_sign (a b : Bool) : ℂ := if a && b then -1 else 1

private theorem cvqcPrivate3_vertical_product {rows cols : ℕ} (column : Fin cols) (u : QState rows) (x : Qubits rows)
    (ps : List (VerticalSweep.Pair rows column.val)) :
    ps.foldl (verticalRow column) u x =
      (ps.map (fun p => cvqcPrivate3_sign (x (VerticalSweep.upper p)) (x (VerticalSweep.lower p)))).prod * u x := by
  induction ps generalizing u with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.prod_cons, verticalRow, mbqcVerticalRound_run, cvqcPrivate3_sign]
    split <;> ring

private theorem cvqcPrivate3_cz_entry (x y : Bool × Bool) :
    controlled pauliZ x y = if x = y then cvqcPrivate3_sign x.1 x.2 else 0 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [controlled, pauliZ, cvqcPrivate3_sign]

private theorem cvqcPrivate3_tensor_cz_entry {m : ℕ} (x y : Fin m → Bool × Bool) :
    rowTensor (fun _ : Fin m => controlled pauliZ) x y =
      if x = y then ∏ i, cvqcPrivate3_sign (x i).1 (x i).2 else 0 := by
  simp only [rowTensor, Matrix.of_apply, cvqcPrivate3_cz_entry]
  by_cases he : x = y
  · simp [he]
  · rw [if_neg he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem cvqcPrivate3_leading_le {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) : shifted.toNat ≤ rows := by
  cases shifted
  · exact Nat.zero_le rows
  · exact (by decide : 1 ≤ 2).trans hr

private theorem cvqcPrivate3_matchingWidth {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) :
    shifted.toNat + (brickworkPairs rows shifted.toNat * 2 + brickworkTrailing rows shifted.toNat) = rows :=
  brickworkRowLayout_width rows shifted.toNat (cvqcPrivate3_leading_le hr shifted)

def matchingRow {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (i : Fin (brickworkPairs rows shifted.toNat))
    (side : Bool) : Fin rows :=
  Fin.cast (cvqcPrivate3_matchingWidth hr shifted)
    (brickworkRowAddresses shifted.toNat (brickworkPairs rows shifted.toNat) (brickworkTrailing rows shifted.toNat)
      (.inl (i,side)))

theorem matchingRow_val {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (i : Fin (brickworkPairs rows shifted.toNat))
    (side : Bool) : (matchingRow hr shifted i side).val = shifted.toNat + 2*i.val + side.toNat :=
  brickworkRowAddresses_pair _ _ _ i side

private theorem cvqcPrivate3_vertical_matrix_apply {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool)
    (u : QState rows) (x : Qubits rows) :
    (realCopyVerticalOn hr shifted *ᵥ u) x =
      (∏ i, cvqcPrivate3_sign (x (matchingRow hr shifted i false)) (x (matchingRow hr shifted i true))) * u x := by
  let leading := shifted.toNat
  let pairs := brickworkPairs rows leading
  let trailing := brickworkTrailing rows leading
  let R := (Fin leading ⊕ Fin trailing) → Bool
  let e := (Equiv.arrowCongr (finCongr (cvqcPrivate3_matchingWidth hr shifted).symm) (Equiv.refl Bool)).trans
    (brickworkRowGrouping leading pairs trailing)
  have hPoint (y : Qubits rows) : realCopyVerticalOn hr shifted x y =
      if x = y then ∏ i, cvqcPrivate3_sign (x (matchingRow hr shifted i false)) (x (matchingRow hr shifted i true)) else 0 := by
    change ((rowTensor (fun _ : Fin pairs => controlled pauliZ) ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e) x y = _
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, cvqcPrivate3_tensor_cz_entry, Matrix.one_apply]
    by_cases he : x = y
    · subst y
      simp only [if_true, mul_one]
      apply Finset.prod_congr rfl
      intro i _
      rfl
    · rw [if_neg he]
      by_cases h1 : (e x).1 = (e y).1
      · have h2 : (e x).2 ≠ (e y).2 := fun h => he (e.injective (Prod.ext h1 h))
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  simp only [Matrix.mulVec,dotProduct,hPoint,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

private def cvqcPrivate3_actualPair {rows cols : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = decide (row % 2 = shifted.toNat))
    (i : Fin (brickworkPairs rows shifted.toNat)) : VerticalSweep.Pair rows column.val :=
  ⟨(matchingRow hr shifted i false).val,by
    have hLower := (matchingRow hr shifted i true).isLt
    rw [matchingRow_val] at hLower ⊢
    refine ⟨by simp at *; omega,?_⟩
    rw [hColumn]
    cases shifted <;> simp⟩

private theorem cvqcPrivate3_actualPair_upper {rows cols : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = decide (row % 2 = shifted.toNat))
    (i : Fin (brickworkPairs rows shifted.toNat)) :
    VerticalSweep.upper (cvqcPrivate3_actualPair hr shifted column hColumn i) = matchingRow hr shifted i false := rfl

private theorem cvqcPrivate3_actualPair_lower {rows cols : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = decide (row % 2 = shifted.toNat))
    (i : Fin (brickworkPairs rows shifted.toNat)) :
    VerticalSweep.lower (cvqcPrivate3_actualPair hr shifted column hColumn i) = matchingRow hr shifted i true := by
  apply Fin.ext
  change (matchingRow hr shifted i false).val+1 = (matchingRow hr shifted i true).val
  rw [matchingRow_val,matchingRow_val]
  rfl

/-- The native column's vertical schedule equals the abstract strip
matching in the original row order, also on entangled inputs. -/
theorem vertical_eq_matching {rows cols : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = decide (row % 2 = shifted.toNat)) (u : QState rows) :
    vertical column u = realCopyVerticalOn hr shifted *ᵥ u := by
  let e : Fin (brickworkPairs rows shifted.toNat) ↪ VerticalSweep.Pair rows column.val :=
    ⟨cvqcPrivate3_actualPair hr shifted column hColumn,fun i j he => by
      have h := congrArg (fun p => p.val) he
      change (matchingRow hr shifted i false).val = (matchingRow hr shifted j false).val at h
      rw [matchingRow_val,matchingRow_val] at h
      exact Fin.ext (by omega)⟩
  have hPairs : (Finset.univ.map e) = (Column.pairs rows column.val).toFinset := by
    ext p
    simp only [Finset.mem_map, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · intro _
      exact Column.pairs_mem column.val p
    · intro _
      have hParity := p.property.2
      rw [hColumn, decide_eq_true_eq] at hParity
      obtain ⟨i,hi⟩ := brickworkRowLayout_find_pair rows p.val shifted.toNat p.property.1 (by cases shifted <;> decide) hParity
      refine ⟨i,Subtype.ext ?_⟩
      change (matchingRow hr shifted i false).val = p.val
      rw [matchingRow_val,hi]
      rfl
  funext x
  rw [vertical, cvqcPrivate3_vertical_product, cvqcPrivate3_vertical_matrix_apply]
  congr 1
  let f (p : VerticalSweep.Pair rows column.val) := cvqcPrivate3_sign (x (VerticalSweep.upper p)) (x (VerticalSweep.lower p))
  rw [← List.prod_toFinset f (Column.pairs_nodup rows column.val), ← hPairs, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg₂ (fun a b => cvqcPrivate3_sign (x a) (x b)) (cvqcPrivate3_actualPair_upper hr shifted column hColumn i)
    (cvqcPrivate3_actualPair_lower hr shifted column hColumn i)

/-- A column with no scheduled vertical CZ has the identity live-row map. -/
theorem vertical_eq_identity {rows cols : ℕ} (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = false) (u : QState rows) :
    vertical column u = u := by
  have hNil : Column.pairs rows column.val = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p _
    have h := p.property.2
    rw [hColumn] at h
    contradiction
  simp [vertical,hNil]

private def cvqcPrivate3_matchingAddress {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) :
    ((Fin (brickworkPairs rows shifted.toNat) × Bool) ⊕ (Fin shifted.toNat ⊕
      Fin (brickworkTrailing rows shifted.toNat))) ≃ Fin rows :=
  (brickworkRowAddresses shifted.toNat (brickworkPairs rows shifted.toNat) (brickworkTrailing rows shifted.toNat)).trans
    (finCongr (cvqcPrivate3_matchingWidth hr shifted))

private theorem cvqcPrivate3_verticalKey_pointwise {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool)
    (key : Fin rows → RealCopyWireKey) (r : Fin rows) :
    let a := cvqcPrivate3_matchingAddress hr shifted
    realCopyVerticalOnKey hr shifted key r =
      match a.symm r with
      | .inl (i,b) =>
        let k := mbqcCZKeys (key (a (.inl (i,false)))) (key (a (.inl (i,true))))
        if b then k.2 else k.1
      | .inr _ => key r := by
  let w := cvqcPrivate3_matchingWidth hr shifted
  let original := brickworkRowAddresses shifted.toNat (brickworkPairs rows shifted.toNat)
    (brickworkTrailing rows shifted.toNat)
  have hAddress (i : _) : cvqcPrivate3_matchingAddress hr shifted i = Fin.cast w (original i) := by
    simp only [cvqcPrivate3_matchingAddress, Equiv.trans_apply, finCongr_apply, original]
  have hSymm : (cvqcPrivate3_matchingAddress hr shifted).symm r = original.symm (Fin.cast w.symm r) := by
    apply (cvqcPrivate3_matchingAddress hr shifted).injective
    rw [Equiv.apply_symm_apply, hAddress, Equiv.apply_symm_apply, Fin.cast_cast]
    rfl
  dsimp only
  rw [hSymm]
  split
  · rename_i i b he
    have h := realCopyVerticalOnKey_apply hr shifted key r
    dsimp only at h
    rw [he] at h
    simpa only [hAddress, mbqcCZKeys] using h
  · rename_i i he
    have h := realCopyVerticalOnKey_apply hr shifted key r
    dsimp only at h
    change original.symm (Fin.cast w.symm r) = .inr i at he
    rw [he] at h
    exact h

/-- The abstract strip transports exactly the verifier's simultaneous
vertical-mate keys, including the unmatched leading and trailing rows. -/
theorem verticalMatchingKeys_eq_replay {rows cols : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = decide (row % 2 = shifted.toNat))
    (B : MBQCCopyReplay) (hRows : B.rows = rows) :
    realCopyVerticalOnKey hr shifted (fun r => B.enteringKey r.val column.val) =
      fun r => B.horizontalKey r.val column.val := by
  let a := cvqcPrivate3_matchingAddress hr shifted
  funext r
  have hKey := cvqcPrivate3_verticalKey_pointwise hr shifted (fun r => B.enteringKey r.val column.val) r
  change _ = (match a.symm r with
    | .inl (i,b) => if b then (mbqcCZKeys (B.enteringKey (a (.inl (i,false))).val column.val)
          (B.enteringKey (a (.inl (i,true))).val column.val)).2
        else (mbqcCZKeys (B.enteringKey (a (.inl (i,false))).val column.val)
          (B.enteringKey (a (.inl (i,true))).val column.val)).1
    | .inr _ => B.enteringKey r.val column.val) at hKey
  rw [hKey]
  cases he : a.symm r with
  | inl endpoint =>
    obtain ⟨i,b⟩ := endpoint
    have hrEq : r = matchingRow hr shifted i b := (a.apply_symm_apply r).symm.trans (congrArg a he)
    let p := cvqcPrivate3_actualPair hr shifted column hColumn i
    have hU : VerticalSweep.upper p = a (.inl (i,false)) := cvqcPrivate3_actualPair_upper hr shifted column hColumn i
    have hL : VerticalSweep.lower p = a (.inl (i,true)) := cvqcPrivate3_actualPair_lower hr shifted column hColumn i
    have hEq := B.horizontalKey_pair (hRows ▸ p.property.1) p.property.2
    have hEq' : (B.horizontalKey (VerticalSweep.upper p).val column.val,
          B.horizontalKey (VerticalSweep.lower p).val column.val) =
        mbqcCZKeys (B.enteringKey (VerticalSweep.upper p).val column.val)
          (B.enteringKey (VerticalSweep.lower p).val column.val) := hEq
    cases b
    · change (mbqcCZKeys (B.enteringKey (a (.inl (i,false))).val column.val)
          (B.enteringKey (a (.inl (i,true))).val column.val)).1 = _
      rw [hrEq, ← hU, ← hL]
      exact (congrArg Prod.fst hEq').symm
    · change (mbqcCZKeys (B.enteringKey (a (.inl (i,false))).val column.val)
          (B.enteringKey (a (.inl (i,true))).val column.val)).2 = _
      rw [hrEq, ← hU, ← hL]
      rw [← cvqcPrivate3_actualPair_lower hr shifted column hColumn i]
      exact (congrArg Prod.snd hEq').symm
  | inr endpoint =>
    have hUnmatched (p : VerticalSweep.Pair rows column.val) (_ : p ∈ Column.pairs rows column.val) :
        r ≠ VerticalSweep.upper p ∧ r ≠ VerticalSweep.lower p := by
      have hPar := p.property.2
      rw [hColumn, decide_eq_true_eq] at hPar
      obtain ⟨i,hI⟩ := brickworkRowLayout_find_pair rows p.val shifted.toNat p.property.1
        (by cases shifted <;> decide) hPar
      have hRows (b : Bool) : ∀ q : Fin rows, q.val = p.val+b.toNat → q = a (.inl (i,b)) := by
        intro q hq
        apply Fin.ext
        change q.val = (matchingRow hr shifted i b).val
        rw [hq,hI,matchingRow_val]
      have hNe (b : Bool) : r ≠ a (.inl (i,b)) := by
        intro h
        rw [h,Equiv.symm_apply_apply] at he
        contradiction
      exact ⟨fun h => hNe false (h.trans (hRows false _ (by simp [VerticalSweep.upper]))),
        fun h => hNe true (h.trans (hRows true _ (by simp [VerticalSweep.lower])))⟩
    rw [MBQCCopyReplay.horizontalKey, Column.unmatched_none B hRows column r hUnmatched]

/-- The literal matching transports the encrypted live register to
the verifier's exact post-vertical pad. -/
theorem vertical_transport {rows cols : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = decide (row % 2 = shifted.toNat))
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (u : QState rows) :
    let input (r : Fin rows) := B.enteringKey r.val column.val
    let output (r : Fin rows) := B.horizontalKey r.val column.val
    ∃ z : ℂ, ‖z‖ = 1 ∧ vertical column (realCopyRowPad input *ᵥ u) =
      z • ((realCopyRowPad output * realCopyVerticalOn hr shifted) *ᵥ u) := by
  let input (r : Fin rows) := B.enteringKey r.val column.val
  obtain ⟨z,hz,hTransport⟩ := (RealCopyBrickworkStep.vertical shifted).transport hr input
  refine ⟨z,?_,?_⟩
  · have hz' : ‖z‖ ^ 2 = 1 := by simpa only [RealCopyBrickworkStep.numMeasuredColumns, pow_zero] using hz
    rcases sq_eq_one_iff.mp hz' with h | h
    · exact h
    · have := norm_nonneg z
      linarith
  · simp only [RealCopyBrickworkStep.physical, RealCopyBrickworkStep.stepKey, RealCopyBrickworkStep.action,
      RealCopyBrickworkAction.logical] at hTransport
    rw [vertical_eq_matching hr shifted column hColumn, Matrix.mulVec_mulVec, hTransport, Matrix.smul_mulVec,
      verticalMatchingKeys_eq_replay hr shifted column hColumn B hRows]

end MBQCRealColumn

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCRealTrajectory


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord MBQCCopyReplay
open TrapCopy
open scoped Matrix Classical

noncomputable section

namespace MBQCRealTrajectory

variable {rows cols n : ℕ}

def verticalMode (column : ℕ) : Option Bool :=
  if column % 8 = 2 ∨ column % 8 = 4 then some false
  else if column % 8 = 6 ∨ column % 8 = 0 ∧ column ≠ 0 then some true
  else none

theorem verticalMode_spec (column row : ℕ) :
    brickworkVertical row column =
      match verticalMode column with | none => false | some shifted => decide (row%2 = shifted.toNat) := by
  unfold verticalMode brickworkVertical
  by_cases hEven : column % 8 = 2 ∨ column % 8 = 4
  · have hOdd : ¬ (column % 8 = 6 ∨ column % 8 = 0 ∧ column ≠ 0) := by omega
    simp only [if_pos hEven, Bool.toNat_false]
    by_cases h : row % 2 = 0 <;> simp [h,hEven,hOdd]
  · by_cases hOdd : column % 8 = 6 ∨ column % 8 = 0 ∧ column ≠ 0
    · simp only [if_neg hEven,if_pos hOdd,Bool.toNat_true]
      by_cases h : row % 2 = 0
      · simp [h,hEven]
      · have he : row % 2 = 1 := by omega
        simp [hOdd,he]
    · simp only [if_neg hEven,if_neg hOdd]
      split <;> simp [hEven,hOdd]

def verticalMatrix (hr : 2 ≤ rows) (c : ℕ) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  match verticalMode c with | none => 1 | some b => realCopyVerticalOn hr b

private theorem cvqcPrivate4_vertical_all (hr : 2 ≤ rows) (c : Fin cols) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (u : QState rows) :
    let before (r : Fin rows) := B.enteringKey r.val c.val
    let after (r : Fin rows) := B.horizontalKey r.val c.val
    ∃ a : ℂ, ‖a‖ = 1 ∧ MBQCRealColumn.vertical c (realCopyRowPad before *ᵥ u) =
      a • (realCopyRowPad after *ᵥ (verticalMatrix hr c.val *ᵥ u)) := by
  cases h : verticalMode c.val with
  | none =>
    have hN (row : ℕ) : brickworkVertical row c.val = false := by simpa only [h] using verticalMode_spec c.val row
    refine ⟨1,norm_one,?_⟩
    have hKey (r : Fin rows) : B.horizontalKey r.val c.val = B.enteringKey r.val c.val := by
      have hUnmatched (p : VerticalSweep.Pair rows c.val) (_ : p ∈ Column.pairs rows c.val) :
          r ≠ VerticalSweep.upper p ∧ r ≠ VerticalSweep.lower p := by
        have hs := p.property.2
        rw [hN] at hs
        contradiction
      rw [MBQCCopyReplay.horizontalKey, Column.unmatched_none B hRows c r hUnmatched]
    simp only [MBQCRealColumn.vertical_eq_identity c hN, verticalMatrix, h, Matrix.one_mulVec, one_smul, hKey]
  | some b =>
    have hB (row : ℕ) : brickworkVertical row c.val = decide (row % 2 = b.toNat) := by
      simpa only [h] using verticalMode_spec c.val row
    obtain ⟨a,ha,hRun⟩ := MBQCRealColumn.vertical_transport hr b c hB B hRows u
    refine ⟨a,ha,?_⟩
    simpa only [verticalMatrix,h,Matrix.mulVec_mulVec] using hRun

def activeAfter (c : Fin cols) : Fin cols :=
  if h : c.val+1 < cols then HorizontalSweep.successor c h else c

def keysAfter (B : MBQCCopyReplay) (c : Fin cols) (r : Fin rows) : RealCopyWireKey :=
  if c.val+1 < cols then B.enteringKey r.val (c.val+1) else B.horizontalKey r.val c.val

def logicalColumn (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8) (c : Fin cols) (u : QState rows) : QState rows :=
  let v := verticalMatrix hr c.val *ᵥ u
  if c.val+1 < cols then realCopyLogicalHorizontal (fun r => angle r.val c.val) *ᵥ v else v

def ketAfter (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (c : Fin cols)
    (ket : Fin n → Bool → ℂ) : Fin n → Bool → ℂ :=
  if h : c.val+1 < cols then MBQCRealColumn.horizontalKets L B c h ket else ket

def freshKet (B : MBQCCopyReplay) (r : Fin rows) (c : Fin cols) : Bool → ℂ :=
  padXT (B.initial r.val c.val).1 (B.initial r.val c.val).2 *ᵥ equatorialState 0

def Ready (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (c : Fin cols) (ket : Fin n → Bool → ℂ) : Prop :=
  (∀ r j, c < j → ket (L.data (r,j)) = freshKet B r j) ∧
    ∀ r j (w : Fin 7), c ≤ j → ket (L.work ((r,j),w)) = Pi.single false (1 : ℂ)

private theorem cvqcPrivate4_state_smul (e : Fin rows ↪ Fin n) (a : ℂ) (u : QState rows) (ket : Fin n → Bool → ℂ) :
    MBQCRegister.state e (a • u) ket = a • MBQCRegister.state e u ket := by
  funext x
  simp only [MBQCRegister.state,Pi.smul_apply,smul_eq_mul,mul_assoc]

private theorem cvqcPrivate4_horizontal_smul (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (c : Fin cols)
    (h : c.val+1 < cols) (rs : List (Fin rows)) (a : ℂ) (u : QState n) :
    rs.foldl (HorizontalSweep.response L B c h) (a • u) =
      a • rs.foldl (HorizontalSweep.response L B c h) u := by
  induction rs generalizing u with
  | nil => rfl
  | cons r rs ih => simp only [List.foldl_cons,HorizontalSweep.response_smul,ih]

/-- The actual edge operations for one real column, including all
literal raw reports. The active register, next Pauli-X/T pad, and
still-unused physical workspaces are all identified. -/
theorem run_column (L : MBQCQuantumGrid rows cols n) (hr : 2 ≤ rows)
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (angle : ℕ → ℕ → ZMod 8) (hChoice : B.choice = .real angle)
    (c : Fin cols) (ket : Fin n → Bool → ℂ) (u : QState rows) (hReady : Ready L B c ket) :
    let start := realCopyRowPad (fun r => B.enteringKey r.val c.val) *ᵥ u
    let final := realCopyRowPad (keysAfter B c) *ᵥ logicalColumn hr angle c u
    ∃ a : ℂ, ‖a‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ^ (if c.val+1 < cols then 1 else 0) ∧
      Column.response L B c (MBQCRegister.state (MBQCNativeTerminal.address L c) start ket) =
        MBQCRegister.state (MBQCNativeTerminal.address L (activeAfter c)) (a • final) (ketAfter L B c ket) ∧
      Ready L B (activeAfter c) (ketAfter L B c ket) := by
  obtain ⟨a,ha,hV⟩ := cvqcPrivate4_vertical_all hr c B hRows u
  let v := verticalMatrix hr c.val *ᵥ u
  by_cases hNext : c.val+1 < cols
  · let new := HorizontalSweep.successor c hNext
    have hKey : keysAfter B c = fun r : Fin rows => B.enteringKey r.val (c.val+1) := by
      funext r
      exact if_pos hNext
    have hLt : c < new := by change c.val < c.val+1; omega
    have hHReady (r : Fin rows) : MBQCRealHorizontal.Ready L B angle c hNext ket r :=
      ⟨hReady.1 r new hLt,fun j => hReady.2 r c j le_rfl⟩
    obtain ⟨b,hb,hRun⟩ := MBQCRealColumn.run_horizontal_transport L B angle hChoice c hNext ket v hHReady
    refine ⟨a*b,by rw [norm_mul,mul_pow,ha,one_pow,one_mul,hb,if_pos hNext,pow_one],?_,?_⟩
    · simp only [Column.response, dif_pos hNext, MBQCRealColumn.run_vertical, hV, cvqcPrivate4_state_smul,
        cvqcPrivate4_horizontal_smul, activeAfter, logicalColumn, ketAfter, if_pos hNext]
      change a • (List.finRange rows).foldl (HorizontalSweep.response L B c hNext)
        (MBQCRegister.state (MBQCNativeTerminal.address L c)
          (realCopyRowPad (fun r => B.horizontalKey r.val c.val) *ᵥ v) ket) = _
      rw [hRun,cvqcPrivate4_state_smul,smul_smul,hKey]
      simp only [← Matrix.mulVec_mulVec]
      rfl
    · simp only [activeAfter, ketAfter, dif_pos hNext]
      refine ⟨?_,?_⟩
      · intro r j hj
        have hFar : c < j := hLt.trans hj
        refine (MBQCRealColumn.horizontalKets_untouched L B c hNext _ ket ?_ (fun i w => L.separate _ _)).trans
          (hReady.1 r j hFar)
        intro k he
        exact (ne_of_gt hFar) (congrArg Prod.snd (L.data.injective he))
      · intro r j w hj
        have hFar : c < j := hLt.trans_le hj
        refine (MBQCRealColumn.horizontalKets_untouched L B c hNext _ ket (fun _ => (L.separate _ _).symm) ?_).trans
          (hReady.2 r j w hFar.le)
        intro i b he
        exact (ne_of_gt hFar) (congrArg (fun p => p.1.2) (L.work.injective he))
  · have hKey : keysAfter B c = fun r : Fin rows => B.horizontalKey r.val c.val := by
      funext r
      exact if_neg hNext
    refine ⟨a,by simp [ha,hNext],?_,?_⟩
    · simp only [Column.response, dif_neg hNext, MBQCRealColumn.run_vertical, hV, activeAfter,
        logicalColumn, ketAfter, if_neg hNext, hKey]
    · simpa only [activeAfter, ketAfter, dif_neg hNext] using hReady

private theorem cvqcPrivate4_take_succ (k : ℕ) (hk : k < cols) :
    (List.finRange cols).take (k+1) = (List.finRange cols).take k ++ [⟨k,hk⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hk), List.getElem_finRange]
  rfl

def logicalOutput (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8) (cols : ℕ) (u : QState rows) : QState rows :=
  (List.finRange cols).foldl (fun v c => logicalColumn hr angle c v) u

def finalKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (ket : Fin n → Bool → ℂ) :
    Fin n → Bool → ℂ :=
  (List.finRange cols).foldl (fun state c => ketAfter L B c state) ket

private theorem cvqcPrivate4_run_prefix (L : MBQCQuantumGrid rows cols n) (hr : 2 ≤ rows)
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (angle : ℕ → ℕ → ZMod 8) (hChoice : B.choice = .real angle)
    (hCols : 0 < cols) (ket : Fin n → Bool → ℂ) (u : QState rows) (hReady : Ready L B ⟨0,hCols⟩ ket)
    (k : ℕ) (hk : k < cols) :
    let current : Fin cols := ⟨k,hk⟩
    let cs := (List.finRange cols).take k
    let start := MBQCRegister.state (MBQCNativeTerminal.address L ⟨0,hCols⟩)
      (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ u) ket
    let plain := cs.foldl (fun v c => logicalColumn hr angle c v) u
    let residual := cs.foldl (fun state c => ketAfter L B c state) ket
    ∃ a : ℂ, ‖a‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ^ k ∧
      cs.foldl (fun ψ c => Column.response L B c ψ) start =
        MBQCRegister.state (MBQCNativeTerminal.address L current)
          (a • (realCopyRowPad (fun r => B.enteringKey r.val current.val) *ᵥ plain)) residual ∧
      Ready L B current residual := by
  induction k with
  | zero =>
    refine ⟨1,by simp,?_,hReady⟩
    simp only [List.take_zero,List.foldl_nil,one_smul,MBQCCopyReplay.enteringKey]
  | succ k ih =>
    have hk' : k < cols := Nat.lt_of_succ_lt hk
    let c : Fin cols := ⟨k,hk'⟩
    let cs := (List.finRange cols).take k
    let plain := cs.foldl (fun v c => logicalColumn hr angle c v) u
    let residual := cs.foldl (fun state c => ketAfter L B c state) ket
    obtain ⟨a,ha,hState,hReadyNow⟩ := ih hk'
    obtain ⟨b,hb,hCol,hReadyAfter⟩ := run_column L hr B hRows angle hChoice c residual plain hReadyNow
    have hNext : c.val+1 < cols := hk
    have hActive : activeAfter c = (⟨k+1,hk⟩ : Fin cols) := by
      unfold activeAfter
      rw [dif_pos hNext]
      rfl
    have hKey : keysAfter B c = fun r : Fin rows => B.enteringKey r.val (k+1) := by
      funext r
      unfold keysAfter
      rw [if_pos hNext]
    refine ⟨a*b,?_,?_,?_⟩
    · rw [if_pos hNext, pow_one] at hb
      rw [norm_mul,mul_pow,ha,hb,pow_succ]
    · simp only [cvqcPrivate4_take_succ k hk', List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [hState, cvqcPrivate4_state_smul, Column.response_smul, hCol, ← cvqcPrivate4_state_smul, smul_smul, hActive, hKey]
    · simp only [cvqcPrivate4_take_succ k hk',List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [hActive] at hReadyAfter
      exact hReadyAfter

/-- The entire native real-copy edge sequence gives the exact padded
logical column evolution at the ordered final wires. Every outgoing
horizontal column contributes the fixed squared factor 2^(-rows). -/
theorem run_edges (L : MBQCQuantumGrid rows cols n) (hr : 2 ≤ rows)
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (angle : ℕ → ℕ → ZMod 8) (hChoice : B.choice = .real angle)
    (hCols : 0 < cols) (ket : Fin n → Bool → ℂ) (u : QState rows) (hReady : Ready L B ⟨0,hCols⟩ ket) :
    let last : Fin cols := ⟨cols-1,by omega⟩
    let start := MBQCRegister.state (MBQCNativeTerminal.address L ⟨0,hCols⟩)
      (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ u) ket
    let expected := logicalOutput hr angle cols u
    let keys (r : Fin rows) := B.outputKey cols r.val
    ∃ a : ℂ, ‖a‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ^ (cols-1) ∧
      (brickworkEdges rows cols).foldl (TrapCopy.edgeResponse L B) start =
        MBQCRegister.state (MBQCNativeTerminal.address L last)
          (a • (realCopyRowPad keys *ᵥ expected)) (finalKets L B ket) ∧
      Ready L B last (finalKets L B ket) := by
  let i := cols-1
  have hi : i < cols := by unfold i; omega
  let c : Fin cols := ⟨i,hi⟩
  let cs := (List.finRange cols).take i
  let plain := cs.foldl (fun v c => logicalColumn hr angle c v) u
  let residual := cs.foldl (fun state c => ketAfter L B c state) ket
  obtain ⟨a,ha,hState,hReadyNow⟩ := cvqcPrivate4_run_prefix L hr B hRows angle hChoice hCols ket u hReady i hi
  obtain ⟨b,hb,hCol,hReadyAfter⟩ := run_column L hr B hRows angle hChoice c residual plain hReadyNow
  have hLast : ¬ c.val+1 < cols := by change ¬cols-1+1 < cols; omega
  have hActive : activeAfter c = c := by unfold activeAfter; rw [dif_neg hLast]
  have hKey : keysAfter B c = fun r : Fin rows => B.outputKey cols r.val := by
    funext r
    simp only [keysAfter,if_neg hLast,MBQCCopyReplay.outputKey,c,i]
  have hSucc : i+1 = cols := by unfold i; omega
  have hList : List.finRange cols = cs ++ [c] := by
    rw [← cvqcPrivate4_take_succ i hi, hSucc, List.take_of_length_le (by simp)]
  refine ⟨a*b,?_,?_,?_⟩
  · rw [if_neg hLast, pow_zero] at hb
    rw [norm_mul,mul_pow,ha,hb,mul_one]
  · rw [TrapCopy.brickwork_response_eq]
    simp only [logicalOutput, finalKets]
    rw [hList]
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [hState,cvqcPrivate4_state_smul,Column.response_smul,hCol,← cvqcPrivate4_state_smul,smul_smul,hActive,hKey]
  · change Ready L B c (finalKets L B ket)
    unfold finalKets
    rw [hList]
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [hActive] at hReadyAfter
    exact hReadyAfter

/-- A real-copy branch followed by the actual terminal downgrade has
the row-ordered Pauli-encrypted output dyad. -/
theorem run_outputMarginal (L : MBQCQuantumGrid rows cols n) (hr : 2 ≤ rows)
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (angle : ℕ → ℕ → ZMod 8) (hChoice : B.choice = .real angle)
    (hCols : 0 < cols) (ket : Fin n → Bool → ℂ) (u : QState rows) (hReady : Ready L B ⟨0,hCols⟩ ket)
    (hNorm : bornWeight (logicalOutput hr angle cols u) = 1) :
    let last : Fin cols := ⟨cols-1,by omega⟩
    let start := MBQCRegister.state (MBQCNativeTerminal.address L ⟨0,hCols⟩)
      (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ u) ket
    let keys (r : Fin rows) := B.outputKey cols r.val
    let measured := (brickworkEdges rows cols).foldl (TrapCopy.edgeResponse L B) start
    let done := (List.finRange rows).foldl (MBQCNativeTerminal.response L last keys) measured
    let result := terminalPauli keys *ᵥ logicalOutput hr angle cols u
    HNTest.NativeMeasurement.referenceMarginal (MBQCNativeTerminal.address L last)
        (Matrix.vecMulVec done (star done)) = (bornWeight done : ℂ) • Matrix.vecMulVec result (star result) := by
  let c : Fin cols := ⟨cols-1,by omega⟩
  let keys (r : Fin rows) := B.outputKey cols r.val
  obtain ⟨a,_,hRun,hReadyFinal⟩ := run_edges L hr B hRows angle hChoice hCols ket u hReady
  dsimp only
  rw [hRun]
  exact MBQCNativeTerminal.run_outputMarginal L c keys (finalKets L B ket) (logicalOutput hr angle cols u)
    hNorm a (fun r j => hReadyFinal.2 r c j le_rfl)

end MBQCRealTrajectory

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCCompiledNativeOutput


set_option autoImplicit false

namespace QSampVerif.MBQCRealTrajectory

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

variable {rows : ℕ}

private def cvqcPrivate5_verticalActions (rows column : ℕ) : List (RealCopyBrickworkAction rows) :=
  (verticalMode column).toList.map RealCopyBrickworkAction.vertical

private def cvqcPrivate5_interleave : ℕ → List (Fin rows → ZMod 8) → List (RealCopyBrickworkAction rows)
  | _, [] => []
  | j, a :: as => RealCopyBrickworkAction.horizontal a ::
      (cvqcPrivate5_verticalActions rows (j+1) ++ cvqcPrivate5_interleave (j+1) as)

private theorem cvqcPrivate5_interleave_append (j : ℕ) (as bs : List (Fin rows → ZMod 8)) :
    cvqcPrivate5_interleave j (as ++ bs) = cvqcPrivate5_interleave j as ++ cvqcPrivate5_interleave (j+as.length) bs := by
  induction as generalizing j with
  | nil => simp [cvqcPrivate5_interleave]
  | cons a l ih =>
    simp [cvqcPrivate5_interleave,ih,List.append_assoc]
    congr 1
    omega

private theorem cvqcPrivate5_interleave_range (j : ℕ) (as : List (Fin rows → ZMod 8)) :
    cvqcPrivate5_interleave j as = (List.range as.length).flatMap (fun i =>
      RealCopyBrickworkAction.horizontal (as.getD i (fun _ => 0)) :: cvqcPrivate5_verticalActions rows (j+i+1)) := by
  induction as generalizing j with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,cvqcPrivate5_interleave,ih]
    simp only [List.getD_cons_zero,List.getD_cons_succ,List.cons_append]
    congr 2
    apply List.flatMap_congr
    intro i _
    congr 1
    congr 1
    omega

private def cvqcPrivate5_runActions (hr : 2 ≤ rows) (xs : List (RealCopyBrickworkAction rows)) (u : QState rows) : QState rows :=
  xs.foldl (fun v s => s.logical hr *ᵥ v) u

private theorem cvqcPrivate5_runActions_append (hr : 2 ≤ rows) (a b : List (RealCopyBrickworkAction rows)) (u : QState rows) :
    cvqcPrivate5_runActions hr (a ++ b) u = cvqcPrivate5_runActions hr b (cvqcPrivate5_runActions hr a u) :=
  List.foldl_append

private theorem cvqcPrivate5_runActions_matrix (hr : 2 ≤ rows) (xs : List (RealCopyBrickworkAction rows)) (u : QState rows) :
    cvqcPrivate5_runActions hr xs u = realCopyBrickworkLogicalProduct hr xs *ᵥ u := by
  induction xs generalizing u with
  | nil => simp [cvqcPrivate5_runActions,realCopyBrickworkLogicalProduct]
  | cons s xs ih =>
    simp only [cvqcPrivate5_runActions,List.foldl_cons]
    change cvqcPrivate5_runActions hr xs (s.logical hr *ᵥ u) = _
    rw [ih,Matrix.mulVec_mulVec]
    simp [realCopyBrickworkLogicalProduct,List.reverse_cons,List.prod_append, List.map_append]

private theorem cvqcPrivate5_runActions_vertical (hr : 2 ≤ rows) (j : ℕ) (u : QState rows) :
    cvqcPrivate5_runActions hr (cvqcPrivate5_verticalActions rows j) u = verticalMatrix hr j *ᵥ u := by
  cases h : verticalMode j <;>
    simp [cvqcPrivate5_verticalActions,verticalMatrix,h,cvqcPrivate5_runActions, RealCopyBrickworkAction.logical]

private theorem cvqcPrivate5_runActions_slice (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8) (i : ℕ) (u : QState rows) :
    cvqcPrivate5_runActions hr (RealCopyBrickworkAction.horizontal (fun r => angle r.val i) :: cvqcPrivate5_verticalActions rows (i+1)) u =
      verticalMatrix hr (i+1) *ᵥ (realCopyLogicalHorizontal (fun r => angle r.val i) *ᵥ u) := by
  rw [← cvqcPrivate5_runActions_vertical hr (i+1)]
  rfl

private theorem cvqcPrivate5_prefixActions (hr : 2 ≤ rows) (cols : ℕ) (angle : ℕ → ℕ → ZMod 8) (u : QState rows)
    (k : ℕ) (hk : k < cols) :
    verticalMatrix hr k *ᵥ ((List.finRange cols).take k).foldl (fun v c => logicalColumn hr angle c v) u =
      cvqcPrivate5_runActions hr ((List.range k).flatMap (fun i =>
        RealCopyBrickworkAction.horizontal (fun r => angle r.val i) :: cvqcPrivate5_verticalActions rows (i+1))) u := by
  induction k with
  | zero =>
    simp only [List.take_zero,List.range_zero,List.flatMap_nil,List.foldl_nil]
    simp [cvqcPrivate5_runActions,verticalMatrix,verticalMode]
  | succ k ih =>
    have hlt : k < cols := Nat.lt_of_succ_lt hk
    have hTake : (List.finRange cols).take (k+1) = (List.finRange cols).take k ++ [⟨k,hlt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hlt),List.getElem_finRange]
      rfl
    rw [hTake, List.foldl_append,List.foldl_cons,List.foldl_nil,List.range_succ,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,cvqcPrivate5_runActions_append,cvqcPrivate5_runActions_slice,← ih hlt]
    simp only [logicalColumn, if_pos (show (⟨k,hlt⟩ : Fin cols).val+1 < cols from hk)]

private theorem cvqcPrivate5_outputAsActions (hr : 2 ≤ rows) (cols : ℕ) (hCols : 0 < cols)
    (angle : ℕ → ℕ → ZMod 8) (u : QState rows) :
    logicalOutput hr angle cols u = cvqcPrivate5_runActions hr ((List.range (cols-1)).flatMap (fun i =>
      RealCopyBrickworkAction.horizontal (fun r => angle r.val i) :: cvqcPrivate5_verticalActions rows (i+1))) u := by
  let k := cols-1
  have hk : k < cols := by unfold k; omega
  have hEnd : k+1 = cols := by unfold k; omega
  have hTake : List.finRange cols = (List.finRange cols).take k ++ [⟨k,hk⟩] := by
    have h := List.take_succ_eq_append_getElem (l := List.finRange cols) (i := k) (by simpa using hk)
    rw [hEnd,List.take_of_length_le (by simp),List.getElem_finRange] at h
    exact h
  unfold logicalOutput
  rw [hTake,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have hLast : ¬ (⟨k,hk⟩ : Fin cols).val+1 < cols := by change ¬k+1<cols; omega
  simp only [logicalColumn,if_neg hLast]
  exact cvqcPrivate5_prefixActions hr cols angle u k hk

private theorem cvqcPrivate5_interleave_strips (hr : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) (offset : ℕ) :
    cvqcPrivate5_interleave (8*offset) (brickworkAngleColumns hr strips) = realCopyBrickworkActions hr strips := by
  induction strips generalizing offset with
  | nil => rfl
  | cons s ss ih =>
    have hAngles : brickworkAngleColumns hr (s::ss) =
        ((realCopyStripActions hr false s.even ++ realCopyStripActions hr true s.odd).filterMap
          RealCopyBrickworkAction.angleColumn) ++ brickworkAngleColumns hr ss := by
      simp only [brickworkAngleColumns,realCopyBrickworkActions,List.filterMap_append]
      rfl
    let left := (realCopyStripActions hr false s.even ++ realCopyStripActions hr true s.odd).filterMap
      RealCopyBrickworkAction.angleColumn
    have hLength : left.length = 8 := rfl
    have hOffset : 8*offset+left.length = 8*(offset+1) := by rw [hLength]; omega
    rw [hAngles,cvqcPrivate5_interleave_append]
    change cvqcPrivate5_interleave (8*offset) left ++ cvqcPrivate5_interleave (8*offset+left.length) (brickworkAngleColumns hr ss) = _
    rw [hOffset,ih]
    change _ = (realCopyStripActions hr false s.even ++ realCopyStripActions hr true s.odd) ++ _
    congr 1
    have hV₁ : verticalMode (8*offset+1) = none := by
      have h : (8*offset+1)%8 = 1 := by omega
      simp [verticalMode,h]
    have hV₂ : verticalMode (8*offset+2) = some false := by
      have h : (8*offset+2)%8 = 2 := by omega
      simp [verticalMode,h]
    have hV₃ : verticalMode (8*offset+3) = none := by
      have h : (8*offset+3)%8 = 3 := by omega
      simp [verticalMode,h]
    have hV₄ : verticalMode (8*offset+4) = some false := by
      have h : (8*offset+4)%8 = 4 := by omega
      simp [verticalMode,h]
    have hV₅ : verticalMode (8*offset+5) = none := by
      have h : (8*offset+5)%8 = 5 := by omega
      simp [verticalMode,h]
    have hV₆ : verticalMode (8*offset+6) = some true := by
      have h : (8*offset+6)%8 = 6 := by omega
      simp [verticalMode,h]
    have hV₇ : verticalMode (8*offset+7) = none := by
      have h : (8*offset+7)%8 = 7 := by omega
      simp [verticalMode,h]
    have hV₈ : verticalMode (8*offset+8) = some true := by
      have h : (8*offset+8)%8 = 0 := by omega
      simp [verticalMode,h]
    simp only [left,List.filterMap_append,realCopyStripActions,List.filterMap_cons,
      RealCopyBrickworkAction.angleColumn,List.filterMap_nil]
    simp [cvqcPrivate5_interleave,cvqcPrivate5_verticalActions,
      Nat.add_assoc,hV₁,hV₂,hV₃,hV₄,hV₅,hV₆,hV₇,hV₈]

set_option maxHeartbeats 1000000 in
/-- The literal angle table for compiled strips implements the ordered
strip product on the original entangled register. -/
theorem strip_output (hr : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) (u : QState rows) :
    let cols := 8*strips.length+1
    let angle := fun r c => (brickworkMBQCAngles hr strips).getD (c*rows+r) 0
    logicalOutput hr angle cols u = brickworkStripPairProduct hr strips *ᵥ u := by
  let cols := 8*strips.length+1
  let angle := fun r c => (brickworkMBQCAngles hr strips).getD (c*rows+r) 0
  let as := brickworkAngleColumns hr strips
  have hCols : 0 < cols := by unfold cols; omega
  have hLen : as.length = cols-1 := by simp [as,cols]
  have hActions : (List.range (cols-1)).flatMap (fun i =>
      RealCopyBrickworkAction.horizontal (fun r : Fin rows => angle r.val i) :: cvqcPrivate5_verticalActions rows (i+1)) =
      cvqcPrivate5_interleave 0 as := by
    rw [cvqcPrivate5_interleave_range, hLen]
    apply List.flatMap_congr
    intro i hi
    have hLt : i < as.length := by rw [hLen]; exact List.mem_range.mp hi
    simp only [Nat.zero_add]
    congr 1
    apply congrArg RealCopyBrickworkAction.horizontal
    funext r
    exact (brickworkMBQCAngles_at hr strips i hLt r).trans
      (congrFun (List.getD_eq_getElem _ _ hLt) r).symm
  change logicalOutput hr angle cols u = _
  rw [cvqcPrivate5_outputAsActions hr cols hCols angle u, hActions,
    show cvqcPrivate5_interleave 0 as = realCopyBrickworkActions hr strips from cvqcPrivate5_interleave_strips hr strips 0,
    cvqcPrivate5_runActions_matrix, realCopyBrickworkActions_logical]

/-- The actual column-major angle table for a compiled native circuit
implements that circuit up to one global phase. -/
theorem compiled_output {n : ℕ} (C : Layered n) (slots : ℕ) (u : QState (n+2)) :
    let hr : 2 ≤ n+2 := by omega
    let strips := brickworkFixedStrips C slots
    let cols := 8*strips.length+1
    let angle := fun r c => (brickworkMBQCAngles hr strips).getD (c*(n+2)+r) 0
    ∃ z : ℂ, ‖z‖ = 1 ∧ logicalOutput hr angle cols u = z • runLayered (brickworkPaddedCircuit C) u := by
  let hr : 2 ≤ n+2 := by omega
  let strips := brickworkFixedStrips C slots
  obtain ⟨z,hz,h⟩ := brickworkFixedStrips_apply C slots u
  exact ⟨z,hz,(strip_output hr strips u).trans h⟩

/-- The angle table for the private preparation slots implements the
exact native word, including all inactive fixed-size slots. -/
theorem fixedSlot_output {n : ℕ} (gates : List (Option (Instr n))) (u : QState (n+2)) :
    let p := fixedGateSlotCopyPlan gates none
    let hr : 2 ≤ n+2 := by omega
    let angle := fun r c => p.angles.getD (c*(n+2)+r) 0
    ∃ z : ℂ, ‖z‖ = 1 ∧ logicalOutput hr angle p.shape.columns u =
      z • runLayered (brickworkPaddedCircuit (gates.map Option.toList)) u := by
  let hr : 2 ≤ n+2 := by omega
  let strips := brickworkFixedGateSlots gates
  obtain ⟨z,hz,h⟩ := brickworkFixedGateSlots_run gates u
  have hRun := strip_output hr strips u
  rw [brickworkFixedGateSlots_length] at hRun
  exact ⟨z,hz,hRun.trans h⟩

private theorem cvqcPrivate5_dyad_unit_smul {X : Type*} (z : ℂ) (hz : ‖z‖ = 1) (v : X → ℂ) :
    Matrix.vecMulVec (z • v) (star (z • v)) = Matrix.vecMulVec v (star v) := by
  have hOne : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  ext x y
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
  rw [show z * v x * (star (v y) * star z) = (z * star z) * (v x * star (v y)) by ring, hOne, one_mul]

/-- The actual private fixed-slot native copy leaves the terminal Pauli
dyad of the intended preparation circuit, in original row order. -/
theorem fixedSlot_nativeOutputMarginal {n width : ℕ} (gates : List (Option (Instr n)))
    (L : MBQCQuantumGrid (n+2) (fixedGateSlotCopyPlan gates none).shape.columns width)
    (B : MBQCCopyReplay) (hRows : B.rows = n+2)
    (hChoice : B.choice = .real (fun r c => (fixedGateSlotCopyPlan gates none).angles.getD (c*(n+2)+r) 0))
    (ket : Fin width → Bool → ℂ) (u : QState (n+2)) (hNorm : bornWeight u = 1)
    (hReady : Ready L B ⟨0,by simp [fixedGateSlotCopyPlan]⟩ ket) :
    let cols := (fixedGateSlotCopyPlan gates none).shape.columns
    let last : Fin cols := ⟨cols-1,by simp [cols,fixedGateSlotCopyPlan]⟩
    let start := MBQCRegister.state (MBQCNativeTerminal.address L ⟨0,by simp [fixedGateSlotCopyPlan]⟩)
      (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ u) ket
    let keys (r : Fin (n+2)) := B.outputKey cols r.val
    let measured := (brickworkEdges (n+2) cols).foldl (TrapCopy.edgeResponse L B) start
    let done := (List.finRange (n+2)).foldl (MBQCNativeTerminal.response L last keys) measured
    let result := terminalPauli keys *ᵥ runLayered (brickworkPaddedCircuit (gates.map Option.toList)) u
    HNTest.NativeMeasurement.referenceMarginal (MBQCNativeTerminal.address L last)
        (Matrix.vecMulVec done (star done)) = (bornWeight done : ℂ) • Matrix.vecMulVec result (star result) := by
  let p := fixedGateSlotCopyPlan gates none
  let cols := p.shape.columns
  let angle := fun r c => p.angles.getD (c*(n+2)+r) 0
  let hr : 2 ≤ n+2 := by omega
  let hc : 0 < cols := by simp [cols,p,fixedGateSlotCopyPlan]
  let keys (r : Fin (n+2)) := B.outputKey cols r.val
  let logical := logicalOutput hr angle cols u
  let expected := runLayered (brickworkPaddedCircuit (gates.map Option.toList)) u
  obtain ⟨z,hz,hEq⟩ := fixedSlot_output gates u
  have hLogical : logical = z • expected := hEq
  have hNormOut : bornWeight logical = 1 := by
    rw [hLogical, bornWeight]
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,hz,one_mul]
    change bornWeight expected = 1
    exact (runLayered_preserves_born_weight _ _).trans hNorm
  have hNative := run_outputMarginal L hr B hRows angle hChoice hc ket u hReady hNormOut
  change _ = _ at hNative
  have hDyad : Matrix.vecMulVec (terminalPauli keys *ᵥ logical) (star (terminalPauli keys *ᵥ logical)) =
      Matrix.vecMulVec (terminalPauli keys *ᵥ expected) (star (terminalPauli keys *ᵥ expected)) := by
    rw [hLogical,Matrix.mulVec_smul,cvqcPrivate5_dyad_unit_smul z hz]
  exact hNative.trans (congrArg (fun D => _ • D) hDyad)

end

end QSampVerif.MBQCRealTrajectory

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCRecordedCopy


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

noncomputable section

namespace MBQCRecordedCopy

variable {rows cols n : ℕ}

def edgeRecord (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (edge : BrickworkEdge) : RoundRecord n :=
  let s := if h : edge.inGrid rows cols then some (L.edgeStep edge h) else none
  match edge with
  | .vertical .. => (s,([],[]))
  | .horizontal r c => (s,(List.ofFn (phaseBits (B.horizontalMessage r c)),[B.report r c]))

private theorem cvqcPrivate6_blank_load (ψ : QState n) : loadX [] (padEnc []) ψ = ψ := by
  funext x
  change ψ (fun i => xor (x i) false) = ψ x
  simp

private theorem cvqcPrivate6_edgeRecord_run (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (edge : BrickworkEdge) (ψ : QState n) :
    replayRecord ψ (edgeRecord L B edge) = TrapCopy.edgeResponse L B ψ edge := by
  by_cases h : edge.inGrid rows cols
  · cases edge with
    | vertical r c =>
      simp only [edgeRecord, TrapCopy.edgeResponse, dif_pos h, replayRecord, rawResponse]
      let s := L.edgeStep (.vertical r c) h
      change (fun x => if s.outW.map x = [] then runLayered s.circ (loadX s.inW (padEnc []) ψ) x else 0) =
        runLayered s.circ ψ
      have hin : s.inW = [] := rfl
      have hout : s.outW = [] := rfl
      simp only [hin,hout,List.map_nil,if_true,cvqcPrivate6_blank_load]
    | horizontal r c =>
      let s := L.edgeStep (.horizontal r c) h
      let a : Qubits s.outW.length := fun _ => B.report r c
      have hWord : reply (some s) a = [B.report r c] := rfl
      have hz := rawResponse_reply (some s) (List.ofFn (phaseBits (B.horizontalMessage r c))) a ψ
      rw [hWord] at hz
      simp only [edgeRecord, TrapCopy.edgeResponse, dif_pos h,replayRecord]
      exact hz
  · cases edge <;> simp only [edgeRecord, TrapCopy.edgeResponse, dif_neg h, replayRecord, rawResponse]

def edgeRecords (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) : List (RoundRecord n) :=
  (brickworkEdges rows cols).map (edgeRecord L B)

theorem edgeRecords_steps (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) :
    (edgeRecords L B).map Prod.fst = L.schedule.map some := by
  rw [edgeRecords, MBQCQuantumGrid.schedule,List.map_map,List.map_map]
  rw [← List.attach_map_val (f := Prod.fst ∘ edgeRecord L B)]
  apply List.map_congr_left
  intro e _
  have hf := brickworkEdges_inGrid rows cols e.property
  rcases e with ⟨e,he⟩
  cases e <;> simp only [Function.comp_apply,edgeRecord,dif_pos hf]

theorem edgeRecords_run (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (ψ : QState n) :
    (edgeRecords L B).foldl replayRecord ψ = (brickworkEdges rows cols).foldl (TrapCopy.edgeResponse L B) ψ := by
  rw [edgeRecords,List.foldl_map]
  congr 1
  funext φ e
  exact cvqcPrivate6_edgeRecord_run L B e φ

def terminalRecords (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (last : Fin cols) :
    List (RoundRecord n) :=
  (List.finRange rows).map fun r =>
    (some (L.downgradePorts r last).step, (MBQCNativeTerminal.packet (fun r : Fin rows => B.outputKey cols r.val) r,[]))

theorem terminalRecords_steps (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (h : 0 < cols) :
    (terminalRecords L B ⟨cols-1,by omega⟩).map Prod.fst = L.downgradeSchedule.map some := by
  rw [MBQCQuantumGrid.downgradeSchedule, dif_pos h, List.ofFn_eq_map, terminalRecords, List.map_map, List.map_map]
  rfl

theorem terminalRecords_run (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (last : Fin cols)
    (ψ : QState n) :
    (terminalRecords L B last).foldl replayRecord ψ =
      (List.finRange rows).foldl (MBQCNativeTerminal.response L last (fun r => B.outputKey cols r.val)) ψ := by
  rw [terminalRecords,List.foldl_map]
  congr 1

/-- A rejecting trap trace has zero physical state when the adaptive
records are the actual copy records with the verifier's replay. This
applies in any larger disjoint placement by the remap-fiber theorem. -/
theorem adaptiveTrap_reject {P : Prover} {rows cols : ℕ} (L : MBQCQuantumGrid rows cols P.n)
    (next : Transcript → Str) (i k : ℕ) (a : Path P i k) (tr : Transcript)
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (color : Bool) (hChoice : B.choice = .trap color)
    (ket : Fin P.n → Bool → ℂ)
    (hInitial : ∀ row c, ket (L.data (row,c)) = TrapCopy.Column.initialKet B color row c)
    (hFresh : ∀ row c j, ket (L.work ((row,c),j)) = Pi.single false (1 : ℂ))
    (hRecorded : adaptiveRecords P next i k a tr = edgeRecords L B) (hReject : B.accepts cols = false) :
    (adaptivePath P next i k a tr (TrapCopy.wireProduct ket)).2 = 0 := by
  have h := congrArg Prod.snd (adaptivePath_eq_replay P next i k a tr (TrapCopy.wireProduct ket))
  dsimp only at h
  rw [h,hRecorded,edgeRecords_run]
  exact TrapCopy.brickwork_reject_zero L B hRows color hChoice ket hInitial hFresh hReject

end MBQCRecordedCopy

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCCopyBanks


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript
open HNTest.NativeMeasurement
open scoped Classical

namespace MBQCCopyBanks

variable {n : ℕ}

private theorem cvqcPrivate7_counts_append (a b : List MBQCDimensions) :
    mbqcVertexCount (a ++ b) = mbqcVertexCount a + mbqcVertexCount b := by
  simp [mbqcVertexCount,List.map_append,List.sum_append]

private theorem cvqcPrivate7_counts_take_le (copies : List MBQCDimensions) (k : ℕ) :
    mbqcVertexCount (copies.take k) ≤ mbqcVertexCount copies := by
  calc
    _ ≤ mbqcVertexCount (copies.take k) + mbqcVertexCount (copies.drop k) := Nat.le_add_right _ _
    _ = _ := by rw [← cvqcPrivate7_counts_append,List.take_append_drop]

theorem count_after (copies : List MBQCDimensions) (i : Fin copies.length) :
    mbqcVertexCount (copies.take (i.val+1)) = mbqcVertexCount (copies.take i.val) + copies[i].vertices := by
  rw [List.take_succ_eq_append_getElem i.isLt, cvqcPrivate7_counts_append]
  rfl

theorem count_order (copies : List MBQCDimensions) (i j : Fin copies.length) (h : i < j) :
    mbqcVertexCount (copies.take i.val) + copies[i].vertices ≤ mbqcVertexCount (copies.take j.val) := by
  rw [← count_after copies i]
  have hTake : (copies.take j.val).take (i.val+1) = copies.take (i.val+1) := by
    rw [List.take_take, Nat.min_eq_left (by omega : i.val+1 ≤ j.val)]
  rw [← hTake]
  exact cvqcPrivate7_counts_take_le _ _

/-- Ordered physical coordinates of the copy-local data and its seven
workspace wires per vertex. For every copy both chunks start after the
same public prefix, measured in vertices. -/
def bank (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n) (i : Fin copies.length) :
    Fin copies[i].coreWidth ↪ Fin n :=
  let before := mbqcVertexCount (copies.take i.val)
  let d := copies[i]
  have hBefore : before+d.vertices ≤ mbqcVertexCount copies := (count_after copies i).symm ▸ cvqcPrivate7_counts_take_le copies (i.val+1)
  mbqcSplitPlacement d.vertices (data+before) (work+before*7) (by omega) (by omega)

theorem bank_val (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n)
    (i : Fin copies.length) (q : Fin copies[i].coreWidth) :
    (bank data work copies hData hWork i q).val =
      if q.val < copies[i].vertices then data+mbqcVertexCount (copies.take i.val)+q.val
      else work+mbqcVertexCount (copies.take i.val)*7+(q.val-copies[i].vertices) := rfl

/-- Different copy banks share neither a graph qubit nor a message or
work qubit, even when their public geometries differ. -/
theorem bank_disjoint (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n)
    (i j : Fin copies.length) (hne : i ≠ j) (a : Fin copies[i].coreWidth) (b : Fin copies[j].coreWidth) :
    bank data work copies hData hWork i a ≠ bank data work copies hData hWork j b := by
  have hi : mbqcVertexCount (copies.take i.val)+copies[i].vertices ≤ mbqcVertexCount copies :=
    (count_after copies i).symm ▸ cvqcPrivate7_counts_take_le copies (i.val+1)
  have hj : mbqcVertexCount (copies.take j.val)+copies[j].vertices ≤ mbqcVertexCount copies :=
    (count_after copies j).symm ▸ cvqcPrivate7_counts_take_le copies (j.val+1)
  have ha : a.val < copies[i].vertices + copies[i].vertices*7 := a.isLt
  have hb : b.val < copies[j].vertices + copies[j].vertices*7 := b.isLt
  intro he
  have hv := congrArg Fin.val he
  rw [bank_val,bank_val] at hv
  rcases lt_or_gt_of_ne hne with hij | hij
  · have h := count_order copies i j hij
    split at hv <;> split at hv <;> omega
  · have h := count_order copies j i hij
    split at hv <;> split at hv <;> omega

private theorem cvqcPrivate7_bank_tail (data work : ℕ) (d : MBQCDimensions) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount (d::copies) ≤ work) (hWork : work+mbqcVertexCount (d::copies)*7 ≤ n)
    (hData' : data+d.vertices+mbqcVertexCount copies ≤ work+d.vertices*7)
    (hWork' : work+d.vertices*7+mbqcVertexCount copies*7 ≤ n) (i : Fin copies.length) :
    bank data work (d::copies) hData hWork i.succ =
      bank (data+d.vertices) (work+d.vertices*7) copies hData' hWork' i := by
  apply Function.Embedding.ext
  intro q
  apply Fin.ext
  rw [bank_val,bank_val]
  simp only [show (d::copies)[i.succ].vertices = copies[i].vertices from rfl,Fin.val_succ,
    List.take_succ_cons,mbqcVertexCount_cons]
  split <;> omega

def edgeSteps (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n)
    (i : Fin copies.length) : List (RoundStep n) :=
  ((MBQCQuantumGrid.affine copies[i].1 copies[i].2).schedule).map (remapStep (bank data work copies hData hWork i))

def terminalSteps (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n)
    (i : Fin copies.length) : List (RoundStep n) :=
  ((MBQCQuantumGrid.affine copies[i].1 copies[i].2).downgradeSchedule).map
    (remapStep (bank data work copies hData hWork i))

/-- This bank-indexed list is the actual placed prover schedule. It runs
all edge sweeps first and all terminal stages afterwards. -/
theorem schedule_eq (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n) :
    placedMBQCSteps data work copies hData hWork =
      ((List.ofFn (edgeSteps data work copies hData hWork)).flatten,
        (List.ofFn (terminalSteps data work copies hData hWork)).flatten) := by
  induction copies generalizing data work with
  | nil => rfl
  | cons d ds ih =>
    have hd : data+d.vertices+mbqcVertexCount ds ≤ work+d.vertices*7 := by
      rw [mbqcVertexCount_cons] at hData
      omega
    have hw : work+d.vertices*7+mbqcVertexCount ds*7 ≤ n := by
      rw [mbqcVertexCount_cons,Nat.add_mul] at hWork
      omega
    let tail := placedMBQCSteps (data+d.vertices) (work+d.vertices*7) ds hd hw
    have hTail := ih (data+d.vertices) (work+d.vertices*7) hd hw
    have hE (i : Fin ds.length) : edgeSteps data work (d::ds) hData hWork i.succ =
        edgeSteps (data+d.vertices) (work+d.vertices*7) ds hd hw i := by
      change (MBQCQuantumGrid.affine ds[i].1 ds[i].2).schedule.map
        (remapStep (bank data work (d::ds) hData hWork i.succ)) = _
      rw [cvqcPrivate7_bank_tail data work d ds hData hWork hd hw i]
      rfl
    have hT (i : Fin ds.length) : terminalSteps data work (d::ds) hData hWork i.succ =
        terminalSteps (data+d.vertices) (work+d.vertices*7) ds hd hw i := by
      change (MBQCQuantumGrid.affine ds[i].1 ds[i].2).downgradeSchedule.map
        (remapStep (bank data work (d::ds) hData hWork i.succ)) = _
      rw [cvqcPrivate7_bank_tail data work d ds hData hWork hd hw i]
      rfl
    change (edgeSteps data work (d::ds) hData hWork 0 ++ tail.1,
        terminalSteps data work (d::ds) hData hWork 0 ++ tail.2) = _
    rw [show tail = _ from hTail]
    simp only [List.ofFn_succ,List.flatten_cons]
    rw [show (fun i => edgeSteps data work (d::ds) hData hWork i.succ) =
      edgeSteps (data+d.vertices) (work+d.vertices*7) ds hd hw from funext hE,
      show (fun i => terminalSteps data work (d::ds) hData hWork i.succ) =
        terminalSteps (data+d.vertices) (work+d.vertices*7) ds hd hw from funext hT]

end MBQCCopyBanks

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCSharedRecords


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript
open scoped Classical

noncomputable section

namespace MBQCSharedRecords

abbrev logWidth (copies : List MBQCDimensions) (i : Fin copies.length) : ℕ := copies[i].coreWidth

def localEdge (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay)
    (i : Fin copies.length) : List (RoundRecord (logWidth copies i)) :=
  MBQCRecordedCopy.edgeRecords (MBQCQuantumGrid.affine copies[i].1 copies[i].2) (B i)

def localTerminal (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay)
    (i : Fin copies.length) : List (RoundRecord (logWidth copies i)) :=
  if h : 0 < copies[i].2 then
    MBQCRecordedCopy.terminalRecords (MBQCQuantumGrid.affine copies[i].1 copies[i].2) (B i) ⟨copies[i].2-1,by omega⟩
  else []

def jobs (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay) : List (CopyRecords (logWidth copies)) :=
  List.ofFn (fun i => ⟨i,localEdge copies B i⟩) ++
    List.ofFn (fun i => ⟨i,localTerminal copies B i⟩)

private theorem cvqcPrivate8_remapRecord_steps {m n : ℕ} (bank : Fin m ↪ Fin n) (rs : List (RoundRecord m)) :
    (rs.map (remapRecord bank)).map Prod.fst = (rs.map Prod.fst).map (Option.map (remapStep bank)) := by
  simp only [List.map_map]
  rfl

private theorem cvqcPrivate8_localTerminal_steps (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay)
    (i : Fin copies.length) :
    (localTerminal copies B i).map Prod.fst =
      (MBQCQuantumGrid.affine copies[i].1 copies[i].2).downgradeSchedule.map some := by
  by_cases h : 0 < copies[i].2
  · simp only [localTerminal,dif_pos h]
    exact MBQCRecordedCopy.terminalRecords_steps _ _ h
  · rw [localTerminal,MBQCQuantumGrid.downgradeSchedule,dif_neg h,dif_neg h]
    rfl

private theorem cvqcPrivate8_map_job_steps {n : ℕ} (copies : List MBQCDimensions)
    (bank : ∀ i, Fin (logWidth copies i) ↪ Fin n) (rs : ∀ i, List (RoundRecord (logWidth copies i))) :
    (placedRecords bank (List.ofFn (fun i => ⟨i,rs i⟩))).map Prod.fst =
      (List.ofFn (fun i => ((rs i).map (remapRecord (bank i))).map Prod.fst)).flatten := by
  simp only [placedRecords,List.flatMap,List.map_flatten,List.map_ofFn,Function.comp_def]

/-- Reading just the quantum step field of every shared raw copy record
gives exactly the actual native placed prover schedule. -/
theorem steps_match {n : ℕ} (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n)
    (B : Fin copies.length → MBQCCopyReplay) :
    let placed := placedMBQCSteps data work copies hData hWork
    (placedRecords (MBQCCopyBanks.bank data work copies hData hWork) (jobs copies B)).map Prod.fst =
      (placed.1 ++ placed.2).map some := by
  let bank := MBQCCopyBanks.bank data work copies hData hWork
  have hE (i : Fin copies.length) :
      ((localEdge copies B i).map (remapRecord (bank i))).map Prod.fst =
        (MBQCCopyBanks.edgeSteps data work copies hData hWork i).map some := by
    let grid : MBQCQuantumGrid copies[i].1 copies[i].2 (logWidth copies i) := MBQCQuantumGrid.affine _ _
    rw [cvqcPrivate8_remapRecord_steps]
    change ((MBQCRecordedCopy.edgeRecords grid (B i)).map Prod.fst).map (Option.map (remapStep (bank i))) =
      (grid.schedule.map (remapStep (bank i))).map some
    rw [MBQCRecordedCopy.edgeRecords_steps,List.map_map,List.map_map]
    rfl
  have hT (i : Fin copies.length) :
      ((localTerminal copies B i).map (remapRecord (bank i))).map Prod.fst =
        (MBQCCopyBanks.terminalSteps data work copies hData hWork i).map some := by
    let grid : MBQCQuantumGrid copies[i].1 copies[i].2 (logWidth copies i) := MBQCQuantumGrid.affine _ _
    have h : (localTerminal copies B i).map Prod.fst = grid.downgradeSchedule.map some :=
      cvqcPrivate8_localTerminal_steps copies B i
    rw [cvqcPrivate8_remapRecord_steps,h]
    change (grid.downgradeSchedule.map some).map (Option.map (remapStep (bank i))) =
      (grid.downgradeSchedule.map (remapStep (bank i))).map some
    rw [List.map_map,List.map_map]
    rfl
  dsimp only
  rw [MBQCCopyBanks.schedule_eq]
  have hAppend (a b : List (CopyRecords (logWidth copies))) : placedRecords bank (a ++ b) =
      placedRecords bank a ++ placedRecords bank b := List.flatMap_append
  change (placedRecords bank (jobs copies B)).map Prod.fst =
    ((List.ofFn (MBQCCopyBanks.edgeSteps data work copies hData hWork)).flatten ++
      (List.ofFn (MBQCCopyBanks.terminalSteps data work copies hData hWork)).flatten).map some
  rw [jobs,hAppend,List.map_append,List.map_append,cvqcPrivate8_map_job_steps,cvqcPrivate8_map_job_steps]
  simp only [hE,hT,List.map_flatten,List.map_ofFn,Function.comp_def]

private theorem cvqcPrivate8_each_once {I : Type*} [Fintype I] {w : I → ℕ} (P : ∀ j, List (RoundRecord (w j)))
    (v : ∀ j, QState (w j)) (rs : List I) (hn : rs.Nodup) (i : I) :
    localRecords v (rs.map (fun j => ⟨j,P j⟩)) i = if i ∈ rs then (P i).foldl replayRecord (v i) else v i := by
  induction rs generalizing v with
  | nil => simp [localRecords]
  | cons j rs ih =>
    simp only [List.map_cons, localRecords, List.foldl_cons]
    change localRecords (Function.update v j ((P j).foldl replayRecord (v j))) (rs.map (fun j => ⟨j,P j⟩)) i = _
    rw [ih _ (List.nodup_cons.mp hn).2]
    by_cases h : i = j
    · subst j
      simp only [(List.nodup_cons.mp hn).1,if_false,Function.update_self,List.mem_cons_self,if_true]
    · simp only [Function.update_of_ne h,List.mem_cons,h,false_or]

/-- The local record of each copy is its full brickwork sweep followed
by the exact terminal Pauli downgrade, even though the physical tail
visits all edge sweeps before visiting any terminal banks. -/
theorem localRecord_eq (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay)
    (v : ∀ i, QState (logWidth copies i)) (i : Fin copies.length) :
    localRecords v (jobs copies B) i =
      (localTerminal copies B i).foldl replayRecord ((localEdge copies B i).foldl replayRecord (v i)) := by
  have hEdge (v : ∀ i, QState (logWidth copies i)) :
      localRecords v (List.ofFn (fun i => ⟨i,localEdge copies B i⟩)) i = (localEdge copies B i).foldl replayRecord (v i) := by
    rw [List.ofFn_eq_map,cvqcPrivate8_each_once (localEdge copies B) _ _ (List.nodup_finRange _) i]
    simp
  have hTerminal (v : ∀ i, QState (logWidth copies i)) :
      localRecords v (List.ofFn (fun i => ⟨i,localTerminal copies B i⟩)) i = (localTerminal copies B i).foldl replayRecord (v i) := by
    rw [List.ofFn_eq_map,cvqcPrivate8_each_once (localTerminal copies B) _ _ (List.nodup_finRange _) i]
    simp
  unfold jobs localRecords
  rw [List.foldl_append]
  change localRecords (localRecords v (List.ofFn (fun i => ⟨i,localEdge copies B i⟩)))
    (List.ofFn (fun i => ⟨i,localTerminal copies B i⟩)) i = _
  rw [hTerminal,hEdge]

/-- One rejected local trap forces the entire adaptive shared branch to
vanish, including any real-copy or terminal stages after that trap. -/
theorem adaptive_rejected_zero (P : Prover) (next : Transcript → Str) (j k : ℕ) (a : Path P j k) (tr : Transcript)
    (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ P.n)
    (B : Fin copies.length → MBQCCopyReplay) (v : ∀ i, QState (logWidth copies i)) (spectator : QState P.n)
    (hPassive : ∀ i (x y : Qubits P.n),
      (∀ q, q ∉ Set.range (MBQCCopyBanks.bank data work copies hData hWork i) → x q = y q) → spectator x = spectator y)
    (hRecords : adaptiveRecords P next j k a tr =
      placedRecords (MBQCCopyBanks.bank data work copies hData hWork) (jobs copies B))
    (i : Fin copies.length) (hZero : (localEdge copies B i).foldl replayRecord (v i) = 0) :
    (adaptivePath P next j k a tr
      (copyProduct (MBQCCopyBanks.bank data work copies hData hWork) v spectator)).2 = 0 := by
  rw [adaptivePath_copyProducts P next j k a tr _ (MBQCCopyBanks.bank_disjoint data work copies hData hWork)
    v spectator hPassive (jobs copies B) hRecords]
  apply copyProduct_zero i
  rw [localRecord_eq,hZero]
  simpa only [zero_smul] using replayRecords_smul (n := logWidth copies i) 0 0 (localTerminal copies B i)

end MBQCSharedRecords

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCNativeOutputFactor


set_option autoImplicit false

namespace QSampVerif.MBQCRecordedCopy

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

/-- A complete fixed-slot real-copy branch separates the ordered Pauli
output from the measured and scratch coordinates. The discarded factor
retains the actual branch amplitude and its dependence on the raw records. -/
theorem fixedSlot_outputFactor {n width : ℕ} (gates : List (Option (Instr n)))
    (L : MBQCQuantumGrid (n+2) (fixedGateSlotCopyPlan gates none).shape.columns width)
    (B : MBQCCopyReplay) (hRows : B.rows = n+2)
    (hChoice : B.choice = .real (fun r c => (fixedGateSlotCopyPlan gates none).angles.getD (c*(n+2)+r) 0))
    (ket : Fin width → Bool → ℂ) (u : QState (n+2)) (hNorm : bornWeight u = 1)
    (hReady : MBQCRealTrajectory.Ready L B ⟨0,by simp [fixedGateSlotCopyPlan]⟩ ket) :
    let cols := (fixedGateSlotCopyPlan gates none).shape.columns
    let last : Fin cols := ⟨cols-1,by simp [cols,fixedGateSlotCopyPlan]⟩
    let start := MBQCRegister.state (MBQCNativeTerminal.address L ⟨0,by simp [fixedGateSlotCopyPlan]⟩)
      (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ u) ket
    let keys (r : Fin (n+2)) := B.outputKey cols r.val
    let measured := (edgeRecords L B).foldl replayRecord start
    let done := (terminalRecords L B last).foldl replayRecord measured
    let output := MBQCNativeTerminal.address L last
    let result := terminalPauli keys *ᵥ runLayered (brickworkPaddedCircuit (gates.map Option.toList)) u
    bornWeight result = 1 ∧ ∃ discard : QState width,
      (∀ x, done x = result (x ∘ output) * discard x) ∧
      (∀ x y : Qubits width, (∀ q, q ∉ Set.range output → x q = y q) → discard x = discard y) := by
  let p := fixedGateSlotCopyPlan gates none
  let cols := p.shape.columns
  let angle := fun r c => p.angles.getD (c*(n+2)+r) 0
  let hr : 2 ≤ n+2 := by omega
  let hc : 0 < cols := by simp [cols,p,fixedGateSlotCopyPlan]
  let c : Fin cols := ⟨cols-1,by omega⟩
  let keys (r : Fin (n+2)) := B.outputKey cols r.val
  let e := MBQCNativeTerminal.address L c
  let residual := MBQCRealTrajectory.finalKets L B ket
  let finalKets := (List.finRange (n+2)).foldl (MBQCNativeTerminal.updateKets L c keys) residual
  let expected := runLayered (brickworkPaddedCircuit (gates.map Option.toList)) u
  let result := terminalPauli keys *ᵥ expected
  obtain ⟨a,_,hRun,hReadyFinal⟩ := MBQCRealTrajectory.run_edges L hr B hRows angle hChoice hc ket u hReady
  obtain ⟨b,_,hNative⟩ := MBQCRealTrajectory.fixedSlot_output gates u
  obtain ⟨z,_,hTerminal⟩ := terminalPhase_transport keys
  have hNormOut : bornWeight result = 1 :=
    (MBQCNativeTerminal.terminalPauli_bornWeight _ _).trans ((runLayered_preserves_born_weight _ _).trans hNorm)
  refine ⟨hNormOut, fun x => ((a * b) * z) * ∏ q ∈ MBQCRegister.outside e, finalKets q (x q),?_,?_⟩
  · intro x
    rw [terminalRecords_run,edgeRecords_run,hRun]
    rw [MBQCNativeTerminal.run_state L c keys residual _ (fun r j => hReadyFinal.2 r c j le_rfl)]
    change MBQCRegister.state e (terminalPhase keys *ᵥ (a • (realCopyRowPad keys *ᵥ _))) finalKets x = _
    simp only [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, hTerminal, Matrix.smul_mulVec]
    rw [show MBQCRealTrajectory.logicalOutput hr angle cols u = b • expected from hNative,
      Matrix.mulVec_smul, smul_smul]
    change ((a*z)*b) * result (x ∘ e) * (∏ q ∈ MBQCRegister.outside e, finalKets q (x q)) = _
    ring
  · intro x y hXY
    apply congrArg (((a * b) * z) * ·)
    apply Finset.prod_congr rfl
    intro q hq
    rw [hXY q ((MBQCRegister.mem_outside e q).mp hq)]

end

end QSampVerif.MBQCRecordedCopy

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCSharedRecordIndices


set_option autoImplicit false

namespace QSampVerif.MBQCSharedRecords

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

private theorem cvqcPrivate10_flatten_at {A : Type*} (blocks : List (List A)) (r i j : ℕ) (hi : i < blocks.length)
    (hAt : mbqcCopyAtRound (blocks.map List.length) r = (i,j)) :
    blocks.flatten[r]? = blocks[i][j]? := by
  induction blocks generalizing r i with
  | nil => simp at hi
  | cons b bs ih =>
    by_cases hR : r < b.length
    · simp only [List.map_cons,mbqcCopyAtRound,if_pos hR,Prod.mk.injEq] at hAt
      obtain ⟨hI,hJ⟩ := hAt
      subst i
      subst r
      exact List.getElem?_append_left hR
    · simp only [List.map_cons,mbqcCopyAtRound,if_neg hR,Prod.mk.injEq] at hAt
      obtain ⟨hI,hJ⟩ := hAt
      let k := (mbqcCopyAtRound (bs.map List.length) (r-b.length)).1
      have he : i = k+1 := hI.symm
      subst i
      have hk : k < bs.length := by simpa [k] using hi
      change (b ++ bs.flatten)[r]? = (bs[k]'hk)[j]?
      rw [List.getElem?_append_right (by omega)]
      exact ih _ k hk (Prod.ext rfl hJ)

private theorem cvqcPrivate10_blockSizes {I A : Type*} (copies : List I) (b : Fin copies.length → List A) (size : I → ℕ)
    (hSize : ∀ i : Fin copies.length, (b i).length = size copies[i]) :
    (List.ofFn b).map List.length = copies.map size := by
  apply List.ext_getElem
  · simp
  · intro i h₁ _
    have hi : i < copies.length := by simpa only [List.length_map,List.length_ofFn] using h₁
    simp only [List.getElem_map,List.getElem_ofFn]
    exact hSize ⟨i,hi⟩

private theorem cvqcPrivate10_place_blocks {n : ℕ} (copies : List MBQCDimensions)
    (bank : ∀ i, Fin (logWidth copies i) ↪ Fin n) (rs : ∀ i, List (RoundRecord (logWidth copies i))) :
    placedRecords bank (List.ofFn (fun i => ⟨i,rs i⟩)) =
      (List.ofFn (fun i => (rs i).map (remapRecord (bank i)))).flatten := by
  simp only [placedRecords,List.flatMap,List.map_ofFn,Function.comp_def]

private theorem cvqcPrivate10_placedRecords_split {n : ℕ} (copies : List MBQCDimensions)
    (bank : ∀ i, Fin (logWidth copies i) ↪ Fin n) (B : Fin copies.length → MBQCCopyReplay) :
    placedRecords bank (jobs copies B) =
      (List.ofFn (fun i => (localEdge copies B i).map (remapRecord (bank i)))).flatten ++
      (List.ofFn (fun i => (localTerminal copies B i).map (remapRecord (bank i)))).flatten := by
  have hAppend (a b : List (CopyRecords (logWidth copies))) : placedRecords bank (a ++ b) =
      placedRecords bank a ++ placedRecords bank b := List.flatMap_append
  rw [jobs,hAppend,cvqcPrivate10_place_blocks,cvqcPrivate10_place_blocks]

private theorem cvqcPrivate10_edge_size (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay)
    (i : Fin copies.length) : (localEdge copies B i).length = copies[i].edgeRounds := List.length_map _

private theorem cvqcPrivate10_terminal_size (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay)
    (hCols : ∀ i : Fin copies.length, 0 < copies[i].2) (i : Fin copies.length) :
    (localTerminal copies B i).length = copies[i].1 := by
  simp only [localTerminal,dif_pos (hCols i),MBQCRecordedCopy.terminalRecords,List.length_map,List.length_finRange]

theorem placedRecords_length {n : ℕ} (copies : List MBQCDimensions)
    (bank : ∀ i, Fin (logWidth copies i) ↪ Fin n) (B : Fin copies.length → MBQCCopyReplay)
    (hCols : ∀ i : Fin copies.length, 0 < copies[i].2) :
    (placedRecords bank (jobs copies B)).length =
      (copies.map MBQCDimensions.edgeRounds).sum + (copies.map Prod.fst).sum := by
  rw [cvqcPrivate10_placedRecords_split,List.length_append,List.length_flatten,List.length_flatten,
    cvqcPrivate10_blockSizes copies _ MBQCDimensions.edgeRounds (fun i => (List.length_map _).trans (cvqcPrivate10_edge_size copies B i)),
    cvqcPrivate10_blockSizes copies _ Prod.fst (fun i => (List.length_map _).trans (cvqcPrivate10_terminal_size copies B hCols i))]

theorem placedRecords_edges_at {n : ℕ} (copies : List MBQCDimensions)
    (bank : ∀ i, Fin (logWidth copies i) ↪ Fin n) (B : Fin copies.length → MBQCCopyReplay)
    (r : ℕ) (hRound : r < (copies.map MBQCDimensions.edgeRounds).sum)
    (i : Fin copies.length) (j : ℕ) (hAt : mbqcCopyAtRound (copies.map MBQCDimensions.edgeRounds) r = (i.val,j))
    (e : BrickworkEdge) (hEdge : (brickworkEdges copies[i].1 copies[i].2)[j]? = some e) :
    (placedRecords bank (jobs copies B))[r]? = some (remapRecord (bank i)
      (MBQCRecordedCopy.edgeRecord (MBQCQuantumGrid.affine copies[i].1 copies[i].2) (B i) e)) := by
  let blocks := List.ofFn (fun i => (localEdge copies B i).map (remapRecord (bank i)))
  have hSizes : blocks.map List.length = copies.map MBQCDimensions.edgeRounds :=
    cvqcPrivate10_blockSizes copies _ _ (fun i => (List.length_map _).trans (cvqcPrivate10_edge_size copies B i))
  have hLen : blocks.flatten.length = (copies.map MBQCDimensions.edgeRounds).sum := by rw [List.length_flatten,hSizes]
  rw [cvqcPrivate10_placedRecords_split]
  change (blocks.flatten ++ _)[r]? = _
  rw [List.getElem?_append_left (by rwa [hLen]),cvqcPrivate10_flatten_at blocks r i.val j (by simp [blocks]) (by rwa [hSizes])]
  simp only [blocks,List.getElem_ofFn,localEdge,MBQCRecordedCopy.edgeRecords,List.getElem?_map,hEdge,Option.map_some]

theorem placedRecords_terminal_at {n : ℕ} (copies : List MBQCDimensions)
    (bank : ∀ i, Fin (logWidth copies i) ↪ Fin n) (B : Fin copies.length → MBQCCopyReplay)
    (hCols : ∀ i : Fin copies.length, 0 < copies[i].2)
    (r : ℕ) (i : Fin copies.length) (row : Fin copies[i].1)
    (hAt : mbqcCopyAtRound (copies.map Prod.fst) r = (i.val,row.val)) :
    (placedRecords bank (jobs copies B))[(copies.map MBQCDimensions.edgeRounds).sum+r]? =
      some (remapRecord (bank i) (some ((MBQCQuantumGrid.affine copies[i].1 copies[i].2).downgradePorts
        row ⟨copies[i].2-1,by have := hCols i; omega⟩).step,
        (MBQCNativeTerminal.packet (fun j : Fin copies[i].1 => (B i).outputKey copies[i].2 j.val) row,[]))) := by
  let edges := List.ofFn (fun i => (localEdge copies B i).map (remapRecord (bank i)))
  let terms := List.ofFn (fun i => (localTerminal copies B i).map (remapRecord (bank i)))
  have hESizes : edges.map List.length = copies.map MBQCDimensions.edgeRounds :=
    cvqcPrivate10_blockSizes copies _ _ (fun i => (List.length_map _).trans (cvqcPrivate10_edge_size copies B i))
  have hSize : edges.flatten.length = (copies.map MBQCDimensions.edgeRounds).sum := by rw [List.length_flatten,hESizes]
  have hTSizes : terms.map List.length = copies.map Prod.fst :=
    cvqcPrivate10_blockSizes copies _ _ (fun i => (List.length_map _).trans (cvqcPrivate10_terminal_size copies B hCols i))
  rw [cvqcPrivate10_placedRecords_split]
  change (edges.flatten ++ terms.flatten)[(copies.map MBQCDimensions.edgeRounds).sum+r]? = _
  rw [← hSize,List.getElem?_append_right (by omega),show edges.flatten.length+r-edges.flatten.length = r by omega,
    cvqcPrivate10_flatten_at terms r i.val row.val (by simp [terms]) (by rwa [hTSizes])]
  have hRow : (List.finRange copies[i].1)[row.val]? = some row := by
    rw [List.getElem?_eq_getElem (by simp),List.getElem_finRange]
    rfl
  simp only [terms,List.getElem_ofFn,localTerminal,dif_pos (hCols i),MBQCRecordedCopy.terminalRecords,
    List.getElem?_map,hRow,Option.map_some]
  rfl

end

end QSampVerif.MBQCSharedRecords

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCCopyStart


set_option autoImplicit false

namespace QSampVerif.MBQCRecordedCopy

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- The logical input to a real preparation copy is all plus. Any
logical zeros are produced by the first gates of the preparation word. -/
def plusRows (rows : ℕ) : QState rows := fun x => ∏ r, equatorialState 0 (x r)

theorem plusRows_normalized (rows : ℕ) : bornWeight (plusRows rows) = 1 := by
  have h : (∑ b : Bool, ‖equatorialState 0 b‖ ^ 2) = 1 := by
    rw [Fintype.sum_bool]
    simp only [equatorialState,Bool.false_eq_true,if_false,if_true,ZMod.val_zero,pow_zero,mul_one,
      norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hSq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    rw [inv_pow,hSq]
    norm_num
  unfold bornWeight plusRows
  simp only [Complex.norm_prod,← Finset.prod_pow]
  calc
    _ = ∏ _ : Fin rows, ∑ b : Bool, ‖equatorialState 0 b‖ ^ 2 :=
      (Fintype.prod_sum (fun (_ : Fin rows) b => ‖equatorialState 0 b‖ ^ 2)).symm
    _ = 1 := by simp only [h,Finset.prod_const_one]

private theorem cvqcPrivate11_input_row_pad {rows : ℕ} (B : MBQCCopyReplay) (x : Qubits rows) :
    (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ plusRows rows) x =
      ∏ r : Fin rows, ((padXT (B.initial r.val 0).1 (B.initial r.val 0).2) *ᵥ equatorialState 0) (x r) := by
  simp only [realCopyRowPad,realCopyWirePad,rowTensor,plusRows,Matrix.mulVec_apply,dotProduct,Matrix.row_apply,Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (r : Fin rows) b => padXT (B.initial r.val 0).1 (B.initial r.val 0).2 (x r) b *
    equatorialState 0 b)).symm

/-- Put the first column into the live-register form used by the real
trajectory. All physical graph and workspace coordinates are kept. -/
theorem real_start {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hCols : 0 < cols)
    (ket : Fin n → Bool → ℂ) (hData : ∀ r c, ket (L.data (r,c)) = MBQCRealTrajectory.freshKet B r c)
    (hWork : ∀ r c j, ket (L.work ((r,c),j)) = Pi.single false (1 : ℂ)) :
    let first : Fin cols := ⟨0,hCols⟩
    MBQCRealTrajectory.Ready L B first ket ∧
      TrapCopy.wireProduct ket = MBQCRegister.state (MBQCNativeTerminal.address L first)
        (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ plusRows rows) ket := by
  let first : Fin cols := ⟨0,hCols⟩
  let e := MBQCNativeTerminal.address L first
  refine ⟨⟨fun r c _ => hData r c,fun r c j _ => hWork r c j⟩,?_⟩
  funext x
  let used := (Finset.univ : Finset (Fin rows)).map e
  have hOutside : MBQCRegister.outside e = Finset.univ \ used := by
    ext q
    rw [MBQCRegister.mem_outside]
    simp [used,Finset.mem_map,Set.mem_range]
  have hFactor := Finset.prod_sdiff (Finset.subset_univ used) (f := fun i => ket i (x i))
  change (∏ i ∈ Finset.univ \ used, ket i (x i)) * (∏ q ∈ used, ket q (x q)) = _ at hFactor
  unfold TrapCopy.wireProduct MBQCRegister.state
  change _ = (realCopyRowPad _ *ᵥ plusRows rows) (x ∘ e) * ∏ q ∈ MBQCRegister.outside e, ket q (x q)
  rw [hOutside,← hFactor,mul_comm,cvqcPrivate11_input_row_pad]
  congr 1
  rw [show (∏ q ∈ used, ket q (x q)) = ∏ r, ket (e r) (x (e r)) from Finset.prod_map _ _ _]
  exact Finset.prod_congr rfl (fun r _ => congrFun (hData r first) (x (e r)))

end

end QSampVerif.MBQCRecordedCopy

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCRealCopyResult


set_option autoImplicit false

namespace QSampVerif.MBQCRecordedCopy

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

def terminalAddress (d : MBQCDimensions) (h : 0 < d.2) : Fin d.1 ↪ Fin d.coreWidth :=
  MBQCNativeTerminal.address (MBQCQuantumGrid.affine d.1 d.2) ⟨d.2-1,by omega⟩

/-- The normalized keyed preparation of a real copy, expressed on its
public row count. The gate slots may depend on the private tape. -/
def fixedTarget {n : ℕ} (d : MBQCDimensions) (hRows : n+2 = d.1) (B : MBQCCopyReplay)
    (gates : List (Option (Instr n))) : QState d.1 :=
  fun x => (terminalPauli (fun r : Fin (n+2) => B.outputKey d.2 r.val) *ᵥ
    runLayered (brickworkPaddedCircuit (gates.map Option.toList)) (plusRows (n+2))) (x ∘ Fin.cast hRows)

/-- The local replay of any real fixed-size slot table gives a product
of its keyed output and a physical factor supported off that output. -/
theorem affine_fixed_output {n : ℕ} (d : MBQCDimensions) (B : MBQCCopyReplay) (hRows : B.rows = d.1)
    (gates : List (Option (Instr n))) (hD : d = (fixedGateSlotCopyPlan gates none).dimensions)
    (hChoice : B.choice = (fixedGateSlotCopyPlan gates none).choice)
    (ket : Fin d.coreWidth → Bool → ℂ)
    (hData : ∀ r c, ket ((MBQCQuantumGrid.affine d.1 d.2).data (r,c)) = MBQCRealTrajectory.freshKet B r c)
    (hWork : ∀ r c j, ket ((MBQCQuantumGrid.affine d.1 d.2).work ((r,c),j)) = Pi.single false (1 : ℂ)) :
    let hC : 0 < d.2 := by rw [hD]; simp [MBQCCopyPlan.dimensions,fixedGateSlotCopyPlan]
    let hN : n+2 = d.1 := by rw [hD]; rfl
    let L := MBQCQuantumGrid.affine d.1 d.2
    let out := terminalAddress d hC
    let result := fixedTarget d hN B gates
    let measured := (edgeRecords L B).foldl replayRecord (TrapCopy.wireProduct ket)
    let done := (terminalRecords L B ⟨d.2-1,by omega⟩).foldl replayRecord measured
    bornWeight result = 1 ∧ ∃ discard : QState d.coreWidth,
      (∀ x, done x = result (x ∘ out) * discard x) ∧
      (∀ x y : Qubits d.coreWidth, (∀ q, q ∉ Set.range out → x q = y q) → discard x = discard y) := by
  subst d
  let p := fixedGateSlotCopyPlan gates none
  let cols := p.shape.columns
  let hC : 0 < cols := by simp [cols,p,fixedGateSlotCopyPlan]
  let L := MBQCQuantumGrid.affine (n+2) cols
  obtain ⟨hReady,hInput⟩ := real_start L B hC ket hData hWork
  have h := fixedSlot_outputFactor gates L B hRows hChoice ket (plusRows (n+2)) (plusRows_normalized _) hReady
  obtain ⟨hNorm,discard,hDiscard,hPassive⟩ := h
  let finish (ψ : QState (MBQCQuantumGrid.width (n+2) cols)) :=
    (terminalRecords L B ⟨cols-1,by omega⟩).foldl replayRecord ((edgeRecords L B).foldl replayRecord ψ)
  refine ⟨hNorm,discard,fun x => ?_,hPassive⟩
  exact (congrFun (congrArg finish hInput) x).trans (hDiscard x)

end

end QSampVerif.MBQCRecordedCopy

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCCopyOutputMarginal


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HNTest.NativeMeasurement
open scoped Matrix Classical

noncomputable section

namespace MBQCCopyOutputMarginal

variable {I : Type*} [Fintype I] {T K N : ℕ} {width : I → ℕ} {rows : Fin K → ℕ}

/-- Put each revealed copy's terminal rows in the verifier's specified
combined order. This also covers disjoint blocks of different widths. -/
def outputWires (bank : ∀ i, Fin (width i) ↪ Fin N)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b) (take : Fin K ↪ I)
    (output : ∀ j, Fin (rows j) ↪ Fin (width (take j))) (order : Fin T ≃ (j : Fin K) × Fin (rows j)) :
    Fin T ↪ Fin N where
  toFun q := bank (take (order q).1) (output (order q).1 (order q).2)
  inj' := by
    intro x y he
    apply order.injective
    change bank (take (order x).1) (output (order x).1 (order x).2) =
      bank (take (order y).1) (output (order y).1 (order y).2) at he
    generalize hX : order x = ox at he ⊢
    generalize hY : order y = oy at he ⊢
    obtain ⟨i,a⟩ := ox
    obtain ⟨j,b⟩ := oy
    change bank (take i) (output i a) = bank (take j) (output j b) at he
    have hij : i = j := by
      by_contra hd
      exact hSep _ _ (fun hh => hd (take.injective hh)) _ _ he
    subst j
    have hab : a = b := (output i).injective ((bank (take i)).injective he)
    subst b
    rfl

def outputBasis (order : Fin T ≃ (j : Fin K) × Fin (rows j)) : Qubits T ≃ (∀ j, Qubits (rows j)) where
  toFun x j r := x (order.symm ⟨j,r⟩)
  invFun y j := y (order j).1 (order j).2
  left_inv x := by funext i; simp
  right_inv y := by
    funext i r
    change (fun s : (j : Fin K) × Fin (rows j) => y s.1 s.2) (order (order.symm ⟨i,r⟩)) = y i r
    rw [Equiv.apply_symm_apply]

def outputProduct (order : Fin T ≃ (j : Fin K) × Fin (rows j)) (out : ∀ i, QState (rows i)) : QState T :=
  fun x => ∏ i, out i (outputBasis order x i)

theorem outputProduct_normalized (order : Fin T ≃ (j : Fin K) × Fin (rows j)) (out : ∀ i, QState (rows i))
    (hu : ∀ i, bornWeight (out i) = 1) : bornWeight (outputProduct order out) = 1 := by
  unfold bornWeight outputProduct
  simp only [Complex.norm_prod, ← Finset.prod_pow]
  let f (v : ∀ i, Qubits (rows i)) := ∏ i, ‖out i (v i)‖ ^ 2
  rw [show (∑ x : Qubits T, f (outputBasis order x)) = ∑ v, f v from (outputBasis order).sum_comp f]
  change (∑ v : ∀ i, Qubits (rows i), ∏ i, ‖out i (v i)‖ ^ 2) = _
  calc
    _ = ∏ i, bornWeight (out i) := (Fintype.prod_sum (fun i x => ‖out i x‖ ^ 2)).symm
    _ = 1 := Finset.prod_eq_one (fun i _ => hu i)

private theorem cvqcPrivate13_product_split (take : Fin K ↪ I) (f : I → ℂ) :
    (∏ i, f i) = (∏ j : Fin K, f (take j)) * ∏ i : {i : I // i ∉ Set.range take}, f i.val := by
  let _ : Fintype (Set.range take) := Subtype.fintype (· ∈ Set.range take)
  have eh := (Equiv.ofInjective take take.injective).prod_comp (fun i => f i.val)
  change (∏ j : Fin K, f (take j)) = _ at eh
  rw [eh]
  exact (Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range take) f).symm

/-- The actual joint selected-bank marginal is a single keyed product
dyad on these branches. The other copies and all workspaces appear
only through the full branch Born mass. -/
theorem copyProduct_outputMarginal (bank : ∀ i, Fin (width i) ↪ Fin N)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b) (take : Fin K ↪ I)
    (output : ∀ j, Fin (rows j) ↪ Fin (width (take j))) (order : Fin T ≃ (j : Fin K) × Fin (rows j))
    (v : ∀ i, QState (width i)) (passive : QState N)
    (hPassive : ∀ i (x y : Qubits N), (∀ q, q ∉ Set.range (bank i) → x q = y q) → passive x = passive y)
    (out : ∀ i, QState (rows i)) (hNorm : ∀ i, bornWeight (out i) = 1)
    (discard : ∀ i, QState (width (take i)))
    (hV : ∀ i x, v (take i) x = out i (x ∘ output i) * discard i x)
    (hDiscard : ∀ i (x y : Qubits (width (take i))),
      (∀ q, q ∉ Set.range (output i) → x q = y q) → discard i x = discard i y) :
    let e := outputWires bank hSep take output order
    let ψ := copyProduct bank v passive
    let target := outputProduct order out
    referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (bornWeight ψ : ℂ) • Matrix.vecMulVec target (star target) := by
  let e := outputWires bank hSep take output order
  let ψ := copyProduct bank v passive
  let target := outputProduct order out
  let rest (x : Qubits N) :=
    (passive x * ∏ i : {i : I // i ∉ Set.range take}, v i.val (x ∘ bank i.val)) *
      ∏ i, discard i (x ∘ bank (take i))
  have hState (x : Qubits N) : ψ x = target (x ∘ e) * rest x := by
    change passive x * (∏ i, v i (x ∘ bank i)) = target (x ∘ e) * rest x
    rw [cvqcPrivate13_product_split take]
    simp only [hV, Finset.prod_mul_distrib]
    unfold target outputProduct rest
    have hProd : (∏ i, out i (x ∘ bank (take i) ∘ output i)) =
        ∏ j, out j (outputBasis order (x ∘ ⇑e) j) := by
      apply Finset.prod_congr rfl
      intro j _
      congr 1
      funext q
      change x (bank (take j) (output j q)) =
        (fun s : (j : Fin K) × Fin (rows j) => x (bank (take s.1) (output s.1 s.2))) (order (order.symm ⟨j,q⟩))
      rw [Equiv.apply_symm_apply]
    rw [← hProd]
    simp only [Function.comp_assoc]
    ring
  have hRest (x : Qubits N) (k : Fin T) (b : Bool) : rest (Function.update x (e k) b) = rest x := by
    let j := (order k).1
    let sn := (order k).2
    let p := output j sn
    have he : e k = bank (take j) p := rfl
    let y := Function.update x (e k) b
    have hPassive' : passive y = passive x := by
      apply hPassive (take j)
      intro q hq
      exact Function.update_of_ne (fun h => hq ⟨p,he.trans h.symm⟩) _ _
    have hOther (i : I) (hi : i ≠ take j) : y ∘ bank i = x ∘ bank i := by
      funext r
      exact Function.update_of_ne (fun h => hSep i (take j) hi r p (h.trans he)) _ _
    have hOtherProd :
        (∏ i : {i : I // i ∉ Set.range take}, v i.val (y ∘ bank i.val)) =
        ∏ i : {i : I // i ∉ Set.range take}, v i.val (x ∘ bank i.val) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hOther _ (fun ht => i.property ⟨j,ht.symm⟩)]
    have hDiscardProd : (∏ i, discard i (y ∘ bank (take i))) = ∏ i, discard i (x ∘ bank (take i)) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hai : i = j
      · subst i
        apply hDiscard j
        intro q hq
        exact Function.update_of_ne (fun h => hq ⟨sn,(bank (take j)).injective (he.trans h.symm)⟩) _ _
      · rw [hOther _ (fun h => hai (take.injective h))]
    change (passive y * _) * _ = _
    rw [hPassive',hOtherProd,hDiscardProd]
  exact referenceMarginal_of_product e target rest ψ hState hRest (outputProduct_normalized order out hNorm)

end MBQCCopyOutputMarginal

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCRealPauliChronology


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.MBQCRealTrajectory

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

variable {rows cols : ℕ}

/-- The fixed measured Pauli branch of one real brickwork column, with
its private decoded register still carried by the branch coordinates. -/
def pauliRecordedColumn (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (flip sign decoded : Fin rows → Fin cols → Bool) (c : Fin cols) (u : QState rows) : QState rows :=
  let afterCZ := verticalMatrix hr c.val *ᵥ u
  if c.val+1 < cols then (List.finRange rows).foldl
      (fun v r => realPauliRowResponse (angle r.val c.val) (flip r c) (sign r c) (decoded r c) r v) afterCZ
  else afterCZ

def pauliLogicalColumn (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (flip : Fin rows → Fin cols → Bool) (c : Fin cols) (u : QState rows) : QState rows :=
  let afterCZ := verticalMatrix hr c.val *ᵥ u
  if c.val+1 < cols then (rowTensor (fun r : Fin rows =>
      pauliX ^ (flip r c).toNat * (hadamard * gateT ^ (angle r.val c.val).val))) *ᵥ afterCZ
  else afterCZ

def pauliRecordedColumnScalar (flip sign decoded : Fin rows → Fin cols → Bool) (c : Fin cols) : ℂ :=
  if c.val+1 < cols then ∏ r, realPauliRowScalar (flip r c) (sign r c) (decoded r c) else 1

/-- The real column has the intended gates and only the logical X faults
of the isolated measured Paulis. All remaining phases multiply a common
private outcome vector. -/
theorem pauliRecordedColumn_factor (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (flip sign decoded : Fin rows → Fin cols → Bool) (c : Fin cols) (u : QState rows) :
    pauliRecordedColumn hr angle flip sign decoded c u =
      pauliRecordedColumnScalar flip sign decoded c • pauliLogicalColumn hr angle flip c u := by
  unfold pauliRecordedColumn pauliRecordedColumnScalar pauliLogicalColumn
  by_cases h : c.val+1 < cols
  · simp only [h,if_true]
    rw [realPauliHorizontalSweep_factor, allRows_eq_rowTensor]
    have hProd (f : Fin rows → ℂ) : ((List.finRange rows).map f).prod = ∏ r, f r := by
      simpa only [List.toFinset_finRange] using (List.prod_toFinset f (List.nodup_finRange rows)).symm
    rw [hProd]
  · simp [h]

private theorem cvqcPrivate14_pauliLogicalColumn_smul (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (flip : Fin rows → Fin cols → Bool) (c : Fin cols) (a : ℂ) (u : QState rows) :
    pauliLogicalColumn hr angle flip c (a • u) = a • pauliLogicalColumn hr angle flip c u := by
  unfold pauliLogicalColumn
  split_ifs <;> simp only [Matrix.mulVec_smul]

/-- Runs are chronological over exactly the native columns. Any fixed
record has a scalar independent of its input state, and the scalar's
Pauli phases stay paired until the record is traced out. -/
theorem pauliRecordedSweep_factor (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (flip sign decoded : Fin rows → Fin cols → Bool) (cs : List (Fin cols)) (u : QState rows) :
    cs.foldl (fun v c => pauliRecordedColumn hr angle flip sign decoded c v) u =
      (cs.map (pauliRecordedColumnScalar flip sign decoded)).prod •
        cs.foldl (fun v c => pauliLogicalColumn hr angle flip c v) u := by
  have hScale (xs : List (Fin cols)) (a : ℂ) (v : QState rows) :
      xs.foldl (fun v c => pauliRecordedColumn hr angle flip sign decoded c v) (a • v) =
        a • xs.foldl (fun v c => pauliRecordedColumn hr angle flip sign decoded c v) v := by
    induction xs generalizing v with
    | nil => rfl
    | cons c xs ih =>
      rw [List.foldl_cons,List.foldl_cons,pauliRecordedColumn_factor,pauliRecordedColumn_factor,
        cvqcPrivate14_pauliLogicalColumn_smul,smul_comm (pauliRecordedColumnScalar flip sign decoded c),ih]
  induction cs generalizing u with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,List.foldl_cons, List.map_cons,List.prod_cons,pauliRecordedColumn_factor,hScale,ih,smul_smul]

/-- A fixed Pauli history with no measured X component gives exactly the
original logical real-copy output on every decoded record. -/
theorem pauliRecordedSweep_noFlip (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (sign decoded : Fin rows → Fin cols → Bool) (u : QState rows) :
    (List.finRange cols).foldl (fun v c => pauliRecordedColumn hr angle (fun _ _ => false) sign decoded c v) u =
      ((List.finRange cols).map (pauliRecordedColumnScalar (fun _ _ => false) sign decoded)).prod •
        logicalOutput hr angle cols u := by
  rw [pauliRecordedSweep_factor]
  congr 1
  unfold logicalOutput
  congr 1
  funext v c
  simp only [pauliLogicalColumn,logicalColumn,Bool.toNat_false,pow_zero,Matrix.one_mul,realCopyLogicalHorizontal,brickworkStep]

private abbrev cvqcPrivate14_Measured (rows last : ℕ) := Fin rows × Fin last

private def cvqcPrivate14_actualDecoded {last : ℕ} (d : cvqcPrivate14_Measured rows last → Bool) (r : Fin rows) (c : Fin (last+1)) : Bool :=
  if h : c.val < last then d (r,⟨c.val,h⟩) else false

private def cvqcPrivate14_realPauliCopyScalar {last : ℕ} (flip sign : Fin rows → Fin (last+1) → Bool)
    (d : cvqcPrivate14_Measured rows last → Bool) : ℂ :=
  ∏ p : cvqcPrivate14_Measured rows last, realPauliRowScalar (flip p.1 p.2.castSucc) (sign p.1 p.2.castSucc) (d p)

/-- The complete normalized private decoded record for the real-copy
brickwork contains exactly the horizontally consumed vertices. -/
def realPauliCopyRecord {last : ℕ} (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (flip sign : Fin rows → Fin (last+1) → Bool) (u : QState rows) :
    ((cvqcPrivate14_Measured rows last → Bool) × Qubits rows) → ℂ :=
  fun p => ((List.finRange (last+1)).foldl (fun v c => pauliRecordedColumn hr angle flip sign (cvqcPrivate14_actualDecoded p.1) c v) u) p.2

private theorem cvqcPrivate14_actualDecoded_castSucc {last : ℕ} (d : cvqcPrivate14_Measured rows last → Bool) (r : Fin rows) (c : Fin last) :
    cvqcPrivate14_actualDecoded d r c.castSucc = d (r,c) :=
  dif_pos c.isLt

private theorem cvqcPrivate14_realPauliCopyScalar_eq_history {last : ℕ} (flip sign : Fin rows → Fin (last+1) → Bool)
    (d : cvqcPrivate14_Measured rows last → Bool) :
    ((List.finRange (last+1)).map (pauliRecordedColumnScalar flip sign (cvqcPrivate14_actualDecoded d))).prod =
      cvqcPrivate14_realPauliCopyScalar flip sign d := by
  rw [← List.prod_toFinset _ (List.nodup_finRange (last+1))]
  simp only [List.toFinset_finRange,Fin.prod_univ_castSucc,pauliRecordedColumnScalar]
  have h : ¬ (Fin.last last).val+1 < last+1 := by simp
  rw [if_neg h,mul_one]
  rw [cvqcPrivate14_realPauliCopyScalar,Fintype.prod_prod_type,Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro c _
  have h : c.castSucc.val+1 < last+1 := by simpa only [Fin.val_castSucc,Nat.add_lt_add_iff_right] using c.isLt
  simp only [if_pos h, cvqcPrivate14_actualDecoded_castSucc]

/-- Each common Pauli history gives unit total decoded record mass,
including all record-dependent phases, after the final column. -/
theorem realPauliCopyScalar_normalized {last : ℕ} (flip sign : Fin rows → Fin (last+1) → Bool) :
    ∑ d : cvqcPrivate14_Measured rows last → Bool, ‖cvqcPrivate14_realPauliCopyScalar flip sign d‖ ^ 2 = 1 := by
  simp only [cvqcPrivate14_realPauliCopyScalar,norm_prod,← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (p : cvqcPrivate14_Measured rows last) (b : Bool) =>
    ‖realPauliRowScalar (flip p.1 p.2.castSucc) (sign p.1 p.2.castSucc) b‖ ^ 2)]
  simp only [norm_realPauliRowScalar_sq,Fintype.sum_bool, show (1/2 : ℝ)+(1/2)=1 by norm_num,Finset.prod_const_one]

/-- Tracing the actual coherent decoded record gives the exact original
real-copy output when the fixed measured Paulis are all harmless for
traps. This identity preserves a cross term, not just a self density. -/
theorem realPauliCopyRecord_noFlip_cross {last : ℕ} (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (sign : Fin rows → Fin (last+1) → Bool) (u v : QState rows) :
    let w := logicalOutput hr angle (last+1) u
    let z := logicalOutput hr angle (last+1) v
    let x := realPauliCopyRecord hr angle (fun _ _ => false) sign u
    let y := realPauliCopyRecord hr angle (fun _ _ => false) sign v
    traceExtracted (Matrix.vecMulVec x (star y)) = Matrix.vecMulVec w (star z) := by
  intro w z x y
  let σ (d : cvqcPrivate14_Measured rows last → Bool) := cvqcPrivate14_realPauliCopyScalar (fun _ _ => false) sign d
  have hx (d : cvqcPrivate14_Measured rows last → Bool) (p : Qubits rows) : x (d,p) = σ d * w p := by
    have h := congrFun (pauliRecordedSweep_noFlip hr angle sign (cvqcPrivate14_actualDecoded d) u) p
    rwa [cvqcPrivate14_realPauliCopyScalar_eq_history] at h
  have hy (d : cvqcPrivate14_Measured rows last → Bool) (p : Qubits rows) : y (d,p) = σ d * z p := by
    have h := congrFun (pauliRecordedSweep_noFlip hr angle sign (cvqcPrivate14_actualDecoded d) v) p
    rwa [cvqcPrivate14_realPauliCopyScalar_eq_history] at h
  have hNorm : (∑ d : cvqcPrivate14_Measured rows last → Bool, σ d * star (σ d)) = 1 := by
    simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum]
    rw [realPauliCopyScalar_normalized,Complex.ofReal_one]
  ext a b
  simp only [traceExtracted,Matrix.of_apply,Matrix.vecMulVec_apply,Pi.star_apply,hx,hy,star_mul]
  calc
    _ = ∑ d, (σ d * star (σ d)) * (w a * star (z b)) := by
      apply Finset.sum_congr rfl
      intro _ _
      ring
    _ = _ := by rw [← Finset.sum_mul,hNorm,one_mul]

end

end QSampVerif.MBQCRealTrajectory

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCReducedOutputProduct


set_option autoImplicit false

namespace QSampVerif.MBQCCopyOutputMarginal

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement
open scoped Matrix Classical

noncomputable section

variable {K T A : ℕ} {rows kept : Fin K → ℕ}

def outputSubrows (order : Fin T ≃ (j : Fin K) × Fin (rows j))
    (suborder : Fin A ≃ (j : Fin K) × Fin (kept j)) (pick : ∀ j, Fin (kept j) ↪ Fin (rows j)) : Fin A ↪ Fin T where
  toFun i := order.symm ⟨(suborder i).1,pick (suborder i).1 (suborder i).2⟩
  inj' := by
    intro i j h
    apply suborder.injective
    have hPair := order.symm.injective h
    generalize hi : suborder i = a at hPair ⊢
    generalize hj : suborder j = b at hPair ⊢
    obtain ⟨s,x⟩ := a
    obtain ⟨t,y⟩ := b
    have he := congrArg Sigma.fst hPair
    change s = t at he
    subst t
    exact congrArg (Sigma.mk s) ((pick s).injective (eq_of_heq (Sigma.mk.inj hPair).2))

theorem outputSubrows_basis (order : Fin T ≃ (j : Fin K) × Fin (rows j))
    (suborder : Fin A ≃ (j : Fin K) × Fin (kept j)) (pick : ∀ j, Fin (kept j) ↪ Fin (rows j))
    (x : Qubits T) (j : Fin K) :
    outputBasis suborder (x ∘ outputSubrows order suborder pick) j = outputBasis order x j ∘ pick j := by
  funext r
  change (fun p : (j : Fin K) × Fin (kept j) => x (order.symm ⟨p.1,pick p.1 p.2⟩)) (suborder (suborder.symm ⟨j,r⟩)) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Retain just the selected resource rows in each independent prepared
output, tracing out the unused rows in the same global physical order. -/
theorem outputProduct_reduced (order : Fin T ≃ (j : Fin K) × Fin (rows j))
    (suborder : Fin A ≃ (j : Fin K) × Fin (kept j)) (pick : ∀ j, Fin (kept j) ↪ Fin (rows j))
    (full : ∀ j, QState (rows j)) (target : ∀ j, QState (kept j)) (rest : ∀ j, QState (rows j))
    (hFactor : ∀ j x, full j x = target j (x ∘ pick j) * rest j x)
    (hRest : ∀ j (x y : Qubits (rows j)), (∀ w, w ∉ Set.range (pick j) → x w = y w) → rest j x = rest j y)
    (hFull : ∀ j, bornWeight (full j) = 1) (hTarget : ∀ j, bornWeight (target j) = 1) :
    referenceMarginal (outputSubrows order suborder pick) (Matrix.vecMulVec (outputProduct order full) (star (outputProduct order full))) =
      Matrix.vecMulVec (outputProduct suborder target) (star (outputProduct suborder target)) := by
  let e := outputSubrows order suborder pick
  let keptState := outputProduct suborder target
  let spare := outputProduct order rest
  let complete := outputProduct order full
  have hState (x : Qubits T) : complete x = keptState (x ∘ e) * spare x := by
    simp only [complete,keptState,spare,outputProduct,hFactor,outputSubrows_basis,Finset.prod_mul_distrib,e]
  have hSpare (x : Qubits T) (i : Fin A) (b : Bool) : spare (Function.update x (e i) b) = spare x := by
    unfold spare outputProduct
    apply Finset.prod_congr rfl
    intro j _
    apply hRest j
    intro w hw
    change Function.update x (e i) b (order.symm ⟨j,w⟩) = x (order.symm ⟨j,w⟩)
    refine Function.update_of_ne (fun he => hw ?_) _ _
    have hp : (⟨j,w⟩ : (j : Fin K) × Fin (rows j)) = ⟨(suborder i).1,pick (suborder i).1 (suborder i).2⟩ := order.symm.injective he
    generalize hk : suborder i = located at hp
    obtain ⟨k,r⟩ := located
    have hj := congrArg Sigma.fst hp
    change j = k at hj
    subst k
    exact ⟨r,(eq_of_heq (Sigma.mk.inj hp).2).symm⟩
  change referenceMarginal e (Matrix.vecMulVec complete (star complete)) = _
  rw [referenceMarginal_of_product e keptState spare complete hState hSpare (outputProduct_normalized _ _ hTarget),
    show bornWeight complete = 1 from outputProduct_normalized _ _ hFull]
  simp [keptState]

end

end QSampVerif.MBQCCopyOutputMarginal

end


