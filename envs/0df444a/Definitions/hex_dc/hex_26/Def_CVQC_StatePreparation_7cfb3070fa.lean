-- Prove2me | Definitions.hex_dc.hex_26.Def_CVQC_StatePreparation_7cfb3070fa
-- name    : CVQC_StatePreparation_7cfb3070fa
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T00:18:27.145672+00:00
-- url     : https://prove2.me/theorems/dc2698c8-5653-5080-86ef-1601e496ae82
-- title:
--   Honest group parity tests and conjugation of Pauli axes
-- statement:
--   - **HN Honest Group Parity Tests.** Both tested groups use the honest parity, commutation or Magic Square instruments selected by the actual finite sampler.
--   - **HN Native Conjugation Axes.** The exact three source conjugation relations, including the two independent masks in the mixed-axis branch.
--   - **HN Native Pauli Core.** The compiled normal form on the original prover wires. A native scalar minus sign acts on any chosen wire independently of its state.
--   - **HN Source Second Amplitude.** Expected input to Bob's body in a fixed sector of the full two-round schedule, after the first output has been projected.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNHonestGroupParityTests](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestGroupParityTests.lean), [Lem_QSampVerif_HNHonestSmallCommutation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestSmallCommutation.lean), [Lem_QSampVerif_HNNativeConjugationAxes](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeConjugationAxes.lean), [Lem_QSampVerif_HNNativePauliCore](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativePauliCore.lean), [Lem_QSampVerif_HNSourceSecondAmplitude](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceSecondAmplitude.lean), [Lem_QSampVerif_HNHonestConjugation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestConjugation.lean), [Lem_QSampVerif_HNParityWordRigidity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNParityWordRigidity.lean), [Lem_QSampVerif_HNSourceSecondOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceSecondOutput.lean), [Lem_QSampVerif_HonestSourceEvalSerialization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestSourceEvalSerialization.lean), [Lem_QSampVerif_HNHonestSourceScore](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestSourceScore.lean), [Lem_QSampVerif_HNMeasuredProjectorTransfer](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMeasuredProjectorTransfer.lean), [Lem_QSampVerif_HNParityWordStability](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNParityWordStability.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNHonestGroupParityTests.lean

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

import Definitions.hex_4d.hex_b9.Def_CVQC_StatePreparation_c577613c51
import Definitions.hex_28.hex_4c.Def_CVQC_StatePreparation_3d164d3d11
import Definitions.hex_12.hex_65.Def_CVQC_StatePreparation_47516077c8
import Definitions.hex_89.hex_41.Def_CVQC_StatePreparation_6484c888ce
import Definitions.hex_9e.hex_3e.Def_CVQC_Authentication_38f8c303ce
import Definitions.hex_bd.hex_63.Def_CVQC_StatePreparation_6d29aad93b
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestGroupParityTests


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

theorem idealCommutationRelation_anticommute (g : Bool) (c : SourceTestCoins)
    (hBit : c.relationBit = true) (hDot : dotBits c.mask c.otherMask = true)
    (h : (commutationRelation (sourceAxes g) c).WithinFrame) :
    idealSourceTrialScore (commutationRelation (sourceAxes g) c) h = 1 := by
  let p : ParityLabel 9 := (.pure (sourceAxes g c.ax₁), c.mask)
  let q (j : Fin 3) : ParityLabel 9 := (.pure (sourceAxes g j), c.otherMask)
  have hSelected : ∃ j : Fin 3, j ≠ c.ax₁ ∧ commutationRelation (sourceAxes g) c =
      wrapConsistency (anticommutation (.parity p) (.parity (q j)) c.commutation.row c.commutation.column
        c.commutation.useColumn) c.commutation.consistent c.commutation.secondMarginal := by
    refine ⟨_, distinctIndex_ne c.ax₁ c.ax₂, ?_⟩
    simp [commutationRelation, hBit, hDot]
    rfl
  obtain ⟨j, hj, hTrial⟩ := hSelected
  have hSwap := parityMatrix_group_swap g c.ax₁ j hj.symm c.mask c.otherMask
  dsimp only at hSwap
  rw [hDot, show answerSign true = -1 from rfl, neg_one_smul] at hSwap
  have hPair := magicSquarePair_parity p (q j) hSwap
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (fun ht => idealAnticommutation_wrapper_perfect (.parity p) (.parity (q j)) hPair c.commutation.row
      c.commutation.column c.commutation.useColumn c.commutation.consistent c.commutation.secondMarginal ht) hTrial.symm h

/-- Both tested groups use the honest parity, commutation or Magic Square
instruments selected by the actual finite sampler. -/
theorem idealCommutationRelation_perfect (g : Bool) (c : SourceTestCoins)
    (h : (commutationRelation (sourceAxes g) c).WithinFrame) :
    idealSourceTrialScore (commutationRelation (sourceAxes g) c) h = 1 := by
  cases hb : c.relationBit
  · exact idealCommutationRelation_smallLarge (sourceAxes g) c hb h
  · cases hd : dotBits c.mask c.otherMask
    · exact idealCommutationRelation_commute g c hb hd h
    · exact idealCommutationRelation_anticommute g c hb hd h

theorem idealCliffordGroup_axisCommutation (c : SourceTestCoins) (g : Bool)
    (hg : c.groupItem = if g then 1 else 0) (h : (cliffordGroup c).WithinFrame) :
    idealSourceTrialScore (cliffordGroup c) h = 1 := by
  have he : cliffordGroup c = commutationRelation (sourceAxes g) c := by
    cases g
    · have h0 : c.groupItem = 0 := hg
      simp [cliffordGroup, h0, sourceAxes]
    · have h1 : c.groupItem = 1 := hg
      simp [cliffordGroup, h1, sourceAxes]
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (idealCommutationRelation_perfect g c) he.symm h

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestSmallCommutation


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private theorem cvqcPrivate2_sourceAuxX_commutes (i j : Fin 11) (h : i ≠ j) :
    Commute (sourceAuxX i) (sourceAuxX j) := by
  show sourceAuxX i * sourceAuxX j = sourceAuxX j * sourceAuxX i
  apply matrix_eq_via_mulVec
  intro ψ
  funext z
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    sourceAuxX_mulVec, sourceAuxX_mulVec, sourceAuxX_mulVec, sourceAuxX_mulVec,
    Function.update_of_ne h.symm, Function.update_of_ne h, Function.update_comm h]

private theorem cvqcPrivate2_sourceAuxXZ_commute (i j : Fin 11) (h : i ≠ j) :
    Commute (sourceAuxX i) (sourceAuxZ j) := by
  show sourceAuxX i * sourceAuxZ j = sourceAuxZ j * sourceAuxX i
  apply matrix_eq_via_mulVec
  intro ψ
  funext z
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAuxX_mulVec, sourceAuxZ_mulVec,
    sourceAuxZ_mulVec, sourceAuxX_mulVec, Function.update_of_ne h.symm]

private theorem cvqcPrivate2_sourceAuxZ_commutes (i j : Fin 11) : Commute (sourceAuxZ i) (sourceAuxZ j) := by
  show sourceAuxZ i * sourceAuxZ j = sourceAuxZ j * sourceAuxZ i
  apply matrix_eq_via_mulVec
  intro ψ
  funext z
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAuxZ_mulVec,
    sourceAuxZ_mulVec, sourceAuxZ_mulVec, sourceAuxZ_mulVec]
  ac_rfl

theorem magicSquarePair_flags : MagicSquarePair .auxiliaryX .auxiliaryZ := by
  constructor <;> simp only [observableMatrix_flagX, observableMatrix_flagZ]
  · exact sourceAuxX_square _
  · exact sourceAuxZ_square _
  · exact cvqcPrivate2_sourceAuxX_commutes _ _ (by decide)
  · exact cvqcPrivate2_sourceAuxXZ_commute _ _ (by decide)
  · exact (cvqcPrivate2_sourceAuxXZ_commute _ _ (by decide)).symm
  · exact cvqcPrivate2_sourceAuxZ_commutes _ _
  · rw [sourceAux_anticommute conditionalFlag, neg_neg]

theorem idealSmallCommutation_perfect (p q : Small 9) (s : Bool)
    (h : (commutation p q s).WithinFrame)
    (hComm : Commute (observableMatrix (.small p)) (observableMatrix (.small q))) :
    idealSourceTrialScore (commutation p q s) h = 1 := by
  let hPair : CommutingObservablePair (.small p) (.small q) :=
    ⟨observableSmall_square p, observableSmall_square q, hComm⟩
  cases s
  · apply idealPairSingle_of_projection (.small p) (.small q) (.small p) hPair _ h rfl rfl
    intro x y hBad
    refine ⟨reportBit x 0, ?_, pairProjection_eigenP _ _ hPair _ _⟩
    intro hEq
    change (commutation p q false).accepts ((bodyReport x).take 2) ((bodyReport y).take 1) = false at hBad
    rw [take_pair, take_single] at hBad
    change (reportBit x 0 == reportBit y 0) = false at hBad
    simp [hEq] at hBad
  · apply idealPairSingle_of_projection (.small p) (.small q) (.small q) hPair _ h rfl rfl
    intro x y hBad
    refine ⟨reportBit x 1, ?_, pairProjection_eigenQ _ _ hPair _ _⟩
    intro hEq
    change (commutation p q true).accepts ((bodyReport x).take 2) ((bodyReport y).take 1) = false at hBad
    rw [take_pair, take_single] at hBad
    change (reportBit x 1 == reportBit y 0) = false at hBad
    simp [hEq] at hBad

theorem idealSmallCommutation_wrapper_perfect (p q : Small 9) (s consistent marginal : Bool)
    (h : (wrapConsistency (commutation p q s) consistent marginal).WithinFrame)
    (hComm : Commute (observableMatrix (.small p)) (observableMatrix (.small q))) :
    idealSourceTrialScore (wrapConsistency (commutation p q s) consistent marginal) h = 1 := by
  cases consistent
  · exact idealSmallCommutation_perfect p q s h hComm
  · cases marginal
    · exact idealSamePairObservables_perfect (.small p) (.small q)
        ⟨observableSmall_square p, observableSmall_square q, hComm⟩ h
    · cases s
      · exact idealSameObservable_perfect _ (observableSmall_square p) h
      · exact idealSameObservable_perfect _ (observableSmall_square q) h

theorem wrapConsistency_twice (t : Trial 9) (c s d m : Bool) :
    wrapConsistency (wrapConsistency t c s) d m =
      wrapConsistency t (c || d) (if c then s else m) := by
  cases c <;> cases d <;> cases s <;> cases m <;> rfl

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeConjugationAxes


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

private theorem cvqcPrivate3_axisX : axisMatrix X = pauliX := axisMatrix_eq X
private theorem cvqcPrivate3_axisY : axisMatrix Y = pauliY := axisMatrix_eq Y
private theorem cvqcPrivate3_axisF : axisMatrix F = sourceAxisF := axisMatrix_eq F
private theorem cvqcPrivate3_axisG : axisMatrix G = sourceAxisG := axisMatrix_eq G

private theorem cvqcPrivate3_local_conjugation_Y :
    axisMatrix Y * axisMatrix G * axisMatrix Y = axisMatrix F := by
  rw [cvqcPrivate3_axisY, cvqcPrivate3_axisG, cvqcPrivate3_axisF]
  ext x y
  cases x <;> cases y <;>
    simp [sourceAxisG, sourceAxisF, pauliX, pauliY, Matrix.mul_apply, Complex.real_smul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem cvqcPrivate3_local_conjugation_G :
    axisMatrix G * axisMatrix X * axisMatrix G = axisMatrix Y := by
  rw [cvqcPrivate3_axisG, cvqcPrivate3_axisX, cvqcPrivate3_axisY, ExtendedPauli.g_conjugates_x, ExtendedPauli.derived_y]

private theorem cvqcPrivate3_axisG_square : axisMatrix G * axisMatrix G = 1 := by
  rw [cvqcPrivate3_axisG, ExtendedPauli.g_square]

private theorem cvqcPrivate3_parityMatrix_three (a b c : ParityLabel 9) (x y : Qubits 9) :
    (parityMatrix a.1 a.2 * parityMatrix b.1 b.2 * parityMatrix c.1 c.2) x y =
      ∏ i : Fin 9, (parityLocal a.1 a.2 i * parityLocal b.1 b.2 i *
        parityLocal c.1 c.2 i) (x i) (y i) := by
  have h₂ (u v : Qubits 9) :
      (parityMatrix a.1 a.2 * parityMatrix b.1 b.2) u v =
        ∏ i : Fin 9, (parityLocal a.1 a.2 i * parityLocal b.1 b.2 i) (u i) (v i) := by
    rw [Matrix.mul_apply]
    simp only [parityMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib]
    simp only [Matrix.mul_apply, Fintype.prod_sum]
  rw [Matrix.mul_apply]
  simp_rw [h₂]
  simp only [parityMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib]
  conv_rhs =>
    arg 2
    ext i
    rw [Matrix.mul_apply]
  rw [Fintype.prod_sum]

private theorem cvqcPrivate3_sourceConjugation_local (relation : Fin 3) (a b : Qubits 9) (i : Fin 9) :
    let p := sourceConjugationLabels relation a b
    parityLocal p.2.2.1 p.2.2.2 i * parityLocal p.1.1 p.1.2 i * parityLocal p.2.2.1 p.2.2.2 i =
      parityLocal p.2.1.1 p.2.1.2 i := by
  fin_cases relation
  · cases ha : a i <;> simp [sourceConjugationLabels, parityLocal, axes, ha, cvqcPrivate3_local_conjugation_Y]
  · cases ha : a i <;> simp [sourceConjugationLabels, parityLocal, axes, ha, cvqcPrivate3_local_conjugation_G]
  · cases ha : a i <;> cases hb : b i <;>
      simp [sourceConjugationLabels, parityLocal, axes, mixedFromBits, ha, hb,
        cvqcPrivate3_local_conjugation_G, cvqcPrivate3_axisG_square]

/-- The exact three source conjugation relations, including the two independent
masks in the mixed-axis branch. -/
theorem sourceConjugation_matrix (relation : Fin 3) (a b : Qubits 9) :
    let p := sourceConjugationLabels relation a b
    parityWithAux p.2.2.1 p.2.2.2 * parityWithAux p.1.1 p.1.2 * parityWithAux p.2.2.1 p.2.2.2 =
      parityWithAux p.2.1.1 p.2.1.2 := by
  let p := sourceConjugationLabels relation a b
  change parityWithAux p.2.2.1 p.2.2.2 * parityWithAux p.1.1 p.1.2 * parityWithAux p.2.2.1 p.2.2.2 = _
  simp only [parityWithAux_tensor, ← liftBankMatrix_mul]
  congr 1
  ext x y
  rw [cvqcPrivate3_parityMatrix_three p.2.2 p.1 p.2.2]
  change _ = ∏ i : Fin 9, parityLocal p.2.1.1 p.2.1.2 i (x i) (y i)
  apply Finset.prod_congr rfl
  intro i _
  rw [cvqcPrivate3_sourceConjugation_local relation a b i]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativePauliCore


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The compiled normal form on the original prover wires. A native scalar
minus sign acts on any chosen wire independently of its state. -/
def compiledPauliCoreWord {n : ℕ} (B : RoundStep n) (j : Fin 9) (g : ExtendedPauli 9) (wire : Fin n) : Layered n :=
  pauliNormalWord B g.word ++ (if g.phase.val.testBit 0 then pauliPhaseWord B j else []) ++
    (if g.phase.val.testBit 1 then nativeNegation wire else [])

theorem compiledPauliCoreWord_run {n : ℕ} (B : RoundStep n) (j : Fin 9) (g : ExtendedPauli 9)
    (wire : Fin n) (z : QState n) :
    runLayered (compiledPauliCoreWord B j g wire) z = compiledPauliMatrix B j g *ᵥ z := by
  have hAppend (u v : Layered n) (ψ : QState n) : runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append
  have hSign (b : Bool) (ψ : QState n) : runLayered (if b then nativeNegation wire else []) ψ = answerSign b • ψ := by
    cases b
    · simp [answerSign, runLayered]
    · simp [answerSign, nativeNegation_run]
  have hPower (b : Bool) (ψ : QState n) : runLayered (if b then pauliPhaseWord B j else []) ψ =
      (if b then pauliPhaseOperator B j else 1) *ᵥ ψ := by
    cases b
    · simp [runLayered]
    · simp [pauliPhaseWord_run]
  simp only [compiledPauliCoreWord, hAppend, hSign, hPower, pauliNormalWord_run, Matrix.mulVec_mulVec,
    compiledPauliMatrix, pauliPhasePower, Matrix.smul_mul, Matrix.smul_mulVec]

theorem compiledPauliCoreWord_size_le {n : ℕ} (B : RoundStep n) (j : Fin 9) (g : ExtendedPauli 9)
    (wire : Fin n) : numInstr (compiledPauliCoreWord B j g wire) ≤ 6 * parityFactorBudget B + 6 := by
  have hAppend (u v : Layered n) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  have h (w : Axis) (a : Qubits 9) : numInstr (pauliBasisWord B w a) ≤ parityFactorBudget B :=
    pauliBasisWord_numInstr_le _ _ _
  have hNormal : numInstr (pauliNormalWord B g.word) ≤ 3 * parityFactorBudget B := by
    have h₁ := h Z (fun i => (g.word i).z)
    have h₂ := h G (fun i => (g.word i).g)
    have h₃ := h X (fun i => (g.word i).x)
    simp only [pauliNormalWord, hAppend]
    omega
  have hPhase : numInstr (if g.phase.val.testBit 0 then pauliPhaseWord B j else []) ≤ 3 * parityFactorBudget B := by
    split
    · have h₁ := h X (coordinateMask j)
      have h₂ := h Z (coordinateMask j)
      have h₃ := h Y (coordinateMask j)
      simp only [pauliPhaseWord, hAppend]
      omega
    · exact Nat.zero_le _
  have hNeg : numInstr (if g.phase.val.testBit 1 then nativeNegation wire else []) ≤ 6 := by
    split
    · change 6 ≤ 6
      decide
    · exact Nat.zero_le _
  simp only [compiledPauliCoreWord, hAppend]
  omega

theorem compiledPauliMatrix_one {n : ℕ} (B : RoundStep n) (j : Fin 9) :
    compiledPauliMatrix B j (1 : ExtendedPauli 9) = 1 := by
  change pauliPhasePower B j 0 *
    (pauliBasisMatrix B X (fun _ : Fin 9 => false) * pauliBasisMatrix B G (fun _ : Fin 9 => false) *
      pauliBasisMatrix B Z (fun _ : Fin 9 => false)) = 1
  simp [pauliPhasePower_zero, pauliBasisMatrix_zero]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourceSecondAmplitude


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeFiniteChoice
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

theorem sourceRefFits (d : RoundBounds) (hK : d.source.k = 11) : d.source.k ≤ secondBodyWidth := by
  change d.source.k ≤ 22
  omega

private theorem cvqcPrivate5_freshSecondState_injective (capacity : ℕ) : Function.Injective (freshSecondState capacity) := by
  intro ψ φ he
  funext z
  let n := secondBodyWidth
  let k := questionWires capacity
  let e := bodyWire n k
  let u : Qubits (secondCoreWidth capacity) := Steane.replaceBits e (fun _ => false) z
  have hBody : u ∘ e = z := funext fun i => Steane.replaceBits_inside e (fun _ => false) z i
  have hSel : u ∘ selectorWire n k = fun _ => false := by
    funext i
    change u (selectorWire n k i) = false
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    change k + j.val = i.val at hv
    have h := i.isLt
    omega
  have hClean (i : Fin k) : u (cleanWire n k i) = false := by
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    change k + j.val = k + n + i.val at hv
    have h := j.isLt
    omega
  have hFresh (v : QState secondBodyWidth) : freshSecondState capacity v u = v z := by
    unfold freshSecondState
    rw [state_apply, if_pos hClean, blankLabels, if_pos hSel, hBody]
  exact (hFresh ψ).symm.trans ((congrFun he u).trans (hFresh φ))

/-- Expected input to Bob's body in a fixed sector of the full two-round
schedule, after the first output has been projected. -/
def projectedSecondBody (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k) (a : Qubits d.pipeline.reports)
    (x : Qubits (scheduleWidth A d capacity)) : QState secondBodyWidth :=
  let z := x ∘ firstBank A d capacity
  if secondUnusedSuffix A d capacity x ∧ d.sameSpectators A E hFit base z ∧ z ∘ d.reportWires A = a then
    auxiliarySeed (sourceRefFits d hK) (fun y => paddedProject E hReports a φ (z ∘ d.evalInput A E hFit, y))
  else 0

/-- The honest second circuit acts on exactly the retained reference component,
with its zeroed non-reference wires freshly initialized. -/
theorem afterFirstReport_secondFiber (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (packet : Str) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k)
    (hFirst : ∀ z,
      runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) z =
        if d.sameSpectators A E hFit base z ∧
            z ∘ d.reportWires A = evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) then
          φ (z ∘ d.evalInput A E hFit, z ∘ d.reference A)
        else 0)
    (a : Qubits (attachedFirst A d capacity).outW.length) (x : Qubits (scheduleWidth A d capacity)) :
    (fun y => afterFirstReport A d capacity packet a (Steane.replaceBits (secondBank A d capacity hK.ge) x y)) =
    freshSecondState capacity (projectedSecondBody A d capacity hK E hFit hReports base φ
      (firstReportEquiv A d capacity a) x) := by
  let l := firstBank A d capacity
  let e := secondBank A d capacity hK.ge
  let r := secondReferenceWire d capacity hK
  let α := firstReportEquiv A d capacity a
  let z := x ∘ l
  funext y
  let u := Steane.replaceBits e x y
  let w := u ∘ l
  have hReplace : w = Steane.replaceBits (d.reference A) z (y ∘ r) := secondBank_firstFiber A d capacity hK x y
  have hData : w ∘ d.evalInput A E hFit = z ∘ d.evalInput A E hFit := by
    rw [hReplace]
    funext i
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => d.eval_off_reference A E hFit i j hj.symm)
  have hReport : w ∘ d.reportWires A = z ∘ d.reportWires A := by
    rw [hReplace]
    funext i
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => d.report_off_reference A i j hj.symm)
  have hRef : w ∘ d.reference A = y ∘ r := by
    rw [hReplace]
    exact funext fun j => Steane.replaceBits_inside _ z (y ∘ r) j
  have hSpec : d.sameSpectators A E hFit base w ↔ d.sameSpectators A E hFit base z := by
    have hw (j : Fin (d.width A)) (hr : ¬ ∃ i, d.reference A i = j) : w j = z j := by
      rw [hReplace]
      exact Steane.replaceBits_outside _ _ _ _ hr
    exact ⟨fun h j h₁ h₂ h₃ => (h j h₁ h₂ h₃).trans (hw j h₂),
      fun h j h₁ h₂ h₃ => (h j h₁ h₂ h₃).trans (hw j h₂).symm⟩
  let selector := y ∘ selectorWire secondBodyWidth (questionWires capacity)
  let body := y ∘ bodyWire secondBodyWidth (questionWires capacity)
  let clean := ∀ i, y (cleanWire secondBodyWidth (questionWires capacity) i) = false
  let tail := ∀ i : Fin secondBodyWidth, d.source.k ≤ i.val → body i = false
  let sector := secondUnusedSuffix A d capacity x
  let spect := d.sameSpectators A E hFit base z
  let raw := z ∘ d.reportWires A
  let observed := paddedOutcome hReports (fun i => (z ∘ d.evalInput A E hFit) (E.outW.get i))
  have hTail : (∀ i : Fin secondBodyWidth, 11 ≤ i.val → body i = false) ↔ tail := by
    dsimp only [tail]
    rw [hK]
  have hFresh : freshSuffix A d capacity u ↔ sector ∧ (selector = (fun _ => false) ∧ clean ∧ tail) := by
    change freshSuffix A d capacity (Steane.replaceBits (secondBank A d capacity hK.ge) x y) ↔ _
    rw [secondBank_suffixFiber A d capacity hK, secondCore_zero_off_reference capacity]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl hTail))
  have hRead : evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) = observed :=
    evalReport_eq E _ hReports _
  change afterFirstReport A d capacity packet a u =
    freshSecondState capacity (projectedSecondBody A d capacity hK E hFit hReports base φ α x) y
  rw [afterFirstReport_amplitude]
  change (if freshSuffix A d capacity u ∧ w ∘ d.reportWires A = α then _ else _) = _
  rw [hFirst w, hFresh, hData, hReport, hRef, hSpec, hRead]
  unfold freshSecondState
  rw [state_apply, blankLabels]
  unfold projectedSecondBody
  by_cases hc : clean
  · by_cases hs : selector = (fun _ => false)
    · by_cases hu : sector <;> by_cases hp : spect <;> by_cases hr : raw = α <;>
        simp only [clean, selector, sector, spect, raw, z, l] at hc hs hu hp hr <;>
        simp only [clean, selector, sector, z, l, hc, hs, hu, hp, hr, true_and, false_and,
          and_true, and_false, if_true, if_false, ite_self, Pi.zero_apply]
      have hAllTrue : ∀ _i : Fin (questionWires capacity), True := fun _ => trivial
      have hTailOnly : ((∀ _i : Fin (questionWires capacity), True) ∧ tail) ↔ tail :=
        ⟨And.right, fun h => ⟨hAllTrue, h⟩⟩
      rw [if_congr hTailOnly rfl rfl, if_pos hAllTrue]
      by_cases he : α = observed
      · rw [if_pos he]
        by_cases ht : tail
        · rw [if_pos ht, auxiliarySeed, if_pos (show ∀ i : Fin secondBodyWidth,
              d.source.k ≤ i.val → (y ∘ bodyWire secondBodyWidth (questionWires capacity)) i = false from ht)]
          unfold paddedProject
          rw [if_pos (show paddedOutcome hReports (fun i =>
            (((x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit) (E.outW.get i))) = α from he.symm)]
          rfl
        · rw [if_neg ht, auxiliarySeed, if_neg (show ¬ ∀ i : Fin secondBodyWidth,
              d.source.k ≤ i.val → (y ∘ bodyWire secondBodyWidth (questionWires capacity)) i = false from ht)]
      · rw [if_neg he]
        by_cases ht : tail
        · rw [if_pos ht, auxiliarySeed, if_pos (show ∀ i : Fin secondBodyWidth,
              d.source.k ≤ i.val → (y ∘ bodyWire secondBodyWidth (questionWires capacity)) i = false from ht)]
          unfold paddedProject
          rw [if_neg (show paddedOutcome hReports (fun i =>
            (((x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit) (E.outW.get i))) ≠ α from Ne.symm he)]
        · rw [if_neg ht, auxiliarySeed, if_neg (show ¬ ∀ i : Fin secondBodyWidth,
              d.source.k ≤ i.val → (y ∘ bodyWire secondBodyWidth (questionWires capacity)) i = false from ht)]
    · simp only [clean, selector] at hc hs
      simp [clean, selector, hc, hs]
  · simp only [clean] at hc
    simp only [clean, hc, false_and, and_false, if_false]

/-- Exact amplitude of the attached second response on the same reference
vector as the padded Eval correctness experiment. -/
theorem attachedSecond_projected_run (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (packet : Str) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k)
    (hFirst : ∀ z,
      runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) z =
        if d.sameSpectators A E hFit base z ∧
            z ∘ d.reportWires A = evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) then
          φ (z ∘ d.evalInput A E hFit, z ∘ d.reference A)
        else 0)
    (a : Qubits (attachedFirst A d capacity).outW.length)
    (q : Question 9) (hAnswer : q.answerBits ≤ 9) (hCode : q.code.length ≤ capacity)
    (x : Qubits (scheduleWidth A d capacity)) :
    let S := attachedSecond A d capacity hK.ge
    let e := secondBank A d capacity hK.ge
    runLayered S.circ (loadX S.inW (padEnc q.code) (afterFirstReport A d capacity packet a)) x =
      NativeFiniteChoice.state (questionWires capacity) (fun label =>
        if label = paddedBank capacity q.code then
          runLayered (questionCircuit secondLayout q hAnswer)
            (projectedSecondBody A d capacity hK E hFit hReports base φ (firstReportEquiv A d capacity a) x)
        else 0) (x ∘ e) := by
  obtain ⟨body, hBody, hRun⟩ := attachedSecond_run A d capacity hK.ge packet a q hAnswer hCode x
  have hFiber := afterFirstReport_secondFiber A d capacity hK packet E hFit hReports base φ hFirst a x
  have hEq := cvqcPrivate5_freshSecondState_injective capacity (hBody.symm.trans hFiber)
  rw [hEq] at hRun
  exact hRun

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestConjugation


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

private theorem cvqcPrivate6_perfect_of_eq {t u : Trial 9} (he : t = u) (h : t.WithinFrame)
    (hu : ∀ hw : u.WithinFrame, idealSourceTrialScore u hw = 1) :
    idealSourceTrialScore t h = 1 := by
  subst u
  exact hu h

private def cvqcPrivate6_nestedWrap (c : ConjugationCoins) (t : Trial 9) : Trial 9 :=
  wrapConsistency (wrapConsistency t c.commutation.consistent c.commutation.secondMarginal)
    c.consistent c.secondMarginal

private theorem cvqcPrivate6_nestedComm_perfect (c : ConjugationCoins) (p q : Small 9)
    (h : (cvqcPrivate6_nestedWrap c (commutation p q c.commutation.takeSecond)).WithinFrame)
    (hc : Commute (observableMatrix (.small p)) (observableMatrix (.small q))) :
    idealSourceTrialScore (cvqcPrivate6_nestedWrap c (commutation p q c.commutation.takeSecond)) h = 1 := by
  refine cvqcPrivate6_perfect_of_eq (wrapConsistency_twice _ _ _ _ _) h fun hw => ?_
  exact idealSmallCommutation_wrapper_perfect p q c.commutation.takeSecond
    (c.commutation.consistent || c.consistent)
    (if c.commutation.consistent then c.commutation.secondMarginal else c.secondMarginal) hw hc

private theorem cvqcPrivate6_nestedAnti_perfect (c : ConjugationCoins)
    (h : (cvqcPrivate6_nestedWrap c (anticommutation .auxiliaryX .auxiliaryZ
      c.commutation.row c.commutation.column c.commutation.useColumn)).WithinFrame) :
    idealSourceTrialScore (cvqcPrivate6_nestedWrap c (anticommutation .auxiliaryX .auxiliaryZ
      c.commutation.row c.commutation.column c.commutation.useColumn)) h = 1 := by
  refine cvqcPrivate6_perfect_of_eq (wrapConsistency_twice _ _ _ _ _) h fun hw => ?_
  exact idealAnticommutation_wrapper_perfect .auxiliaryX .auxiliaryZ magicSquarePair_flags
    c.commutation.row c.commutation.column c.commutation.useColumn
    (c.commutation.consistent || c.consistent)
    (if c.commutation.consistent then c.commutation.secondMarginal else c.secondMarginal) hw

private theorem cvqcPrivate6_conjugation_commutation_perfect (a b r : ParityLabel 9) (c : ConjugationCoins)
    (hPart : c.part = 0) (h : (conjugation a b r c).WithinFrame)
    (hab : parityWithAux r.1 r.2 * parityWithAux a.1 a.2 * parityWithAux r.1 r.2 = parityWithAux b.1 b.2) :
    idealSourceTrialScore (conjugation a b r c) h = 1 := by
  have hRel : c.relation = 0 ∨ c.relation = 1 ∨ c.relation = 2 ∨ c.relation = 3 ∨ c.relation = 4 := by omega
  rcases hRel with hr | hr | hr | hr | hr
  · have hEq : conjugation a b r c =
        cvqcPrivate6_nestedWrap c (commutation (.productX r) (.conjugate a b) c.commutation.takeSecond) := by
      simp [conjugation, hPart, hr]
      rfl
    exact cvqcPrivate6_perfect_of_eq hEq h fun ht => cvqcPrivate6_nestedComm_perfect c _ _ ht (productX_commutes_conditional a b r hab)
  · have hEq : conjugation a b r c =
        cvqcPrivate6_nestedWrap c (anticommutation .auxiliaryX .auxiliaryZ
          c.commutation.row c.commutation.column c.commutation.useColumn) := by
      simp [conjugation, hPart, hr]
      rfl
    exact cvqcPrivate6_perfect_of_eq hEq h (cvqcPrivate6_nestedAnti_perfect c)
  · have hEq : conjugation a b r c =
        cvqcPrivate6_nestedWrap c (commutation (.parity a) .auxiliaryX c.commutation.takeSecond) := by
      simp [conjugation, hPart, hr]
      rfl
    refine cvqcPrivate6_perfect_of_eq hEq h fun ht => cvqcPrivate6_nestedComm_perfect c _ _ ht ?_
    rw [observableMatrix_parity, observableMatrix_flagX]
    exact parityWithAux_commutes_X a conditionalFlag (by decide)
  · have hEq : conjugation a b r c =
        cvqcPrivate6_nestedWrap c (commutation (.parity b) .auxiliaryX c.commutation.takeSecond) := by
      simp [conjugation, hPart, hr]
      rfl
    refine cvqcPrivate6_perfect_of_eq hEq h fun ht => cvqcPrivate6_nestedComm_perfect c _ _ ht ?_
    rw [observableMatrix_parity, observableMatrix_flagX]
    exact parityWithAux_commutes_X b conditionalFlag (by decide)
  · have hEq : conjugation a b r c =
        cvqcPrivate6_nestedWrap c (commutation (.parity r) .auxiliaryZ c.commutation.takeSecond) := by
      simp [conjugation, hPart, hr]
      rfl
    refine cvqcPrivate6_perfect_of_eq hEq h fun ht => cvqcPrivate6_nestedComm_perfect c _ _ ht ?_
    rw [observableMatrix_parity, observableMatrix_flagZ]
    exact parityWithAux_commutes_Z r conditionalFlag (by decide)

/-- The native EPR strategy wins every named branch of Protocol 4 and every
choice of its two consistency wrappers. -/
theorem idealConjugation_perfect (a b r : ParityLabel 9) (c : ConjugationCoins)
    (h : (conjugation a b r c).WithinFrame)
    (hab : parityWithAux r.1 r.2 * parityWithAux a.1 a.2 * parityWithAux r.1 r.2 = parityWithAux b.1 b.2) :
    idealSourceTrialScore (conjugation a b r c) h = 1 := by
  have hp : c.part = 0 ∨ c.part = 1 ∨ c.part = 2 := by omega
  rcases hp with hp | hp | hp
  · exact cvqcPrivate6_conjugation_commutation_perfect a b r c hp h hab
  · have he : conjugation a b r c =
        wrapConsistency (conjugateCharacterization a b c.conjugateQuestion c.takeB) c.consistent c.secondMarginal := by
      simp [conjugation, hp]
    exact cvqcPrivate6_perfect_of_eq he h (idealConjugateCharacterization_wrapper_perfect
      a b c.conjugateQuestion c.takeB c.consistent c.secondMarginal)
  · have he : conjugation a b r c =
        wrapConsistency (productXCharacterization r c.productQuestion) c.consistent c.secondMarginal := by
      simp [conjugation, hp]
    exact cvqcPrivate6_perfect_of_eq he h (idealProductXCharacterization_wrapper_perfect
      r c.productQuestion c.consistent c.secondMarginal)

theorem idealCliffordConjugation_perfect (c : SourceTestCoins)
    (h : (cliffordConjugation c).WithinFrame) :
    idealSourceTrialScore (cliffordConjugation c) h = 1 := by
  have hi : c.conjugationItem = 0 ∨ c.conjugationItem = 1 ∨ c.conjugationItem = 2 := by omega
  rcases hi with hi | hi | hi
  · let p := sourceConjugationLabels c.conjugationRelation c.mask c.otherMask
    have he : cliffordConjugation c = conjugation p.1 p.2.1 p.2.2 c.conjugation := by
      by_cases h₀ : c.conjugationRelation = 0
      · simp [p, cliffordConjugation, sourceConjugationLabels, hi, h₀]
      · by_cases h₁ : c.conjugationRelation = 1 <;>
          simp [p, cliffordConjugation, sourceConjugationLabels, hi, h₀, h₁]
    exact cvqcPrivate6_perfect_of_eq he h fun ht => idealConjugation_perfect p.1 p.2.1 p.2.2 c.conjugation ht
      (sourceConjugation_matrix c.conjugationRelation c.mask c.otherMask)
  · exact idealCliffordConjugation_smallLarge c hi h
  · exact idealCliffordConjugation_mixedBasis c hi h

/-- Exact completeness for the full finite dispatcher of Protocol 10. -/
theorem idealCliffordGroup_perfect (c : SourceTestCoins) (h : (cliffordGroup c).WithinFrame) :
    idealSourceTrialScore (cliffordGroup c) h = 1 := by
  have hi : c.groupItem = 0 ∨ c.groupItem = 1 ∨ c.groupItem = 2 ∨ c.groupItem = 3 ∨ c.groupItem = 4 := by omega
  rcases hi with hi | hi | hi | hi | hi
  · exact idealCliffordGroup_axisCommutation c false hi h
  · exact idealCliffordGroup_axisCommutation c true hi h
  · exact idealCliffordGroup_XZProduct c hi h
  · exact idealCliffordGroup_GZProduct c hi h
  · exact cvqcPrivate6_perfect_of_eq (by simp [cliffordGroup, hi]) h (idealCliffordConjugation_perfect c)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNParityWordRigidity


set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

def mixedRigidityGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  rigidityGateBudget B + 24 * parityFactorBudget B + 12

noncomputable def pureRigidityLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  6010000000000 * sourceLocalLoss bits ε η + 1502200000000 * η

def testedParityWord (p : TestedParity) : ExtendedPauli 9 := pauliAxisWord p.factor.1 p.factor.2

def testedParityGroupProduct (xs : List TestedParity) : ExtendedPauli 9 :=
  (xs.map testedParityWord).prod

theorem axisWord_measured_multiplication_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (g : ExtendedPauli 9) (p : TestedParity) :
    let f := compiledPauliMatrix B j
    let W := pauliBasisMatrix B p.factor.1 p.factor.2
    sourceQuestionError S κ L first prep q (f g * W - f (g * testedParityWord p)) ≤ pureRigidityLoss bits ε η := by
  let f := compiledPauliMatrix B j
  let W := pauliBasisMatrix B p.factor.1 p.factor.2
  let w := testedParityWord p
  let E := sourceQuestionError S κ L first prep q
  let D := f g * f w - f (g * w)
  let A := f w - W
  have hD : E D ≤ 3000000000000 * sourceLocalLoss bits ε η + 750000000000 * η :=
    axisWord_multiplication_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut q hFit j g p.factor.1 p.factor.2
  have hA : E A ≤ 5000000000 * sourceLocalLoss bits ε η + 1100000000 * η :=
    axisWord_approximation_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut q hFit j p.factor.1 p.factor.2
  have hEq : f g * W - f (g * w) = D + -(f g * A) := by unfold D A; simp only [Matrix.mul_sub]; abel
  have h := sourceQuestionError_add_le S κ L first prep q D (-(f g * A))
  have hNeg (M : Matrix (Qubits n) (Qubits n) ℂ) : E (-M) = E M := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q M true
  have hLeft : E (f g * A) = E A := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ (compiledPauliMatrix_isometry B j g)
  change E (D + -(f g * A)) ≤ 2 * E D + 2 * E (-(f g * A)) at h
  rw [hNeg, hLeft] at h
  change E (f g * W - f (g * w)) ≤ pureRigidityLoss bits ε η
  rw [hEq]
  unfold pureRigidityLoss
  linarith only [h, hD, hA]

/-- A product of tested parity reflections approximates the compiled normal
form of the product of their group labels. Each suffix switch uses the
literal matching pure-basis marginal. -/
theorem testedParityProduct_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (g : ExtendedPauli 9) (xs : List TestedParity) (hLen : xs.length ≤ 5) :
    let f := compiledPauliMatrix B j
    let E := sourceQuestionError S κ L first prep q
    let rLoss := pureRigidityLoss bits ε η + (32 * sourceLocalLoss bits ε η + 12 * η)
    E (f g * largeParityProduct B (xs.map TestedParity.factor) - f (g * testedParityGroupProduct xs)) ≤
      (4 : ℝ)^xs.length * rLoss := by
  let f := compiledPauliMatrix B j
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let rLoss := pureRigidityLoss bits ε η
  let sLoss := 32 * δ + 12 * η
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hr : 0 ≤ rLoss := by change 0 ≤ 6010000000000 * δ + 1502200000000 * η; positivity
  have hs : 0 ≤ sLoss := by unfold sLoss; positivity
  induction xs generalizing g with
  | nil =>
    change E (f g * 1 - f (g * 1)) ≤ (4 : ℝ)^0 * (rLoss + sLoss)
    rw [mul_one, mul_one, sub_self]
    have hZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
    rw [hZero]
    positivity
  | cons p xs ih =>
    let W := pauliBasisMatrix B p.factor.1 p.factor.2
    let w := testedParityWord p
    let P := largeParityProduct B (xs.map TestedParity.factor)
    let u := pauliBasisWord B p.factor.1 p.factor.2 ++ compiledPauliCoreWord B j g wire
    let v := compiledPauliCoreWord B j (g * w) wire
    let D := f g * W - f (g * w)
    let H := f (g * w) * P - f ((g * w) * testedParityGroupProduct xs)
    let k := (2 : ℝ)^xs.length
    let m := (4 : ℝ)^xs.length
    have hTail : xs.length ≤ 4 := by rw [List.length_cons] at hLen; omega
    have hD : E D ≤ rLoss := axisWord_measured_multiplication_error_of_score S κ L bits first B prep decode ε η
      hε hη hChsh hScore (hHide.mono (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))) hComb
      wire hOut q hFit j g p
    have hRun (z : QState n) : runLayered u z - runLayered v z = D *ᵥ z := by
      have hAppend := show runLayered u z =
        runLayered (compiledPauliCoreWord B j g wire) (runLayered (pauliBasisWord B p.factor.1 p.factor.2) z) from List.foldl_append
      rw [hAppend, compiledPauliCoreWord_run, pauliBasisWord_run, show runLayered v z = f (g * w) *ᵥ z
        from compiledPauliCoreWord_run _ _ _ _ _, Matrix.mulVec_mulVec]
      exact (Matrix.sub_mulVec _ _ _).symm
    have hCap : numInstr u + numInstr v + 2 * xs.length * parityFactorBudget B ≤ mixedRigidityGateBudget B := by
      have hAppend (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
      have h₁ := pauliBasisWord_numInstr_le B p.factor.1 p.factor.2
      have h₂ := compiledPauliCoreWord_size_le B j g wire
      have h₃ : numInstr v ≤ 6 * parityFactorBudget B + 6 := compiledPauliCoreWord_size_le _ _ _ _
      have h₄ := Nat.mul_le_mul_right (parityFactorBudget B) (Nat.mul_le_mul_left 2 hTail)
      change numInstr (pauliBasisWord B p.factor.1 p.factor.2) ≤ parityFactorBudget B at h₁
      unfold u mixedRigidityGateBudget
      rw [hAppend]
      omega
    have ht := largeParity_suffix_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
      (mixedRigidityGateBudget B) hHide hOut q hFit xs u v D hRun hCap
    change E (D * P) ≤ k * E D + (k - 1) * sLoss at ht
    have hk₀ : 0 ≤ k := by dsimp [k]; positivity
    have hFactor : E (D * P) ≤ k * (rLoss + sLoss) := by
      have hM := mul_le_mul_of_nonneg_left hD hk₀
      linarith only [ht, hM, hs]
    have hkm : k ≤ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hF : E (D * P) ≤ m * (rLoss + sLoss) :=
      hFactor.trans (mul_le_mul_of_nonneg_right hkm (add_nonneg hr hs))
    have hR : E H ≤ m * (rLoss + sLoss) := ih (g * w) (hTail.trans (by decide))
    have hEq : f g * (W * P) - f (g * (w * testedParityGroupProduct xs)) = D * P + H := by
      unfold D H
      simp only [Matrix.sub_mul, Matrix.mul_assoc, mul_assoc]
      abel
    have ht := sourceQuestionError_add_le S κ L first prep q (D * P) H
    change E (D * P + H) ≤ 2 * E (D * P) + 2 * E H at ht
    change E (f g * (W * P) - f (g * (w * testedParityGroupProduct xs))) ≤ (4 : ℝ)^(xs.length + 1) * (rLoss + sLoss)
    rw [hEq, pow_succ]
    change E (D * P + H) ≤ m * 4 * (rLoss + sLoss)
    linarith only [ht, hF, hR]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourceSecondOutput


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeFiniteChoice
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

abbrev secondBodyBasis (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (x : Qubits (scheduleWidth A d capacity)) : Qubits secondBodyWidth :=
  (x ∘ secondBank A d capacity hK.ge) ∘ bodyWire secondBodyWidth (questionWires capacity)

/-- The classical coordinates fixed by the two literal input messages and
the recorded first report. Only the Eval and Bob body coordinates vary. -/
structure SecondOutputReady (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (x : Qubits (scheduleWidth A d capacity)) : Prop where
  unused : secondUnusedSuffix A d capacity x
  spectators : d.sameSpectators A E hFit base (x ∘ firstBank A d capacity)
  report : (x ∘ firstBank A d capacity) ∘ d.reportWires A = a
  selector : (x ∘ secondBank A d capacity hK.ge) ∘ selectorWire secondBodyWidth (questionWires capacity) =
    paddedBank capacity q.code
  clean : ∀ i, (x ∘ secondBank A d capacity hK.ge) (cleanWire secondBodyWidth (questionWires capacity) i) = false

private def cvqcPrivate8_configureCore (capacity : ℕ) (label : Qubits (questionWires capacity))
    (b : Qubits secondBodyWidth) : Qubits (secondCoreWidth capacity) :=
  Steane.replaceBits (bodyWire secondBodyWidth (questionWires capacity))
    (Steane.replaceBits (selectorWire secondBodyWidth (questionWires capacity)) (fun _ => false) label) b

private theorem cvqcPrivate8_configureCore_body (capacity : ℕ) (label : Qubits (questionWires capacity))
    (b : Qubits secondBodyWidth) :
    cvqcPrivate8_configureCore capacity label b ∘ bodyWire secondBodyWidth (questionWires capacity) = b := by
  funext j
  exact Steane.replaceBits_inside (bodyWire secondBodyWidth (questionWires capacity)) _ b j

private theorem cvqcPrivate8_configureCore_selector (capacity : ℕ) (label : Qubits (questionWires capacity))
    (b : Qubits secondBodyWidth) :
    cvqcPrivate8_configureCore capacity label b ∘ selectorWire secondBodyWidth (questionWires capacity) = label := by
  funext j
  have h : ¬∃ i, bodyWire secondBodyWidth (questionWires capacity) i =
      selectorWire secondBodyWidth (questionWires capacity) j := by
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    change questionWires capacity + i.val = j.val at hv
    have hj := j.isLt
    omega
  change cvqcPrivate8_configureCore capacity label b (selectorWire secondBodyWidth (questionWires capacity) j) = label j
  rw [cvqcPrivate8_configureCore, Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_inside]

private theorem cvqcPrivate8_configureCore_clean (capacity : ℕ) (label : Qubits (questionWires capacity))
    (b : Qubits secondBodyWidth) (j : Fin (questionWires capacity)) :
    cvqcPrivate8_configureCore capacity label b (cleanWire secondBodyWidth (questionWires capacity) j) = false := by
  have hB : ¬∃ i, bodyWire secondBodyWidth (questionWires capacity) i =
      cleanWire secondBodyWidth (questionWires capacity) j := by
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    change questionWires capacity + i.val = questionWires capacity + secondBodyWidth + j.val at hv
    have hi := i.isLt
    omega
  have hC : ¬∃ i, selectorWire secondBodyWidth (questionWires capacity) i =
      cleanWire secondBodyWidth (questionWires capacity) j := by
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    change i.val = questionWires capacity + secondBodyWidth + j.val at hv
    have hi := i.isLt
    omega
  rw [cvqcPrivate8_configureCore, Steane.replaceBits_outside _ _ _ _ hB, Steane.replaceBits_outside _ _ _ _ hC]

private def cvqcPrivate8_packOutput (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    Qubits (scheduleWidth A d capacity) :=
  let b := Steane.replaceBits (d.evalInput A E hFit) (Steane.replaceBits (d.reportWires A) base a) p.1
  let x := Steane.replaceBits (firstBank A d capacity) (fun _ => false) b
  Steane.replaceBits (secondBank A d capacity hK.ge) x (cvqcPrivate8_configureCore capacity (paddedBank capacity q.code) p.2)

private theorem cvqcPrivate8_packOutput_core (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    cvqcPrivate8_packOutput A d capacity hK E hFit base a q p ∘ secondBank A d capacity hK.ge =
      cvqcPrivate8_configureCore capacity (paddedBank capacity q.code) p.2 := by
  funext j
  exact Steane.replaceBits_inside (secondBank A d capacity hK.ge) _ _ j

private theorem cvqcPrivate8_packOutput_first (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    cvqcPrivate8_packOutput A d capacity hK E hFit base a q p ∘ firstBank A d capacity =
      Steane.replaceBits (d.reference A)
        (Steane.replaceBits (d.evalInput A E hFit) (Steane.replaceBits (d.reportWires A) base a) p.1)
        (cvqcPrivate8_configureCore capacity (paddedBank capacity q.code) p.2 ∘ secondReferenceWire d capacity hK) := by
  unfold cvqcPrivate8_packOutput
  rw [secondBank_firstFiber A d capacity hK]
  congr 1
  funext i
  exact Steane.replaceBits_inside (firstBank A d capacity) _ _ i

@[simp] private theorem cvqcPrivate8_packOutput_eval (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    (cvqcPrivate8_packOutput A d capacity hK E hFit base a q p ∘ firstBank A d capacity) ∘ d.evalInput A E hFit = p.1 := by
  rw [cvqcPrivate8_packOutput_first]
  funext i
  change Steane.replaceBits (d.reference A) _ _ (d.evalInput A E hFit i) = _
  rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => d.eval_off_reference A E hFit i j hj.symm),
    Steane.replaceBits_inside]

@[simp] private theorem cvqcPrivate8_packOutput_body (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    secondBodyBasis A d capacity hK (cvqcPrivate8_packOutput A d capacity hK E hFit base a q p) = p.2 := by
  unfold secondBodyBasis
  rw [cvqcPrivate8_packOutput_core, cvqcPrivate8_configureCore_body]

private theorem cvqcPrivate8_packOutput_ready (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    SecondOutputReady A d capacity hK E hFit base a q (cvqcPrivate8_packOutput A d capacity hK E hFit base a q p) := by
  constructor
  · intro i hi
    rw [cvqcPrivate8_packOutput, Steane.replaceBits_outside _ _ _ _ (secondBank_off_unusedSuffix A d capacity hK i hi)]
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    change j.val = d.width A + i.val at hv
    have h := j.isLt
    omega
  · intro i he hr ha
    rw [cvqcPrivate8_packOutput_first, Steane.replaceBits_outside _ _ _ _ hr, Steane.replaceBits_outside _ _ _ _ he,
      Steane.replaceBits_outside _ _ _ _ ha]
  · rw [cvqcPrivate8_packOutput_first]
    funext i
    change Steane.replaceBits (d.reference A) _ _ (d.reportWires A i) = _
    rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => d.report_off_reference A i j hj.symm),
      Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => d.eval_off_report A E hFit j i hj),
      Steane.replaceBits_inside]
  · rw [cvqcPrivate8_packOutput_core, cvqcPrivate8_configureCore_selector]
  · rw [cvqcPrivate8_packOutput_core]
    exact cvqcPrivate8_configureCore_clean capacity _ _

/-- The two live coordinates determine a unique physical basis vector within
the ready sector. -/
theorem secondOutputReady_ext (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (x y : Qubits (scheduleWidth A d capacity))
    (hx : SecondOutputReady A d capacity hK E hFit base a q x)
    (hy : SecondOutputReady A d capacity hK E hFit base a q y)
    (hEval : (x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit =
      (y ∘ firstBank A d capacity) ∘ d.evalInput A E hFit)
    (hBody : secondBodyBasis A d capacity hK x = secondBodyBasis A d capacity hK y) : x = y := by
  let l := firstBank A d capacity
  let s := secondBank A d capacity hK.ge
  have hSecond : x ∘ s = y ∘ s := by
    funext i
    rcases selector_body_clean_cover secondBodyWidth (questionWires capacity) i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact congrFun (hx.selector.trans hy.selector.symm) j
    · exact congrFun hBody j
    · exact (hx.clean j).trans (hy.clean j).symm
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change x (l j) = y (l j)
    by_cases he : ∃ i, d.evalInput A E hFit i = j
    · obtain ⟨i, rfl⟩ := he
      exact congrFun hEval i
    by_cases hr : ∃ i, d.reference A i = j
    · obtain ⟨i, rfl⟩ := hr
      rw [← secondBank_full_reference A d capacity hK i]
      exact congrFun hSecond (secondReferenceWire d capacity hK i)
    by_cases ha : ∃ i, d.reportWires A i = j
    · obtain ⟨i, rfl⟩ := ha
      exact congrFun (hx.report.trans hy.report.symm) i
    exact (hx.spectators j he hr ha).symm.trans (hy.spectators j he hr ha)
  · by_cases hj : sourceReferenceSlot capacity j
    · exact (hx.unused j hj).trans (hy.unused j hj).symm
    ·
      rw [← secondBank_external A d capacity hK.ge j hj]
      exact congrFun hSecond j

def sourceTestOutputBasis (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) :
    Qubits E.N × Qubits secondBodyWidth ↪ Qubits (scheduleWidth A d capacity) where
  toFun := cvqcPrivate8_packOutput A d capacity hK E hFit base a q
  inj' p z h := Prod.ext
    (by simpa only [cvqcPrivate8_packOutput_eval] using congrArg (fun x => (x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit) h)
    (by simpa only [cvqcPrivate8_packOutput_body] using congrArg (secondBodyBasis A d capacity hK) h)

@[simp] theorem sourceTestOutputBasis_eval (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    (sourceTestOutputBasis A d capacity hK E hFit base a q p ∘ firstBank A d capacity) ∘
      d.evalInput A E hFit = p.1 := cvqcPrivate8_packOutput_eval A d capacity hK E hFit base a q p

@[simp] theorem sourceTestOutputBasis_body (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    secondBodyBasis A d capacity hK (sourceTestOutputBasis A d capacity hK E hFit base a q p) = p.2 :=
  cvqcPrivate8_packOutput_body A d capacity hK E hFit base a q p

theorem sourceTestOutputBasis_range (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (x : Qubits (scheduleWidth A d capacity)) :
    x ∈ Set.range (sourceTestOutputBasis A d capacity hK E hFit base a q) ↔
      SecondOutputReady A d capacity hK E hFit base a q x := by
  constructor
  · rintro ⟨p, rfl⟩
    exact cvqcPrivate8_packOutput_ready A d capacity hK E hFit base a q p
  · intro hx
    let p := ((x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit, secondBodyBasis A d capacity hK x)
    refine ⟨p, secondOutputReady_ext A d capacity hK E hFit base a q _ _ (cvqcPrivate8_packOutput_ready A d capacity hK E hFit base a q p)
      hx (cvqcPrivate8_packOutput_eval A d capacity hK E hFit base a q p) (cvqcPrivate8_packOutput_body A d capacity hK E hFit base a q p)⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestSourceEvalSerialization


set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open NativeEvalProgram NativeRoundSerializer UnaryTupleArithmetic

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

private theorem cvqcPrivate9_normalize_flatten {n : ℕ} (c : Layered n) : (singletonLayers c).flatten = c.flatten := by
  simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' c.flatten

def roundArgs (d : RoundBounds) : Fin 8 → ℕ :=
  ![d.pipeline.cap, d.pipeline.time, d.pipeline.data, d.pipeline.gates, d.pipeline.reports,
    d.packetLength, d.source.k, d.headerCode.length]

/-- Public unary bounds and the literal header needed to generate the physical
first response. The encrypted packet itself is supplied only during the round. -/
def serializationInput (d : RoundBounds) : Str := tup [input (roundArgs d), d.headerCode]

private theorem cvqcPrivate9_coreWidth_hasProgram :
    HasProgram (fun a : Fin 8 → ℕ => Padded.width A (a 0) (a 1) + NativeEvalProgram.width (a 2) (a 3) (a 4) + a 6) :=
  add (add (compilerWidth_hasProgram A (argument 0) (argument 1))
    (width_hasProgram (argument 2) (argument 3) (argument 4))) (argument 6)

private theorem cvqcPrivate9_first_input_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (input (roundArgs d)) = wireList (List.ofFn (d.packetWires A)) :=
  NativeDynamicWireList.wireList_polytime roundArgs (mul (constant 2) (argument 5))
    (fun d => d.packetWires A) (fun a => 2 * a 7 + a 8) (add (mul (constant 2) (argument 7)) (argument 8))
    (fun _ _ => rfl)

private theorem cvqcPrivate9_first_output_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (input (roundArgs d)) = wireList (List.ofFn (d.reportWires A)) := by
  let offset (a : Fin 9 → ℕ) := Padded.width A (a 0) (a 1)
  let gap (a : Fin 9 → ℕ) := NativeProgramCode.width (a 2) (a 3) - a 2
  let address (a : Fin 9 → ℕ) := offset a + (a 2 + a 8 + gap a)
  have hOffset : HasProgram offset := compilerWidth_hasProgram A (argument 0) (argument 1)
  have hGap : HasProgram gap := sub (programWidth_hasProgram (argument 2) (argument 3)) (argument 2)
  have hAddr : HasProgram address := add hOffset (add (add (argument 2) (argument 8)) hGap)
  refine NativeDynamicWireList.wireList_polytime roundArgs (argument 4) (fun d => d.reportWires A) address hAddr ?_
  intro d i
  change d.pipeline.compilerWidth A + (d.pipeline.data + i.val + (NativeProgramCode.width d.pipeline.data d.pipeline.gates - d.pipeline.data)) =
    d.pipeline.compilerWidth A + (if d.pipeline.data + i.val < d.pipeline.data then d.pipeline.data + i.val
      else d.pipeline.data + i.val + (NativeProgramCode.width d.pipeline.data d.pipeline.gates - d.pipeline.data))
  rw [if_neg (by omega)]

private theorem cvqcPrivate9_first_epr_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (input (roundArgs d)) = encCirc (singletonLayers (NativeEPR.circuit (d.eprWires A))) := by
  let p (a : Fin 9 → ℕ) := Padded.width A (a 0) (a 1)
  let interp (a : Fin 9 → ℕ) := NativeEvalProgram.width (a 2) (a 3) (a 4)
  have hp : HasProgram p := compilerWidth_hasProgram A (argument 0) (argument 1)
  have hi : HasProgram interp := width_hasProgram (argument 2) (argument 3) (argument 4)
  exact NativeEPR.circuit_polytime roundArgs (argument 6) (fun d => d.eprWires A)
    (fun a => p a + a 8) (fun a => p a + interp a + a 8)
    (add hp (argument 8)) (add (add hp hi) (argument 8)) (fun _ _ => rfl) (fun _ _ => rfl)

private theorem cvqcPrivate9_padded_size (bits : Str) : (padEnc bits).length = 2 * bits.length := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    change ([true, b] ++ padEnc rest).length = 2 * (b :: rest).length
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem cvqcPrivate9_header_mask_at (d : RoundBounds) (j : Fin (d.width A)) :
    xmask (List.ofFn (d.headerWires A)) (padEnc d.headerCode) j = (padEnc d.headerCode).getD j.val false := by
  rw [Padded.xmask_ofFn]
  by_cases h : j.val < 2 * d.headerCode.length
  · let i : Fin (2 * d.headerCode.length) := ⟨j.val, h⟩
    have hi : d.headerWires A i = j := Fin.ext rfl
    conv_lhs => rw [← hi]
    exact Steane.replaceBits_inside _ _ _ _
  · have hOut : ¬∃ i, d.headerWires A i = j := by
      rintro ⟨i, hi⟩
      have hv := congrArg Fin.val hi
      change i.val = j.val at hv
      have hI := i.isLt
      omega
    rw [Steane.replaceBits_outside _ _ _ _ hOut, List.getD_eq_default _ _ (by rw [cvqcPrivate9_padded_size]; omega)]

private theorem cvqcPrivate9_header_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f d.headerCode = encCirc (fixedReportCircuit (List.ofFn (d.headerWires A)) (padEnc d.headerCode)) := by
  obtain ⟨active, hActive, ha⟩ := NativeActiveWires.addresses_polytime
  obtain ⟨emitter, hEmit, he⟩ := NativeUnaryGateSerialization.circuit_polytime [[Instr.x 0]]
  let pad := StringTransducers.rewriteBits [] [] (fun b => [true, b])
  refine ⟨emitter ∘ active ∘ pad,
    hEmit.comp (hActive.comp (StringTransducers.rewriteBits_polytime ..)), fun d => ?_⟩
  let bits := padEnc d.headerCode
  let wires := (List.finRange (d.width A)).filter (xmask (List.ofFn (d.headerWires A)) bits)
  have hPad : pad d.headerCode = bits := by simp [pad, bits, StringTransducers.rewriteBits, padEnc]
  have hLen : bits.length ≤ d.width A := by
    change (padEnc d.headerCode).length ≤ d.width A
    rw [cvqcPrivate9_padded_size]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (d.headerWires A).injective
  have hw : wireList wires = tup ((NativeActiveWires.addresses bits).map unary) := by
    have hMask : xmask (List.ofFn (d.headerWires A)) bits = fun j => bits.getD j.val false :=
      funext (cvqcPrivate9_header_mask_at A d)
    have hL : wires.map Fin.val = NativeActiveWires.addresses bits := by
      rw [show wires = (List.finRange (d.width A)).filter (fun j => bits.getD j.val false) from
        congrArg (fun p => (List.finRange (d.width A)).filter p) hMask]
      change List.map Fin.val (List.filter ((fun j : ℕ => bits.getD j false) ∘ Fin.val)
        (List.finRange (d.width A))) = _
      rw [← List.filter_map, TicketRows.finRange_values, NativeActiveWires.filter_ambient _ _ hLen]
    rw [wireList, ← hL, List.map_map]
    rfl
  change emitter (active (pad d.headerCode)) = _
  rw [hPad, ha, ← hw, he, NativeUnaryGateSerialization.x_family]
  congr 1
  change singletonLayers ((wires.map Instr.x).map (fun g => [g])) = singletonLayers [wires.map Instr.x]
  have hEq : (wires.map Instr.x).map (fun g => [g]) = singletonLayers [wires.map Instr.x] := by
    simp only [singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hEq]
  exact congrArg (fun l => l.map (fun g => [g])) (cvqcPrivate9_normalize_flatten [wires.map Instr.x])

private theorem cvqcPrivate9_pipeline_embed_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (input (roundArgs d)) =
        encCirc (singletonLayers (Steane.embedCircuit (d.evalBank A) (d.pipeline.circuit A))) := by
  let fields (i : Fin 5) (a : Fin 8 → ℕ) := a (Fin.castLE (by decide : 5 ≤ 8) i)
  obtain ⟨args, hArgs, ha⟩ := repack_polytime fields (fun i => argument (Fin.castLE (by decide) i))
  obtain ⟨pipe, hPipe, hp⟩ := pipelineCircuit_polytime A
  obtain ⟨offset, hOffset, ho⟩ := offsetCircuit_polytime
  have hZero : PolyTimeComputable (fun _ : Str => unary 0) := by
    convert StringTransducers.rewriteBits_polytime [] [] (fun _ => []) using 1
    funext w
    simp [StringTransducers.rewriteBits, unary]
  refine ⟨fun w => offset (tup [unary 0, pipe (args w)]),
    hOffset.comp (hZero.tup2 (hPipe.comp hArgs)), fun d => ?_⟩
  have hA : args (input (roundArgs d)) = input (pipelineArgs d.pipeline) := by
    rw [ha]
    congr 1
    funext i
    fin_cases i <;> rfl
  change offset (tup [unary 0, pipe (args (input (roundArgs d)))]) = _
  rw [hA, hp]
  have hFit : 0 + d.pipeline.width A ≤ d.width A := by
    change 0 + d.pipeline.width A ≤ d.pipeline.width A + d.source.k
    rw [Nat.zero_add]
    exact Nat.le_add_right _ _
  have hOff := ho _ _ 0 hFit (singletonLayers (d.pipeline.circuit A))
  have hWire : wireOffset 0 hFit = d.evalBank A := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    exact Nat.zero_add i.val
  rw [hOff, hWire]
  have hEmb (c : Layered (d.pipeline.width A)) :
      (Steane.embedCircuit (d.evalBank A) c).flatten = c.flatten.map (Steane.embedInstr (d.evalBank A)) := by
    rw [Steane.embedCircuit, List.map_flatten]
  apply congrArg encCirc
  change (Steane.embedCircuit (d.evalBank A) (singletonLayers (d.pipeline.circuit A))).flatten.map
    (fun g => [g]) = (Steane.embedCircuit (d.evalBank A) (d.pipeline.circuit A)).flatten.map (fun g => [g])
  rw [hEmb, hEmb, cvqcPrivate9_normalize_flatten]

private theorem cvqcPrivate9_serializationFields_polytime :
    ∃ args code : Str → Str, PolyTimeComputable args ∧ PolyTimeComputable code ∧
      ∀ d : RoundBounds, args (serializationInput d) = input (roundArgs d) ∧
        code (serializationInput d) = d.headerCode := by
  obtain ⟨args, hArgs, ha⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨code, hCode, hc⟩ := TupleFieldEmitter.extractField_polytime 1
  refine ⟨args, code, hArgs, hCode, fun d => ⟨?_, ?_⟩⟩
  · simpa [serializationInput, tup] using ha [] rfl (input (roundArgs d)) (selfDelim d.headerCode)
  · simpa [serializationInput, tup] using hc [input (roundArgs d)] rfl d.headerCode []

theorem coreWidth_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (serializationInput d) = unary (d.width A) := by
  obtain ⟨args, _, hArgs, _, ha⟩ := cvqcPrivate9_serializationFields_polytime
  obtain ⟨size, hSize, hs⟩ := cvqcPrivate9_coreWidth_hasProgram A
  refine ⟨size ∘ args, hSize.comp hArgs, fun d => ?_⟩
  change size (args (serializationInput d)) = _
  rw [(ha d).1, hs]
  rfl

/-- The full first-round encoding is produced uniformly from the public
compiler bounds and literal source code, independently of the message. -/
theorem firstStep_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (serializationInput d) = roundCode (d.firstStep A) := by
  obtain ⟨args, code, hArgs, hCode, ha⟩ := cvqcPrivate9_serializationFields_polytime
  obtain ⟨ins, hIn, hi⟩ := cvqcPrivate9_first_input_polytime A
  obtain ⟨outs, hOut, ho⟩ := cvqcPrivate9_first_output_polytime A
  obtain ⟨bell, hBell, hb⟩ := cvqcPrivate9_first_epr_polytime A
  obtain ⟨head, hHead, hh⟩ := cvqcPrivate9_header_polytime A
  obtain ⟨pipe, hPipe, hp⟩ := cvqcPrivate9_pipeline_embed_polytime A
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  let parts := fun w => tup [head (code w), bell (args w), pipe (args w)]
  have hParts : PolyTimeComputable parts := by
    apply tuple_polytime [head ∘ code, bell ∘ args, pipe ∘ args]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact hHead.comp hCode
    · exact hBell.comp hArgs
    · exact hPipe.comp hArgs
  let build := fun w => tup [ins (args w), join (parts w), outs (args w)]
  have hBuild : PolyTimeComputable build := by
    apply tuple_polytime [ins ∘ args, join ∘ parts, outs ∘ args]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact hIn.comp hArgs
    · exact hJoin.comp hParts
    · exact hOut.comp hArgs
  refine ⟨build, hBuild, fun d => ?_⟩
  let a := fixedReportCircuit (List.ofFn (d.headerWires A)) (padEnc d.headerCode)
  let b := NativeEPR.circuit (d.eprWires A)
  let c := Steane.embedCircuit (d.evalBank A) (d.pipeline.circuit A)
  have hActual : parts (serializationInput d) = tup ([a, singletonLayers b, singletonLayers c].map encCirc) := by
    change tup [head (code (serializationInput d)), bell (args (serializationInput d)),
      pipe (args (serializationInput d))] = _
    rw [(ha d).1, (ha d).2, hh, hb, hp]
    rfl
  have hLayers : singletonLayers ([a, singletonLayers b, singletonLayers c].flatten) = (d.firstStep A).circ := by
    have hFlat : ([a, singletonLayers b, singletonLayers c].flatten).flatten = ((a ++ b) ++ c).flatten := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_append, cvqcPrivate9_normalize_flatten,
        List.append_assoc]
    exact congrArg (fun l => l.map (fun g => [g])) hFlat
  change tup [ins (args (serializationInput d)), join (parts (serializationInput d)),
    outs (args (serializationInput d))] = _
  rw [(ha d).1, hi, ho, hActual, hj, hLayers]
  rfl

/-- A uniformly serialized continuation on the shared core extends the honest
source first response to an actual published QPT prover schedule. -/
theorem isQPTProver_cons (family : ℕ → TargetCircuit → RoundBounds)
    (tail : (lam : ℕ) → (C : TargetCircuit) → List (RoundStep ((family lam C).width A)))
    (hFamily : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = serializationInput (family lam C))
    (hTail : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = tup ((tail lam C).map roundCode))
    (hValid : ∀ lam C, ∀ s ∈ tail lam C, s.inW.Nodup ∧ s.outW.Nodup ∧ ∀ l ∈ s.circ, LayerOk l) :
    IsQPTProver (fun lam C => ⟨(family lam C).width A, (family lam C).firstStep A :: tail lam C⟩) := by
  constructor
  · intro lam C s hs
    rcases List.mem_cons.mp hs with rfl | h
    · exact (family lam C).firstStep_valid A
    · exact hValid lam C s h
  · obtain ⟨familyCode, hFamilyCode, hf⟩ := hFamily
    obtain ⟨tailCode, hTailCode, ht⟩ := hTail
    obtain ⟨wide, hWide, hw⟩ := coreWidth_polytime A
    obtain ⟨first, hFirst, hs⟩ := firstStep_polytime A
    let steps := fun w => selfDelim (first (familyCode w)) ++ tailCode w
    have hSteps : PolyTimeComputable steps :=
      (StringTransducers.selfDelim_polytime.comp (hFirst.comp hFamilyCode)).append hTailCode
    refine ⟨fun w => tup [wide (familyCode w), steps w], (hWide.comp hFamilyCode).tup2 hSteps, ?_⟩
    intro lam C
    change tup [wide (familyCode (commonInput lam C)),
      selfDelim (first (familyCode (commonInput lam C))) ++ tailCode (commonInput lam C)] = _
    rw [hf, hw, hs, ht]
    rfl

end

end QSampVerif.HonestSourceEval

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNHonestSourceScore


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval
open scoped Matrix Classical

noncomputable section

/-- All literal non-CHSH source choices pass with certainty. Every CHSH
choice attains the same optimal success probability. -/
theorem idealSourceScore_pointwise (c : SourceTestCoins) :
    idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c) =
      if c.item = 4 then (1 / 2 : ℝ) + Real.sqrt 2 / 4 else 1 := by
  have hItem : c.item = 0 ∨ c.item = 1 ∨ c.item = 2 ∨ c.item = 3 ∨ c.item = 4 ∨ c.item = 5 := by omega
  rcases hItem with h | h | h | h | h | h
  · have he : sourceTrial c = cliffordGroup c := by simp [sourceTrial, cliffordTrial, h]
    simp [h]
    exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
      (idealCliffordGroup_perfect c) he.symm (cliffordTrial_withinFrame c)
  · simpa [h] using sourceTrial_bell_ideal c h
  · simpa [h] using sourceTrial_sign_ideal c h
  · simpa [h] using sourceTrial_mixed3_ideal c h
  · simpa [h] using sourceTrial_chsh_ideal c h
  · simpa [h] using sourceTrial_mixed5_ideal c h

/-- The expected score of the concrete honest native strategy under the
exact uniform sampler of Protocol 11. -/
theorem idealSourceScore_mean :
    (Fintype.card SourceTestCoins : ℝ)⁻¹ *
      (∑ c : SourceTestCoins, idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c)) =
      (22 + Real.sqrt 2) / 24 := by
  let f (i : Fin 6) (_x _y : Bool) : ℝ :=
    if i = 4 then 1 / 2 + Real.sqrt 2 / 4 else 1
  simp_rw [idealSourceScore_pointwise]
  change (Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins, f c.item c.pairing c.component) = _
  rw [cliffordMainCoins_mean f, Fin.sum_univ_six]
  simp [f]
  ring

/-- A uniform per-trial implementation error transfers to the same additive
error in the full Clifford test. -/
theorem sourceScore_mean_close (score : SourceTestCoins → ℝ) (ε : ℝ)
    (hClose : ∀ c, |score c - idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c)| ≤ ε) :
    |(Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins, score c) -
      (22 + Real.sqrt 2) / 24| ≤ ε := by
  let card := (Fintype.card SourceTestCoins : ℝ)
  have hcard : 0 < card := by
    dsimp only [card]
    rw [← sourceCoinCount_eq_card]
    exact_mod_cast sourceCoinCount_pos
  rw [← idealSourceScore_mean, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard.le)]
  calc
    _ ≤ card⁻¹ * ∑ c : SourceTestCoins,
        |score c - idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c)| := by
      apply mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (inv_nonneg.mpr hcard.le)
    _ ≤ card⁻¹ * ∑ _c : SourceTestCoins, ε :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hClose c) (inv_nonneg.mpr hcard.le)
    _ = ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change card⁻¹ * (card * ε) = ε
      rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]

/-- Honest CQ evaluation in the source experiment attains the ideal full
Clifford-test score up to the stated QFHE correctness error. -/
theorem realSourceScore_mean_close (S : QFHEScheme) (κ L : ℕ) (σ ε : ℝ)
    (hCorrect : S.CorrectWithin κ L σ ε) (hDepth : depth sourceCircuit.circ ≤ L)
    (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    |(Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins,
      S.realTest κ L sourceCircuit ((sourceTrial c).first.fixedCode (Question.frameWidth 9))
        (sourceEPR 11) (sourceReferenceEffect (sourceTrial c) (cliffordTrial_withinFrame c))) -
      (22 + Real.sqrt 2) / 24| ≤ ε := by
  apply sourceScore_mean_close
  intro c
  exact sourceRealTest_close S κ L σ ε hCorrect hDepth hSize (sourceTrial c) (cliffordTrial_withinFrame c)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNMeasuredProjectorTransfer


set_option autoImplicit false
set_option maxRecDepth 1400

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem controlProjection_missing_weight {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℂ) (b : Bool) (z : I → ℂ) :
    4 * bornWeight ((1 - controlProjection T b) *ᵥ z) = bornWeight (T *ᵥ z - answerSign b • z) := by
  have h₂ (u : I → ℂ) : bornWeight ((2 : ℂ) • u) = 4 * bornWeight u := by
    have hReal : Complex.ofReal (Real.sqrt 4) = 2 := by norm_num
    rw [← hReal, bornWeight_scaleSqrt 4 (by norm_num)]
  have he : (2 : ℂ) • ((1 - controlProjection T b) *ᵥ z) =
      answerSign (!b) • (T *ᵥ z - answerSign b • z) := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, controlProjection, Matrix.smul_mulVec, Matrix.add_mulVec]
    cases b <;> simp only [answerSign, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      one_smul, neg_one_smul] <;> module
  rw [← h₂, he, bornWeight_answerSign]

/-- Transfer the checked records of a verifier comparison through the
rectangular intertwiner on the actual encrypted question. -/
theorem sourceMeasuredProjection_missing_restricted_le {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n) (prep : Layered n) (q : Question 9)
    (msg : Str) (read : Str → Bool) (T : Matrix I I ℂ) (V : Matrix I (Qubits n) ℂ) (hV : Vᴴ *ₘ V = 1)
    (label keep : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length → Bool)
    (rigidity disagreement : ℝ)
    (hRigid : refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ B.responseSign msg read - T *ₘ V) ≤ rigidity)
    (hDisagree :
      let ℓ := Question.frameWidth 9
      let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
      (∑ r, if keep r then bornWeight ((1 - B.responseEffect msg (fun z => decide (read z = label r))) *ᵥ φ r) else 0) ≤ disagreement) :
    let ℓ := Question.frameWidth 9
    let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
    (∑ r, if keep r then bornWeight (((1 - controlProjection T (label r)) *ₘ V) *ᵥ φ r) else 0) ≤ rigidity / 2 + 2 * disagreement := by
  let ℓ := Question.frameWidth 9
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
  let U := B.responseSign msg read
  let D := V *ₘ U - T *ₘ V
  let e (r : R) := bornWeight ((1 - B.responseEffect msg (fun z => decide (read z = label r))) *ᵥ φ r)
  let z (r : R) := V *ᵥ φ r
  let w (r : R) := bornWeight (((1 - controlProjection T (label r)) *ₘ V) *ᵥ φ r)
  have hLocal (r : R) : 4 * w r ≤ 2 * bornWeight (D *ᵥ φ r) + 8 * e r := by
    have hEq : T *ᵥ z r - answerSign (label r) • z r =
        V *ᵥ (U *ᵥ φ r - answerSign (label r) • φ r) - D *ᵥ φ r := by
      simp only [z, D, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
      abel
    change 4 * bornWeight (((1 - controlProjection T (label r)) *ₘ V) *ᵥ φ r) ≤ _
    rw [← Matrix.mulVec_mulVec, controlProjection_missing_weight, hEq]
    have ht := bornWeight_sub_le (V *ᵥ (U *ᵥ φ r - answerSign (label r) • φ r)) (D *ᵥ φ r)
    rw [bornWeight_isometry V hV] at ht
    have hd : bornWeight (U *ᵥ φ r - answerSign (label r) • φ r) = 4 * e r :=
      B.responseSign_bit_branch_defect msg (label r) read (φ r)
    linarith only [ht, hd]
  have hRestricted (r : R) : 4 * (if keep r then w r else 0) ≤
      2 * bornWeight (D *ᵥ φ r) + 8 * (if keep r then e r else 0) := by
    cases hKeep : keep r
    · simp only [hKeep, Bool.false_eq_true, if_false, mul_zero, add_zero]
      unfold bornWeight
      positivity
    · simpa only [hKeep, if_true] using hLocal r
  have hSum := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hRestricted r
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  have hD : (∑ r : R, bornWeight (D *ᵥ φ r)) ≤ rigidity := by
    change refMass (sourceQuestionDensity S κ L first prep q) D ≤ rigidity at hRigid
    exact (le_of_eq (sourceQuestionDensity_mass S κ L first prep q D).symm).trans hRigid
  have he : (∑ r : R, if keep r then e r else 0) ≤ disagreement := hDisagree
  change (∑ r : R, if keep r then w r else 0) ≤ _
  linarith only [hSum, hD, he]

theorem sourceMeasuredProjection_missing_le {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n) (prep : Layered n) (q : Question 9)
    (msg : Str) (read : Str → Bool) (T : Matrix I I ℂ) (V : Matrix I (Qubits n) ℂ) (hV : Vᴴ *ₘ V = 1)
    (label : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length → Bool)
    (rigidity disagreement : ℝ)
    (hRigid : refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ B.responseSign msg read - T *ₘ V) ≤ rigidity)
    (hDisagree :
      let ℓ := Question.frameWidth 9
      let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
      (∑ r, bornWeight ((1 - B.responseEffect msg (fun z => decide (read z = label r))) *ᵥ φ r)) ≤ disagreement) :
    let ℓ := Question.frameWidth 9
    let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
    (∑ r, bornWeight (((1 - controlProjection T (label r)) *ₘ V) *ᵥ φ r)) ≤ rigidity / 2 + 2 * disagreement := by
  simpa only [if_true] using sourceMeasuredProjection_missing_restricted_le S κ L first B prep q msg read T V hV label
    (fun _ => true) rigidity disagreement hRigid (by simpa only [if_true] using hDisagree)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNParityWordStability


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable def parityWordLoss (bits : ℕ) (ε η : ℝ) (count : ℕ) : ℝ :=
  (4 : ℝ)^count * (pureRigidityLoss bits ε η + (32 * sourceLocalLoss bits ε η + 12 * η))

/-- The measured word and its group product have both the necessary
operator approximation and the right-multiplication estimate. -/
theorem testedParityWord_bounds_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (xs : List TestedParity) (hLen : xs.length ≤ 5) :
    let f := compiledPauliMatrix B j
    let E := sourceQuestionError S κ L first prep q
    let g := testedParityGroupProduct xs
    let P := largeParityProduct B (xs.map TestedParity.factor)
    let loss := parityWordLoss bits ε η xs.length
    E (f g - P) ≤ loss ∧ (∀ h, E (f h * f g - f (h * g)) ≤ 4 * loss) := by
  let f := compiledPauliMatrix B j
  let E := sourceQuestionError S κ L first prep q
  let g := testedParityGroupProduct xs
  let P := largeParityProduct B (xs.map TestedParity.factor)
  let loss := parityWordLoss bits ε η xs.length
  have hProd (h : ExtendedPauli 9) : E (f h * P - f (h * g)) ≤ loss :=
    testedParityProduct_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb
      wire hOut q hFit j h xs hLen
  have hNeg (D : Matrix (Qubits n) (Qubits n) ℂ) : E (-D) = E D := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q D true
  have hApp : E (f g - P) ≤ loss := by
    have h := hProd 1
    have hOne : f 1 = 1 := compiledPauliMatrix_one B j
    rw [hOne, Matrix.one_mul, one_mul] at h
    rwa [← neg_sub P (f g), hNeg]
  refine ⟨hApp, fun h => ?_⟩
  let D := f h * (f g - P)
  let A := f h * P - f (h * g)
  have hEq : f h * f g - f (h * g) = D + A := by unfold D A; simp only [Matrix.mul_sub]; abel
  have hD : E D = E (f g - P) := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ (compiledPauliMatrix_isometry B j h)
  have ht : E (D + A) ≤ 2 * E D + 2 * E A := sourceQuestionError_add_le _ _ _ _ _ _ _ _
  have hA : E A ≤ loss := hProd h
  change E (f h * f g - f (h * g)) ≤ 4 * loss
  rw [hEq]
  linarith only [ht, hD, hApp, hA]

end QSampVerif.HNTest

end


