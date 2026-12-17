-- Prove2me | Definitions.hex_12.hex_82.Def_CVQC_StatePreparation_741e5453ea
-- name    : CVQC_StatePreparation_741e5453ea
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T00:54:43.458576+00:00
-- url     : https://prove2.me/theorems/1282cf48-9989-5993-b20e-a2983b1aebe2
-- title:
--   HN Source Preparation Effects
-- statement:
--   - **HN Source Preparation Effects.** The probability of a reference effect on an unnormalized density.
--   - **RSP Honest Tag Bell.** A unit vector representing the exact one-qubit state of a source label.
--   - **HN Source Preparation Correctness.** Test the decoded first response and a designated ordered register of the actual prover immediately after preparation.
--   - **RSP Honest Tag Placement.** The actual replay never retains the same physical attempt twice.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNSourcePreparationEffects](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourcePreparationEffects.lean), [Lem_QSampVerif_RSPHonestTagBell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestTagBell.lean), [Lem_QSampVerif_HNSourcePreparationCorrectness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourcePreparationCorrectness.lean), [Lem_QSampVerif_RSPHonestTagPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestTagPlacement.lean), [Lem_QSampVerif_HNSourceBankPreparationTest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceBankPreparationTest.lean), [Lem_QSampVerif_RSPHonestTagProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestTagProduct.lean), [Lem_QSampVerif_RSPTagPortCompiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagPortCompiler.lean), [Lem_QSampVerif_HNSourceUniformCompleteness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceUniformCompleteness.lean), [Lem_QSampVerif_RSPHonestTagCompleteness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestTagCompleteness.lean), [Lem_QSampVerif_RSPTagProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagProgram.lean), [Lem_QSampVerif_RSPTagRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagRuntime.lean), [Lem_QSampVerif_RSPTagRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagRound.lean), [Lem_QSampVerif_RSPTagRoundSerialization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagRoundSerialization.lean), [Lem_QSampVerif_RSPTagResources](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagResources.lean), [Lem_QSampVerif_RSPInitialPad](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPInitialPad.lean), [Lem_QSampVerif_RSPMessageCap](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMessageCap.lean), [Lem_QSampVerif_RSPComputationLabelRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPComputationLabelRuntime.lean), [Lem_QSampVerif_RSPInitialPadProjectors](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPInitialPadProjectors.lean), [Lem_QSampVerif_RSPTagLabelRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagLabelRuntime.lean), [Lem_QSampVerif_RSPRetainedRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedRows.lean), [Lem_QSampVerif_RSPTagEdgeRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagEdgeRuntime.lean), [Lem_QSampVerif_RSPTagTablePredicate](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagTablePredicate.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourcePreparationEffects.lean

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

import Definitions.hex_e5.hex_df.Def_CVQC_StatePreparation_fc0af10d2e
import Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_ad.hex_c3.Def_CVQC_StatePreparation_90e5426f26
import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_4d.hex_b9.Def_CVQC_StatePreparation_c577613c51
import Definitions.hex_bd.hex_63.Def_CVQC_StatePreparation_6d29aad93b
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourcePreparationEffects


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeProgramEncoding
open scoped Classical Matrix ComplexOrder

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The probability of a reference effect on an unnormalized density. -/
def referenceScore {k : ℕ} (D M : Matrix (Qubits k) (Qubits k) ℂ) : ℝ :=
  (Matrix.trace (M * D)).re

private theorem cvqcPrivate1_trace_slices {I R : Type*} [Fintype I] [Fintype R] (φ : I × R → ℂ)
    (M : Matrix R R ℂ) :
    Matrix.trace (M * (Matrix.of fun u v => ∑ s : I, φ (s, u) * star (φ (s, v)))) =
      ∑ s : I, ∑ u : R, ∑ v : R, star (φ (s, u)) * M u v * φ (s, v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext u
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem referenceScore_evalMarginal {n k : ℕ} (ψ : JVec n k) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    referenceScore (evalReferenceMarginal ψ) M = expR ψ M := by
  exact congrArg Complex.re (cvqcPrivate1_trace_slices ψ M)

private theorem cvqcPrivate1_referenceScore_quadratic {n k : ℕ} (w : Fin k ↪ Fin n) (ψ : QState n)
    (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let e := wireSubsetBasisEquiv w
    referenceScore (referenceMarginal w (Matrix.vecMulVec ψ (star ψ))) M =
      ∑ s, (star (fun u => ψ (e.symm (u, s))) ⬝ᵥ (M *ᵥ fun u => ψ (e.symm (u, s)))).re := by
  let e := wireSubsetBasisEquiv w
  let φ (p : ({i : Fin n // i ∉ Set.range w} → Bool) × Qubits k) := ψ (e.symm (p.2, p.1))
  unfold referenceScore referenceMarginal
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  change (Matrix.trace (M * (Matrix.of fun u v => ∑ s, φ (s, u) * star (φ (s, v))))).re = _
  rw [cvqcPrivate1_trace_slices φ M]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc, Complex.re_sum]
  rfl

private theorem cvqcPrivate1_referenceScore_mass {n k : ℕ} (w : Fin k ↪ Fin n) (ψ : QState n) :
    referenceScore (referenceMarginal w (Matrix.vecMulVec ψ (star ψ))) 1 = bornWeight ψ := by
  let e := wireSubsetBasisEquiv w
  rw [cvqcPrivate1_referenceScore_quadratic]
  simp_rw [Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  have hTerm (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
  simp only [hTerm]
  unfold bornWeight
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun p => ‖ψ (e.symm p)‖ ^ 2)).symm.trans
    (e.symm.sum_comp (fun x => ‖ψ x‖ ^ 2))

theorem referenceScore_bounds {n k : ℕ} (w : Fin k ↪ Fin n) (ψ : QState n)
    (M : Matrix (Qubits k) (Qubits k) ℂ) (hM : M.PosSemidef ∧ (1 - M).PosSemidef) :
    let D := referenceMarginal w (Matrix.vecMulVec ψ (star ψ))
    0 ≤ referenceScore D M ∧ referenceScore D M ≤ bornWeight ψ := by
  let D := referenceMarginal w (Matrix.vecMulVec ψ (star ψ))
  have hNonnegative (P : Matrix (Qubits k) (Qubits k) ℂ) (hP : P.PosSemidef) : 0 ≤ referenceScore D P := by
    rw [show referenceScore D P = _ from cvqcPrivate1_referenceScore_quadratic w ψ P]
    exact Finset.sum_nonneg fun _ _ => Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg _) |>.1
  refine ⟨hNonnegative M hM.1, ?_⟩
  have hb := hNonnegative (1 - M) hM.2
  have he : referenceScore D (1 - M) = referenceScore D 1 - referenceScore D M := by
    simp only [referenceScore, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [he, show referenceScore D 1 = bornWeight ψ from cvqcPrivate1_referenceScore_mass w ψ] at hb
  exact sub_nonneg.mp hb

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- Execute only the first exchange and evaluate a bounded test on the
decoded label and retained reference register. -/
def sourcePreparationPacketTest (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (decode : Str → Str) (M : Str → Matrix (Qubits d.source.k) (Qubits d.source.k) ℂ) : ℝ :=
  ∑ a : Qubits (attachedFirst A d capacity).outW.length,
    let ψ := afterFirstReport A d capacity packet a
    referenceScore (referenceMarginal (attachedReference A d capacity) (Matrix.vecMulVec ψ (star ψ)))
      (M (decode (List.ofFn a)))

theorem sourcePreparationPacketTest_bounds (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (decode : Str → Str) (M : Str → Matrix (Qubits d.source.k) (Qubits d.source.k) ℂ)
    (hM : ∀ y, (M y).PosSemidef ∧ (1 - M y).PosSemidef) :
    0 ≤ sourcePreparationPacketTest A d capacity packet decode M ∧
      sourcePreparationPacketTest A d capacity packet decode M ≤ 1 := by
  let P := attachedFirst A d capacity
  let v := runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (scheduleWidth A d capacity)))
  unfold sourcePreparationPacketTest
  constructor
  · exact Finset.sum_nonneg fun a _ => (referenceScore_bounds _ _ _ (hM _)).1
  · calc
      _ ≤ ∑ a : Qubits P.outW.length, bornWeight (project P.outW a v) :=
        Finset.sum_le_sum fun a _ => (referenceScore_bounds _ _ _ (hM _)).2
      _ = _ := by
        rw [bornWeight_sum_project, show bornWeight v = _ from runLayered_preserves_born_weight ..]
        change bornWeight (loadX P.inW (padEnc packet) (zeroState (scheduleWidth A d capacity))) = 1
        rw [bornWeight_loadX, bornWeight_zeroState]


/-- On every sufficiently wide Eval result, the bounded test on the actual
retained physical reference computes the original CQ correctness test. -/
theorem sourcePreparationPacket_eq {f : Str → Str} (compiler : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ k, Fintype (compiler.tm.Γ k)]
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (S : QFHEScheme) (sk ek ct : Str) (M : Str → Matrix (Qubits 11) (Qubits 11) ℂ)
    (hPacket : (tup [ek, ct]).length ≤ packetSize)
    (hData : (S.eval ek sourceCircuit.code ct).N ≤ data)
    (hAux : 11 ≤ (S.eval ek sourceCircuit.code ct).N)
    (hGates : (S.eval ek sourceCircuit.code ct).circ.flatten.length ≤ gates)
    (hReports : (S.eval ek sourceCircuit.code ct).outW.length ≤ reports)
    (hRaw : f (compilerInput data gates reports sourceCircuit ek ct) =
      rawEvalProgram data gates reports (S.eval ek sourceCircuit.code ct) hData) :
    let A := compiler.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds compiler
    let packet := tup [ek, ct]
    sourcePreparationPacketTest A d questionCap packet (decodeFirstReply S sk sourceCircuit.code packet) M =
      evalTest S (S.eval ek sourceCircuit.code ct) 11 (sourceEPR 11) sk M := by
  let A := compiler.toTM2ComputableAux
  let D := sourcePublic packetSize data gates reports hFit
  let d := D.bounds compiler
  let packet := tup [ek, ct]
  let E := S.eval ek sourceCircuit.code ct
  let φ := liftRun E.circ (initEval E 11 (sourceEPR 11))
  let decode (a : Str) := S.dec sk (a.take E.outW.length)
  have hRuntime := D.compiler_fits compiler packet hPacket
  have hCompiled : f (d.headerCode ++ packet) = rawEvalProgram data gates reports E hData := hRaw
  obtain ⟨base, hFirst⟩ := firstStep_eval_factor compiler d packet hPacket hRuntime.1 hRuntime.2
    E hData hAux hGates hCompiled
  let term (a : Qubits (attachedFirst A d questionCap).outW.length) :=
    let ψ := afterFirstReport A d questionCap packet a
    referenceScore (referenceMarginal (attachedReference A d questionCap) (Matrix.vecMulVec ψ (star ψ)))
      (M (decodeFirstReply S sk sourceCircuit.code packet (List.ofFn a)))
  let test (a : Qubits reports) := expR (paddedProject E hReports a φ) (M (decode (List.ofFn a)))
  have hTerm (a : Qubits (attachedFirst A d questionCap).outW.length) :
      term a = test (firstReportEquiv A d questionCap a) := by
    have hCipher : decodeFirstReply S sk sourceCircuit.code packet (List.ofFn a) =
        decode (List.ofFn (firstReportEquiv A d questionCap a)) := by
      rw [show packet = tup [ek, ct] from rfl, decodeFirstReply_tup, firstReportEquiv_list]
      rfl
    unfold term test
    rw [hCipher]
    let H : Matrix (Qubits d.source.k) (Qubits d.source.k) ℂ :=
      M (decode (List.ofFn (firstReportEquiv A d questionCap a)))
    have hm := afterFirstReport_referenceMarginal A d questionCap packet E hData hReports base φ hFirst a
    exact (congrArg (fun D => referenceScore D H) hm).trans (referenceScore_evalMarginal _ H)
  change ∑ a, term a = _
  simp_rw [hTerm]
  rw [(firstReportEquiv A d questionCap).sum_comp test]
  exact padded_evalTest S E hReports (sourceEPR 11) sk M

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestTagBell


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- A unit vector representing the exact one-qubit state of a source label. -/
def sourceTagAmplitude (lab : Axis × Bool) : Bool → ℂ :=
  star (bobLocalMeasurement lab.1 lab.2)

theorem sourceTagAmplitude_density (lab : Axis × Bool) :
    Matrix.vecMulVec (sourceTagAmplitude lab) (star (sourceTagAmplitude lab)) = sourceTagState lab := by
  obtain ⟨w, b⟩ := lab
  rw [sourceTagAmplitude, star_star]
  exact bobLocalMeasurement_dyad w b

/-- The exact native Bell amplitude. The outcomes are ordered XX, then ZZ. -/
def tagBellAmplitude (left right : Axis × Bool) (rawX rawZ : Bool) : ℂ :=
  ∑ u : Bool, hMat rawX u * sourceTagAmplitude left u * sourceTagAmplitude right (xor rawZ u)

private theorem cvqcPrivate2_tagBellAmplitude_eq (left right : Axis × Bool) (rawX rawZ : Bool) :
    tagBellAmplitude left right rawX rawZ =
      star (bellPairOverlap rawX rawZ left.1 right.1 left.2 right.2) := by
  have hH (x y : Bool) : star (hMat x y) = hMat x y := by
    cases x <;> cases y <;> simp [hMat]
  rw [tagBellAmplitude, bellPairOverlap, star_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [star_mul, star_mul, hH]
  simp only [sourceTagAmplitude, Pi.star_apply]
  ring

/-- The local Bell instrument gives zero weight to every rejected pair of
reports on the corresponding independently prepared source tags. -/
theorem tagBellAmplitude_rejected_zero (left right : Axis × Bool) (rawX rawZ : Bool)
    (h : rspTagEdgeAccepted left right rawX rawZ = false) :
    tagBellAmplitude left right rawX rawZ = 0 := by
  obtain ⟨w, a⟩ := left
  obtain ⟨v, b⟩ := right
  have hEq : w = v := by
    by_contra hne
    have ht := rspTagEdgeAccepted_mixed (w, a) (v, b) rawX rawZ hne
    rw [ht] at h
    contradiction
  subst v
  rw [cvqcPrivate2_tagBellAmplitude_eq]
  have hReject : ¬ ((w = X → xor a b = rawX) ∧ (w = Y → xor a b = !(xor rawX rawZ)) ∧
      (w = Z → xor a b = rawZ)) := by
    intro hp
    have he := (rspTagEdgeAccepted_equal w a b rawX rawZ).mpr hp
    rw [he] at h
    contradiction
  have hZero : bellPairOverlap rawX rawZ w w a b = 0 := by
    fin_cases w
    · apply bellPairOverlap_X_zero
      intro hb
      apply hReject
      exact ⟨fun _ => hb, fun h => (by decide : X ≠ Y) h |>.elim, fun h => (by decide : X ≠ Z) h |>.elim⟩
    · apply bellPairOverlap_Y_zero
      intro hb
      apply hReject
      exact ⟨fun h => (by decide : Y ≠ X) h |>.elim, fun _ => hb, fun h => (by decide : Y ≠ Z) h |>.elim⟩
    · apply bellPairOverlap_Z_zero
      intro hb
      apply hReject
      exact ⟨fun h => (by decide : Z ≠ X) h |>.elim, fun h => (by decide : Z ≠ Y) h |>.elim, fun _ => hb⟩
    · exact (hReject ⟨fun h => (by decide : F ≠ X) h |>.elim, fun h => (by decide : F ≠ Y) h |>.elim,
          fun h => (by decide : F ≠ Z) h |>.elim⟩).elim
    · exact (hReject ⟨fun h => (by decide : G ≠ X) h |>.elim, fun h => (by decide : G ≠ Y) h |>.elim,
          fun h => (by decide : G ≠ Z) h |>.elim⟩).elim
  rw [hZero, star_zero]

/-- The two selected bits of the input are the source tag product, with any
unmeasured remainder carried as an unchanged factor. -/
theorem tagBellWord_on_factors {n : ℕ} (a b : Fin n) (hab : a ≠ b) (left right : Axis × Bool)
    (rest : QState n)
    (hRest : ∀ x u v, rest (Function.update (Function.update x a u) b v) = rest x)
    (x : Qubits n) :
    runLayer (pairBellWord a b hab)
      (fun y => sourceTagAmplitude left (y a) * sourceTagAmplitude right (y b) * rest y) x =
        tagBellAmplitude left right (x a) (x b) * rest x := by
  rw [pairBellWord_run]
  unfold pairBellAmplitude tagBellAmplitude
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  dsimp only
  rw [Function.update_of_ne hab, Function.update_self, Function.update_self, hRest]
  ring

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourcePreparationCorrectness


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval
open scoped Classical Matrix ComplexOrder

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private def cvqcPrivate3_sourceCoinMean {g e : ℕ} (F : Qubits g → Qubits e → ℝ) : ℝ :=
  ((2 : ℝ) ^ g)⁻¹ * ∑ a, ((2 : ℝ) ^ e)⁻¹ * ∑ b, F a b

private theorem cvqcPrivate3_sourceCoinMean_mono {g e : ℕ} {F G : Qubits g → Qubits e → ℝ} (h : ∀ a b, F a b ≤ G a b) :
    cvqcPrivate3_sourceCoinMean F ≤ cvqcPrivate3_sourceCoinMean G := by
  unfold cvqcPrivate3_sourceCoinMean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => h a b) (by positivity)

private theorem cvqcPrivate3_sourceCoinMean_sub {g e : ℕ} (F G : Qubits g → Qubits e → ℝ) :
    cvqcPrivate3_sourceCoinMean F - cvqcPrivate3_sourceCoinMean G = cvqcPrivate3_sourceCoinMean (fun a b => F a b - G a b) := by
  simp [cvqcPrivate3_sourceCoinMean, Finset.sum_sub_distrib, mul_sub]

private theorem cvqcPrivate3_sourceCoinMean_zero (g e : ℕ) : cvqcPrivate3_sourceCoinMean (fun (_ : Qubits g) (_ : Qubits e) => 0) = 0 := by
  simp [cvqcPrivate3_sourceCoinMean]

variable {S : QFHEScheme} {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- Test the decoded first response and a designated ordered register of the
actual prover immediately after preparation. -/
def firstPreparationEffectTest {n k : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin k ↪ Fin n) (code x : Str) (test : Str → Matrix (Qubits k) (Qubits k) ℂ) : ℝ :=
  cvqcPrivate3_sourceCoinMean (g := S.genCoins κ L) (e := S.encCoins κ x.length) fun g e =>
    let key := S.gen κ L (List.ofFn g)
    let ct := S.enc κ key.1 x (List.ofFn e)
    let packet := tup [key.2, ct]
    let ψ := runLayered first.circ (loadX first.inW (padEnc packet) (zeroState n))
    ∑ a : Qubits first.outW.length,
      let φ := project first.outW a ψ
      referenceScore (referenceMarginal ref (Matrix.vecMulVec φ (star φ)))
        (test (decodeFirstReply S key.1 code packet (List.ofFn a)))

/-- The source preparation test on the actual physical first response, averaged
over fresh keys and ciphertext coins. The second circuit is unused. -/
def sourcePreparationTest (S : QFHEScheme) (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (x : Str) (test : Str → Matrix (Qubits 11) (Qubits 11) ℂ) : ℝ :=
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  firstPreparationEffectTest S κ L (attachedFirst A d questionCap) (attachedReference A d questionCap)
    sourceCircuit.code x test

/-- Arbitrary tests of the decoded preparation and retained reference are
correct up to the stated QFHE error. The extra upper-side error is the
possible mass of undersized Eval results, which is itself at most ε. -/
theorem sourcePreparationTest_correct (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (x : Str) (hx : x.length = Question.frameWidth 9)
    (test : Str → Matrix (Qubits 11) (Qubits 11) ℂ)
    (hTest : ∀ y, (test y).PosSemidef ∧ (1 - test y).PosSemidef) :
    let ideal := idealTest sourceCircuit x (sourceEPR sourceCircuit.k) test
    let physical := sourcePreparationTest M S κ L packetSize data gates reports hFit x test
    ideal - ε ≤ physical ∧ physical ≤ ideal + 2 * ε := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let C := sourceCircuit
  let key (g : Qubits (S.genCoins κ L)) := S.gen κ L (List.ofFn g)
  let ct (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)) := S.enc κ (key g).1 x (List.ofFn e)
  let E (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)) := S.eval (key g).2 C.code (ct g e)
  let phys (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)) : ℝ :=
    let packet := tup [(key g).2, ct g e]
    sourcePreparationPacketTest A d questionCap packet (decodeFirstReply S (key g).1 C.code packet) test
  let exactTest (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)) : ℝ :=
    evalTest S (E g e) 11 (sourceEPR 11) (key g).1 test
  let bad (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)) : ℝ :=
    if (E g e).N < 11 then 1 else 0
  have hEach (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ x.length)) :
      0 ≤ phys g e - exactTest g e ∧ phys g e - exactTest g e ≤ bad g e := by
    obtain ⟨hp, hn, hg, hr⟩ := hPackets x hx g e
    by_cases hAux : 11 ≤ (E g e).N
    · have hRaw := hCompiler data gates reports (key g).2 (ct g e) hAux hn hg hr
      have he : phys g e = exactTest g e :=
        sourcePreparationPacket_eq M packetSize data gates reports hFit S (key g).1 (key g).2
          (ct g e) test hp hn hAux hg hr hRaw
      rw [he, sub_self]
      exact ⟨le_rfl, by simp [bad, Nat.not_lt_of_ge hAux]⟩
    · have hSmall := Nat.lt_of_not_ge hAux
      have hz : exactTest g e = 0 := sourceEvalTest_undersized S (E g e) (key g).1 test hSmall
      have hBad : bad g e = 1 := if_pos hSmall
      rw [hz, sub_zero, hBad]
      exact sourcePreparationPacketTest_bounds A d questionCap _ _ _ hTest
  have hDiff : 0 ≤ cvqcPrivate3_sourceCoinMean phys - cvqcPrivate3_sourceCoinMean exactTest ∧
      cvqcPrivate3_sourceCoinMean phys - cvqcPrivate3_sourceCoinMean exactTest ≤ cvqcPrivate3_sourceCoinMean bad := by
    rw [cvqcPrivate3_sourceCoinMean_sub]
    exact ⟨(cvqcPrivate3_sourceCoinMean_zero _ _).symm.trans_le (cvqcPrivate3_sourceCoinMean_mono fun g e => (hEach g e).1),
      cvqcPrivate3_sourceCoinMean_mono fun g e => (hEach g e).2⟩
  have hLen : x.length = C.inW.length := by
    change x.length = sourceCircuit.inW.length
    rw [hx, show sourceCircuit.inW.length = Question.frameWidth 9 from aliceCircuit_input_length ..]
  have hb : cvqcPrivate3_sourceCoinMean bad ≤ ε :=
    hCorrect.undersized_probability_le C sourceCircuit_valid hDepth hSize x hLen
  have hIdeal :
      |cvqcPrivate3_sourceCoinMean exactTest - idealTest C x (sourceEPR C.k) test| ≤ ε :=
    hCorrect C sourceCircuit_valid hDepth hSize x hLen 11 (sourceEPR C.k)
      (sourceEPR_normalized 11) test hTest
  change idealTest C x (sourceEPR C.k) test - ε ≤ cvqcPrivate3_sourceCoinMean phys ∧
    cvqcPrivate3_sourceCoinMean phys ≤ idealTest C x (sourceEPR C.k) test + 2 * ε
  have he := abs_le.mp hIdeal
  constructor <;> linarith [hDiff.1, hDiff.2, he.1, he.2]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestTagPlacement


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity

private theorem cvqcPrivate4_retained_empty :
    (∀ p ∈ RSPAttemptLog.empty.retained, p.attempt < RSPAttemptLog.empty.attempts) ∧
      (RSPAttemptLog.empty.retained.map RSPRetainedPreparation.attempt).Nodup := by
  simp [RSPAttemptLog.empty]

private theorem cvqcPrivate4_retention_record (K : ℕ) (log : RSPAttemptLog) (A : RSPAttemptRequest) (decoded second : Str)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let out := rspRecordAttempt K log A decoded second
    (∀ p ∈ out.retained, p.attempt < out.attempts) ∧
      (out.retained.map RSPRetainedPreparation.attempt).Nodup := by
  cases A with
  | test trial =>
    exact ⟨fun p hp => (hb p hp).trans (Nat.lt_succ_self _), hn⟩
  | prepare axes =>
    dsimp only [rspRecordAttempt]
    split
    · constructor
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Nat.lt_succ_self _
        · exact (hb p hp).trans (Nat.lt_succ_self _)
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hn⟩
        rintro h
        obtain ⟨p, hp, he⟩ := List.mem_map.mp h
        exact (Nat.ne_of_lt (hb p hp)) he
    · exact ⟨fun p hp => (hb p hp).trans (Nat.lt_succ_self _), hn⟩

private theorem cvqcPrivate4_retention_replay {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (log : RSPAttemptLog) (rows : List (RSPAttemptCoins S κ L bits × (Str × Str)))
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let out := rspReplayAttempts decode C₀ d modes log rows
    (∀ p ∈ out.retained, p.attempt < out.attempts) ∧
      (out.retained.map RSPRetainedPreparation.attempt).Nodup := by
  induction rows generalizing log with
  | nil => exact ⟨hb, hn⟩
  | cons row rows ih =>
    let next := rspReplayAttempt decode C₀ d modes log row.1 row.2
    have h : (∀ p ∈ next.retained, p.attempt < next.attempts) ∧
        (next.retained.map RSPRetainedPreparation.attempt).Nodup :=
      cvqcPrivate4_retention_record modes.length log _ _ _ hb hn
    exact ih next h.1 h.2

/-- The actual replay never retains the same physical attempt twice. -/
theorem rspVerifierPrefixLog_retained_banks (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) :
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
    (∀ p ∈ log.retained, p.attempt < log.attempts) ∧
      (log.retained.map RSPRetainedPreparation.attempt).Nodup := by
  unfold rspVerifierPrefixLog
  exact cvqcPrivate4_retention_replay decode C₀ d modes RSPAttemptLog.empty _ cvqcPrivate4_retained_empty.1 cvqcPrivate4_retained_empty.2

variable (r : ℕ) [NeZero r]

/-- Row-major ordering of retained vertices. -/
def rspTagVertexOrder : RSPTagVertex r ≃ Fin (r * r) :=
  (Equiv.prodCongr (ZMod.finEquiv r).toEquiv.symm (ZMod.finEquiv r).toEquiv.symm).trans finProdFinEquiv

private theorem cvqcPrivate4_finEquiv_index (x : ZMod r) : ((ZMod.finEquiv r).symm x).val = x.val := by
  cases r with
  | zero => exact (by have h := NeZero.ne 0; contradiction)
  | succ t => rfl

theorem rspTagVertexOrder_index (v : RSPTagVertex r) :
    (rspTagVertexOrder r v).val = v.1.val * r + v.2.val := by
  change ((ZMod.finEquiv r).symm v.2).val + r * ((ZMod.finEquiv r).symm v.1).val = _
  rw [cvqcPrivate4_finEquiv_index, cvqcPrivate4_finEquiv_index]
  ac_rfl

/-- Four edge records per vertex, with consecutive XX and ZZ slots. -/
def rspTagEdgeOrder : RSPTagEdge r ≃ Fin (r * r * 4) :=
  (Equiv.prodCongr (rspTagVertexOrder r) (Equiv.refl _)).trans finProdFinEquiv

def rspTagReportOrder : (RSPTagEdge r × Bool) ≃ Fin (r * r * 4 * 2) :=
  (Equiv.prodCongr (rspTagEdgeOrder r) finTwoEquiv.symm).trans finProdFinEquiv

theorem rspTagReportOrder_index (e : RSPTagEdge r) (b : Bool) :
    (rspTagReportOrder r (e, b)).val = rspTagEdgeReportIndex r e + b.toNat := by
  change (finTwoEquiv.symm b).val + 2 * (e.2.val + 4 * (rspTagVertexOrder r e.1).val) = _
  have hb : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  rw [hb, rspTagVertexOrder_index, rspTagEdgeReportIndex]
  omega

def keptAtTagVertex (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (v : RSPTagVertex r) : RSPRetainedPreparation :=
  log.retained.reverse.get ⟨(rspTagVertexOrder r v).val, by
    rw [List.length_reverse]
    exact (rspTagVertexOrder r v).isLt.trans_le hKeep⟩

/-- Recover the physical attempt index from the verifier's chronological
retention order. Its injectivity uses only the replay invariants. -/
def rspTagChosenAttempts (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) : RSPTagVertex r ↪ Fin log.attempts where
  toFun v := ⟨(keptAtTagVertex r log hKeep v).attempt, hb _ (List.mem_reverse.mp (List.get_mem ..))⟩
  inj' v w h := by
    let a : List ℕ := log.retained.reverse.map RSPRetainedPreparation.attempt
    have ha : a.Nodup := by simpa [a, List.map_reverse] using hn
    let i : Fin a.length := ⟨(rspTagVertexOrder r v).val, by
      simpa [a] using (rspTagVertexOrder r v).isLt.trans_le hKeep⟩
    let j : Fin a.length := ⟨(rspTagVertexOrder r w).val, by
      simpa [a] using (rspTagVertexOrder r w).isLt.trans_le hKeep⟩
    have hget : a.get i = a.get j := by
      change (log.retained.reverse.map RSPRetainedPreparation.attempt)[i.val]'i.isLt =
        (log.retained.reverse.map RSPRetainedPreparation.attempt)[j.val]'j.isLt
      rw [List.getElem_map, List.getElem_map]
      exact congrArg Fin.val h
    have he := congrArg Fin.val ((List.nodup_iff_injective_get.mp ha) hget)
    exact (rspTagVertexOrder r).injective (Fin.ext he)

theorem rspTagPrivateLabel_kept (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (p : RSPTagVertex r × Fin 8) :
    rspTagPrivateLabel r log p =
      ((keptAtTagVertex r log hKeep p.1).axes p.2.succ, (keptAtTagVertex r log hKeep p.1).label p.2.succ) := by
  have h : p.1.1.val * r + p.1.2.val < log.retained.reverse.length := by
    rw [← rspTagVertexOrder_index r p.1, List.length_reverse]
    exact (rspTagVertexOrder r p.1).isLt.trans_le hKeep
  unfold rspTagPrivateLabel
  dsimp only
  rw [List.getElem?_eq_getElem h]
  have he : log.retained.reverse[p.1.1.val * r + p.1.2.val] = keptAtTagVertex r log hKeep p.1 := by
    apply congrArg log.retained.reverse.get
    exact Fin.ext (rspTagVertexOrder_index r p.1).symm
  rw [he]

/-- Interpret the graph incidences as actual, distinct physical qubits in the
retained attempt banks. The computation coordinate zero is never selected. -/
def rspTagIncidenceWire {n N : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n) (keep : RSPTagVertex r ↪ Fin N) :
    (RSPTagEdge r × Bool) ↪ Fin n :=
  ((rspTagPort r).toEmbedding.trans
    (Function.Embedding.prodMap keep ⟨Fin.succ, Fin.succ_injective _⟩)).trans bank

def rspTagNativeWord {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (e : RSPTagEdge r) : List (Instr n) :=
  pairBellWord (ports (e, false)) (ports (e, true)) (fun h => Bool.noConfusion (congrArg Prod.snd (ports.injective h)))

def rspTagNativeStep {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n) : RoundStep n where
  inW := []
  circ := singletonLayers [(List.finRange (r * r * 4)).flatMap fun i => rspTagNativeWord r ports ((rspTagEdgeOrder r).symm i)]
  outW := List.ofFn (ports ∘ (rspTagReportOrder r).symm)

theorem rspTagNativeStep_valid {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n) :
    (rspTagNativeStep r ports).inW.Nodup ∧ (rspTagNativeStep r ports).outW.Nodup ∧
      ∀ l ∈ (rspTagNativeStep r ports).circ, LayerOk l :=
  ⟨List.nodup_nil, List.nodup_ofFn_ofInjective (ports.injective.comp (rspTagReportOrder r).symm.injective),
    singletonLayers_layerOk _⟩

theorem rspTagNativeStep_report_length {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n) :
    (rspTagNativeStep r ports).outW.length = 8 * r ^ 2 := by
  change (List.ofFn (ports ∘ (rspTagReportOrder r).symm)).length = _
  rw [List.length_ofFn]
  ring

theorem rspTagNativeStep_getD {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n) (x : Qubits n)
    (e : RSPTagEdge r) (b : Bool) :
    ((rspTagNativeStep r ports).outW.map x).getD (rspTagEdgeReportIndex r e + b.toNat) false = x (ports (e, b)) := by
  let i := rspTagReportOrder r (e, b)
  rw [← rspTagReportOrder_index r e b]
  change ((List.ofFn (ports ∘ (rspTagReportOrder r).symm)).map x).getD i.val false = _
  rw [List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
  change x (ports ((rspTagReportOrder r).symm (rspTagReportOrder r (e, b)))) = _
  rw [Equiv.symm_apply_apply]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourceBankPreparationTest


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval
open scoped Classical Matrix ComplexOrder

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem cvqcPrivate5_liftBankMatrix_complement (P : Matrix (Qubits 9) (Qubits 9) ℂ) :
    liftBankMatrix (1 - P) = 1 - liftBankMatrix P := by
  ext x y
  unfold liftBankMatrix
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have h : sourceAuxSplit x = sourceAuxSplit y ↔ x = y := sourceAuxSplit.injective.eq_iff
  by_cases hr : (sourceAuxSplit x).1 = (sourceAuxSplit y).1 <;>
    by_cases hs : (sourceAuxSplit x).2 = (sourceAuxSplit y).2
  · have he : x = y := h.mp (Prod.ext hr hs)
    simp [he]
  · have he : x ≠ y := fun he => hs (congrArg (fun z => (sourceAuxSplit z).2) he)
    simp [hr, hs, he]
  · have he : x ≠ y := fun he => hr (congrArg (fun z => (sourceAuxSplit z).1) he)
    simp [hr, hs, he]
  · have he : x ≠ y := fun he => hr (congrArg (fun z => (sourceAuxSplit z).1) he)
    simp [hr, hs, he]

theorem liftBankMatrix_effect (P : Matrix (Qubits 9) (Qubits 9) ℂ)
    (h : P.PosSemidef ∧ (1 - P).PosSemidef) :
    (liftBankMatrix P).PosSemidef ∧ (1 - liftBankMatrix P).PosSemidef := by
  have hOne : (1 : Matrix (Qubits 2) (Qubits 2) ℂ).PosSemidef := Matrix.PosSemidef.one
  rw [← cvqcPrivate5_liftBankMatrix_complement]
  exact ⟨(h.1.kronecker hOne).submatrix _, (h.2.kronecker hOne).submatrix _⟩

/-- A test on the nine source wires is the lifted effect with identity on the
two unused reference halves. -/
theorem referenceScore_traceSourceAux (D : Matrix (Qubits 11) (Qubits 11) ℂ)
    (P : Matrix (Qubits 9) (Qubits 9) ℂ) :
    referenceScore D (liftBankMatrix P) = referenceScore (traceSourceAux D) P := by
  let e := sourceAuxSplit
  let f (u v : Qubits 11) := liftBankMatrix P u v * D v u
  unfold referenceScore
  apply congrArg Complex.re
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  change (∑ u, ∑ v, f u v) = ∑ u : Qubits 9, ∑ v : Qubits 9, P u v * traceSourceAux D v u
  rw [← e.symm.sum_comp (fun u => ∑ v, f u v), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  have hReindex (a : Qubits 2) : (∑ v : Qubits 11, f (e.symm (u, a)) v) =
      ∑ v : Qubits 9 × Qubits 2, f (e.symm (u, a)) (e.symm v) :=
    (e.symm.sum_comp (fun v => f (e.symm (u, a)) v)).symm
  simp_rw [hReindex]
  simp only [Fintype.sum_prod_type]
  have hEntry (a b : Qubits 2) (v : Qubits 9) :
      f (e.symm (u, a)) (e.symm (v, b)) =
        if a = b then P u v * D (e.symm (v, b)) (e.symm (u, a)) else 0 := by
    have hAux (p : Qubits 9 × Qubits 2) : sourceAuxSplit (e.symm p) = p := e.apply_symm_apply p
    simp only [f, liftBankMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hAux, Matrix.one_apply]
    split <;> simp
  simp_rw [hEntry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have hSingle (a : Qubits 2) :
      (∑ b : Qubits 2, if a = b then P u v * D (e.symm (v, b)) (e.symm (u, a)) else 0) =
        P u v * D (e.symm (v, a)) (e.symm (u, a)) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      exact if_neg (Ne.symm hb)
    · simp
  simp only [hSingle, traceSourceAux, Matrix.of_apply, Finset.mul_sum]
  rfl

private theorem cvqcPrivate5_aliceIdealReport (cap frame : ℕ) (hf : frame ≤ questionWires cap)
    (q : Question 9) (a : Qubits (aliceCircuit cap frame hf).outW.length) :
    let C := aliceCircuit cap frame hf
    let φ := liftRun C.circ (initIdeal C (q.fixedCode frame) (sourceEPR C.k))
    evalReferenceMarginal (jproject C.outW a φ) = aliceReportDensity cap frame hf q (List.ofFn a) := by
  let C := aliceCircuit cap frame hf
  let φ := liftRun C.circ (initIdeal C (q.fixedCode frame) (sourceEPR C.k))
  apply Matrix.ext
  intro u v
  change (∑ x : Qubits C.N, jproject C.outW a φ (x, u) * star (jproject C.outW a φ (x, v))) =
    ∑ x : Qubits C.N, if (List.ofFn fun i => x (C.outW.get i)) = List.ofFn a then
      φ (x, u) * star (φ (x, v)) else 0
  apply Finset.sum_congr rfl
  intro x _
  have h : (List.ofFn fun i => x (C.outW.get i)) = List.ofFn a ↔ ∀ i, x (C.outW.get i) = a i := by
    constructor
    · intro h i
      exact congrFun (List.ofFn_injective h) i
    · intro h
      exact congrArg List.ofFn (funext h)
  unfold jproject
  rw [if_congr h rfl rfl]
  by_cases hx : ∀ i, x (C.outW.get i) = a i
  · rw [if_pos hx, if_pos hx, if_pos hx]
  · rw [if_neg hx, zero_mul, if_neg hx]

private theorem cvqcPrivate5_sourceIdealReport (q : Question 9) (a : Qubits sourceCircuit.outW.length) :
    let φ := liftRun sourceCircuit.circ (initIdeal sourceCircuit (q.fixedCode (Question.frameWidth 9))
      (sourceEPR sourceCircuit.k))
    evalReferenceMarginal (jproject sourceCircuit.outW a φ) = sourceReportDensity q (List.ofFn a) :=
  cvqcPrivate5_aliceIdealReport questionCap (Question.frameWidth 9) _ q a

/-- The direct source preparation test evaluates the exact uniform ensemble of
nine-qubit source bank states. -/
abbrev idealSourceBankExpectation (w : Fin 9 → Axis)
    (T : Str → Matrix (Qubits 9) (Qubits 9) ℂ) : ℝ :=
  ∑ a : Qubits 9, referenceScore (((2 : ℂ)⁻¹ ^ 9) • sourceBankState w a) (T (List.ofFn a))

theorem sourceIdealBankTest_eq (w : Fin 9 → Axis)
    (T : Str → Matrix (Qubits 9) (Qubits 9) ℂ) :
    idealTest sourceCircuit ((preparationQuestion 9 w).fixedCode (Question.frameWidth 9))
      (sourceEPR sourceCircuit.k) (fun lab => liftBankMatrix (T lab)) =
        idealSourceBankExpectation w T := by
  let q := preparationQuestion 9 w
  let C := sourceCircuit
  let φ := liftRun C.circ (initIdeal C (q.fixedCode (Question.frameWidth 9)) (sourceEPR C.k))
  change (∑ a : Qubits C.outW.length, expR (jproject C.outW a φ) (liftBankMatrix (T (List.ofFn a)))) = _
  have hTerm (a : Qubits C.outW.length) :
      expR (jproject C.outW a φ) (liftBankMatrix (T (List.ofFn a))) =
        referenceScore (((2 : ℂ)⁻¹ ^ 9) • sourceBankState w a) (T (List.ofFn a)) := by
    calc
      _ = referenceScore (evalReferenceMarginal (jproject C.outW a φ)) (liftBankMatrix (T (List.ofFn a))) :=
        (referenceScore_evalMarginal _ _).symm
      _ = referenceScore (traceSourceAux (sourceReportDensity q (List.ofFn a))) (T (List.ofFn a)) := by
        exact (congrArg (fun D => referenceScore D (liftBankMatrix (T (List.ofFn a)))) (cvqcPrivate5_sourceIdealReport q a)).trans
          (referenceScore_traceSourceAux _ _)
      _ = _ := congrArg (fun D => referenceScore D (T (List.ofFn a))) (sourcePreparation_density w a)
  exact Finset.sum_congr rfl (fun a _ => hTerm a)


/-- The honest preparation guarantee holds for any test of the private label
and the nine retained source wires, with the two idle halves traced out. -/
theorem sourcePhysicalBankTest_correct {S : QFHEScheme} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (w : Fin 9 → Axis) (T : Str → Matrix (Qubits 9) (Qubits 9) ℂ)
    (hT : ∀ lab, (T lab).PosSemidef ∧ (1 - T lab).PosSemidef) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let ideal := idealSourceBankExpectation w T
    let physical := firstPreparationEffectTest S κ L (attachedFirst A d questionCap)
      (attachedReference A d questionCap) sourceCircuit.code
      ((preparationQuestion 9 w).fixedCode (Question.frameWidth 9)) (fun lab => liftBankMatrix (T lab))
    ideal - ε ≤ physical ∧ physical ≤ ideal + 2 * ε := by
  let q := preparationQuestion 9 w
  let x := q.fixedCode (Question.frameWidth 9)
  have hFitCode : 2 * q.code.length + 1 ≤ Question.frameWidth 9 := q.code_fits_of_jointSize (by change 0 ≤ 3; decide)
  have hx : x.length = Question.frameWidth 9 := q.fixedCode_length _ hFitCode
  have h := sourcePreparationTest_correct M κ L packetSize data gates reports hFit hPackets hCompiler
    σ ε hCorrect hDepth hSize x hx (fun lab => liftBankMatrix (T lab)) (fun lab => liftBankMatrix_effect _ (hT lab))
  dsimp only at h
  have hIdeal := sourceIdealBankTest_eq w T
  change idealTest sourceCircuit x (sourceEPR sourceCircuit.k) (fun lab => liftBankMatrix (T lab)) = _ at hIdeal
  rw [hIdeal] at h
  exact h

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestTagProduct


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

variable (r : ℕ) [NeZero r]

private def cvqcPrivate6_tagEdgeFactor {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (lab : RSPTagEdge r × Bool → Axis × Bool) (done : Finset (RSPTagEdge r))
    (j : RSPTagEdge r) (x : Qubits n) : ℂ :=
  let a := x (ports (j, false))
  let b := x (ports (j, true))
  if j ∈ done then tagBellAmplitude (lab (j, false)) (lab (j, true)) a b
  else sourceTagAmplitude (lab (j, false)) a * sourceTagAmplitude (lab (j, true)) b

private def cvqcPrivate6_tagPayload {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (lab : RSPTagEdge r × Bool → Axis × Bool) (done : Finset (RSPTagEdge r)) (rest : QState n) : QState n :=
  fun x => (∏ j : RSPTagEdge r, cvqcPrivate6_tagEdgeFactor r ports lab done j x) * rest x

private theorem cvqcPrivate6_tagPayload_insert {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (lab : RSPTagEdge r × Bool → Axis × Bool) (done : Finset (RSPTagEdge r)) (rest : QState n)
    (hRest : ∀ x p b, rest (Function.update x (ports p) b) = rest x)
    (j : RSPTagEdge r) (hDone : j ∉ done) :
    runLayer (rspTagNativeWord r ports j) (cvqcPrivate6_tagPayload r ports lab done rest) =
      cvqcPrivate6_tagPayload r ports lab (insert j done) rest := by
  let residual (x : Qubits n) :=
    (∏ k ∈ (Finset.univ : Finset (RSPTagEdge r)).erase j, cvqcPrivate6_tagEdgeFactor r ports lab done k x) * rest x
  have hIn : cvqcPrivate6_tagPayload r ports lab done rest = fun x =>
      sourceTagAmplitude (lab (j, false)) (x (ports (j, false))) *
      sourceTagAmplitude (lab (j, true)) (x (ports (j, true))) * residual x := by
    funext x
    unfold cvqcPrivate6_tagPayload residual
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), cvqcPrivate6_tagEdgeFactor, if_neg hDone]
    ring
  have hKeep (x : Qubits n) (u v : Bool) :
      residual (Function.update (Function.update x (ports (j, false)) u) (ports (j, true)) v) = residual x := by
    unfold residual
    rw [hRest, hRest]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have hn : k ≠ j := (Finset.mem_erase.mp hk).1
    have hOff (c d : Bool) : ports (k, c) ≠ ports (j, d) := fun h => hn (congrArg Prod.fst (ports.injective h))
    simp only [cvqcPrivate6_tagEdgeFactor, Function.update_of_ne (hOff _ _)]
  funext x
  rw [hIn, rspTagNativeWord, tagBellWord_on_factors _ _ _ _ _ _ hKeep]
  unfold cvqcPrivate6_tagPayload residual
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hHere : cvqcPrivate6_tagEdgeFactor r ports lab (insert j done) j x =
      tagBellAmplitude (lab (j, false)) (lab (j, true)) (x (ports (j, false))) (x (ports (j, true))) := by
    simp [cvqcPrivate6_tagEdgeFactor]
  rw [hHere, mul_assoc]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have hn := (Finset.mem_erase.mp hk).1
  simp only [cvqcPrivate6_tagEdgeFactor, Finset.mem_insert, hn, false_or]

private theorem cvqcPrivate6_tagPayload_word {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (lab : RSPTagEdge r × Bool → Axis × Bool) (rest : QState n)
    (hRest : ∀ x p b, rest (Function.update x (ports p) b) = rest x)
    (jobs : List (RSPTagEdge r)) (hn : jobs.Nodup)
    (done : Finset (RSPTagEdge r)) (hFresh : ∀ j ∈ jobs, j ∉ done) :
    runLayer (jobs.flatMap (rspTagNativeWord r ports)) (cvqcPrivate6_tagPayload r ports lab done rest) =
      cvqcPrivate6_tagPayload r ports lab (done ∪ jobs.toFinset) rest := by
  induction jobs generalizing done with
  | nil => simp [runLayer]
  | cons j jobs ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons, show ∀ U V : List (Instr n), ∀ ψ : QState n,
      runLayer (U ++ V) ψ = runLayer V (runLayer U ψ) from fun _ _ _ => List.foldl_append ..,
      cvqcPrivate6_tagPayload_insert r ports lab done rest hRest j (hFresh _ (List.mem_cons_self ..))]
    rw [ih hn (insert j done)]
    · have hUnion : insert j done ∪ jobs.toFinset = done ∪ (j :: jobs).toFinset := by
        ext k
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
        tauto
      rw [hUnion]
    · intro k hk
      have hne : k ≠ j := fun h => hj (h ▸ hk)
      simp only [Finset.mem_insert, hne, false_or]
      exact hFresh k (List.mem_cons_of_mem _ hk)

/-- An honest input is the product of the source tags placed at all eight
incidences, times the unchanged state of the remaining wires. -/
def honestTagInput {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (lab : RSPTagEdge r × Bool → Axis × Bool) (rest : QState n) : QState n :=
  fun x => (∏ j : RSPTagEdge r × Bool, sourceTagAmplitude (lab j) (x (ports j))) * rest x

/-- The physical Bell rotation acts on every placed pair, preserving the
unmeasured computation wires and the other memory. -/
theorem rspTagNativeStep_run_product {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (lab : RSPTagEdge r × Bool → Axis × Bool) (rest : QState n)
    (hRest : ∀ x p b, rest (Function.update x (ports p) b) = rest x)
    (x : Qubits n) :
    runLayered (rspTagNativeStep r ports).circ (honestTagInput r ports lab rest) x =
      (∏ j : RSPTagEdge r,
        tagBellAmplitude (lab (j, false)) (lab (j, true)) (x (ports (j, false))) (x (ports (j, true)))) * rest x := by
  let jobs := (List.finRange (r * r * 4)).map (rspTagEdgeOrder r).symm
  have hn : jobs.Nodup := (List.nodup_finRange _).map (rspTagEdgeOrder r).symm.injective
  have hAll : jobs.toFinset = Finset.univ := by
    ext j
    simp only [jobs, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Finset.mem_univ, iff_true]
    exact ⟨rspTagEdgeOrder r j, (rspTagEdgeOrder r).symm_apply_apply j⟩
  have hInput : honestTagInput r ports lab rest = cvqcPrivate6_tagPayload r ports lab ∅ rest := by
    funext x
    unfold honestTagInput cvqcPrivate6_tagPayload
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, cvqcPrivate6_tagEdgeFactor, Finset.notMem_empty, if_false]
    simp_rw [mul_comm]
  unfold rspTagNativeStep
  rw [singletonLayers_run, hInput]
  have hJobs : jobs.flatMap (rspTagNativeWord r ports) =
      (List.finRange (r * r * 4)).flatMap (fun i => rspTagNativeWord r ports ((rspTagEdgeOrder r).symm i)) :=
    List.flatMap_map _ _ _
  rw [← hJobs]
  change runLayer (jobs.flatMap (rspTagNativeWord r ports)) (cvqcPrivate6_tagPayload r ports lab ∅ rest) x = _
  rw [cvqcPrivate6_tagPayload_word r ports lab rest hRest jobs hn ∅ (fun j _ => Finset.notMem_empty j), hAll]
  simp [cvqcPrivate6_tagPayload, cvqcPrivate6_tagEdgeFactor]

private theorem cvqcPrivate6_rspTagReplyAccepted_of_edges (log : RSPAttemptLog) (raw : Str)
    (hLen : 8 * r ^ 2 ≤ raw.length)
    (hEdge : ∀ e : RSPTagEdge r,
      rspTagEdgeAccepted (rspTagPrivateLabel r log (rspTagPort r (e, false)))
        (rspTagPrivateLabel r log (rspTagPort r (e, true)))
        (raw.getD (rspTagEdgeReportIndex r e) false) (raw.getD (rspTagEdgeReportIndex r e + 1) false) = true) :
    rspTagReplyAccepted r log raw = true := by
  unfold rspTagReplyAccepted
  simp only [decide_eq_true_eq.mpr hLen, Bool.true_and]
  apply List.all_eq_true.mpr
  intro x _
  apply List.all_eq_true.mpr
  intro y _
  apply List.all_eq_true.mpr
  intro j _
  exact hEdge ((x.val, y.val), j)

/-- Every nonzero physical outcome on honest source tags passes the literal
verifier check, including both independently placed ends of any loop. -/
theorem rspTagNativeStep_accepted {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (log : RSPAttemptLog) (rest : QState n)
    (hRest : ∀ x p b, rest (Function.update x (ports p) b) = rest x)
    (x : Qubits n)
    (hx : runLayered (rspTagNativeStep r ports).circ
      (honestTagInput r ports (fun p => rspTagPrivateLabel r log (rspTagPort r p)) rest) x ≠ 0) :
    rspTagReplyAccepted r log ((rspTagNativeStep r ports).outW.map x) = true := by
  let raw := (rspTagNativeStep r ports).outW.map x
  have hLen : 8 * r ^ 2 ≤ raw.length := by simp [raw, rspTagNativeStep_report_length]
  refine cvqcPrivate6_rspTagReplyAccepted_of_edges r log raw hLen fun e => ?_
  have hX : raw.getD (rspTagEdgeReportIndex r e) false = x (ports (e, false)) := by
    simpa only [Bool.toNat_false, Nat.add_zero] using rspTagNativeStep_getD r ports x e false
  have hZ : raw.getD (rspTagEdgeReportIndex r e + 1) false = x (ports (e, true)) :=
    rspTagNativeStep_getD r ports x e true
  rw [hX, hZ]
  by_contra hn
  have hReject := Bool.eq_false_of_not_eq_true hn
  have hZero := tagBellAmplitude_rejected_zero _ _ _ _ hReject
  apply hx
  rw [rspTagNativeStep_run_product r ports _ rest hRest x]
  rw [Finset.prod_eq_zero (Finset.mem_univ e) hZero, zero_mul]


/-- The actual report projectors put all Born weight on reports accepted by
the verifier's tag predicate. -/
theorem rspTagNativeStep_pass_mass {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (log : RSPAttemptLog) (rest : QState n)
    (hRest : ∀ x p b, rest (Function.update x (ports p) b) = rest x) :
    let P := rspTagNativeStep r ports
    let input := honestTagInput r ports (fun p => rspTagPrivateLabel r log (rspTagPort r p)) rest
    let output := runLayered P.circ input
    (∑ a : Qubits P.outW.length, if rspTagReplyAccepted r log (List.ofFn a) then
      bornWeight (project P.outW a output) else 0) = bornWeight input := by
  let P := rspTagNativeStep r ports
  let input := honestTagInput r ports (fun p => rspTagPrivateLabel r log (rspTagPort r p)) rest
  let output := runLayered P.circ input
  have hTerm (a : Qubits P.outW.length) :
      (if rspTagReplyAccepted r log (List.ofFn a) then bornWeight (project P.outW a output) else 0) =
        bornWeight (project P.outW a output) := by
    by_cases hPass : rspTagReplyAccepted r log (List.ofFn a) = true
    · rw [if_pos hPass]
    · rw [if_neg hPass]
      have hz : project P.outW a output = 0 := by
        funext x
        unfold project
        split
        · rename_i hProj
          have hFun : a = fun i => x (P.outW.get i) := (funext hProj).symm
          have hReport : List.ofFn a = P.outW.map x := by
            rw [hFun]
            change List.ofFn (x ∘ P.outW.get) = _
            rw [← List.map_ofFn (f := P.outW.get) (g := x)]
            congr 1
            exact List.ofFn_getElem
          by_contra hNonzero
          apply hPass
          rw [hReport]
          exact rspTagNativeStep_accepted r ports log rest hRest x hNonzero
        · rfl
      simp [hz, bornWeight]
  change (∑ a : Qubits P.outW.length, if rspTagReplyAccepted r log (List.ofFn a) then
    bornWeight (project P.outW a output) else 0) = bornWeight input
  simp_rw [hTerm]
  rw [bornWeight_sum_project]
  exact runLayered_preserves_born_weight _ _

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagPortCompiler


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity UnaryTupleArithmetic HonestSourceEval TicketWordAssembly

private theorem cvqcPrivate7_unaryMod {k : ℕ} {f g : (Fin k → ℕ) → ℕ}
    (hf : HasProgram f) (hg : HasProgram g) : HasProgram (fun w => f w % g w) := by
  have he : (fun w => f w - g w * (f w / g w)) = fun w => f w % g w := by
    funext w
    have h := Nat.div_add_mod (f w) (g w)
    omega
  rw [← he]
  exact sub hf (mul hg (UnaryVariableDivision.div hf hg))

/-- A graph row is decoded by division of its unary ordinal. The last two
coordinates are offsets from the start of the nine-qubit retained banks. -/
def tagPortRow (w : Fin 2 → ℕ) : Fin 4 → ℕ :=
  let r := w 0
  let row := w 1
  let v := row / 4
  let dir := row % 4
  let x := v / r
  let y := v % r
  let extra := (dir % 2) % r
  let shift (z : ℕ) := (((2 % r) * z) % r + extra) % r
  let nx := if dir < 2 then (x + shift y) % r else x
  let ny := if dir < 2 then y else (y + shift x) % r
  ![v, nx * r + ny, dir + 1, dir + 5]

theorem tagPortRow_component_polytime (j : Fin 4) : HasProgram (fun w => tagPortRow w j) := by
  let r (w : Fin 2 → ℕ) := w 0
  let row (w : Fin 2 → ℕ) := w 1
  let v (w : Fin 2 → ℕ) := row w / 4
  let d (w : Fin 2 → ℕ) := row w % 4
  let x (w : Fin 2 → ℕ) := v w / r w
  let y (w : Fin 2 → ℕ) := v w % r w
  let extra (w : Fin 2 → ℕ) := (d w % 2) % r w
  let shift (z : (Fin 2 → ℕ) → ℕ) (w : Fin 2 → ℕ) := ((((2 % r w) * z w) % r w) + extra w) % r w
  have hR : HasProgram r := argument 0
  have hRow : HasProgram row := argument 1
  have hv : HasProgram v := UnaryVariableDivision.div hRow (constant 4)
  have hd : HasProgram d := cvqcPrivate7_unaryMod hRow (constant 4)
  have hx : HasProgram x := UnaryVariableDivision.div hv hR
  have hy : HasProgram y := cvqcPrivate7_unaryMod hv hR
  have hExtra : HasProgram extra := cvqcPrivate7_unaryMod (cvqcPrivate7_unaryMod hd (constant 2)) hR
  have hShift (z : (Fin 2 → ℕ) → ℕ) (hz : HasProgram z) : HasProgram (shift z) :=
    cvqcPrivate7_unaryMod (add (cvqcPrivate7_unaryMod (mul (cvqcPrivate7_unaryMod (constant 2) hR) hz) hR) hExtra) hR
  have hX : HasProgram (fun w => if d w < 2 then (x w + shift y w) % r w else x w) :=
    ifLt hd (constant 2) (cvqcPrivate7_unaryMod (add hx (hShift y hy)) hR) hx
  have hY : HasProgram (fun w => if d w < 2 then y w else (y w + shift x w) % r w) :=
    ifLt hd (constant 2) hy (cvqcPrivate7_unaryMod (add hy (hShift x hx)) hR)
  fin_cases j
  · exact hv
  · exact add (mul hX hR) hY
  · exact add hd (constant 1)
  · exact add hd (constant 5)

variable (r : ℕ) [NeZero r]

private theorem cvqcPrivate7_ordinal_div (e : RSPTagEdge r) : (rspTagEdgeOrder r e).val / 4 = (rspTagVertexOrder r e.1).val := by
  change (e.2.val + 4 * (rspTagVertexOrder r e.1).val) / 4 = _
  have h := e.2.isLt
  omega

private theorem cvqcPrivate7_ordinal_mod (e : RSPTagEdge r) : (rspTagEdgeOrder r e).val % 4 = e.2.val := by
  change (e.2.val + 4 * (rspTagVertexOrder r e.1).val) % 4 = _
  have h := e.2.isLt
  omega

private theorem cvqcPrivate7_vertex_quotient (v : RSPTagVertex r) : (rspTagVertexOrder r v).val / r = v.1.val := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hy : v.2.val < r := ZMod.val_lt v.2
  rw [rspTagVertexOrder_index, Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hy, zero_add]

private theorem cvqcPrivate7_vertex_remainder (v : RSPTagVertex r) : (rspTagVertexOrder r v).val % r = v.2.val := by
  rw [rspTagVertexOrder_index, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (ZMod.val_lt v.2)]

/-- The unary row program computes exactly the endpoints and private port
offsets of the verifier's Margulis graph, even for self-loops. -/
theorem tagPortRow_exact (e : RSPTagEdge r) :
    tagPortRow (![r, (rspTagEdgeOrder r e).val] : Fin 2 → ℕ) =
      ![(rspTagVertexOrder r (rspTagPort r (e, false)).1).val,
        (rspTagVertexOrder r (rspTagPort r (e, true)).1).val,
        (rspTagPort r (e, false)).2.val + 1, (rspTagPort r (e, true)).2.val + 1] := by
  have h2 : (2 : ZMod r).val = 2 % r := ZMod.val_natCast r 2
  have h1 : (1 : ZMod r).val = 1 % r := ZMod.val_one_eq_one_mod r
  funext j
  fin_cases j
  · change (rspTagEdgeOrder r e).val / 4 = (rspTagVertexOrder r e.1).val
    exact cvqcPrivate7_ordinal_div r e
  · rw [show (rspTagPort r (e, true)).1 = rspTagForward r e.2 e.1 from rfl]
    let row := (rspTagEdgeOrder r e).val
    let d := row % 4
    let v := row / 4
    let h (u : ℕ) := ((2 % r * u) % r + (d % 2) % r) % r
    change (if d < 2 then (v / r + h (v % r)) % r else v / r) * r +
      (if d < 2 then v % r else (v % r + h (v / r)) % r) =
        (rspTagVertexOrder r (rspTagForward r e.2 e.1)).val
    dsimp only [h]
    rw [rspTagVertexOrder_index, show d = e.2.val from cvqcPrivate7_ordinal_mod r e,
      show v = (rspTagVertexOrder r e.1).val from cvqcPrivate7_ordinal_div r e,
      cvqcPrivate7_vertex_quotient r e.1, cvqcPrivate7_vertex_remainder r e.1]
    obtain ⟨w, direction⟩ := e
    fin_cases direction <;>
      simp [rspTagForward, ZMod.val_add, ZMod.val_mul, h2, h1]
  · change (rspTagEdgeOrder r e).val % 4 + 1 = e.2.val + 1
    rw [cvqcPrivate7_ordinal_mod]
  · change (rspTagEdgeOrder r e).val % 4 + 5 = (4 + e.2.val) + 1
    rw [cvqcPrivate7_ordinal_mod]
    omega


theorem attemptField_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (j : ℕ) (ids : List ℕ) (h : j < ids.length),
      f (tup [unary j, tup (ids.map unary)]) = unary (ids[j]'h) := by
  obtain ⟨index, hIndex, hi⟩ := tupField_polytime (n := 2) 0
  obtain ⟨fields, hFields, hf⟩ := tupField_polytime (n := 2) 1
  obtain ⟨read, hRead, hs⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  let close := affineField 1 0
  let input := fun w => close (index w) ++ fields w
  have hInput : PolyTimeComputable input := ((affineField_polytime _ _).comp hIndex).append hFields
  refine ⟨read ∘ input, hRead.comp hInput, fun j ids hj => ?_⟩
  let values := ids.map unary
  let w := tup [unary j, tup values]
  let rows : Fin 2 → Str := ![unary j, tup values]
  have hw : w = tup (List.ofFn rows) := rfl
  have hArgs : input w = encNat j ++ tup values := by
    change close (index w) ++ fields w = _
    rw [hw, hi, hf]
    change close (unary j) ++ tup values = _
    rw [show close (unary j) = encNat j from by simp [close, affineField_spec]]
  change read (input w) = _
  rw [hArgs]
  have hp : j < values.length := by simpa [values] using hj
  have hl : (values.take j).length = j := by simp [Nat.min_eq_left hp.le]
  have hs' : values = values.take j ++ values[j] :: values.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hFrame : tup values = tup (values.take j) ++ selfDelim values[j] ++ tup (values.drop (j + 1)) := by
    calc
      _ = tup (values.take j ++ values[j] :: values.drop (j + 1)) := congrArg tup hs'
      _ = _ := by simp only [tup, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have he := hs (values.take j) values[j] (tup (values.drop (j + 1)))
  rw [hl] at he
  rw [hFrame, he]
  simp only [values, List.getElem_map]

/-- Emit one physical wire index from the runtime retained-attempt tuple.
The public stride is the allocated working width per attempt, and the
base is the first reference-coordinate offset in each attempt. -/
theorem tagAddressRow_polytime (side : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (a : Fin 2 → ℕ) (stride base : ℕ) (ids : List ℕ)
      (h : tagPortRow a (if side then 1 else 0) < ids.length),
      f (tup [input a, unary stride, unary base, tup (ids.map unary)]) =
        unary (stride * ids[tagPortRow a (if side then 1 else 0)]'h + base + tagPortRow a (if side then 3 else 2)) := by
  let vertex : Fin 4 := if side then 1 else 0
  let port : Fin 4 := if side then 3 else 2
  obtain ⟨getV, hGetV, hv⟩ := tagPortRow_component_polytime vertex
  obtain ⟨getP, hGetP, hp⟩ := tagPortRow_component_polytime port
  obtain ⟨getAttempt, hGetAttempt, ha⟩ := attemptField_polytime
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let localVertex := getV ∘ field 0
  let localPort := getP ∘ field 0
  let attempt := getAttempt ∘ (fun w => tup [localVertex w, field 3 w])
  let wire (a : Fin 4 → ℕ) := a 0 * a 1 + a 2 + a 3
  obtain ⟨emit, hEmit, he⟩ : HasProgram wire :=
    add (add (mul (argument 0) (argument 1)) (argument 2)) (argument 3)
  have hAttempt : PolyTimeComputable attempt := hGetAttempt.comp ((hGetV.comp (hField 0)).tup2 (hField 3))
  let params := fun w => tup [field 1 w, attempt w, field 2 w, localPort w]
  have hParams : PolyTimeComputable params := by
    apply tuple_polytime [field 1, attempt, field 2, localPort]
    intro g hg
    simp at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hField 1
    · exact hAttempt
    · exact hField 2
    · exact hGetP.comp (hField 0)
  refine ⟨emit ∘ params, hEmit.comp hParams, fun a stride base ids h => ?_⟩
  let request : Fin 4 → Str := ![input a, unary stride, unary base, tup (ids.map unary)]
  let w := tup [input a, unary stride, unary base, tup (ids.map unary)]
  have hw : w = tup (List.ofFn request) := rfl
  have hPair : tup [localVertex w, field 3 w] = tup [unary (tagPortRow a vertex), tup (ids.map unary)] := by
    simp only [localVertex, Function.comp_apply, hw, hF]
    change tup [getV (input a), tup (ids.map unary)] = _
    rw [hv]
  have hA : attempt w = unary (ids[tagPortRow a vertex]'h) := by
    change getAttempt (tup [localVertex w, field 3 w]) = _
    rw [hPair, ha]
  have hPort : localPort w = unary (tagPortRow a port) := by
    simp only [localPort, Function.comp_apply, hw, hF]
    exact hp a
  have hParam : params w = input (![stride, ids[tagPortRow a vertex]'h, base, tagPortRow a port] : Fin 4 → ℕ) := by
    have hStride : field 1 w = unary stride := (congrArg (field 1) hw).trans (hF 1 request)
    have hBase : field 2 w = unary base := (congrArg (field 2) hw).trans (hF 2 request)
    unfold params
    rw [hStride, hBase, hA, hPort]
    rfl
  change emit (params w) = _
  rw [hParam, he]
  rfl

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourceUniformCompleteness


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeProgramEncoding
open scoped Classical Matrix ComplexOrder

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The source prefix uses the same native circuit and framed plaintext
length at every security and homomorphic depth parameter. -/
def sourceRequest (κ L : ℕ) : Request :=
  ⟨κ, L, Question.frameWidth 9, sourceCircuit⟩

private theorem cvqcPrivate8_sourcePublic_eq (d : PublicSource) (h : d.circuit = sourceCircuit) (hFit : 11 ≤ d.data) :
    sourcePublic d.packetSize d.data d.gates d.reports hFit = d := by
  rcases d with ⟨C, p, n, g, r, hC⟩
  change C = sourceCircuit at h
  subst C
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- A single polynomial-time uniform prover achieves both the full Clifford
test score and the retained-source preparation guarantee. -/
theorem uniformHonestSourceProver_withPreparation {S : QFHEScheme} (hS : S.Efficient)
    (security level : ℕ → TargetCircuit → ℕ)
    (hRequest : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = (sourceRequest (security lam C) (level lam C)).serialInput) :
    ∃ P : ℕ → TargetCircuit → Prover, IsQPTProver P ∧ ∀ lam C,
      ∃ (first second : RoundStep (P lam C).n) (ref : Fin 11 ↪ Fin (P lam C).n),
        (P lam C).steps = [first, second] ∧
        (∀ (bits : ℕ) (σ ε : ℝ), S.CorrectWithin (security lam C) (level lam C) σ ε →
          depth sourceCircuit.circ ≤ level lam C → (sourceCircuit.size : ℝ) ≤ σ →
          (22 + Real.sqrt 2) / 24 - ε - ((2 : ℝ) ^ bits)⁻¹ ≤
            sampledCliffordScore S (security lam C) (level lam C) (bits + 120) first second
              (zeroState (P lam C).n) (sourceFirstDecoder sourceCircuit.code)) ∧
        (∀ (σ ε : ℝ), S.CorrectWithin (security lam C) (level lam C) σ ε →
          depth sourceCircuit.circ ≤ level lam C → (sourceCircuit.size : ℝ) ≤ σ →
          ∀ (w : Fin 9 → Axis) (T : Str → Matrix (Qubits 9) (Qubits 9) ℂ),
            (∀ lab, (T lab).PosSemidef ∧ (1 - T lab).PosSemidef) →
            let physical := firstPreparationEffectTest S (security lam C) (level lam C) first ref sourceCircuit.code
              ((preparationQuestion 9 w).fixedCode (Question.frameWidth 9)) (fun lab => liftBankMatrix (T lab))
            idealSourceBankExpectation w T - ε ≤ physical ∧
              physical ≤ idealSourceBankExpectation w T + 2 * ε) := by
  obtain ⟨f, hF, hProgram⟩ := packetCompilerWithDummy_polytime hS
  obtain ⟨raw⟩ := hF
  let M := FiniteStackAlphabet.normalize raw
  let alphabet : ∀ k, Fintype (M.tm.Γ k) := fun k => FiniteStackAlphabet.normalizeAlphabet raw k
  let A := M.toTM2ComputableAux
  obtain ⟨source, hC, ⟨publicCode, hPublicCode, hp⟩, hFit⟩ := schemeBounds_polytime hS
  obtain ⟨boundsCode, hBoundsCode, hb⟩ := PublicSource.bounds_polytime M
  obtain ⟨requestCode, hRequestCode, hr⟩ := hRequest
  let request (lam : ℕ) (C : TargetCircuit) := sourceRequest (security lam C) (level lam C)
  let original (lam : ℕ) (C : TargetCircuit) := source (request lam C)
  have hFixed (lam : ℕ) (C : TargetCircuit) : (original lam C).circuit = sourceCircuit := hC (request lam C)
  have hData (lam : ℕ) (C : TargetCircuit) : 11 ≤ (original lam C).data := by
    have hK : (original lam C).circuit.k = 11 := congrArg COCircuit.k (hFixed lam C)
    rw [← hK]
    exact (original lam C).inputFits
  let chosen (lam : ℕ) (C : TargetCircuit) :=
    sourcePublic (original lam C).packetSize (original lam C).data (original lam C).gates
      (original lam C).reports (hData lam C)
  have hChosen (lam : ℕ) (C : TargetCircuit) : chosen lam C = original lam C :=
    cvqcPrivate8_sourcePublic_eq (original lam C) (hFixed lam C) (hData lam C)
  let family (lam : ℕ) (C : TargetCircuit) := (chosen lam C).bounds M
  have hAux (lam : ℕ) (C : TargetCircuit) : 11 ≤ (family lam C).source.k := by
    change 11 ≤ 11
    exact le_rfl
  have hFamily : ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ lam C,
      g (commonInput lam C) = serializationInput (family lam C) := by
    refine ⟨boundsCode ∘ publicCode ∘ requestCode, hBoundsCode.comp (hPublicCode.comp hRequestCode), fun lam C => ?_⟩
    change boundsCode (publicCode (requestCode (commonInput lam C))) =
      serializationInput ((chosen lam C).bounds M)
    rw [hr, show sourceRequest (security lam C) (level lam C) = request lam C from rfl, hp, hChosen, hb]
  let P (lam : ℕ) (C : TargetCircuit) := twoStepProver A (family lam C) questionCap (hAux lam C)
  refine ⟨P, twoStepProver_qpt A questionCap family hAux hFamily, fun lam C => ?_⟩
  let d := family lam C
  let first := attachedFirst A d questionCap
  let second := attachedSecond A d questionCap (hAux lam C)
  let ref : Fin 11 ↪ Fin (P lam C).n := attachedReference A d questionCap
  refine ⟨first, second, ref, rfl, ?_⟩
  let cfg := original lam C
  have hPackets : SourcePacketsFit S (security lam C) (level lam C) cfg.packetSize cfg.data cfg.gates cfg.reports := by
    intro x hx g e
    exact hFit (request lam C) (List.ofFn g) x (List.ofFn e) List.length_ofFn
      hx.le List.length_ofFn
  have hCompiler : SourceCompilerCorrect S f := by
    intro n gs rs ek ct ha hn hg hr
    have h := hProgram n gs rs sourceCircuit ek ct hn hg hr
    have hAux : ¬ (S.eval ek sourceCircuit.code ct).N < sourceCircuit.k := Nat.not_lt_of_ge ha
    rw [if_neg hAux] at h
    exact h
  constructor
  · intro bits σ ε hCorrect hDepth hSize
    exact honestSampledCliffordScore_ge M (security lam C) (level lam C) bits cfg.packetSize cfg.data cfg.gates cfg.reports
      (hData lam C) hPackets hCompiler σ ε hCorrect hDepth hSize
  · intro σ ε hCorrect hDepth hSize w T hT
    exact sourcePhysicalBankTest_correct M (security lam C) (level lam C) cfg.packetSize cfg.data cfg.gates cfg.reports
      (hData lam C) hPackets hCompiler σ ε hCorrect hDepth hSize w T hT


/-- The same uniform preparation prover attains the honest Clifford-test
lower bound on its two actual rounds. -/
theorem uniformHonestSourceProver {S : QFHEScheme} (hS : S.Efficient)
    (security level : ℕ → TargetCircuit → ℕ)
    (hRequest : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = (sourceRequest (security lam C) (level lam C)).serialInput) :
    ∃ P : ℕ → TargetCircuit → Prover, IsQPTProver P ∧ ∀ lam C,
      ∃ first second : RoundStep (P lam C).n,
        (P lam C).steps = [first, second] ∧
        ∀ (bits : ℕ) (σ ε : ℝ), S.CorrectWithin (security lam C) (level lam C) σ ε →
          depth sourceCircuit.circ ≤ level lam C → (sourceCircuit.size : ℝ) ≤ σ →
          (22 + Real.sqrt 2) / 24 - ε - ((2 : ℝ) ^ bits)⁻¹ ≤
            sampledCliffordScore S (security lam C) (level lam C) (bits + 120) first second
              (zeroState (P lam C).n) (sourceFirstDecoder sourceCircuit.code) := by
  obtain ⟨P, hP, h⟩ := uniformHonestSourceProver_withPreparation hS security level hRequest
  refine ⟨P, hP, fun lam C => ?_⟩
  obtain ⟨first, second, _, hSteps, hTest, _⟩ := h lam C
  exact ⟨first, second, hSteps, hTest⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestTagCompleteness


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- The exact source vector for a nine-qubit preparation, in its published
basis and label order. -/
def sourceBankAmplitude (axes : Fin 9 → Axis) (label : Qubits 9) : QState 9 :=
  fun x => ∏ i : Fin 9, sourceTagAmplitude (axes i, label i) (x i)

theorem sourceBankAmplitude_density (axes : Fin 9 → Axis) (label : Qubits 9) :
    Matrix.vecMulVec (sourceBankAmplitude axes label) (star (sourceBankAmplitude axes label)) =
      sourceBankState axes label := by
  ext x y
  simp only [sourceBankAmplitude, Matrix.vecMulVec_apply, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib,
    sourceBankState, Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro i _
  exact congrFun (congrFun (sourceTagAmplitude_density (axes i, label i)) (x i)) (y i)

variable (r : ℕ) [NeZero r]

/-- Place the complete retained preparations in their original, globally
disjoint attempt banks. The first bit of each bank remains computational. -/
def chronologicalBankInput {n : ℕ} (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (unused : QState n) : QState n :=
  let choose := rspTagChosenAttempts r log hKeep hb hn
  fun x =>
    (∏ v : RSPTagVertex r,
      sourceBankAmplitude (keptAtTagVertex r log hKeep v).axes (keptAtTagVertex r log hKeep v).label
        (fun j => x (bank (choose v, j)))) * unused x

theorem chronologicalBankInput_factor {n : ℕ} (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x) :
    let choose := rspTagChosenAttempts r log hKeep hb hn
    let ports := rspTagIncidenceWire r bank choose
    let rest : QState n := fun x =>
      (∏ v : RSPTagVertex r,
        sourceTagAmplitude ((keptAtTagVertex r log hKeep v).axes 0, (keptAtTagVertex r log hKeep v).label 0)
          (x (bank (choose v, 0)))) * unused x
    (∀ x p b, rest (Function.update x (ports p) b) = rest x) ∧
      chronologicalBankInput r log hKeep hb hn bank unused =
        honestTagInput r ports (fun p => rspTagPrivateLabel r log (rspTagPort r p)) rest := by
  let keep := rspTagChosenAttempts r log hKeep hb hn
  let ports := rspTagIncidenceWire r bank keep
  let L (v : RSPTagVertex r) (j : Fin 9) :=
    ((keptAtTagVertex r log hKeep v).axes j, (keptAtTagVertex r log hKeep v).label j)
  let rest (x : Qubits n) := (∏ v : RSPTagVertex r, sourceTagAmplitude (L v 0) (x (bank (keep v, 0)))) * unused x
  refine ⟨?_, ?_⟩
  · intro x p b
    change rest (Function.update x (ports p) b) = rest x
    let q := rspTagPort r p
    have hWire : ports p = bank (keep q.1, q.2.succ) := rfl
    have hOff (v : RSPTagVertex r) : bank (keep v, 0) ≠ ports p := by
      intro h
      rw [hWire] at h
      have he := congrArg (fun t : Fin log.attempts × Fin 9 => t.2.val) (bank.injective h)
      change 0 = q.2.val + 1 at he
      omega
    unfold rest
    rw [hWire, hUnused x q.1 q.2.succ b]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    rw [← hWire, Function.update_of_ne (hOff v)]
  · funext x
    change chronologicalBankInput r log hKeep hb hn bank unused x =
      honestTagInput r ports _ rest x
    unfold chronologicalBankInput honestTagInput sourceBankAmplitude rest
    change (∏ v : RSPTagVertex r, ∏ i : Fin 9, sourceTagAmplitude (L v i) (x (bank (keep v, i)))) *
      unused x = _
    have hSplit (v : RSPTagVertex r) :
        (∏ i : Fin 9, sourceTagAmplitude (L v i) (x (bank (keep v, i)))) =
          sourceTagAmplitude (L v 0) (x (bank (keep v, 0))) *
            ∏ j : Fin 8, sourceTagAmplitude (L v j.succ) (x (bank (keep v, j.succ))) :=
      Fin.prod_univ_succ _
    simp_rw [hSplit]
    rw [Finset.prod_mul_distrib]
    have hTags :
        (∏ v : RSPTagVertex r, ∏ j : Fin 8, sourceTagAmplitude (L v j.succ) (x (bank (keep v, j.succ)))) =
          ∏ p : RSPTagEdge r × Bool, sourceTagAmplitude (rspTagPrivateLabel r log (rspTagPort r p)) (x (ports p)) := by
      rw [← Fintype.prod_prod_type (fun p : RSPTagVertex r × Fin 8 =>
        sourceTagAmplitude (L p.1 p.2.succ) (x (bank (keep p.1, p.2.succ))))]
      refine ((rspTagPort r).prod_comp (fun p : RSPTagVertex r × Fin 8 =>
        sourceTagAmplitude (L p.1 p.2.succ) (x (bank (keep p.1, p.2.succ))))).symm.trans ?_
      apply Finset.prod_congr rfl
      intro p _
      rw [rspTagPrivateLabel_kept r log hKeep]
      rfl
    change (∏ v : RSPTagVertex r, sourceTagAmplitude (L v 0) (x (bank (keep v, 0)))) *
        (∏ v : RSPTagVertex r, ∏ j : Fin 8, sourceTagAmplitude (L v j.succ) (x (bank (keep v, j.succ)))) *
        unused x = _
    rw [hTags]
    ring

/-- All physically possible Bell reports of the chronological honest banks
pass the complete degree-eight check. -/
theorem chronologicalTagReport_accepted {n : ℕ} (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x)
    (x : Qubits n) :
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
    runLayered (rspTagNativeStep r ports).circ (chronologicalBankInput r log hKeep hb hn bank unused) x ≠ 0 →
      rspTagReplyAccepted r log ((rspTagNativeStep r ports).outW.map x) = true := by
  obtain ⟨hRest, hInput⟩ := chronologicalBankInput_factor r log hKeep hb hn bank unused hUnused
  dsimp only
  intro hx
  rw [hInput] at hx
  exact rspTagNativeStep_accepted r _ log _ hRest x hx

private theorem cvqcPrivate9_checked_retention {C₀ d K : ℕ} {log : RSPAttemptLog}
    (hCheck : rspAttemptChecks C₀ d K log = true) : K ≤ log.retained.length := by
  simp only [rspAttemptChecks, Bool.and_eq_true, decide_eq_true_eq] at hCheck
  exact hCheck.1

/-- The final report uses the original acceptance predicate once the literal
prefix has completed its source checks. -/
theorem rspVerifierAccepted_of_tagCheck {S : QFHEScheme} (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (hRound : raw.length = 2 * rspAttemptCount C₀ modes.length d)
    (hCheck : rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw) = true)
    (reply : Str)
    (hTag : rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw) reply = true) :
    rspVerifierAccepted S κ L bits C₀ d r modes decode coins (raw ++ [reply]) = true := by
  let N := rspAttemptCount C₀ modes.length d
  have hTake : (raw ++ [reply]).take (2 * N) = raw := by rw [← hRound, List.take_left]
  have hGet : (raw ++ [reply]).getD (2 * N) [] = reply := by
    rw [← hRound, List.getD_append_right raw [reply] [] raw.length (le_refl _), Nat.sub_self]
    rfl
  have hLen : (raw ++ [reply]).length = 2 * N + 1 := by simp [hRound, N]
  unfold rspVerifierAccepted
  dsimp only
  rw [show 2 * rspAttemptCount C₀ modes.length d = 2 * N from rfl, hTake, hGet, hLen, hCheck, hTag]
  simp

/-- Completeness at the exact verifier prefix boundary, after the source
checks and with enough chronological preparations for the tag graph. -/
theorem rspVerifierAccepted_of_chronologicalTagReport {n : ℕ} {S : QFHEScheme} (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (hRound : raw.length = 2 * rspAttemptCount C₀ modes.length d)
    (hGrid : r * r ≤ modes.length)
    (hCheck : rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw) = true) :
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
    let hKeep : r * r ≤ log.retained.length := hGrid.trans (cvqcPrivate9_checked_retention hCheck)
    let hHistory := rspVerifierPrefixLog_retained_banks S κ L bits C₀ d modes decode coins raw
    ∀ (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (unused : QState n)
      (_hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
        unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hHistory.1 hHistory.2) v, j)) b) = unused x)
      (x : Qubits n),
      let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hHistory.1 hHistory.2)
      runLayered (rspTagNativeStep r ports).circ
        (chronologicalBankInput r log hKeep hHistory.1 hHistory.2 bank unused) x ≠ 0 →
      rspVerifierAccepted S κ L bits C₀ d r modes decode coins
        (raw ++ [(rspTagNativeStep r ports).outW.map x]) = true := by
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
  have hKeep : r * r ≤ log.retained.length := hGrid.trans (cvqcPrivate9_checked_retention hCheck)
  have hHistory := rspVerifierPrefixLog_retained_banks S κ L bits C₀ d modes decode coins raw
  dsimp only
  intro bank unused hUnused x
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hHistory.1 hHistory.2)
  intro hx
  let reply := (rspTagNativeStep r ports).outW.map x
  have hTag : rspTagReplyAccepted r log reply = true :=
    chronologicalTagReport_accepted r log hKeep hHistory.1 hHistory.2 bank unused hUnused x hx
  exact rspVerifierAccepted_of_tagCheck r κ L bits C₀ d modes decode coins raw hRound hCheck reply hTag

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagProgram


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity UnaryTupleArithmetic HonestSourceEval TicketWordAssembly NativeProgramEncoding
open scoped Classical

/-- Public placement bounds and the literal tag message supplied to the
classical Bell-program compiler. -/
def tagRuntimeInput (r stride base width : ℕ) (msg : Str) : Str :=
  tup [unary r, unary stride, unary base, unary width, msg]

/-- The physical reference coordinates selected by one graph incidence. -/
def tagWireOrdinal (r stride base : ℕ) [NeZero r] (ids : List ℕ) (e : RSPTagEdge r) (b : Bool) : ℕ :=
  let p := rspTagPort r (e, b)
  stride * ids.getD (rspTagVertexOrder r p.1).val 0 + base + (p.2.val + 1)

private theorem cvqcPrivate10_tagAddressMessageRow_polytime (b : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (r : ℕ) [NeZero r] (stride base width : ℕ) (ids : List ℕ) (_hKeep : r * r ≤ ids.length) (e : RSPTagEdge r),
      f (tup [tagRuntimeInput r stride base width (tup [unary r, tup (ids.map unary)]),
          unary (rspTagEdgeOrder r e).val]) = unary (tagWireOrdinal r stride base ids e b) := by
  obtain ⟨address, hAddress, ha⟩ := tagAddressRow_polytime b
  choose pair hPair hp using (fun i : Fin 2 => tupField_polytime i)
  choose header hHeader hh using (fun i : Fin 5 => tupField_polytime i)
  let rCode := header 0 ∘ pair 0
  let rowCode := pair 1
  let strideCode := header 1 ∘ pair 0
  let baseCode := header 2 ∘ pair 0
  let idsCode := pair 1 ∘ header 4 ∘ pair 0
  let metadata := fun w => tup [rCode w, rowCode w]
  let frame := fun w => tup [metadata w, strideCode w, baseCode w, idsCode w]
  have hFrame : PolyTimeComputable frame := by
    apply tuple_polytime [metadata, strideCode, baseCode, idsCode]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (hHeader 0 |>.comp (hPair 0)).tup2 (hPair 1)
    · exact (hHeader 1).comp (hPair 0)
    · exact (hHeader 2).comp (hPair 0)
    · exact (hPair 1).comp ((hHeader 4).comp (hPair 0))
  refine ⟨address ∘ frame, hAddress.comp hFrame, ?_⟩
  intro r _ stride base width ids hKeep e
  let ord := (rspTagEdgeOrder r e).val
  let list := tup (ids.map unary)
  let msg := tup [unary r, list]
  let H := tagRuntimeInput r stride base width msg
  let w := tup [H, unary ord]
  let a : Fin 2 → ℕ := ![r, ord]
  have hw : w = tup (List.ofFn (![H, unary ord] : Fin 2 → Str)) := rfl
  have hH : H = tup (List.ofFn (![unary r, unary stride, unary base, unary width, msg] : Fin 5 → Str)) := rfl
  have hm : msg = tup (List.ofFn (![unary r, list] : Fin 2 → Str)) := rfl
  have hF : frame w = tup [input a, unary stride, unary base, list] := by
    simp only [frame, metadata, rCode, rowCode, strideCode, baseCode, idsCode, Function.comp_apply, hw, hp]
    change tup [tup [header 0 H, unary ord], header 1 H, header 2 H, pair 1 (header 4 H)] = _
    simp only [hH, hh]
    change tup [tup [unary r, unary ord], unary stride, unary base, pair 1 msg] = _
    rw [hm, hp]
    rfl
  let p := rspTagPort r (e, b)
  let rank := (rspTagVertexOrder r p.1).val
  have hRow : tagPortRow a (if b then 1 else 0) = rank := by
    have h := tagPortRow_exact r e
    cases b
    · exact congrFun h (0 : Fin 4)
    · exact congrFun h (1 : Fin 4)
  have hOffset : tagPortRow a (if b then 3 else 2) = p.2.val + 1 := by
    have h := tagPortRow_exact r e
    cases b
    · exact congrFun h (2 : Fin 4)
    · exact congrFun h (3 : Fin 4)
  have hRank : rank < ids.length := (rspTagVertexOrder r p.1).isLt.trans_le hKeep
  have hIdFit : tagPortRow a (if b then 1 else 0) < ids.length := hRow ▸ hRank
  have hIdentity : ids[tagPortRow a (if b then 1 else 0)]'hIdFit = ids.getD rank 0 := by
    rw [← List.getD_eq_getElem _ _ hIdFit, hRow]
  change address (frame w) = _
  rw [hF, ha a stride base ids hIdFit, hIdentity, hOffset]
  rfl

private theorem cvqcPrivate10_tagRows_polytime :
    ∃ (gates reports : Str → Str), PolyTimeComputable gates ∧ PolyTimeComputable reports ∧
      ∀ (r : ℕ) [NeZero r] (stride base width : ℕ) (ids : List ℕ) (_hKeep : r * r ≤ ids.length)
        (e : RSPTagEdge r),
        let w := tup [tagRuntimeInput r stride base width (tup [unary r, tup (ids.map unary)]),
          unary (rspTagEdgeOrder r e).val]
        let a := tagWireOrdinal r stride base ids e false
        let b := tagWireOrdinal r stride base ids e true
        gates w = (encNat 1 ++ (encNat 4 ++ encNat a ++ encNat b)) ++ (encNat 1 ++ (encNat 0 ++ encNat a)) ∧
          reports w = tup [unary a, unary b] := by
  obtain ⟨left, hLeft, hl⟩ := cvqcPrivate10_tagAddressMessageRow_polytime false
  obtain ⟨right, hRight, hr⟩ := cvqcPrivate10_tagAddressMessageRow_polytime true
  let close := affineField 1 0
  have hClose := affineField_polytime 1 0
  let cnotHead := StringTransducers.rewriteBits (encNat 1 ++ encNat 4) [] (fun _ => [])
  let hHead := StringTransducers.rewriteBits (encNat 1 ++ encNat 0) [] (fun _ => [])
  let gates := fun w => ((cnotHead w ++ close (left w)) ++ close (right w)) ++ (hHead w ++ close (left w))
  have hGates : PolyTimeComputable gates :=
    (((StringTransducers.rewriteBits_polytime ..).append (hClose.comp hLeft)).append
      (hClose.comp hRight)).append ((StringTransducers.rewriteBits_polytime ..).append (hClose.comp hLeft))
  refine ⟨gates, fun w => tup [left w, right w], hGates, hLeft.tup2 hRight, ?_⟩
  intro r _ stride base width ids hKeep e
  dsimp only [gates]
  have henc (k : ℕ) : close (unary k) = encNat k := by simp [close, affineField_spec]
  have hNil (w : Str) : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [hl r stride base width ids hKeep e, hr r stride base width ids hKeep e]
  simp [henc, cnotHead, hHead, StringTransducers.rewriteBits, List.append_assoc, hNil]


/-- The runtime program for the honest Bell response, with the original
ordered XX/ZZ report list. -/
def rspTagEval (r n : ℕ) [NeZero r] (ports : (RSPTagEdge r × Bool) ↪ Fin n) : EvalCircuit :=
  let P := rspTagNativeStep r ports
  ⟨n, P.circ, P.outW⟩

private def cvqcPrivate10_tagLayerBytes (a b : ℕ) : Str :=
  (encNat 1 ++ (encNat 4 ++ encNat a ++ encNat b)) ++ (encNat 1 ++ (encNat 0 ++ encNat a))

private theorem cvqcPrivate10_rspTagEval_gateCode (r n : ℕ) [NeZero r] (ports : (RSPTagEdge r × Bool) ↪ Fin n) :
    encCirc (rspTagEval r n ports).circ =
      encNat (2 * (r * r * 4)) ++
        (List.finRange (r * r * 4)).flatMap (fun i =>
          let e := (rspTagEdgeOrder r).symm i
          cvqcPrivate10_tagLayerBytes (ports (e, false)).val (ports (e, true)).val) := by
  let jobs := List.finRange (r * r * 4)
  let word (i : Fin (r * r * 4)) := rspTagNativeWord r ports ((rspTagEdgeOrder r).symm i)
  let bytes (i : Fin (r * r * 4)) :=
    let e := (rspTagEdgeOrder r).symm i
    cvqcPrivate10_tagLayerBytes (ports (e, false)).val (ports (e, true)).val
  have hSize (l : List (Fin (r * r * 4))) : (l.flatMap word).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have hw : (word a).length = 2 := rfl
      rw [hw]
      omega
  have hBytes (l : List (Fin (r * r * 4))) :
      ((l.flatMap word).map (fun g => encLayer [g])).flatten = l.flatMap bytes := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.map_append, List.flatten_append, ih, List.flatMap_cons]
      simp [word, bytes, rspTagNativeWord, pairBellWord, encLayer, encStr, encInstr, cvqcPrivate10_tagLayerBytes, List.append_assoc]
  simp only [rspTagEval, rspTagNativeStep, singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil]
  change encCirc ((jobs.flatMap word).map fun g => [g]) = encNat (2 * (r * r * 4)) ++ jobs.flatMap bytes
  unfold encCirc encStr
  rw [List.length_map, List.length_map, hSize, show jobs.length = r * r * 4 from List.length_finRange,
    List.map_map]
  exact congrArg (fun w => encNat (2 * (r * r * 4)) ++ w) (hBytes jobs)

private theorem cvqcPrivate10_rspTagEval_reportCode (r n : ℕ) [NeZero r] (ports : (RSPTagEdge r × Bool) ↪ Fin n) :
    wireList (rspTagEval r n ports).outW =
      (List.finRange (r * r * 4)).flatMap (fun i =>
        let e := (rspTagEdgeOrder r).symm i
        tup [unary (ports (e, false)).val, unary (ports (e, true)).val]) := by
  let m := r * r * 4
  let report (i : Fin (m * 2)) := unary (ports ((rspTagReportOrder r).symm i)).val
  let pair (i : Fin m) :=
    let e := (rspTagEdgeOrder r).symm i
    [unary (ports (e, false)).val, unary (ports (e, true)).val]
  have hPair (i : Fin m) :
      (List.ofFn fun j : Fin 2 => report (finProdFinEquiv (i, j))) = pair i := by
    have h (j : Fin 2) : (rspTagReportOrder r).symm (finProdFinEquiv (i, j)) =
        ((rspTagEdgeOrder r).symm i, finTwoEquiv j) := by
      apply (rspTagReportOrder r).injective
      rw [Equiv.apply_symm_apply]
      unfold rspTagReportOrder
      simp
    simp_rw [report, h]
    rfl
  have hSplit : List.ofFn report = (List.finRange m).flatMap pair := by
    rw [List.ofFn_mul (m := m) (n := 2)]
    have hh (i : Fin m) :
        (List.ofFn fun j : Fin 2 => report ⟨i.val * 2 + j.val,
          (Nat.add_lt_add_left j.isLt _).trans_le (by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ i.isLt)⟩) = pair i := by
      apply Eq.trans _ (hPair i)
      apply congrArg List.ofFn
      funext j
      apply congrArg report
      apply Fin.ext
      change i.val * 2 + j.val = j.val + 2 * i.val
      omega
    simp_rw [hh]
    rw [List.ofFn_eq_map]
    rfl
  change tup ((List.ofFn (ports ∘ (rspTagReportOrder r).symm)).map fun i => unary i.val) = _
  rw [List.map_ofFn]
  change tup (List.ofFn report) = (List.finRange m).flatMap (tup ∘ pair)
  rw [hSplit]
  simp [tup, List.flatMap_assoc, Function.comp_def]



/-- Uniform serialization of the complete runtime Bell word and its actual
ordered report wires. The message contains only the retained attempt IDs. -/
theorem tagProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (r : ℕ) [NeZero r] (stride base width : ℕ) (ids : List ℕ) (_hKeep : r * r ≤ ids.length)
      (ports : (RSPTagEdge r × Bool) ↪ Fin width),
      (∀ e b, (ports (e, b)).val = tagWireOrdinal r stride base ids e b) →
      f (tagRuntimeInput r stride base width (tup [unary r, tup (ids.map unary)])) =
        (rspTagEval r width ports).encode := by
  obtain ⟨gates, reports, hg, hr, hRow⟩ := cvqcPrivate10_tagRows_polytime
  obtain ⟨gateRows, hGateRows, hGS⟩ := NativeTemplateStream.indexedRows_polytime hg
  obtain ⟨reportRows, hReportRows, hRS⟩ := NativeTemplateStream.indexedRows_polytime hr
  choose header hHeader hh using (fun i : Fin 5 => tupField_polytime i)
  let edgeCount (w : Fin 1 → ℕ) := w 0 * w 0 * 4
  obtain ⟨count, hCount, hc⟩ : HasProgram edgeCount := mul (mul (argument 0) (argument 0)) (constant 4)
  let numEdges := count ∘ (fun w => tup [header 0 w])
  have hNum : PolyTimeComputable numEdges := by
    have he : (fun w => tup [header 0 w]) = selfDelim ∘ header 0 := by
      funext w
      simp [tup]
    unfold numEdges
    rw [he]
    exact hCount.comp (StringTransducers.selfDelim_polytime.comp (hHeader 0))
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
    funext w
    simp [StringTransducers.rewriteBits]
  have hId : PolyTimeComputable id := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  let rows := fun w => tup [w, numEdges w]
  have hRows : PolyTimeComputable rows := hId.tup2 hNum
  let gateCode := fun w => affineField 2 0 (numEdges w) ++ gateRows (rows w)
  have hGateCode : PolyTimeComputable gateCode :=
    ((affineField_polytime 2 0).comp hNum).append (hGateRows.comp hRows)
  refine ⟨fun w => tup [header 3 w, gateCode w, reportRows (rows w)], ?_, ?_⟩
  · apply tuple_polytime [header 3, gateCode, reportRows ∘ rows]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact hHeader 3
    · exact hGateCode
    · exact hReportRows.comp hRows
  · intro r _ stride base width ids hKeep ports hPorts
    let msg := tup [unary r, tup (ids.map unary)]
    let w := tagRuntimeInput r stride base width msg
    let m := r * r * 4
    have hw : w = tup (List.ofFn (![unary r, unary stride, unary base, unary width, msg] : Fin 5 → Str)) := rfl
    have hN : numEdges w = unary m := by
      change count (tup [header 0 w]) = _
      rw [hw, hh]
      exact hc (fun _ => r)
    have hWidth : header 3 w = unary width := by rw [hw, hh]; rfl
    have hGate (i : Fin m) : gates (tup [w, unary i.val]) =
        cvqcPrivate10_tagLayerBytes (ports ((rspTagEdgeOrder r).symm i, false)).val (ports ((rspTagEdgeOrder r).symm i, true)).val := by
      let e := (rspTagEdgeOrder r).symm i
      have hi : rspTagEdgeOrder r e = i := (rspTagEdgeOrder r).apply_symm_apply i
      have he := (hRow r stride base width ids hKeep e).1
      rw [hi, ← hPorts e false, ← hPorts e true] at he
      exact he
    have hReport (i : Fin m) : reports (tup [w, unary i.val]) =
        tup [unary (ports ((rspTagEdgeOrder r).symm i, false)).val,
          unary (ports ((rspTagEdgeOrder r).symm i, true)).val] := by
      let e := (rspTagEdgeOrder r).symm i
      have hi : rspTagEdgeOrder r e = i := (rspTagEdgeOrder r).apply_symm_apply i
      have he := (hRow r stride base width ids hKeep e).2
      rw [hi, ← hPorts e false, ← hPorts e true] at he
      exact he
    have hCircuit : gateCode w = encCirc (rspTagEval r width ports).circ := by
      change affineField 2 0 (numEdges w) ++ gateRows (tup [w, numEdges w]) = _
      rw [hN, affineField_spec, Nat.add_zero, hGS, cvqcPrivate10_rspTagEval_gateCode, ← TicketRows.finRange_values,
        List.flatMap_map]
      congr 1
      apply congrArg (fun f => (List.finRange m).flatMap f)
      funext i
      exact hGate i
    have hOut : reportRows (rows w) = wireList (rspTagEval r width ports).outW := by
      change reportRows (tup [w, numEdges w]) = _
      rw [hN, hRS, cvqcPrivate10_rspTagEval_reportCode, ← TicketRows.finRange_values, List.flatMap_map]
      apply congrArg (fun f => (List.finRange m).flatMap f)
      funext i
      exact hReport i
    change tup [header 3 w, gateCode w, reportRows (rows w)] = _
    rw [hWidth, hCircuit, hOut]
    rfl



/-- The public tag header is hardwired before the literal two-field verifier
message enters the clocked classical compiler. -/
def tagProgramHeader (r stride base width gates reports : ℕ) : Str :=
  tup [unary r, unary stride, unary base, unary width, unary gates, unary reports]

/-- Generate the fixed native gate/readout records directly from the public
header and the verifier's original retained-attempt message. -/
theorem tagRawProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (r : ℕ) [NeZero r] (stride base width gates reports : ℕ) (ids : List ℕ)
      (_hKeep : r * r ≤ ids.length) (ports : (RSPTagEdge r × Bool) ↪ Fin width),
      (∀ e b, (ports (e, b)).val = tagWireOrdinal r stride base ids e b) →
      (rspTagEval r width ports).circ.flatten.length ≤ gates →
      (rspTagEval r width ports).outW.length ≤ reports →
      f (tagProgramHeader r stride base width gates reports ++ tup [unary r, tup (ids.map unary)]) =
        rawEvalProgram width gates reports (rspTagEval r width ports) (by exact le_rfl) := by
  obtain ⟨build, hBuild, hb⟩ := tagProgram_polytime
  obtain ⟨assemble, hAssemble, ha⟩ := evalProgram_polytime
  choose field hField hf using (fun i : Fin 8 => tupField_polytime i)
  choose pair hPair hp using (fun i : Fin 2 => tupField_polytime i)
  let payload := fun w => tup [field 6 w, field 7 w]
  let tag := fun w => tup [field 0 w, field 1 w, field 2 w, field 3 w, payload w]
  have hTag : PolyTimeComputable tag := by
    apply tuple_polytime [field 0, field 1, field 2, field 3, payload]
    intro h hh
    simp at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact (hField 6).tup2 (hField 7)
  let prepare := fun w => tup [field 3 w, field 4 w, field 5 w, build (tag w)]
  have hPrepare : PolyTimeComputable prepare := by
    apply tuple_polytime [field 3, field 4, field 5, build ∘ tag]
    intro h hh
    simp at hh
    rcases hh with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hBuild.comp hTag
  refine ⟨fun w => pair 0 (assemble (prepare w)) ++ pair 1 (assemble (prepare w)),
    ((hPair 0).comp (hAssemble.comp hPrepare)).append ((hPair 1).comp (hAssemble.comp hPrepare)), ?_⟩
  intro r _ stride base width gates reports ids hKeep ports hPorts hGate hReport
  let idsCode := tup (ids.map unary)
  let E := rspTagEval r width ports
  let w := tagProgramHeader r stride base width gates reports ++ tup [unary r, idsCode]
  have hw : w = tup (List.ofFn
      (![unary r, unary stride, unary base, unary width, unary gates, unary reports, unary r, idsCode] : Fin 8 → Str)) := by
    simp [w, tagProgramHeader, tup, List.ofFn_succ, List.append_assoc]
  have ht : tag w = tagRuntimeInput r stride base width (tup [unary r, idsCode]) := by
    simp only [tag, payload, hw, hf]
    rfl
  have hPrep : prepare w = tup [unary width, unary gates, unary reports, E.encode] := by
    have h3 : field 3 w = unary width := by rw [hw, hf]; rfl
    have h4 : field 4 w = unary gates := by rw [hw, hf]; rfl
    have h5 : field 5 w = unary reports := by rw [hw, hf]; rfl
    unfold prepare
    rw [h3, h4, h5, ht, hb r stride base width ids hKeep ports hPorts]
  change pair 0 (assemble (prepare w)) ++ pair 1 (assemble (prepare w)) = _
  rw [hPrep, ha width gates reports E (by exact le_rfl) hGate hReport]
  let q := evalProgram width gates reports E (by exact le_rfl)
  change pair 0 q ++ pair 1 q = _
  have hQ : q = tup (List.ofFn (![gateProgram (NativeEvalProgram.evalWord E (by exact le_rfl)) gates,
      readoutProgram (E.outW.map (Fin.castLEEmb (by exact le_rfl))) reports] : Fin 2 → Str)) := rfl
  rw [hQ, hp, hp]
  rfl

private theorem cvqcPrivate10_tagWireOrdinal_log (r stride base width : ℕ) [NeZero r] (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin width)
    (hBank : ∀ i j, (bank (i, j)).val = stride * i.val + base + j.val)
    (e : RSPTagEdge r) (b : Bool) :
    let ids := log.retained.reverse.map RSPRetainedPreparation.attempt
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
    (ports (e, b)).val = tagWireOrdinal r stride base ids e b := by
  let p := rspTagPort r (e, b)
  let ids := log.retained.reverse.map RSPRetainedPreparation.attempt
  let keep := rspTagChosenAttempts r log hKeep hb hn
  let i := rspTagVertexOrder r p.1
  have hi : i.val < ids.length := by simpa [ids] using i.isLt.trans_le hKeep
  have hRead : ids.getD i.val 0 = (keep p.1).val := by
    rw [List.getD_eq_getElem _ _ hi]
    change (log.retained.reverse.map RSPRetainedPreparation.attempt)[i.val]'hi = _
    rw [List.getElem_map]
    rfl
  change (bank (keep p.1, p.2.succ)).val = stride * ids.getD i.val 0 + base + (p.2.val + 1)
  rw [hBank, hRead]
  rfl

/-- The same compiler accepts the exact chronological tag message of the
published verifier prefix, with all wires taken from the retained banks. -/
theorem rspTagRawProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (r stride base width gates reports : ℕ) [NeZero r] (log : RSPAttemptLog)
      (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
      (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
      (bank : (Fin log.attempts × Fin 9) ↪ Fin width),
      (∀ i j, (bank (i, j)).val = stride * i.val + base + j.val) →
      let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
      (rspTagEval r width ports).circ.flatten.length ≤ gates →
      (rspTagEval r width ports).outW.length ≤ reports →
      f (tagProgramHeader r stride base width gates reports ++ rspVerifierTagMessage r log) =
        rawEvalProgram width gates reports (rspTagEval r width ports) (by exact le_rfl) := by
  obtain ⟨f, hf, hs⟩ := tagRawProgram_polytime
  refine ⟨f, hf, ?_⟩
  intro r stride base width gates reports _ log hKeep hb hn bank hBank
  dsimp only
  intro hG hR
  let ids := log.retained.reverse.map RSPRetainedPreparation.attempt
  have hLen : r * r ≤ ids.length := by simpa [ids] using hKeep
  have hMsg : rspVerifierTagMessage r log = tup [unary r, tup (ids.map unary)] := by
    simp only [rspVerifierTagMessage, ids, List.map_map, Function.comp_def]
  rw [hMsg]
  exact hs r stride base width gates reports ids hLen _ (cvqcPrivate10_tagWireOrdinal_log r stride base width log hKeep hb hn bank hBank) hG hR


end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagRuntime


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeProgramEncoding
open BoundedStackExecution Turing E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {m n gates reports cap localWidth : ℕ} (r : ℕ) [NeZero r]

/-- Each data-register fiber contains the exact chronological source product
on the retained banks and arbitrary amplitudes on unused data. -/
def ChronologicalTagFiber (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (data : Fin n ↪ Fin m) (ψ : QState m) : Prop :=
  ∀ z : Qubits m, ∃ unused : QState n,
    (∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x) ∧
    (fun y => ψ (Steane.replaceBits data z y)) = chronologicalBankInput r log hKeep hb hn bank unused

/-- The classical input is fixed and both programmable banks start clear. -/
def TagInterpreterReady {L : Layout m n gates reports} (W : CompilerWires L localWidth cap)
    (a : Qubits localWidth) (ψ : QState m) : Prop :=
  ∀ x, ψ x ≠ 0 → x ∘ W.localBank = a ∧
    ¬gateDirty L x ∧ ¬readoutDirty L x ∧ ¬reportDirty L x ∧
    (∀ j, x (gateProgramWires L j) = false) ∧ (∀ j, x (readoutProgramWires L j) = false)

/-- Once the exact Bell program is computed and loaded, every nonzero final
amplitude gives an accepted report from the fixed physical readout wires. -/
theorem rspTagCompiled_accepted {L : Layout m n gates reports} (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (ψ : QState m) (hReady : TagInterpreterReady W a ψ)
    (hFiber : ChronologicalTagFiber r log hKeep hb hn bank (dataWire L) ψ)
    (x : Qubits m) (hx : runLayered (W.circuit hCap p) ψ x ≠ 0) :
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
    let E := rspTagEval r n ports
    E.circ.flatten.length ≤ gates → E.outW.length = reports →
    b ∘ W.paddedOutput = paddedBank cap (rawEvalProgram n gates reports E (by exact le_rfl)) →
    rspTagReplyAccepted r log (List.ofFn (x ∘ reportWire L)) = true := by
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
  let E := rspTagEval r n ports
  dsimp only
  intro hG hR hOut
  change E.circ.flatten.length ≤ gates at hG
  change E.outW.length = reports at hR
  have hFit : E.N ≤ n := le_rfl
  change b ∘ W.paddedOutput = paddedBank cap (rawEvalProgram n gates reports E hFit) at hOut
  let ζ := runLayered (W.preparation hCap p) ψ
  have hCircuit : runLayered (W.circuit hCap p) ψ = runLayered (NativeEvalProgram.circuit L) ζ := by
    simp only [CompilerWires.circuit, CompilerWires.preparation, ζ, runLayered, List.foldl_append]
  have hInstalled (z : Qubits m) (hz : ζ z ≠ 0) :
      installed L (evalWord E hFit) (evalRoute reports E hFit) z := by
    obtain ⟨hg, hr, _, hgCode, hrCode⟩ := W.preparation_support hCap E hFit p a b hp hOut ψ hReady z hz
    exact ⟨hg, hr, hgCode, hrCode⟩
  obtain ⟨hxG, hxR, hgCode, hrCode⟩ := circuit_installed ζ hInstalled x (hCircuit ▸ hx)
  have hAmplitude := W.run_eval hCap E hFit hG p a b hp ψ
    (fun z hz => ⟨(hReady z hz).1, (hReady z hz).2.1, (hReady z hz).2.2.1, (hReady z hz).2.2.2.1⟩)
    x hxG hxR hgCode hrCode
  let e : Fin n ↪ Fin m := (Fin.castLEEmb hFit).trans (dataWire L)
  have he : e = dataWire L := by ext i; rfl
  let loader := W.loader hCap
  let cleared := Steane.replaceBits (reportWire L) x (fun _ => false)
  let z := loader.before cleared
  let base := Steane.replaceBits W.localBank z a
  let compiled (v : Qubits m) :=
    if (loader.before v) ∘ W.localBank = b then ψ (Steane.replaceBits W.localBank (loader.before v) a) else 0
  let readout (s : Fin reports) := ((E.outW[s.val]?).map (x ∘ e)).getD false
  change runLayered (W.circuit hCap p) ψ x =
    (if x ∘ reportWire L = readout then
      runLayered E.circ (fun y => compiled (Steane.replaceBits e cleared y)) (x ∘ e) else 0) at hAmplitude
  rw [hAmplitude] at hx
  have hReadout : x ∘ reportWire L = readout := by
    by_contra hBad
    exact hx (if_neg hBad)
  rw [if_pos hReadout] at hx
  have hOff (i : Fin localWidth) (j : Fin n) : W.localBank i ≠ e j := W.offGate i _
  have hCompiled (y : Qubits n) : compiled (Steane.replaceBits e cleared y) =
      (if z ∘ W.localBank = b then ψ (Steane.replaceBits e base y) else 0) := by
    unfold compiled
    rw [show loader.before (Steane.replaceBits e cleared y) = Steane.replaceBits e z y from
      HonestSourceEval.Loader.before_data loader hFit cleared y]
    have hLocal : Steane.replaceBits e z y ∘ W.localBank = z ∘ W.localBank := by
      funext i
      exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => hOff i j hj.symm)
    rw [hLocal, HonestSourceEval.replaceComm W.localBank e hOff]
  have hFiberIn : (fun y : Qubits E.N => compiled (Steane.replaceBits e cleared y)) =
      fun y => if z ∘ W.localBank = b then ψ (Steane.replaceBits e base y) else 0 :=
    funext hCompiled
  rw [hFiberIn] at hx
  have hCompiler : z ∘ W.localBank = b := by
    by_contra hBad
    simp only [if_neg hBad] at hx
    exact hx (congrFun (Steane.runLayered_zero E.circ) (x ∘ e))
  simp only [if_pos hCompiler, he] at hx
  obtain ⟨unused, hUnused, hInput⟩ := hFiber base
  rw [hInput] at hx
  have hPass := chronologicalTagReport_accepted r log hKeep hb hn bank unused hUnused (x ∘ dataWire L) hx
  have hRead := HonestSourceEval.take_report E reports hR.le (x ∘ e)
  rw [List.take_of_length_le (by simpa only [List.length_ofFn] using hR.symm.le)] at hRead
  change List.ofFn readout = E.outW.map (x ∘ e) at hRead
  rw [hReadout, hRead, he]
  exact hPass

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagRound


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeProgramEncoding
open BoundedStackExecution NativeRoundSerializer Turing E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Public parameters for the final physical Bell round. The payload is the
original verifier message giving the retained attempt indices. -/
structure TagRoundBounds (r : ℕ) where
  pipeline : PipelineBounds
  packetLength : ℕ
  stride : ℕ
  base : ℕ
  packetFits : (tagProgramHeader r stride base pipeline.data pipeline.gates pipeline.reports).length +
    packetLength ≤ pipeline.cap
  reportLength : pipeline.reports = 8 * r ^ 2

variable {r : ℕ}

abbrev TagRoundBounds.header (d : TagRoundBounds r) : Str :=
  tagProgramHeader r d.stride d.base d.pipeline.data d.pipeline.gates d.pipeline.reports

/-- All qubits of an attempt fit in its affine block of the common data register. -/
def TagRoundBounds.attemptBank (d : TagRoundBounds r) (N : ℕ)
    (hStride : d.base + 9 ≤ d.stride) (hData : N * d.stride ≤ d.pipeline.data) :
    (Fin N × Fin 9) ↪ Fin d.pipeline.data where
  toFun x := ⟨d.stride * x.1.val + d.base + x.2.val, by
    have hb := Nat.mul_le_mul_left d.stride (Nat.succ_le_of_lt x.1.isLt)
    rw [Nat.mul_succ, Nat.mul_comm d.stride N] at hb
    have hw := x.2.isLt
    omega⟩
  inj' := by
    intro x y hxy
    have h := congrArg Fin.val hxy
    change d.stride * x.1.val + d.base + x.2.val = d.stride * y.1.val + d.base + y.2.val at h
    have hx := x.2.isLt
    have hy := y.2.isLt
    have ha : x.1.val = y.1.val := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hl | hl
      · have hb := Nat.mul_le_mul_left d.stride (Nat.succ_le_of_lt hl)
        rw [Nat.mul_succ] at hb
        omega
      · have hb := Nat.mul_le_mul_left d.stride (Nat.succ_le_of_lt hl)
        rw [Nat.mul_succ] at hb
        omega
    have hb : x.2.val = y.2.val := by rw [ha] at h; omega
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

abbrev TagRoundBounds.width (d : TagRoundBounds r) := d.pipeline.width A

def TagRoundBounds.headerWire (d : TagRoundBounds r) : Fin (2 * d.header.length) ↪ Fin (d.width A) :=
  (Fin.castLEEmb (Nat.mul_le_mul_left 2 ((Nat.le_add_right d.header.length d.packetLength).trans d.packetFits))).trans
    (d.pipeline.inputWire A)

def TagRoundBounds.packetWire (d : TagRoundBounds r) : Fin (2 * d.packetLength) ↪ Fin (d.width A) :=
  (wireOffset (2 * d.header.length) (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 2 d.packetFits)).trans
    (d.pipeline.inputWire A)

/-- The last round reads the unaltered padded tag packet, adds its fixed
public header, runs the Bell compiler and reports in the verifier's order. -/
def TagRoundBounds.step (d : TagRoundBounds r) : RoundStep (d.width A) where
  inW := List.ofFn (d.packetWire A)
  circ := singletonLayers (fixedReportCircuit (List.ofFn (d.headerWire A)) (padEnc d.header) ++ d.pipeline.circuit A)
  outW := List.ofFn (reportWire (d.pipeline.layout A))

theorem TagRoundBounds.step_valid (d : TagRoundBounds r) :
    (d.step A).inW.Nodup ∧ (d.step A).outW.Nodup ∧ ∀ l ∈ (d.step A).circ, LayerOk l :=
  ⟨List.nodup_ofFn_ofInjective (d.packetWire A).injective,
    List.nodup_ofFn_ofInjective (reportWire (d.pipeline.layout A)).injective,
    singletonLayers_layerOk _⟩

theorem TagRoundBounds.step_reportLength (d : TagRoundBounds r) : (d.step A).outW.length = 8 * r ^ 2 :=
  List.length_ofFn.trans d.reportLength

theorem TagRoundBounds.step_run (d : TagRoundBounds r) (packet : Str)
    (hPacket : packet.length ≤ d.packetLength) (ψ : QState (d.width A)) :
    runLayered (d.step A).circ (loadX (d.step A).inW (padEnc packet) ψ) =
      runLayered (d.pipeline.circuit A)
        (loadX (List.ofFn (d.pipeline.inputWire A)) (padEnc (d.header ++ packet)) ψ) := by
  unfold TagRoundBounds.step
  rw [singletonLayers_run, show ∀ (c p : Layered (d.width A)) (φ : QState (d.width A)),
    runLayered (c ++ p) φ = runLayered p (runLayered c φ) from fun _ _ _ => List.foldl_append ..,
    fixedReportCircuit_run]
  exact congrArg (runLayered (d.pipeline.circuit A))
    (HonestSourceEval.loadX_joined (d.pipeline.inputWire A) d.header packet hPacket d.packetFits ψ)

theorem replace_xor_mask {m n : ℕ} (data : Fin n ↪ Fin m) (x mask : Qubits m)
    (hMask : ∀ i, mask (data i) = false) (y : Qubits n) :
    (fun j => xor (Steane.replaceBits data x y j) (mask j)) =
      Steane.replaceBits data (fun j => xor (x j) (mask j)) y := by
  funext j
  by_cases h : ∃ i, data i = j
  · obtain ⟨i, rfl⟩ := h
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside, hMask, Bool.xor_false]
  · rw [Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_outside _ _ _ _ h]

theorem _root_.QSampVerif.NativeEvalProgram.PipelineBounds.loaded_ready (d : PipelineBounds) (w : Str) (ψ : QState (d.width A))
    (hReady : TagInterpreterReady (d.compilerWires A) (fun _ => false) ψ) :
    TagInterpreterReady (d.compilerWires A) (Padded.initialBasis A d.cap d.time w)
      (loadX (List.ofFn (d.inputWire A)) (padEnc w) ψ) := by
  let L := d.layout A
  let W := d.compilerWires A
  let mask := xmask (List.ofFn (d.inputWire A)) (padEnc w)
  intro x hx
  let z (i : Fin (d.width A)) := xor (x i) (mask i)
  change ψ z ≠ 0 at hx
  obtain ⟨hLocal, hG, hR, hO, hGP, hRP⟩ := hReady z hx
  have hGate (i : Fin (NativeProgramCode.width d.data d.gates)) :
      z (L.program i) = x (L.program i) := by
    unfold z
    have hOff : ¬∃ j, d.inputWire A j = L.program i :=
      fun ⟨j, hj⟩ => W.offGate (Padded.inputWire A d.cap d.time j) i hj
    change xor (x (L.program i)) (xmask _ _ (L.program i)) = _
    rw [Padded.xmask_ofFn, Steane.replaceBits_outside _ _ _ _ hOff, Bool.xor_false]
  have hRead (i : Fin (NativeProgrammableReadout.width d.data d.reports)) :
      z (L.readout i) = x (L.readout i) := by
    unfold z
    have hOff : ¬∃ j, d.inputWire A j = L.readout i :=
      fun ⟨j, hj⟩ => W.offReadout (Padded.inputWire A d.cap d.time j) i hj
    change xor (x (L.readout i)) (xmask _ _ (L.readout i)) = _
    rw [Padded.xmask_ofFn, Steane.replaceBits_outside _ _ _ _ hOff, Bool.xor_false]
  change ¬gateDirty L z at hG
  change ¬readoutDirty L z at hR
  change ¬reportDirty L z at hO
  change (∀ j, z (gateProgramWires L j) = false) at hGP
  change (∀ j, z (readoutProgramWires L j) = false) at hRP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    have hMask : mask (W.localBank i) = Padded.initialBasis A d.cap d.time w i := by
      let input := Padded.inputWire A d.cap d.time
      unfold mask
      rw [Padded.xmask_ofFn]
      change Steane.replaceBits (input.trans W.localBank) (fun _ => false) (paddedBank d.cap w)
        (W.localBank i) = Steane.replaceBits input (fun _ => false) (paddedBank d.cap w) i
      by_cases h : ∃ j, input j = i
      · obtain ⟨j, rfl⟩ := h
        exact (Steane.replaceBits_inside (input.trans W.localBank) _ _ j).trans
          (Steane.replaceBits_inside input _ _ j).symm
      · have hh : ¬∃ j, (input.trans W.localBank) j = W.localBank i :=
          fun ⟨j, hj⟩ => h ⟨j, W.localBank.injective hj⟩
        rw [Steane.replaceBits_outside _ _ _ _ hh, Steane.replaceBits_outside _ _ _ _ h]
    have hBit := congrFun hLocal i
    change xor (x (W.localBank i)) (mask (W.localBank i)) = false at hBit
    change x (W.localBank i) = _
    rw [← hMask]
    revert hBit
    cases x (W.localBank i) <;> cases mask (W.localBank i) <;> decide
  · simpa only [gateDirty, show z ∘ L.program = x ∘ L.program from funext hGate] using hG
  · simpa only [readoutDirty, show z ∘ L.readout = x ∘ L.readout from funext hRead] using hR
  · simpa only [reportDirty, show ∀ i, z (reportWire L i) = x (reportWire L i) from
      fun i => hRead (NativeProgrammableReadout.report d.data d.reports i)] using hO
  · intro j
    exact (hGate _).symm.trans (hGP j)
  · intro j
    exact (hRead _).symm.trans (hRP j)

theorem TagRoundBounds.loaded_ready (d : TagRoundBounds r) (w : Str) (ψ : QState (d.width A))
    (hReady : TagInterpreterReady (d.pipeline.compilerWires A) (fun _ => false) ψ) :
    TagInterpreterReady (d.pipeline.compilerWires A) (Padded.initialBasis A d.pipeline.cap d.pipeline.time w)
      (loadX (List.ofFn (d.pipeline.inputWire A)) (padEnc w) ψ) :=
  d.pipeline.loaded_ready A w ψ hReady

variable [NeZero r]

theorem rspTagEval_gateLength {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n) :
    (rspTagEval r n ports).circ.flatten.length = 8 * r ^ 2 := by
  let word := fun i : Fin (r * r * 4) => rspTagNativeWord r ports ((rspTagEdgeOrder r).symm i)
  have hLen (l : List (Fin (r * r * 4))) : (l.flatMap word).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih, show (word i).length = 2 from rfl]
      omega
  let rows := [(List.finRange (r * r * 4)).flatMap word]
  change (singletonLayers rows).flatten.length = _
  have hFlat : (singletonLayers rows).flatten = rows.flatten := by
    simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' rows.flatten
  rw [hFlat]
  simp only [rows, List.flatten_cons, List.flatten_nil, List.append_nil, hLen, List.length_finRange]
  ring

private theorem TagRoundBounds.cvqcPrivate12_loaded_fiber (d : TagRoundBounds r) (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin d.pipeline.data) (w : Str) (ψ : QState (d.width A))
    (hFiber : ChronologicalTagFiber r log hKeep hb hn bank (dataWire (d.pipeline.layout A)) ψ) :
    ChronologicalTagFiber r log hKeep hb hn bank (dataWire (d.pipeline.layout A))
      (loadX (List.ofFn (d.pipeline.inputWire A)) (padEnc w) ψ) := by
  let data := dataWire (d.pipeline.layout A)
  let W := d.pipeline.compilerWires A
  let mask := xmask (List.ofFn (d.pipeline.inputWire A)) (padEnc w)
  have hMask (i : Fin d.pipeline.data) : mask (data i) = false := by
    unfold mask
    rw [Padded.xmask_ofFn]
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    exact W.offGate (Padded.inputWire A d.pipeline.cap d.pipeline.time j) (Fin.castLEEmb (by
      unfold NativeProgramCode.width NativeProgramInterpreter.width
      omega) i) hj
  intro x
  obtain ⟨rest, hr, hInput⟩ := hFiber (fun j => xor (x j) (mask j))
  refine ⟨rest, hr, ?_⟩
  funext y
  change ψ (fun j => xor (Steane.replaceBits data x y j) (mask j)) = _
  rw [replace_xor_mask data x mask hMask]
  exact congrFun hInput y

section Interpreter

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- Exact acceptance of the physical readout on honest input banks. The
compiler's word bound is public and independent of the actual retained packet. -/
theorem TagRoundBounds.accepted (d : TagRoundBounds r) (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin d.pipeline.data)
    (hPacket : (rspVerifierTagMessage r log).length ≤ d.packetLength)
    (hTime : M.time.eval (d.header ++ rspVerifierTagMessage r log).length ≤ d.pipeline.time)
    (hCap : (d.header ++ rspVerifierTagMessage r log).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (ψ : QState (d.width M.toTM2ComputableAux))
    (hReady : TagInterpreterReady (d.pipeline.compilerWires M.toTM2ComputableAux) (fun _ => false) ψ)
    (hFiber : ChronologicalTagFiber r log hKeep hb hn bank (dataWire (d.pipeline.layout M.toTM2ComputableAux)) ψ) :
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
    let E := rspTagEval r d.pipeline.data ports
    E.circ.flatten.length ≤ d.pipeline.gates →
    f (d.header ++ rspVerifierTagMessage r log) =
      rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E (by exact le_rfl) →
    ∀ x, runLayered (d.step M.toTM2ComputableAux).circ
      (loadX (d.step M.toTM2ComputableAux).inW (padEnc (rspVerifierTagMessage r log)) ψ) x ≠ 0 →
      rspTagReplyAccepted r log ((d.step M.toTM2ComputableAux).outW.map x) = true := by
  let A := M.toTM2ComputableAux
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
  let packet := rspVerifierTagMessage r log
  let w := d.header ++ packet
  let W := d.pipeline.compilerWires A
  dsimp only
  intro hG hRaw x hx
  obtain ⟨b, hp, hOut⟩ := Padded.circuit_padded_correct M w d.pipeline.time d.pipeline.cap hTime hCap
  change b ∘ W.paddedOutput = paddedBank d.pipeline.cap (f w) at hOut
  rw [hRaw] at hOut
  rw [d.step_run A packet hPacket ψ] at hx
  have hR : (rspTagEval r d.pipeline.data ports).outW.length = d.pipeline.reports :=
    (rspTagNativeStep_report_length r ports).trans d.reportLength.symm
  change rspTagReplyAccepted r log ((List.ofFn (reportWire (d.pipeline.layout A))).map x) = true
  rw [List.map_ofFn]
  exact rspTagCompiled_accepted r W d.pipeline.fits log hKeep hb hn bank _ _ b hp _
    (d.loaded_ready A w ψ hReady) (d.cvqcPrivate12_loaded_fiber A log hKeep hb hn bank w ψ hFiber) x hx hG hR hOut

/-- The physical tag stage consumes the verifier's original next message and
puts all amplitude on replies accepted by its complete predicate. -/
theorem TagRoundBounds.prefix_accepted {S : QFHEScheme} (d : TagRoundBounds r)
    (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : Str) (raw : List Str) (hRound : raw.length = 2 * rspAttemptCount C₀ modes.length depth)
    (hCheck : rspAttemptChecks C₀ depth modes.length
      (rspVerifierPrefixLog S κ L bits C₀ depth modes decode coins raw) = true)
    (hKeep : r * r ≤ (rspVerifierPrefixLog S κ L bits C₀ depth modes decode coins raw).retained.length)
    (hGates : 8 * r ^ 2 ≤ d.pipeline.gates) (hStride : d.base + 9 ≤ d.stride)
    (hData : (rspVerifierPrefixLog S κ L bits C₀ depth modes decode coins raw).attempts * d.stride ≤ d.pipeline.data)
    (ψ : QState (d.width M.toTM2ComputableAux))
    (hReady : TagInterpreterReady (d.pipeline.compilerWires M.toTM2ComputableAux) (fun _ => false) ψ) :
    let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode coins raw
    let packet := rspVerifierTagMessage r log
    let bank := d.attemptBank log.attempts hStride hData
    let hHistory := rspVerifierPrefixLog_retained_banks S κ L bits C₀ depth modes decode coins raw
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hHistory.1 hHistory.2)
    let E := rspTagEval r d.pipeline.data ports
    packet.length ≤ d.packetLength → M.time.eval (d.header ++ packet).length ≤ d.pipeline.time →
    (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap →
    f (d.header ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E (by exact le_rfl) →
    ChronologicalTagFiber r log hKeep hHistory.1 hHistory.2 bank
      (dataWire (d.pipeline.layout M.toTM2ComputableAux)) ψ →
    ∀ x, runLayered (d.step M.toTM2ComputableAux).circ
      (loadX (d.step M.toTM2ComputableAux).inW
        (padEnc (rspVerifierNext S κ L bits C₀ depth r modes decode coins raw)) ψ) x ≠ 0 →
      rspVerifierAccepted S κ L bits C₀ depth r modes decode coins
        (raw ++ [(d.step M.toTM2ComputableAux).outW.map x]) = true := by
  let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode coins raw
  let bank := d.attemptBank log.attempts hStride hData
  have hHistory := rspVerifierPrefixLog_retained_banks S κ L bits C₀ depth modes decode coins raw
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hHistory.1 hHistory.2)
  dsimp only
  intro hPacket hTime hCap hRaw hFiber x hx
  rw [rspVerifierNext_tag S κ L bits C₀ depth r modes decode coins raw hRound,
    show rspAttemptChecks C₀ depth modes.length log = true from hCheck, if_pos rfl] at hx
  have hG : (rspTagEval r d.pipeline.data ports).circ.flatten.length ≤ d.pipeline.gates :=
    (rspTagEval_gateLength ports).le.trans hGates
  apply rspVerifierAccepted_of_tagCheck r κ L bits C₀ depth modes decode coins raw hRound hCheck
  exact d.accepted M log hKeep hHistory.1 hHistory.2 bank hPacket hTime hCap ψ hReady hFiber hG hRaw x hx

end Interpreter

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagRoundSerialization


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeRoundSerializer
open UnaryTupleArithmetic BoundedStackExecution Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

private theorem cvqcPrivate13_normalize_flatten {n : ℕ} (c : Layered n) : (singletonLayers c).flatten = c.flatten := by
  simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' c.flatten

/-- The tag round is serialized from two fields, the unary interpreter bounds
and the hardwired header. The retained-attempt packet is only a runtime input. -/
def TagRoundBounds.args {r : ℕ} (d : TagRoundBounds r) : Fin 7 → ℕ :=
  ![d.pipeline.cap, d.pipeline.time, d.pipeline.data, d.pipeline.gates, d.pipeline.reports,
    d.packetLength, d.header.length]

def TagRoundBounds.serializationInput {r : ℕ} (d : TagRoundBounds r) : Str :=
  tup [input d.args, d.header]

private theorem cvqcPrivate13_tag_input_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ r (d : TagRoundBounds r),
      f (input d.args) = wireList (List.ofFn (d.packetWire A)) :=
  NativeDynamicWireList.wireList_polytime (fun d : Sigma TagRoundBounds => d.2.args)
    (mul (constant 2) (argument 5)) (fun d => d.2.packetWire A) (fun a => 2 * a 6 + a 7)
    (add (mul (constant 2) (argument 6)) (argument 7)) (fun _ _ => rfl) |>.imp fun _ h =>
      ⟨h.1, fun r d => h.2 ⟨r, d⟩⟩

private theorem cvqcPrivate13_tagHeader_mask {r : ℕ} (d : TagRoundBounds r) (i : Fin (d.width A)) :
    xmask (List.ofFn (d.headerWire A)) (padEnc d.header) i = (padEnc d.header).getD i.val false := by
  rw [Padded.xmask_ofFn]
  by_cases hi : i.val < 2 * d.header.length
  · let j : Fin (2 * d.header.length) := ⟨i.val, hi⟩
    have hj : d.headerWire A j = i := Fin.ext rfl
    conv_lhs => rw [← hj]
    exact Steane.replaceBits_inside _ _ _ j
  · have hOff : ¬∃ j, d.headerWire A j = i := by
      rintro ⟨j, h⟩
      have he := congrArg Fin.val h
      change j.val = i.val at he
      exact hi (he ▸ j.isLt)
    rw [Steane.replaceBits_outside _ _ _ _ hOff, List.getD_eq_default]
    simpa [padEnc, List.length_flatMap, List.map_const, List.sum_replicate, Nat.mul_comm] using Nat.le_of_not_gt hi

private theorem cvqcPrivate13_tag_header_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ r (d : TagRoundBounds r),
      f d.header = encCirc (fixedReportCircuit (List.ofFn (d.headerWire A)) (padEnc d.header)) := by
  obtain ⟨active, hActive, ha⟩ := NativeActiveWires.addresses_polytime
  obtain ⟨emit, hEmit, he⟩ := NativeUnaryGateSerialization.circuit_polytime [[Instr.x 0]]
  let pad := StringTransducers.rewriteBits [] [] (fun b => [true, b])
  refine ⟨emit ∘ active ∘ pad,
    hEmit.comp (hActive.comp (StringTransducers.rewriteBits_polytime ..)), fun r d => ?_⟩
  let bits := padEnc d.header
  let wires := (List.finRange (d.width A)).filter (xmask (List.ofFn (d.headerWire A)) bits)
  have hPad : pad d.header = bits := by simp [pad, bits, StringTransducers.rewriteBits, padEnc]
  have hLen : bits.length ≤ d.width A := by
    change (padEnc d.header).length ≤ d.width A
    have hFit := Fintype.card_le_of_injective _ (d.headerWire A).injective
    simpa [padEnc, List.length_flatMap, List.map_const, List.sum_replicate, Nat.mul_comm] using hFit
  have hw : wireList wires = tup ((NativeActiveWires.addresses bits).map unary) := by
    have hMask : xmask (List.ofFn (d.headerWire A)) bits = fun j => bits.getD j.val false :=
      funext (cvqcPrivate13_tagHeader_mask A d)
    have hL : wires.map Fin.val = NativeActiveWires.addresses bits := by
      rw [show wires = (List.finRange (d.width A)).filter (fun j => bits.getD j.val false) from
        congrArg (fun p => (List.finRange (d.width A)).filter p) hMask]
      change List.map Fin.val (List.filter ((fun j : ℕ => bits.getD j false) ∘ Fin.val)
        (List.finRange (d.width A))) = _
      rw [← List.filter_map, TicketRows.finRange_values, NativeActiveWires.filter_ambient _ _ hLen]
    rw [wireList, ← hL, List.map_map]
    rfl
  change emit (active (pad d.header)) = _
  rw [hPad, ha, ← hw, he, NativeUnaryGateSerialization.x_family]
  congr 1
  change singletonLayers ((wires.map Instr.x).map (fun g => [g])) = singletonLayers [wires.map Instr.x]
  have hFlat : ((wires.map Instr.x).map (fun g => [g])) = singletonLayers [wires.map Instr.x] := by
    simp only [singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hFlat]
  exact congrArg (fun l => l.map (fun g => [g])) (cvqcPrivate13_normalize_flatten [wires.map Instr.x])

/-- Uniformly generate the exact public final-step code, including both physical
wire lists and every gate of the padded native interpreter. -/
theorem tagRoundCode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ r (d : TagRoundBounds r),
    f d.serializationInput = roundCode (d.step A) := by
  obtain ⟨arg, hArg, harg⟩ := HonestSourceEval.tupField_polytime (0 : Fin 2)
  obtain ⟨hdr, hHdr, hhdr⟩ := HonestSourceEval.tupField_polytime (1 : Fin 2)
  let fields (i : Fin 5) (a : Fin 7 → ℕ) := a (Fin.castLE (by decide : 5 ≤ 7) i)
  obtain ⟨args, hArgs, hargs⟩ := repack_polytime fields (fun i => argument (Fin.castLE (by decide) i))
  obtain ⟨ins, hIn, hi⟩ := cvqcPrivate13_tag_input_polytime A
  obtain ⟨outs, hOut, ho⟩ := pipelineOutput_polytime A
  obtain ⟨head, hHead, hh⟩ := cvqcPrivate13_tag_header_polytime A
  obtain ⟨pipe, hPipe, hp⟩ := pipelineCircuit_polytime A
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  let parts := fun w => tup [head (hdr w), pipe (args (arg w))]
  have hParts : PolyTimeComputable parts := (hHead.comp hHdr).tup2 (hPipe.comp (hArgs.comp hArg))
  let programs := fun w => tup [ins (arg w), join (parts w), outs (args (arg w))]
  have hPrograms : PolyTimeComputable programs := by
    apply tuple_polytime [ins ∘ arg, join ∘ parts, outs ∘ args ∘ arg]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact hIn.comp hArg
    · exact hJoin.comp hParts
    · exact hOut.comp (hArgs.comp hArg)
  refine ⟨programs, hPrograms, fun r d => ?_⟩
  let a : Fin 2 → Str := ![input d.args, d.header]
  have hInput : d.serializationInput = tup (List.ofFn a) := rfl
  have hArg' : arg d.serializationInput = input d.args := hInput.symm ▸ harg a
  have hHdr' : hdr d.serializationInput = d.header := hInput.symm ▸ hhdr a
  have hA : args (input d.args) = input (pipelineArgs d.pipeline) := by
    rw [hargs]
    congr 1
    funext i
    fin_cases i <;> rfl
  let pre := fixedReportCircuit (List.ofFn (d.headerWire A)) (padEnc d.header)
  let main := d.pipeline.circuit A
  have hActual : parts d.serializationInput = tup ([pre, singletonLayers main].map encCirc) := by
    change tup [head (hdr d.serializationInput), pipe (args (arg d.serializationInput))] = _
    rw [hArg', hHdr', hA, hh, hp]
    rfl
  have hLayers : singletonLayers ([pre, singletonLayers main].flatten) = (d.step A).circ := by
    have hFlat : ([pre, singletonLayers main].flatten).flatten = (pre ++ main).flatten := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_append, cvqcPrivate13_normalize_flatten]
    exact congrArg (fun l => l.map (fun g => [g])) hFlat
  change tup [ins (arg d.serializationInput), join (parts d.serializationInput), outs (args (arg d.serializationInput))] = _
  rw [hArg', hA, hi, ho, hActual, hj, hLayers]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagResources


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeProgramEncoding
open BoundedStackExecution UnaryTupleArithmetic Turing E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The number of Boolean bits needed for the final chronological tag packet.
Each attempt index has unary length at most the total attempt count. -/
def rspTagPacketBound (r attempts : ℕ) : ℕ := 2 * (r + attempts * (2 * attempts + 1)) + 2

/-- The verifier's original two-field tag packet fits the public bound on any
replayed transcript, irrespective of its encrypted or measured contents. -/
theorem rspVerifierTagMessage_length_le (r : ℕ) (log : RSPAttemptLog)
    (hBound : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hUnique : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    (rspVerifierTagMessage r log).length ≤ rspTagPacketBound r log.attempts := by
  let index (i : Fin log.retained.length) : Fin log.attempts :=
    ⟨(log.retained.get i).attempt, hBound _ (List.get_mem ..)⟩
  have hInj : Function.Injective index := by
    intro i j hij
    have he := congrArg Fin.val hij
    let hi : Fin (log.retained.map RSPRetainedPreparation.attempt).length := ⟨i.val, by simpa using i.isLt⟩
    let hj : Fin (log.retained.map RSPRetainedPreparation.attempt).length := ⟨j.val, by simpa using j.isLt⟩
    have hget : (log.retained.map RSPRetainedPreparation.attempt).get hi =
        (log.retained.map RSPRetainedPreparation.attempt).get hj := by
      simp only [List.get_eq_getElem, List.getElem_map]
      exact he
    have hm := (List.nodup_iff_injective_get.mp hUnique) hget
    have hv := congrArg (fun q : Fin (log.retained.map RSPRetainedPreparation.attempt).length => q.val) hm
    exact Fin.ext hv
  have hLen : log.retained.length ≤ log.attempts := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective index hInj
  have hWords (xs : List RSPRetainedPreparation) (h : ∀ p ∈ xs, p.attempt ≤ log.attempts) :
      (tup (xs.map fun p => unary p.attempt)).length ≤ xs.length * (2 * log.attempts + 1) := by
    induction xs with
    | nil => simp [tup]
    | cons p xs ih =>
      have hp := h p List.mem_cons_self
      have ht := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
      change (selfDelim (unary p.attempt) ++ tup (xs.map fun q => unary q.attempt)).length ≤
        (xs.length + 1) * (2 * log.attempts + 1)
      rw [List.length_append, selfDelim_length, Nat.add_mul, Nat.one_mul]
      rw [show (unary p.attempt).length = p.attempt from List.length_replicate]
      omega
  have hIds := (hWords log.retained.reverse (fun p h => (hBound p (List.mem_reverse.mp h)).le)).trans
    (Nat.mul_le_mul_right _ (by simpa only [List.length_reverse] using hLen))
  unfold rspVerifierTagMessage
  rw [show ∀ a b, tup [a, b] = selfDelim a ++ selfDelim b from
    fun a b => by simp only [tup, List.flatMap_cons, List.flatMap_nil, List.append_nil]]
  simp only [List.length_append, selfDelim_length, show (unary r).length = r from List.length_replicate]
  unfold rspTagPacketBound
  omega

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)

private def cvqcPrivate14_tagSize (r : ℕ) : ℕ := 8 * r ^ 2

private def cvqcPrivate14_tagHeader (r attempts stride base : ℕ) : Str :=
  tagProgramHeader r stride base (attempts * stride) (cvqcPrivate14_tagSize r) (cvqcPrivate14_tagSize r)

private def cvqcPrivate14_inputBound (r attempts stride base : ℕ) : ℕ :=
  (cvqcPrivate14_tagHeader r attempts stride base).length + rspTagPacketBound r attempts

/-- Public clock and storage for the exact checker. Its data are the contiguous
attempt banks, and it allocates exactly one gate and one report slot per tag bit. -/
def rspTagBounds (r attempts stride base : ℕ) : TagRoundBounds r :=
  let n := attempts * stride
  let k := cvqcPrivate14_tagSize r
  let size := cvqcPrivate14_inputBound r attempts stride base
  let time := M.time.eval size
  let cap := size + time * pushMax M.tm.m + (k * NativeProgramCode.recordWidth n + k * n)
  ⟨⟨cap, time, n, k, k, Nat.le_add_left ..⟩, rspTagPacketBound r attempts, stride, base,
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..), rfl⟩

theorem rspTagBounds_compiler_fits (r attempts stride base : ℕ) (packet : Str)
    (hPacket : packet.length ≤ rspTagPacketBound r attempts) :
    let d := rspTagBounds M r attempts stride base
    M.time.eval (d.header ++ packet).length ≤ d.pipeline.time ∧
      (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap := by
  let d := rspTagBounds M r attempts stride base
  have hLen : (d.header ++ packet).length ≤ cvqcPrivate14_inputBound r attempts stride base := by
    rw [List.length_append]
    exact Nat.add_le_add_left hPacket _
  refine ⟨evalNat_monotone _ hLen, ?_⟩
  apply (Nat.add_le_add_right hLen _).trans
  exact Nat.le_add_right ..

/-- Compute the public padded Bell interpreter bounds directly from unary
side, attempt count, attempt stride and reference offset. -/
theorem rspTagBounds_polytime : ∃ gen : Str → Str, PolyTimeComputable gen ∧
    ∀ r attempts stride base : ℕ, gen (input ![r, attempts, stride, base]) =
      (rspTagBounds M r attempts stride base).serializationInput := by
  let a0 : Fin 4 := 0
  let r (a : Fin 4 → ℕ) := a a0
  let N (a : Fin 4 → ℕ) := a 1
  let stride (a : Fin 4 → ℕ) := a 2
  let base (a : Fin 4 → ℕ) := a 3
  let data (a : Fin 4 → ℕ) := N a * stride a
  let tags (a : Fin 4 → ℕ) := cvqcPrivate14_tagSize (r a)
  let packet (a : Fin 4 → ℕ) := rspTagPacketBound (r a) (N a)
  have hData : HasProgram data := mul (argument 1) (argument 2)
  have hTags : HasProgram tags := by simpa only [tags, cvqcPrivate14_tagSize, pow_two] using
    (mul (constant 8) (mul (argument a0) (argument a0)))
  have hPacket : HasProgram packet := add
    (mul (constant 2) (add (argument a0) (mul (argument 1) (add (mul (constant 2) (argument 1)) (constant 1)))))
    (constant 2)
  let fields (i : Fin 6) (a : Fin 4 → ℕ) := (![r a, stride a, base a, data a, tags a, tags a] : Fin 6 → ℕ) i
  have hFields (i : Fin 6) : HasProgram (fields i) := by
    fin_cases i
    · exact argument a0
    · exact argument 2
    · exact argument 3
    · exact hData
    · exact hTags
    · exact hTags
  obtain ⟨header, hHeader, hh⟩ := repack_polytime fields hFields
  let headerLen (a : Fin 4 → ℕ) := (cvqcPrivate14_tagHeader (r a) (N a) (stride a) (base a)).length
  have hHdrEq (a : Fin 4 → ℕ) : header (input a) = cvqcPrivate14_tagHeader (r a) (N a) (stride a) (base a) := by
    rw [hh]
    rfl
  have hHeaderLen : HasProgram headerLen :=
    ⟨(fun w => unary w.length) ∘ header, HonestSourceEval.unaryLength_polytime.comp hHeader, fun a => by
      change unary (header (input a)).length = _
      rw [hHdrEq]⟩
  let len (a : Fin 4 → ℕ) := cvqcPrivate14_inputBound (r a) (N a) (stride a) (base a)
  let time (a : Fin 4 → ℕ) := M.time.eval (len a)
  let cap (a : Fin 4 → ℕ) := len a + time a * pushMax M.tm.m +
    (tags a * NativeProgramCode.recordWidth (data a) + tags a * data a)
  have hLen : HasProgram len := add hHeaderLen hPacket
  have hTime : HasProgram time := Padded.polynomial_hasProgram hLen M.time
  have hCap : HasProgram cap := add (add hLen (mul hTime (constant (pushMax M.tm.m))))
    (add (mul hTags (add (constant 5) (add hData hData))) (mul hTags hData))
  let out (i : Fin 7) (a : Fin 4 → ℕ) :=
    (![cap a, time a, data a, tags a, tags a, packet a, headerLen a] : Fin 7 → ℕ) i
  have hOut (i : Fin 7) : HasProgram (out i) := by
    fin_cases i
    · exact hCap
    · exact hTime
    · exact hData
    · exact hTags
    · exact hTags
    · exact hPacket
    · exact hHeaderLen
  obtain ⟨emit, hEmit, he⟩ := repack_polytime out hOut
  refine ⟨fun w => tup [emit w, header w], hEmit.tup2 hHeader, ?_⟩
  intro r₀ N₀ stride₀ base₀
  dsimp only
  rw [he, hHdrEq]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPInitialPad


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms
open scoped Matrix

/-- The base phase exponents of the source's equatorial axes X, Y, F, G. -/
def rspEquatorBase (choice : Fin 4) : ZMod 8 := ![0,2,3,1] choice

def rspEquatorPhase (choice : Fin 4) (label : Bool) : ZMod 8 :=
  rspEquatorBase choice + if label then 4 else 0

/-- The four fair equatorial choices and a fair outcome give the eight
MBQC preparation labels in exactly the original order of axes. -/
noncomputable def rspEquatorPhaseEquiv : Fin 4 × Bool ≃ ZMod 8 :=
  Equiv.ofBijective (fun z => rspEquatorPhase z.1 z.2) (by decide)

inductive RSPComputationLabel
  | computational (label : Bool)
  | equatorial (exponent : ZMod 8)
  deriving DecidableEq

/-- The private description of the one computation qubit in a retained bank. -/
def rspComputationLabel (p : RSPRetainedPreparation) : RSPComputationLabel :=
  let w := p.axes 0
  let lab := p.label 0
  if w = Z then .computational lab else
    let phase : ZMod 8 := ![0,2,0,3,1] w
    .equatorial (phase + if lab then 4 else 0)

theorem rspComputationLabel_computational (p : RSPRetainedPreparation) (h : p.axes 0 = Z) :
    rspComputationLabel p = .computational (p.label 0) := by
  simp only [rspComputationLabel, h, if_true]

theorem rspComputationLabel_equatorial (p : RSPRetainedPreparation) (choice : Fin 4)
    (h : p.axes 0 = RSPComputationMode.equatorial.axis choice) :
    rspComputationLabel p = .equatorial (rspEquatorPhase choice (p.label 0)) := by
  unfold rspComputationLabel
  simp only [h]
  fin_cases choice <;> rfl

private theorem cvqcPrivate15_eighthRoot_cartesian : eighthRoot = ((Real.sqrt 2 : ℂ)⁻¹) * (1 + Complex.I) := by
  have hS : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hInv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hExponent : Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold eighthRoot
  rw [hExponent, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four, hInv]
  push_cast
  ring

private theorem cvqcPrivate15_rspEquatorBase_axis (choice : Fin 4) :
    eighthRoot^(rspEquatorBase choice).val = localCanonicalAxis (RSPComputationMode.equatorial.axis choice) true false := by
  fin_cases choice
  · change eighthRoot^0 = pauliX true false
    simp [pauliX]
  · change eighthRoot^2 = pauliY true false
    rw [eighthRoot_sq]
    rfl
  · change eighthRoot^3 = sourceAxisF true false
    rw [show (3 : ℕ) = 2+1 by decide, pow_succ, eighthRoot_sq, cvqcPrivate15_eighthRoot_cartesian]
    simp [sourceAxisF, pauliX, pauliY, Complex.real_smul]
    ring_nf
    rw [Complex.I_sq]
    ring
  · change eighthRoot^1 = sourceAxisG true false
    rw [pow_one, cvqcPrivate15_eighthRoot_cartesian]
    simp [sourceAxisG, pauliX, pauliY, Complex.real_smul]
    ring_nf

/-- The literal equatorial label gives the lower amplitude phase of the
requested signed eigenstate. -/
theorem rspEquatorPhase_axis (choice : Fin 4) (label : Bool) :
    eighthRoot^(rspEquatorPhase choice label).val =
      (if label then (-1 : ℂ) else 1) * localCanonicalAxis (RSPComputationMode.equatorial.axis choice) true false := by
  cases label
  · have he : rspEquatorPhase choice false = rspEquatorBase choice := by simp [rspEquatorPhase]
    rw [he]
    simpa only [Bool.false_eq_true, if_false, one_mul] using cvqcPrivate15_rspEquatorBase_axis choice
  · change eighthRoot ^ (rspEquatorBase choice + 4).val = (-1 : ℂ) * _
    rw [eighthRoot_pow_add, cvqcPrivate15_rspEquatorBase_axis]
    change _ * eighthRoot^4 = _
    rw [eighthRoot_four]
    simp

/-- A uniformly sampled label, followed by one fresh X coin, is identified
bijectively with the original uniform MBQC X/T pad pair. -/
noncomputable def rspEquatorPadEquiv : (Fin 4 × Bool) × ZMod 2 ≃ ZMod 2 × ZMod 8 :=
  (Equiv.prodComm _ _).trans ((Equiv.prodCongr (Equiv.refl _) rspEquatorPhaseEquiv).trans equatorPadKeyEquiv)

theorem rspEquatorPad_apply (choice : Fin 4) (label : Bool) (x : ZMod 2) :
    rspEquatorPadEquiv ((choice,label),x) = (x,equatorPadExponent x (rspEquatorPhase choice label)) := rfl

theorem rspEquatorPad_state (choice : Fin 4) (label : Bool) (x : ZMod 2) :
    let pad := rspEquatorPadEquiv ((choice,label),x)
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      padXT pad.1 pad.2 *ᵥ equatorialState 0 = ω • equatorialState (rspEquatorPhase choice label) := by
  exact padXT_apply_equator x (rspEquatorPhase choice label)

/-- A computational source label determines the X pad. Every fresh T key
produces the identical computational-basis input. -/
theorem rspComputationalPad_state (label : Bool) (t : ZMod 8) :
    padXT (label.toNat : ZMod 2) t *ᵥ (Pi.single false (1 : ℂ)) = Pi.single label 1 := by
  cases label
  · have h : decide ((0 : ZMod 2) = 1) = false := by decide
    simpa only [Bool.toNat_false, Nat.cast_zero, h] using padXT_apply_basis_zero (0 : ZMod 2) t
  · simpa only [Bool.toNat_true, Nat.cast_one, decide_true] using padXT_apply_basis_zero (1 : ZMod 2) t

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMessageCap


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

/-- A shared message cap for the honest first and second source replies,
the two source questions and the final Bell packet and reply. -/
def rspHonestMessageCap (r attempts packetSize reports : ℕ) : ℕ :=
  packetSize + questionCap + rspTagPacketBound r attempts + reports + 9 + 8 * r ^ 2

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPComputationLabelRuntime


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval

/-- Private encoding used to carry a retained source description into the
MBQC key update. -/
def RSPComputationLabel.encode : RSPComputationLabel → Str
  | .computational b => [false,b]
  | .equatorial u => true :: unary u.val

private def cvqcPrivate17_ordinalComputationLabel (ordinal : Fin 9) (label : Bool) : RSPComputationLabel :=
  if h : 5 ≤ ordinal.val then
    .equatorial (rspEquatorPhase ⟨ordinal.val - 5, by have hm := ordinal.isLt; omega⟩ label)
  else .computational label

private theorem cvqcPrivate17_ordinalComputationLabel_index (mode : RSPComputationMode) (choice : Fin 4) (label : Bool) :
    cvqcPrivate17_ordinalComputationLabel (rspRequestCodeIndex true mode choice) label =
      match mode with
      | .computational => .computational label
      | .equatorial => .equatorial (rspEquatorPhase choice label) := by
  have hc := choice.isLt
  cases mode
  · have h : (rspRequestCodeIndex true .computational choice).val = 1 + choice.val := by
      simp [rspRequestCodeIndex_value,RSPComputationMode.codeBit]
    have hSmall : ¬5 ≤ (rspRequestCodeIndex true .computational choice).val := by rw [h]; omega
    unfold cvqcPrivate17_ordinalComputationLabel
    rw [dif_neg hSmall]
  · have h : (rspRequestCodeIndex true .equatorial choice).val = 5 + choice.val := by
      simp [rspRequestCodeIndex_value,RSPComputationMode.codeBit]
    have hLarge : 5 ≤ (rspRequestCodeIndex true .equatorial choice).val := by rw [h]; omega
    unfold cvqcPrivate17_ordinalComputationLabel
    rw [dif_pos hLarge]
    congr 2
    apply Fin.ext
    change (rspRequestCodeIndex true .equatorial choice).val - 5 = choice.val
    omega

private def cvqcPrivate17_decodeOrdinalLabel (word : Str) : Str :=
  let slot := (packetEvaluationKey word).length % 9
  let label := (packetCiphertext word).getD 0 false
  (cvqcPrivate17_ordinalComputationLabel ⟨slot,Nat.mod_lt _ (by decide)⟩ label).encode

/-- Decode the original computation bit and basis of a kept attempt into
the private description for Protocol 14.1. -/
theorem rspIndexedComputationLabel_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code : Str) (reply : Str × Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        rspIndexedChoice C₀ modes.length d coins i = true →
        let record := rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins (fun _ => reply) i
        f (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply) = (rspComputationLabel record).encode := by
  obtain ⟨index,hIndex,hi⟩ := rspIndexedCodeIndex_polytime hS
  obtain ⟨decode,hDecode,hd⟩ := rspIndexedDecodedFirst_polytime hS
  obtain ⟨read,hRead,hr⟩ := takePrefix_polytime
  obtain ⟨get,hGet,hg⟩ := tupField_polytime (0 : Fin 4)
  obtain ⟨classify,hClassify,hc⟩ := FiniteStateReadout.bounded_polytime 20 cvqcPrivate17_decodeOrdinalLabel
  let frame := StringTransducers.rewriteBits (selfDelim (unary 1)) [] (fun b => [b])
  have hFrame : PolyTimeComputable frame := StringTransducers.rewriteBits_polytime ..
  let label := read ∘ (fun raw => frame (selfDelim raw)) ∘ decode
  have hLabel : PolyTimeComputable label := hRead.comp
    ((hFrame.comp StringTransducers.selfDelim_polytime).comp hDecode)
  let packed (w : Str) := tup [index (get w),label w]
  have hPacked : PolyTimeComputable packed := (hIndex.comp hGet).tup2 hLabel
  refine ⟨classify ∘ packed,hClassify.comp hPacked,?_⟩
  intro C₀ d κ L bits i modes tape code reply hC hD hdK coins hKeep
  let r := coins i
  let A := rspIndexedRequest C₀ d modes coins i
  let record := rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins (fun _ => reply) i
  let j := rspIndexedCodeIndex C₀ d modes coins i
  let w := rspIndexedVoteInput C₀ d κ L bits i modes tape code reply
  let requestInput := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let first := rspAttemptDecode (sourceFirstDecoder code) A r reply.1
  let rawBit := first.getD 0 false
  let retained := (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length
  let chosenMode := modes.getD retained .computational
  let choice := bitsEquivFin 2 r.equatorial
  have hGetSpec : get w = requestInput := hg ![requestInput,code,reply.1,reply.2]
  have hIdx : index (get w) = unary j.val := by rw [hGetSpec]; exact hi C₀ d κ L bits i modes tape hC hD hdK
  have hFirst : decode w = first := hd C₀ d κ L bits i modes tape code reply hC hD hdK
  have hLabelSpec : label w = first.take 1 := by
    dsimp only [label,Function.comp_apply]
    rw [hFirst]
    have he : frame (selfDelim first) = tup [unary 1,first] := by simp [frame,StringTransducers.rewriteBits,tup]
    rw [he]
    exact hr 1 first
  have hPrep : j = rspRequestCodeIndex true chosenMode choice := by
    simp only [j,rspIndexedCodeIndex,hKeep,chosenMode,retained,choice,r]
  have hAxes : record.axes 0 = chosenMode.axis choice := by
    have h : rspChoosePreparation C₀ modes.length d (coins i).keep = true := hKeep
    simp only [record,rspIndexedRetained,rspIndexedRequest,rspAttemptRequestAtCount,h,if_true,rspPreparationAxes_computation,
      chosenMode,retained,choice,r]
  have hLab : record.label 0 = rawBit := rfl
  have hPackedSpec : packed w = tup [unary j.val,first.take 1] := by simp only [packed,hIdx,hLabelSpec]
  have hLen : (packed w).length ≤ 20 := by
    rw [hPackedSpec]
    simp only [tup,List.flatMap_cons,List.flatMap_nil,List.length_append,selfDelim_length,
      unary,List.length_replicate,List.length_take,List.length_nil]
    have hJ := j.isLt
    have hSmall := Nat.min_le_left 1 first.length
    omega
  change classify (packed w) = _
  rw [hc _ hLen,hPackedSpec]
  simp only [cvqcPrivate17_decodeOrdinalLabel,packetEvaluationKey_tup,packetCiphertext_tup,unary,List.length_replicate,
    Nat.mod_eq_of_lt j.isLt,reportPrefix_getD first 0 1 (by decide)]
  change (cvqcPrivate17_ordinalComputationLabel j rawBit).encode = _
  rw [hPrep, cvqcPrivate17_ordinalComputationLabel_index]
  cases hm : chosenMode
  · have hz : record.axes 0 = Z := by rw [hAxes,hm]; rfl
    rw [rspComputationLabel_computational record hz,hLab]
  · have he : record.axes 0 = RSPComputationMode.equatorial.axis choice := hAxes.trans (congrArg (fun x => x.axis choice) hm)
    rw [rspComputationLabel_equatorial record choice he,hLab]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPInitialPadProjectors


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms
open scoped Matrix

/-- The ideal source's signed equatorial projector is exactly the density of
the retained computation state used in the subsequent MBQC preparation. -/
theorem rspEquatorProjector (choice : Fin 4) (label : Bool) :
    (1/2 : ℂ) • ((1 : Matrix Bool Bool ℂ) + (if label then (-1 : ℂ) else 1) •
      localCanonicalAxis (RSPComputationMode.equatorial.axis choice)) =
      (fun a b => equatorialState (rspEquatorPhase choice label) a * star (equatorialState (rspEquatorPhase choice label) b)) := by
  let O := localCanonicalAxis (RSPComputationMode.equatorial.axis choice)
  let sign : ℂ := if label then -1 else 1
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let phase := eighthRoot^(rspEquatorPhase choice label).val
  have hSign : star sign = sign := by cases label <;> simp [sign]
  have hS : star s = s := by simp [s, Complex.star_def]
  have hS2 : s * s = 1/2 := by
    have hsqrt : (Real.sqrt 2 : ℂ)^2 = (2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    change (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1/2
    rw [← pow_two, inv_pow, hsqrt, one_div]
  have hUnit : phase * star phase = 1 := by
    have hn : ‖phase‖ = 1 := by simp [phase,eighthRoot_norm]
    change phase * (starRingEnd ℂ) phase = 1
    rw [Complex.mul_conj', hn]
    norm_num
  have hDiag (b : Bool) : O b b = 0 := by
    fin_cases choice <;> cases b <;>
      simp [O, RSPComputationMode.axis, localCanonicalAxis, X,Y,F,G,pauliX,pauliY,sourceAxisF,sourceAxisG]
  have hAdj : star (O true false) = O false true := by
    fin_cases choice <;>
      simp [O, RSPComputationMode.axis, localCanonicalAxis, X,Y,F,G,pauliX,pauliY,sourceAxisF,sourceAxisG,
        Complex.star_def, Complex.real_smul]
  have hLower : sign * O true false = phase := (rspEquatorPhase_axis choice label).symm
  have hUpper : sign * O false true = star phase := by
    have he := congrArg star hLower
    simpa only [star_mul,hSign,hAdj,mul_comm] using he
  ext i j
  cases i <;> cases j
  · change (1/2 : ℂ) * (1 + sign * O false false) = (s * 1) * star (s * 1)
    simp only [hDiag,mul_zero,add_zero,mul_one,hS,hS2]
  · change (1/2 : ℂ) * (0 + sign * O false true) = (s * 1) * star (s * phase)
    rw [zero_add,hUpper,mul_one,star_mul,hS,← hS2]
    ring
  · change (1/2 : ℂ) * (0 + sign * O true false) = (s * phase) * star (s * 1)
    rw [zero_add,hLower,mul_one,hS,← hS2]
    ring
  · change (1/2 : ℂ) * (1 + sign * O true true) = (s * phase) * star (s * phase)
    rw [hDiag,mul_zero,add_zero,mul_one,star_mul,hS,← hS2]
    calc
      s * s = (s * s) * (phase * star phase) := by rw [hUnit,mul_one]
      _ = (s * phase) * (star phase * s) := by ring

/-- The same statement on the conjugate orientation sector. -/
theorem rspEquatorProjector_conj (choice : Fin 4) (label : Bool) :
    ((1/2 : ℂ) • ((1 : Matrix Bool Bool ℂ) + (if label then (-1 : ℂ) else 1) •
      localCanonicalAxis (RSPComputationMode.equatorial.axis choice))).map star =
      (fun a b => star (equatorialState (rspEquatorPhase choice label) a) * equatorialState (rspEquatorPhase choice label) b) := by
  rw [rspEquatorProjector]
  ext i j
  let ψ := equatorialState (rspEquatorPhase choice label)
  change star (ψ i * star (ψ j)) = star (ψ i) * ψ j
  simp [star_mul, mul_comm]

/-- The source's signed computational projector gives exactly the labeled
basis state on the computation wire. -/
theorem rspComputationalProjector (label : Bool) :
    let ψ : Bool → ℂ := Pi.single label 1
    (1/2 : ℂ) • ((1 : Matrix Bool Bool ℂ) + (if label then (-1 : ℂ) else 1) • localCanonicalAxis Z) =
      (fun a b => ψ a * star (ψ b)) := by
  dsimp only
  rw [show localCanonicalAxis Z = pauliZ from rfl]
  ext i j
  cases label <;> cases i <;> cases j <;>
    norm_num [pauliZ,Matrix.one_apply,Pi.single_apply]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagLabelRuntime


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- A private tag label consists of the original sampled basis and the
corresponding decoded outcome bit. -/
def rspTagLabelCode (label : Axis × Bool) : Str := tup [unary label.1.val, [label.2]]

/-- Read a tag basis and its own outcome from a kept attempt. This uses the
original tag tape segment and the original encrypted first-reply decoder. -/
theorem rspIndexedTagLabel_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code : Str) (reply : Str × Str)
        (port : Fin 8), 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        rspIndexedChoice C₀ modes.length d coins i = true →
        let record := rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins (fun _ => reply) i
        f (tup [rspIndexedVoteInput C₀ d κ L bits i modes tape code reply, unary port.succ.val]) =
          rspTagLabelCode (record.axes port.succ, record.label port.succ) := by
  obtain ⟨decode, hDecode, hd⟩ := rspIndexedDecodedFirst_polytime hS
  obtain ⟨readCoins, hCoins, hc⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨axes, hAxes, ha⟩ := rspTagAxesWord_polytime
  obtain ⟨select, hSelect, hs⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  obtain ⟨readBit, hReadBit, hb⟩ := RSPTapeField.read_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨getRequest, hGetRequest, hRequest⟩ := tupField_polytime (0 : Fin 4)
  obtain ⟨getTags, hGetTags, hTags⟩ := tupField_polytime (2 : Fin 6)
  let row := field 0 ∘ getRequest ∘ field 0
  have hRow : PolyTimeComputable row := (hField 0).comp (hGetRequest.comp (hField 0))
  let axisWord := axes ∘ getTags ∘ readCoins ∘ row
  have hAxisWord : PolyTimeComputable axisWord := hAxes.comp (hGetTags.comp (hCoins.comp hRow))
  let frame := TicketWordAssembly.affineField 1 0
  have hFrame : PolyTimeComputable frame := TicketWordAssembly.affineField_polytime ..
  let idx := frame ∘ field 1
  have hIdx : PolyTimeComputable idx := hFrame.comp (hField 1)
  let axis (w : Str) := select (idx w ++ axisWord w)
  have hAxis : PolyTimeComputable axis := hSelect.comp (hIdx.append hAxisWord)
  let wrap := StringTransducers.rewriteBits (encNat 1) [] (fun b => [b])
  have hWrap : PolyTimeComputable wrap := StringTransducers.rewriteBits_polytime ..
  let bit (w : Str) := readBit (idx w ++ wrap (decode (field 0 w)))
  have hBit : PolyTimeComputable bit := hReadBit.comp (hIdx.append (hWrap.comp (hDecode.comp (hField 0))))
  refine ⟨fun w => tup [axis w, bit w], hAxis.tup2 hBit, ?_⟩
  intro C₀ d κ L bits i modes tape code reply port hC hD hdK coins hKeep
  let seed := coins i
  let request := rspIndexedRequest C₀ d modes coins i
  let H := rspReplayHeader C₀ modes.length d κ L bits tape
  let req := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let input := rspIndexedVoteInput C₀ d κ L bits i modes tape code reply
  let w := tup [input, unary port.succ.val]
  let raw := rspAttemptDecode (sourceFirstDecoder code) request seed reply.1
  let words := [] :: List.ofFn (fun j => unary (sampleRSPTagAxes bits seed.tags j).val)
  let j := port.succ.val
  have hInput : field 0 w = input := hF 0 ![input, unary j]
  have hOrdinal : field 1 w = unary j := hF 1 ![input, unary j]
  have hRowSpec : row w = tup [H, unary i] := by
    dsimp only [row, Function.comp_apply]
    rw [hInput, show getRequest input = req from hRequest ![req,code,reply.1,reply.2]]
    exact hF 0 ![tup [H, unary i], rspModeWord modes]
  have hIdxSpec : idx w = encNat j := by
    dsimp only [idx, Function.comp_apply, frame]
    rw [hOrdinal, TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  have hWords : axisWord w = tup words := by
    dsimp only [axisWord, Function.comp_apply]
    rw [hRowSpec, hc, RSPAttemptCoins.encode_fields, hTags]
    exact ha bits seed.tags
  have hj : j < words.length := by
    have h := port.isLt
    simp only [words, List.length_cons, List.length_ofFn, j, Fin.val_succ]
    omega
  have hLen : (words.take j).length = j := by simp [min_eq_left hj.le]
  have hSplit : words = words.take j ++ words[j] :: words.drop (j+1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hValue : words[j] = unary (sampleRSPTagAxes bits seed.tags port).val := by
    change ([] :: List.ofFn (fun v => unary (sampleRSPTagAxes bits seed.tags v).val))[port.val + 1] = _
    rw [List.getElem_cons_succ, List.getElem_ofFn]
  have hAxisSpec : axis w = unary (sampleRSPTagAxes bits seed.tags port).val := by
    dsimp only [axis]
    rw [hIdxSpec, hWords]
    conv_lhs => rw [hSplit]
    rw [hValue]
    have h := hs (words.take j) (unary (sampleRSPTagAxes bits seed.tags port).val) (tup (words.drop (j+1)))
    rw [hLen] at h
    simpa only [tup, List.flatMap_append, List.flatMap_cons, List.append_assoc] using h
  have hBitSpec : bit w = [raw.getD j false] := by
    dsimp only [bit]
    rw [hIdxSpec, hInput, hd _ _ _ _ _ _ _ _ _ _ hC hD hdK]
    change readBit (encNat j ++ wrap raw) = _
    have hWrapped : wrap raw = encNat 1 ++ raw := by simp [wrap, StringTransducers.rewriteBits]
    rw [hWrapped, hb]
    simp only [List.ofFn_succ, Fin.val_zero, add_zero, List.ofFn_zero]
  change tup [axis w, bit w] = _
  rw [hAxisSpec, hBitSpec]
  have hPrep : rspChoosePreparation C₀ modes.length d seed.keep = true := hKeep
  have hAxisEq : (rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins (fun _ => reply) i).axes port.succ =
      sampleRSPTagAxes bits seed.tags port := by
    simp only [rspIndexedRetained, rspIndexedRequest, rspAttemptRequestAtCount, show
      rspChoosePreparation C₀ modes.length d (coins i).keep = true from hPrep, if_true, rspPreparationAxes_tag]
    rfl
  unfold rspTagLabelCode
  rw [hAxisEq]
  rfl

/-- Serialize all eight private labels of the selected retained bank in
port order. The leading field is reserved for the computation qubit. -/
theorem rspIndexedTagBank_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code : Str) (reply : Str × Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        rspIndexedChoice C₀ modes.length d coins i = true →
        let record := rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins (fun _ => reply) i
        f (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply) =
          tup ([] :: List.ofFn (fun port : Fin 8 => rspTagLabelCode (record.axes port.succ, record.label port.succ))) := by
  obtain ⟨label, hLabel, hl⟩ := rspIndexedTagLabel_polytime hS
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let succ := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hSucc : PolyTimeComputable succ := StringTransducers.rewriteBits_polytime ..
  let row (w : Str) := selfDelim (label (tup [field 0 w, succ (field 1 w)]))
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp
    (hLabel.comp ((hField 0).tup2 (hSucc.comp (hField 1))))
  obtain ⟨emit, hEmit, he⟩ := NativeTemplateStream.indexedRows_polytime hRow
  let eight := StringTransducers.rewriteBits (unary 8) [] (fun _ => [])
  have hEight : PolyTimeComputable eight := StringTransducers.rewriteBits_polytime ..
  have hId : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => false :: emit (tup [w, eight w]),
    (StringTransducers.prepend_polytime [false]).comp (hEmit.comp (hId.tup2 hEight)), ?_⟩
  intro C₀ d κ L bits i modes tape code reply hC hD hdK coins hKeep
  let w := rspIndexedVoteInput C₀ d κ L bits i modes tape code reply
  let record := rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins (fun _ => reply) i
  let entry (j : Fin 8) := rspTagLabelCode (record.axes j.succ, record.label j.succ)
  have hEightSpec : eight w = unary 8 := by
    have heq : List.flatMap (fun _ : Bool => ([] : Str)) w = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp [eight, StringTransducers.rewriteBits, heq]
  have hRowSpec (j : Fin 8) : row (tup [w, unary j.val]) = selfDelim (entry j) := by
    have h₀ : field 0 (tup [w, unary j.val]) = w := hF 0 ![w, unary j.val]
    have h₁ : field 1 (tup [w, unary j.val]) = unary j.val := hF 1 ![w, unary j.val]
    have hSuccEq : succ (unary j.val) = unary j.succ.val := by
      simp [succ, StringTransducers.rewriteBits, unary, List.replicate_succ]
    simp only [row, h₀, h₁, hSuccEq]
    rw [hl C₀ d κ L bits i modes tape code reply j hC hD hdK hKeep]
  have hItems : (List.range 8).flatMap (fun j => row (tup [w, unary j])) = tup (List.ofFn entry) := by
    have hrange : List.range 8 = List.ofFn (fun j : Fin 8 => j.val) := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        rw [List.getElem_range, List.getElem_ofFn]
    simp only [hrange, tup, List.flatMap_def, List.map_ofFn, Function.comp_apply]
    exact congrArg List.flatten (congrArg List.ofFn (funext hRowSpec))
  change false :: emit (tup [w, eight w]) = tup ([] :: List.ofFn entry)
  rw [hEightSpec, he, hItems]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedRows


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval

/-- A row program for the private data of one retained attempt. -/
def RSPRetainedRowProgram (S : QFHEScheme) (serialize : RSPRetainedPreparation → Str) : Prop :=
  ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code : Str) (reply : Str × Str),
      1 ≤ C₀ → 0 < d → d ≤ modes.length →
      let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
      rspIndexedChoice C₀ modes.length d coins i = true →
      let record := rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins (fun _ => reply) i
      f (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply) = serialize record

/-- Read the chronological retained records from the literal verifier view.
The row program sees the original key, query and clipped replies for its
selected attempt, each recovered from the same view and private tape. -/
theorem rspVerifierRetainedRows_polytime {S : QFHEScheme} (hS : S.Efficient)
    (serialize : RSPRetainedPreparation → Str) (hRow : RSPRetainedRowProgram S serialize) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (tape code : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
        modes.length ≤ log.retained.length →
        f (rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes tape code (V.view input tape tr)) =
          tup (log.retained.reverse.map serialize) := by
  obtain ⟨keepIds, hKeepIds, hi⟩ := rspVerifierKeptIndicesWord_polytime hS
  obtain ⟨find, hFind, hf⟩ := unaryTupleLookup_polytime
  obtain ⟨reply, hReply, hr⟩ := rspVerifierAttemptReplies_polytime
  obtain ⟨body, hBody, hBodySpec⟩ := hRow
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose inner hInner hI using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨getK, hGetK, hg⟩ := tupField_polytime (1 : Fin 7)
  let original := field 0
  let context (j : Fin 4) := inner j ∘ field 0 ∘ original
  let attempts := field 1 ∘ original
  have hContext (j : Fin 4) : PolyTimeComputable (context j) := (hInner j).comp ((hField 0).comp (hField 0))
  let ids := keepIds ∘ (fun w => tup [context 0 w, attempts w])
  have hIDs : PolyTimeComputable ids := hKeepIds.comp ((hContext 0).tup2 ((hField 1).comp (hField 0)))
  let chosen := find ∘ (fun w => tup [field 1 w, ids w])
  have hChosen : PolyTimeComputable chosen := hFind.comp ((hField 1).tup2 hIDs)
  let viewPair := reply ∘ (fun w => tup [chosen w, context 3 w])
  have hViewPair : PolyTimeComputable viewPair := hReply.comp (hChosen.tup2 (hContext 3))
  let coordinate (j : Fin 2) := field j ∘ viewPair
  let request (w : Str) := tup [tup [context 0 w, chosen w], context 1 w]
  have hRequest : PolyTimeComputable request := ((hContext 0).tup2 hChosen).tup2 (hContext 1)
  let args (w : Str) := tup [request w, context 2 w, coordinate 0 w, coordinate 1 w]
  have hArgs : PolyTimeComputable args := by
    apply UnaryTupleArithmetic.tuple_polytime [request, context 2, coordinate 0, coordinate 1]
    intro f h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hRequest
    · exact hContext 2
    · exact (hField 0).comp hViewPair
    · exact (hField 1).comp hViewPair
  let one := selfDelim ∘ body ∘ args
  have hOne : PolyTimeComputable one := StringTransducers.selfDelim_polytime.comp (hBody.comp hArgs)
  obtain ⟨run, hRun, hs⟩ := NativeTemplateStream.indexedRows_polytime hOne
  let keptCount := getK ∘ inner 0 ∘ field 0
  have hKeptCount : PolyTimeComputable keptCount := hGetK.comp ((hInner 0).comp (hField 0))
  have hId : PolyTimeComputable (id : Str → Str) := by
    have heq : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    rw [← heq]
    exact StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => run (tup [w, keptCount w]), hRun.comp (hId.tup2 hKeptCount), ?_⟩
  intro V input tr C₀ d κ L bits modes tape code hC hd hdK raw log hAdequate
  let K := modes.length
  let n := tr.length / 2
  let H := rspReplayHeader C₀ K d κ L bits tape
  let view := V.view input tape tr
  let head := tup [H, rspModeWord modes, code, view]
  let w := rspVerifierCounterInput C₀ d κ L bits n modes tape code view
  let coins (j : ℕ) := rspAttemptCoinsAt S κ L bits j tape
  let choose := rspIndexedChoice C₀ K d coins
  let kept := rspKeptIndices choose K n
  let responses (j : ℕ) := (rspCompletedReplies raw).getD j ([], [])
  let records := rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins responses
  have hRaw : raw.length / 2 = n := by simp [raw, n]
  have hLog : log = rspIndexedLog (sourceFirstDecoder code) C₀ d modes coins responses n := by
    unfold log
    rw [rspVerifierPrefixLog_eq_indexed, hRaw]
  have hRetained : log.retained.reverse = kept.map records := by
    rw [hLog]
    exact List.reverse_reverse _
  have hKeepSize : K ≤ kept.length := by simpa only [← List.length_map records, ← hRetained, List.length_reverse] using hAdequate
  have hExact : kept.length = K := le_antisymm (by rw [rspKeptIndices_count]; exact Nat.min_le_left _ _) hKeepSize
  have hHead : field 0 w = head := hF 0 ![head, unary n]
  have hKeptCountEq : keptCount w = unary K := by
    dsimp only [keptCount, Function.comp_apply]
    rw [hHead, show inner 0 head = H from hI 0 ![H,rspModeWord modes,code,view]]
    exact hg ![unary C₀,unary K,unary d,unary κ,unary L,unary bits,tape]
  let expected (v : Fin K) := serialize (records (kept[v.val]'(v.isLt.trans_le hKeepSize)))
  have hActual (v : Fin K) : one (tup [w, unary v.val]) = selfDelim (expected v) := by
    let u := tup [w, unary v.val]
    let i := kept[v.val]'(v.isLt.trans_le hKeepSize)
    have hOriginal : original u = w := hF 0 ![w, unary v.val]
    have hAttempt : attempts u = unary n := by
      change field 1 (original u) = _
      rw [hOriginal]
      exact hF 1 ![head,unary n]
    have hCtx (j : Fin 4) : context j u = (![H,rspModeWord modes,code,view] : Fin 4 → Str) j := by
      change inner j (field 0 (original u)) = _
      rw [hOriginal, hHead]
      exact hI j ![H,rspModeWord modes,code,view]
    have hIds : ids u = tup (kept.map unary) := by
      dsimp only [ids, Function.comp_apply]
      rw [hCtx, hAttempt]
      exact hi C₀ K d κ L bits n tape hC hd hdK
    have hChosenEq : chosen u = unary i := by
      dsimp only [chosen, Function.comp_apply]
      rw [show field 1 u = unary v.val from hF 1 ![w,unary v.val], hIds]
      have hv : v.val < (kept.map unary).length := by simp only [List.length_map]; exact v.isLt.trans_le hKeepSize
      rw [hf (kept.map unary) v.val hv, List.getElem_map]
    have hI : i ∈ (List.range n).filter choose := List.mem_of_mem_take (List.getElem_mem _)
    obtain ⟨hin, hSelect⟩ := List.mem_filter.mp hI
    have hBound := List.mem_range.mp hin
    have hRawPair : viewPair u = tup [(responses i).1,(responses i).2] := by
      dsimp only [viewPair, Function.comp_apply]
      rw [hChosenEq, hCtx]
      exact hr V input tape tr i (by omega)
    have hCoord (j : Fin 2) : coordinate j u = (![(responses i).1,(responses i).2] : Fin 2 → Str) j := by
      dsimp only [coordinate, Function.comp_apply]
      rw [hRawPair]
      exact hF j ![(responses i).1,(responses i).2]
    have hArgsEq : args u = rspIndexedVoteInput C₀ d κ L bits i modes tape code (responses i) := by
      simp only [args, request, hCtx, hChosenEq, hCoord]
      rfl
    dsimp only [one, Function.comp_apply]
    rw [hArgsEq, hBodySpec C₀ d κ L bits i modes tape code (responses i) hC hd hdK hSelect]
    rfl
  have hExpected : List.ofFn expected = log.retained.reverse.map serialize := by
    rw [hRetained, List.map_map]
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_map,hExact]
    · intro j hj hj'
      rw [List.getElem_ofFn, List.getElem_map]
      rfl
  change run (tup [w, keptCount w]) = _
  rw [hKeptCountEq, hs, ← hExpected]
  have hrange : List.range K = List.ofFn (fun j : Fin K => j.val) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      rw [List.getElem_range, List.getElem_ofFn]
  simp only [hrange,tup,List.flatMap_def,List.map_ofFn]
  exact congrArg List.flatten (congrArg List.ofFn (funext hActual))

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagEdgeRuntime


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval

private def cvqcPrivate21_readTagAxis (w : Str) : Axis := ⟨w.length % 5, Nat.mod_lt _ (by decide)⟩

private theorem cvqcPrivate21_readTagAxis_unary (a : Axis) : cvqcPrivate21_readTagAxis (unary a.val) = a := by
  apply Fin.ext
  change (unary a.val).length % 5 = a.val
  simp only [unary, List.length_replicate, Nat.mod_eq_of_lt a.isLt]

private def cvqcPrivate21_readTagLabel (w : Str) : Axis × Bool :=
  (cvqcPrivate21_readTagAxis (packetEvaluationKey w), (packetCiphertext w).getD 0 false)

private theorem cvqcPrivate21_readTagLabel_code (label : Axis × Bool) : cvqcPrivate21_readTagLabel (rspTagLabelCode label) = label := by
  simp [cvqcPrivate21_readTagLabel, rspTagLabelCode, cvqcPrivate21_readTagAxis_unary]

private def cvqcPrivate21_edgeVote (w : Str) : Str :=
  let left := cvqcPrivate21_readTagLabel (packetEvaluationKey w)
  let right := cvqcPrivate21_readTagLabel (packetEvaluationKey (packetCiphertext w))
  let raw := packetCiphertext (packetCiphertext w)
  [rspTagEdgeAccepted left right (raw.getD 0 false) (raw.getD 1 false)]

/-- The private predicate for one actual tag edge, including the minus sign
for the YY eigenvalue, is a certified polynomial-time string program. -/
theorem rspTagEdgeAccepted_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (left right : Axis × Bool) (x z : Bool),
      f (tup [rspTagLabelCode left, tup [rspTagLabelCode right, [x,z]]]) =
        [rspTagEdgeAccepted left right x z] := by
  obtain ⟨f, hf, hs⟩ := FiniteStateReadout.bounded_polytime 90 cvqcPrivate21_edgeVote
  refine ⟨f, hf, ?_⟩
  intro a b x z
  have ha := a.1.isLt
  have hb := b.1.isLt
  have hl : (tup [rspTagLabelCode a, tup [rspTagLabelCode b, [x,z]]]).length ≤ 90 := by
    simp only [rspTagLabelCode, tup, List.flatMap_cons, List.flatMap_nil, List.length_append,
      selfDelim_length, List.length_cons, List.length_nil, unary, List.length_replicate]
    omega
  rw [hs _ hl]
  simp only [cvqcPrivate21_edgeVote, packetEvaluationKey_tup, packetCiphertext_tup, cvqcPrivate21_readTagLabel_code]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagTablePredicate


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic NativeMeasurement

private def cvqcPrivate22_tagBasisRow (r : ℕ) (label : RSPTagVertex r × Fin 8 → Axis × Bool) (v : RSPTagVertex r) : List Str :=
  [] :: List.ofFn fun j => rspTagLabelCode (label (v,j))

/-- Private chronological table with one field for each actual tag port. -/
def rspTagPrivateTable (r : ℕ) [NeZero r] (label : RSPTagVertex r × Fin 8 → Axis × Bool) : Str :=
  tup (List.ofFn fun i => tup (cvqcPrivate22_tagBasisRow r label ((rspTagVertexOrder r).symm i)))

/-- Check a single edge of the private table using the original modular
port schedule and the two literal report offsets. -/
theorem rspTagTableEdge_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (r : ℕ) [NeZero r] (label : RSPTagVertex r × Fin 8 → Axis × Bool) (b : Str) (e : RSPTagEdge r),
      let j := rspTagEdgeReportIndex r e
      f (tup [tup [unary r, rspTagPrivateTable r label, b], unary (rspTagEdgeOrder r e).val]) =
        [rspTagEdgeAccepted (label (rspTagPort r (e,false))) (label (rspTagPort r (e,true)))
          (b.getD j false) (b.getD (j+1) false)] := by
  obtain ⟨lookup, hLookup, hl⟩ := unaryTupleLookup_polytime
  obtain ⟨read, hRead, hr⟩ := RSPTapeField.read_polytime
  obtain ⟨vote, hVote, hv⟩ := rspTagEdgeAccepted_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose inside hInside hI using (fun j : Fin 3 => tupField_polytime j)
  choose atPort hAtPort hPort using tagPortRow_component_polytime
  let header := outer 0
  let index := outer 1
  let field (j : Fin 3) := inside j ∘ header
  have hField (j : Fin 3) : PolyTimeComputable (field j) := (hInside j).comp (hOuter 0)
  let coordinates (w : Str) := tup [field 0 w, index w]
  have hCoordinates : PolyTimeComputable coordinates := (hField 0).tup2 (hOuter 1)
  let address (j : Fin 4) := atPort j ∘ coordinates
  have hAddr (j : Fin 4) : PolyTimeComputable (address j) := (hAtPort j).comp hCoordinates
  let bank (b : Bool) (w : Str) := lookup (tup [address (if b then 1 else 0) w, field 1 w])
  let entry (b : Bool) (w : Str) := lookup (tup [address (if b then 3 else 2) w, bank b w])
  have hBank (b : Bool) : PolyTimeComputable (bank b) := hLookup.comp ((hAddr _).tup2 (hField 1))
  have hEntry (b : Bool) : PolyTimeComputable (entry b) := hLookup.comp ((hAddr _).tup2 (hBank b))
  let offset := TicketWordAssembly.affineField 2 0
  let wrap := StringTransducers.rewriteBits (encNat 2) [] (fun b => [b])
  have hWrap : PolyTimeComputable wrap := StringTransducers.rewriteBits_polytime ..
  let report (w : Str) := read (offset (index w) ++ wrap (field 2 w))
  have hReport : PolyTimeComputable report := hRead.comp
    (((TicketWordAssembly.affineField_polytime _ _).comp (hOuter 1)).append (hWrap.comp (hField 2)))
  let args (w : Str) := tup [entry false w, tup [entry true w, report w]]
  refine ⟨vote ∘ args, hVote.comp ((hEntry false).tup2 ((hEntry true).tup2 hReport)), ?_⟩
  intro r hz label raw e j
  let k := (rspTagEdgeOrder r e).val
  let table := List.ofFn fun i => tup (cvqcPrivate22_tagBasisRow r label ((rspTagVertexOrder r).symm i))
  let h := tup [unary r, tup table, raw]
  let w := tup [h, unary k]
  have hIndex : index w = unary k := hO 1 ![h,unary k]
  have hHeader : header w = h := hO 0 ![h,unary k]
  have hFieldSpec (i : Fin 3) : field i w = (![unary r,tup table,raw] : Fin 3 → Str) i := by
    dsimp only [field, Function.comp_apply]
    rw [hHeader]
    exact hI i ![unary r,tup table,raw]
  have hAddress (i : Fin 4) : address i w = unary (tagPortRow ![r,k] i) := by
    dsimp only [address, Function.comp_apply, coordinates]
    rw [hFieldSpec, hIndex]
    exact hPort i ![r,k]
  have hEntrySpec (b : Bool) : entry b w = rspTagLabelCode (label (rspTagPort r (e,b))) := by
    let p := rspTagPort r (e,b)
    let v := rspTagVertexOrder r p.1
    have hVertexEq : address (if b then 1 else 0) w = unary v.val := by
      rw [hAddress, tagPortRow_exact r e]
      cases b <;> rfl
    have hOffsetEq : address (if b then 3 else 2) w = unary p.2.succ.val := by
      rw [hAddress, tagPortRow_exact r e]
      cases b <;> rfl
    have hV : v.val < table.length := by rw [List.length_ofFn]; exact v.isLt
    have hBankValue : bank b w = tup (cvqcPrivate22_tagBasisRow r label p.1) := by
      dsimp only [bank]
      rw [hVertexEq, hFieldSpec]
      change lookup (tup [unary v.val,tup table]) = _
      rw [hl table v.val hV]
      change (List.ofFn (fun i => tup (cvqcPrivate22_tagBasisRow r label ((rspTagVertexOrder r).symm i))))[v.val] = _
      rw [List.getElem_ofFn]
      simp [v]
    have hQ : p.2.succ.val < (cvqcPrivate22_tagBasisRow r label p.1).length := by
      rw [cvqcPrivate22_tagBasisRow, List.length_cons, List.length_ofFn]
      exact p.2.succ.isLt
    dsimp only [entry]
    rw [hOffsetEq, hBankValue, hl _ _ hQ]
    simp only [cvqcPrivate22_tagBasisRow, Fin.val_succ, List.getElem_cons_succ, List.getElem_ofFn]
    rfl
  have hStart : 2*k = j := by
    have h := rspTagReportOrder_index r e false
    change 0 + 2*k = j+0 at h
    simpa only [zero_add, add_zero] using h
  have hReportEq : report w = [raw.getD j false, raw.getD (j+1) false] := by
    dsimp only [report, offset]
    rw [hIndex, hFieldSpec, TicketWordAssembly.affineField_spec, Nat.add_zero, hStart]
    have hWrapped : wrap raw = encNat 2 ++ raw := by simp [wrap, StringTransducers.rewriteBits]
    change read (encNat j ++ wrap raw) = _
    rw [hWrapped, hr]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.add_zero]
  change vote (args w) = _
  rw [show args w = tup [rspTagLabelCode (label (rspTagPort r (e,false))),
      tup [rspTagLabelCode (label (rspTagPort r (e,true))), [raw.getD j false,raw.getD (j+1) false]]] by
    simp only [args, hEntrySpec, hReportEq]]
  exact hv _ _ _ _

end QSampVerif.HNTest

end


