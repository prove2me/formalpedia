-- Prove2me | Definitions.hex_e5.hex_df.Def_CVQC_StatePreparation_fc0af10d2e
-- name    : CVQC_StatePreparation_fc0af10d2e
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T00:34:47.406477+00:00
-- url     : https://prove2.me/theorems/e5df2f6d-37cd-558c-bfec-81ec9c04be61
-- title:
--   Physical source scoring and serialized Hadamard–nonlocality tests
-- statement:
--   - **HN Source Physical Score.** Summing the actual second report computes the bounded effect on the retained reference. The first ciphertext report is kept as an explicit outcome.
--   - **HN Source Schedule Serialization.** The two physically attached responses have one exact polynomial-time serialization from the public source family. The Bob circuit is fixed for the chosen literal-question bound.
--   - **Honest Source Eval Bounds.** Source data shared by the schedule generator and the ciphertext round.
--   - **HN Bell Projection Soundness.** A literal X/X or Z/Z Bell comparison certifies the corresponding projector of the exact signed representation on every first report.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNSourcePhysicalScore](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourcePhysicalScore.lean), [Lem_QSampVerif_HNSourceScheduleSerialization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourceScheduleSerialization.lean), [Lem_QSampVerif_HonestSourceEvalBounds](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestSourceEvalBounds.lean), [Lem_QSampVerif_HNBellProjectionSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNBellProjectionSoundness.lean), [Lem_QSampVerif_HNMixedParityDecomposition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMixedParityDecomposition.lean), [Lem_QSampVerif_HNProjectionIntersections](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNProjectionIntersections.lean), [Lem_QSampVerif_HNSourcePreparationMarginal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourcePreparationMarginal.lean), [Lem_QSampVerif_HNChshResidualSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNChshResidualSoundness.lean), [Lem_QSampVerif_HNJointBellProjection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNJointBellProjection.lean), [Lem_QSampVerif_HNLinearRigidity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNLinearRigidity.lean), [Lem_QSampVerif_HNMixedRigidity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNMixedRigidity.lean), [Lem_QSampVerif_HNRealWeightedInterference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNRealWeightedInterference.lean), [Lem_QSampVerif_HNBellRepresentedSigns](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNBellRepresentedSigns.lean), [Lem_QSampVerif_HNChshAxisComparison](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNChshAxisComparison.lean), [Lem_QSampVerif_HNExactChshSign](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNExactChshSign.lean), [Lem_QSampVerif_HNPreparedSourceDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPreparedSourceDensity.lean), [Lem_QSampVerif_HNSignBellProjection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSignBellProjection.lean), [Lem_QSampVerif_HNWeightedRigiditySwitch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNWeightedRigiditySwitch.lean), [Lem_QSampVerif_HonestSourceEvalResources](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestSourceEvalResources.lean), [Lem_QSampVerif_HNBellSignRepresentation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNBellSignRepresentation.lean), [Lem_QSampVerif_HNChshSignSoundness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNChshSignSoundness.lean), [Lem_QSampVerif_HNEdgeSignProxy](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNEdgeSignProxy.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNSourcePhysicalScore.lean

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

import Definitions.hex_dc.hex_26.Def_CVQC_StatePreparation_7cfb3070fa
import Definitions.hex_4d.hex_b9.Def_CVQC_StatePreparation_c577613c51
import Definitions.hex_21.hex_b3.Def_CVQC_Compiler_1b9866a3f8
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_12.hex_65.Def_CVQC_StatePreparation_47516077c8
import Definitions.hex_34.hex_14.Def_CVQC_StatePreparation_6dddccbb9b
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_28.hex_4c.Def_CVQC_StatePreparation_3d164d3d11
import Definitions.hex_89.hex_41.Def_CVQC_StatePreparation_6484c888ce
import Definitions.hex_9e.hex_3e.Def_CVQC_Authentication_38f8c303ce
import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db
import Definitions.hex_62.hex_9b.Def_CVQC_UnaryLength


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourcePhysicalScore


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeFiniteChoice
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem cvqcPrivate1_readout_weight {n : ℕ} (w : List (Fin n)) (ψ : QState n)
    (accept : Qubits w.length → Bool) :
    (∑ b : Qubits w.length, if accept b then bornWeight (project w b ψ) else 0) =
      ∑ x : Qubits n, if accept (fun i => x (w.get i)) then ‖ψ x‖ ^ 2 else 0 := by
  have hTerm (b : Qubits w.length) :
      (if accept b then bornWeight (project w b ψ) else 0) =
        ∑ x : Qubits n, if accept b ∧ (fun i => x (w.get i)) = b then ‖ψ x‖ ^ 2 else 0 := by
    by_cases ha : accept b = true
    · simp only [ha, if_true, true_and, bornWeight, project]
      apply Finset.sum_congr rfl
      intro x _
      by_cases he : (fun i => x (w.get i)) = b
      · rw [if_pos he, if_pos (fun i => congrFun he i)]
      · rw [if_neg he, if_neg (fun h => he (funext h))]
        simp
    · simp [ha]
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  let a : Qubits w.length := fun i => x (w.get i)
  rw [Finset.sum_eq_single a]
  · simp [a]
  · intro b _ hb
    have h : (fun i => x (w.get i)) ≠ b := fun eq => hb eq.symm
    exact if_neg (fun he => h he.2)
  · simp

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

private theorem cvqcPrivate1_attachedSecond_reportLength (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11) :
    (attachedSecond A d capacity hK.ge).outW.length = 9 := by
  simp [attachedSecond]

theorem attachedSecond_report (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (x : Qubits (scheduleWidth A d capacity)) :
    List.ofFn (fun i => x ((attachedSecond A d capacity hK.ge).outW.get i)) =
      bodyReport (secondBodyBasis A d capacity hK x) := by
  apply List.ext_getElem
  · simp [bodyReport, cvqcPrivate1_attachedSecond_reportLength A d capacity hK]
  · intro i hi hj
    have ht : i < 9 := by simpa [bodyReport] using hj
    have hL : i < ((List.ofFn (secondReportWire capacity)).map (secondBank A d capacity hK.ge)).length := by
      simpa using ht
    have hR : i < (List.ofFn (secondBodyBasis A d capacity hK x ∘ secondLayout.report)).length := by
      simpa using ht
    rw [List.getElem_ofFn]
    change x (((List.ofFn (secondReportWire capacity)).map (secondBank A d capacity hK.ge))[i]'hL) =
      (List.ofFn (secondBodyBasis A d capacity hK x ∘ secondLayout.report))[i]'hR
    rw [List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
    rfl

def secondResponseState (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (packet : Str) (a : Qubits (attachedFirst A d capacity).outW.length) (q : Question 9) :
    QState (scheduleWidth A d capacity) :=
  let P := attachedSecond A d capacity hK.ge
  runLayered P.circ (loadX P.inW (padEnc q.code) (afterFirstReport A d capacity packet a))

theorem secondResponseState_apply (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (packet : Str) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k)
    (hFirst : ∀ z,
      runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) z =
        if d.sameSpectators A E hFit base z ∧
            z ∘ d.reportWires A = evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) then
          φ (z ∘ d.evalInput A E hFit, z ∘ d.reference A)
        else 0)
    (a : Qubits (attachedFirst A d capacity).outW.length)
    (q : Question 9) (ha : q.answerBits ≤ 9) (hc : q.code.length ≤ capacity)
    (x : Qubits (scheduleWidth A d capacity)) :
    secondResponseState A d capacity hK packet a q x =
      if SecondOutputReady A d capacity hK E hFit base (firstReportEquiv A d capacity a) q x then
        runLayered (questionCircuit secondLayout q ha) (auxiliarySeed (sourceRefFits d hK)
          (fun y => paddedProject E hReports (firstReportEquiv A d capacity a) φ
            ((x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit, y))) (secondBodyBasis A d capacity hK x)
      else 0 := by
  let α := firstReportEquiv A d capacity a
  let e := secondBank A d capacity hK.ge
  let z := x ∘ firstBank A d capacity
  let M := questionCircuit secondLayout q ha
  have hRun := attachedSecond_projected_run A d capacity hK packet E hFit hReports base φ hFirst a q ha hc x
  change secondResponseState A d capacity hK packet a q x =
    NativeFiniteChoice.state (questionWires capacity)
      (fun b => if b = paddedBank capacity q.code then
        runLayered M (projectedSecondBody A d capacity hK E hFit hReports base φ α x) else 0) (x ∘ e) at hRun
  rw [hRun, state_apply]
  by_cases hClean : ∀ i, (x ∘ e) (cleanWire secondBodyWidth (questionWires capacity) i) = false
  · rw [if_pos hClean]
    by_cases hLabel : (x ∘ e) ∘ selectorWire secondBodyWidth (questionWires capacity) = paddedBank capacity q.code
    · rw [if_pos hLabel]
      unfold projectedSecondBody
      change runLayered M
          (if secondUnusedSuffix A d capacity x ∧ d.sameSpectators A E hFit base z ∧ z ∘ d.reportWires A = α then
            auxiliarySeed (sourceRefFits d hK) (fun y =>
              paddedProject E hReports α φ (z ∘ d.evalInput A E hFit, y))
          else 0) _ = _
      by_cases hSpec : secondUnusedSuffix A d capacity x ∧ d.sameSpectators A E hFit base z ∧ z ∘ d.reportWires A = α
      · have hReady : SecondOutputReady A d capacity hK E hFit base α q x :=
          ⟨hSpec.1, hSpec.2.1, hSpec.2.2, hLabel, hClean⟩
        rw [if_pos hSpec, if_pos hReady]
      · have hReady : ¬SecondOutputReady A d capacity hK E hFit base α q x :=
          fun h => hSpec ⟨h.unused, h.spectators, h.report⟩
        rw [if_neg hSpec, if_neg hReady, show (0 : QState secondBodyWidth) = (fun _ => 0) from rfl, Steane.runLayered_zero]
    · rw [if_neg hLabel, if_neg (fun h => hLabel h.selector), Pi.zero_apply]
  · rw [if_neg hClean, if_neg (fun h => hClean h.clean)]

/-- Summing the actual second report computes the bounded effect on the
retained reference. The first ciphertext report is kept as an explicit outcome. -/
theorem secondResponse_effect (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (packet : Str) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k)
    (hFirst : ∀ z,
      runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) z =
        if d.sameSpectators A E hFit base z ∧
            z ∘ d.reportWires A = evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) then
          φ (z ∘ d.evalInput A E hFit, z ∘ d.reference A)
        else 0)
    (a : Qubits (attachedFirst A d capacity).outW.length)
    (q : Question 9) (ha : q.answerBits ≤ 9) (hc : q.code.length ≤ capacity)
    (accept : Str → Bool) :
    (∑ b : Qubits (attachedSecond A d capacity hK.ge).outW.length,
      if accept (List.ofFn b) then
        bornWeight (project (attachedSecond A d capacity hK.ge).outW b (secondResponseState A d capacity hK packet a q))
        else 0) =
      expR (paddedProject E hReports (firstReportEquiv A d capacity a) φ)
        (nativeSeedEffect (sourceRefFits d hK) (questionCircuit secondLayout q ha) (fun y => accept (bodyReport y))) := by
  let α := firstReportEquiv A d capacity a
  let ψ := secondResponseState A d capacity hK packet a q
  let T := questionCircuit secondLayout q ha
  let e := sourceTestOutputBasis A d capacity hK E hFit base α q
  let testAmplitude (x : Qubits (scheduleWidth A d capacity)) :=
    if accept (bodyReport (secondBodyBasis A d capacity hK x)) then ‖ψ x‖ ^ 2 else 0
  rw [cvqcPrivate1_readout_weight _ ψ (fun b => accept (List.ofFn b))]
  simp_rw [attachedSecond_report A d capacity hK]
  change ∑ x, testAmplitude x = _
  have hSupport : (∑ x ∈ Finset.univ.map e, testAmplitude x) = ∑ x, testAmplitude x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hOutside : ¬SecondOutputReady A d capacity hK E hFit base α q x := by
      intro h
      obtain ⟨p, hp⟩ := (sourceTestOutputBasis_range A d capacity hK E hFit base α q x).mpr h
      exact hx (Finset.mem_map.mpr ⟨p, Finset.mem_univ _, hp⟩)
    have hz : ψ x = 0 := by
      rw [show ψ x = _ from secondResponseState_apply A d capacity hK packet E hFit hReports base φ hFirst a q ha hc x,
        if_neg hOutside]
    simp [testAmplitude, hz]
  rw [← hSupport, Finset.sum_map, nativeSeedEffect, expR_gram, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
  have hReady : SecondOutputReady A d capacity hK E hFit base α q (e (u, y)) :=
    (sourceTestOutputBasis_range A d capacity hK E hFit base α q (e (u, y))).mp ⟨(u, y), rfl⟩
  have he : (e (u, y) ∘ firstBank A d capacity) ∘ d.evalInput A E hFit = u :=
    sourceTestOutputBasis_eval A d capacity hK E hFit base α q (u, y)
  have hy : secondBodyBasis A d capacity hK (e (u, y)) = y :=
    sourceTestOutputBasis_body A d capacity hK E hFit base α q (u, y)
  unfold testAmplitude
  rw [reportRows_mulVec, show ψ (e (u, y)) = _ from
      secondResponseState_apply A d capacity hK packet E hFit hReports base φ hFirst a q ha hc (e (u, y)),
    if_pos hReady, he, hy, nativeSeedMatrix_mulVec]
  cases h : accept (bodyReport y) <;> simp

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourceScheduleSerialization


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open NativeRoundSerializer UnaryTupleArithmetic HonestSourceEval NativeEvalProgram

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

private theorem cvqcPrivate2_constantCode (code : Str) : PolyTimeComputable (fun _ : Str => code) := by
  convert StringTransducers.rewriteBits_polytime code [] (fun _ => []) using 1
  funext w
  simp [StringTransducers.rewriteBits]

private theorem cvqcPrivate2_attachedFirst_polytime (capacity : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (serializationInput d) = roundCode (attachedFirst A d capacity) := by
  obtain ⟨build, hBuild, hb⟩ := firstStep_polytime A
  obtain ⟨move, hMove, hm⟩ := offsetRoundCode_polytime
  refine ⟨fun w => move (tup [unary 0, build w]), hMove.comp ((cvqcPrivate2_constantCode _).tup2 hBuild), ?_⟩
  intro d
  have hFit : 0 + d.width A ≤ scheduleWidth A d capacity := by
    rw [Nat.zero_add]
    exact Nat.le_add_right _ _
  have hE : wireOffset 0 hFit = firstBank A d capacity := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    exact Nat.zero_add i.val
  change move (tup [unary 0, build (serializationInput d)]) = _
  rw [hb, hm _ _ 0 hFit, relocateStep, hE]
  rfl

private theorem cvqcPrivate2_attachedSecondWires_polytime (capacity : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds, ∀ hK : 11 ≤ d.source.k,
      f (input (roundArgs d)) = wireList (List.ofFn (secondBank A d capacity hK)) := by
  let spec := {d : RoundBounds // 11 ≤ d.source.k}
  let c (a : Fin 9 → ℕ) := Padded.width A (a 0) (a 1)
  let q (a : Fin 9 → ℕ) := NativeEvalProgram.width (a 2) (a 3) (a 4)
  let p (a : Fin 9 → ℕ) := c a + q a
  let fresh (a : Fin 9 → ℕ) := p a + a 6 + a 8
  let retained (a : Fin 9 → ℕ) := p a + (a 8 - questionWires capacity)
  let value (a : Fin 9 → ℕ) := if a 8 < questionWires capacity then fresh a
    else if a 8 < questionWires capacity + 11 then retained a else fresh a
  have hP : HasProgram p := add (compilerWidth_hasProgram A (argument 0) (argument 1))
    (width_hasProgram (argument 2) (argument 3) (argument 4))
  have hFresh : HasProgram fresh := add (add hP (argument 6)) (argument 8)
  have hKeep : HasProgram retained := add hP (sub (argument 8) (constant (questionWires capacity)))
  have hVal : HasProgram value := ifLt (argument 8) (constant (questionWires capacity)) hFresh
    (ifLt (argument 8) (constant (questionWires capacity + 11)) hKeep hFresh)
  have hAddress (d : spec) (i : Fin (secondCoreWidth capacity)) :
      value (Fin.snoc (roundArgs d.1) i.val) = (secondBank A d.1 capacity d.2 i).val :=
    (secondBank_number A d.1 capacity d.2 i).symm
  obtain ⟨emit, hEmit, he⟩ := NativeDynamicWireList.wireList_polytime
    (fun d : spec => roundArgs d.1) (constant (secondCoreWidth capacity))
    (fun d => secondBank A d.1 capacity d.2) value hVal hAddress
  exact ⟨emit, hEmit, fun d hK => he ⟨d, hK⟩⟩

private theorem cvqcPrivate2_attachedSecond_polytime (capacity : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds, ∀ hK : 11 ≤ d.source.k,
      f (serializationInput d) = roundCode (attachedSecond A d capacity hK) := by
  obtain ⟨args, hArgs, ha⟩ := tupField_polytime (n := 2) 0
  obtain ⟨wires, hWires, hw⟩ := cvqcPrivate2_attachedSecondWires_polytime A capacity
  obtain ⟨remap, hRemap, hr⟩ := remapRoundCode_polytime
  let code := roundCode (honestSecondStep capacity)
  refine ⟨fun w => remap (tup [wires (args w), code]),
    hRemap.comp ((hWires.comp hArgs).tup2 (cvqcPrivate2_constantCode _)), ?_⟩
  intro d hK
  have ha' : args (serializationInput d) = input (roundArgs d) := by
    exact ha (![input (roundArgs d), d.headerCode] : Fin 2 → Str)
  change remap (tup [wires (args (serializationInput d)), code]) = _
  rw [ha', hw d hK]
  exact hr (secondBank A d capacity hK) (honestSecondStep capacity)

/-- The two physically attached responses have one exact polynomial-time
serialization from the public source family. The Bob circuit is fixed for
the chosen literal-question bound. -/
theorem twoStepProver_polytime (capacity : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds, ∀ hK : 11 ≤ d.source.k,
      f (serializationInput d) = (twoStepProver A d capacity hK).encode := by
  obtain ⟨first, hFirst, hf⟩ := cvqcPrivate2_attachedFirst_polytime A capacity
  obtain ⟨second, hSecond, hs⟩ := cvqcPrivate2_attachedSecond_polytime A capacity
  obtain ⟨size, hSize, hn⟩ := coreWidth_polytime A
  let width := fun w => size w ++ unary (secondCoreWidth capacity)
  let steps := fun w => tup [first w, second w]
  have hWidth : PolyTimeComputable width := hSize.append (cvqcPrivate2_constantCode _)
  have hSteps : PolyTimeComputable steps := hFirst.tup2 hSecond
  refine ⟨fun w => tup [width w, steps w], hWidth.tup2 hSteps, ?_⟩
  intro d hK
  change tup [size (serializationInput d) ++ unary (secondCoreWidth capacity),
    tup [first (serializationInput d), second (serializationInput d)]] = _
  rw [hn, hf, hs d hK]
  change tup [unary (d.width A) ++ unary (secondCoreWidth capacity), _] =
    tup [unary (d.width A + secondCoreWidth capacity), _]
  have hUnary : unary (d.width A) ++ unary (secondCoreWidth capacity) =
      unary (d.width A + secondCoreWidth capacity) :=
    (List.replicate_add (d.width A) (secondCoreWidth capacity) true).symm
  rw [hUnary]
  rfl

theorem twoStepProver_qpt (capacity : ℕ) (family : ℕ → TargetCircuit → RoundBounds)
    (hK : ∀ lam C, 11 ≤ (family lam C).source.k)
    (hFamily : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = serializationInput (family lam C)) :
    IsQPTProver (fun lam C => twoStepProver A (family lam C) capacity (hK lam C)) := by
  obtain ⟨make, hMake, hm⟩ := twoStepProver_polytime A capacity
  obtain ⟨encode, hEncode, he⟩ := hFamily
  refine ⟨fun lam C => twoStepProver_valid A (family lam C) capacity (hK lam C),
    make ∘ encode, hMake.comp hEncode, fun lam C => ?_⟩
  change make (encode (commonInput lam C)) = _
  rw [he, hm (family lam C) (hK lam C)]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestSourceEvalBounds


set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open NativeEvalProgram UnaryTupleArithmetic

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin



/-- Source data shared by the schedule generator and the ciphertext round. -/
structure PublicSource where
  circuit : COCircuit
  packetSize : ℕ
  data : ℕ
  gates : ℕ
  reports : ℕ
  inputFits : circuit.k ≤ data

def PublicSource.header (d : PublicSource) : Str :=
  HonestSourceEval.header d.data d.gates d.reports d.circuit

def PublicSource.serialInput (d : PublicSource) : Str :=
  tup [unary d.data, unary d.gates, unary d.reports, unary d.packetSize, unary d.circuit.k, d.circuit.code]

def PublicSource.inputSize (d : PublicSource) : ℕ := d.header.length + d.packetSize

private def cvqcPrivate3_stackCapacity (n time push data gates reports : ℕ) : ℕ :=
  n + time * push + (gates * NativeProgramCode.recordWidth data + reports * data)

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)

/-- Choose the compiler's clock and stack capacity from the maximum incoming
packet and both interpreter record banks. -/
def PublicSource.bounds (d : PublicSource) : RoundBounds where
  pipeline := {
    cap := cvqcPrivate3_stackCapacity d.inputSize (M.time.eval d.inputSize) (pushMax M.tm.m) d.data d.gates d.reports
    time := M.time.eval d.inputSize
    data := d.data
    gates := d.gates
    reports := d.reports
    fits := Nat.le_add_left .. }
  source := d.circuit
  packetLength := d.packetSize
  packetFits := by
    change d.inputSize ≤ cvqcPrivate3_stackCapacity d.inputSize (M.time.eval d.inputSize)
      (pushMax M.tm.m) d.data d.gates d.reports
    unfold cvqcPrivate3_stackCapacity
    omega
  inputFits := d.inputFits

theorem PublicSource.compiler_fits (d : PublicSource) (packet : Str) (hPacket : packet.length ≤ d.packetSize) :
    let b := d.bounds M
    M.time.eval (b.headerCode ++ packet).length ≤ b.pipeline.time ∧
      (b.headerCode ++ packet).length + b.pipeline.time * pushMax M.tm.m ≤ b.pipeline.cap := by
  have ht : (d.header ++ packet).length ≤ d.inputSize := by
    rw [List.length_append]
    exact Nat.add_le_add_left hPacket _
  change M.time.eval (d.header ++ packet).length ≤ M.time.eval d.inputSize ∧
    (d.header ++ packet).length + M.time.eval d.inputSize * pushMax M.tm.m ≤
      cvqcPrivate3_stackCapacity d.inputSize (M.time.eval d.inputSize) (pushMax M.tm.m) d.data d.gates d.reports
  refine ⟨evalNat_monotone _ ht, ?_⟩
  unfold cvqcPrivate3_stackCapacity
  omega

set_option maxHeartbeats 2000000 in
/-- Compute all runtime bounds from the fixed public source description. -/
theorem PublicSource.bounds_polytime :
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ d : PublicSource,
      g d.serialInput = serializationInput (d.bounds M) := by
  choose field hField hF using (fun i : Fin 6 => tupField_polytime i)
  let h := fun w => tup [field 0 w, field 1 w, field 2 w, field 5 w]
  have hh : PolyTimeComputable h := by
    apply tuple_polytime [field 0, field 1, field 2, field 5]
    intro a ha
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl <;> apply hField
  let count := fun w : Str => unary w.length
  have hCount : PolyTimeComputable count := unaryLength_polytime
  let parameters := fun w => tup [field 0 w, field 1 w, field 2 w, field 3 w, field 4 w, count (h w)]
  have hParams : PolyTimeComputable parameters := by
    apply tuple_polytime [field 0, field 1, field 2, field 3, field 4, count ∘ h]
    intro a ha
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | apply hField | exact hCount.comp hh
  let total (a : Fin 6 → ℕ) := a 5 + a 3
  let time (a : Fin 6 → ℕ) := M.time.eval (total a)
  let cap (a : Fin 6 → ℕ) := cvqcPrivate3_stackCapacity (total a) (time a) (pushMax M.tm.m) (a 0) (a 1) (a 2)
  have hTotal : HasProgram total := add (argument 5) (argument 3)
  have hTime : HasProgram time := Padded.polynomial_hasProgram hTotal M.time
  have hCap : HasProgram cap := add (add hTotal (mul hTime (constant (pushMax M.tm.m))))
    (add (mul (argument 1) (add (constant 5) (add (argument 0) (argument 0)))) (mul (argument 2) (argument 0)))
  let out (i : Fin 8) (a : Fin 6 → ℕ) : ℕ :=
    (![cap a, time a, a 0, a 1, a 2, a 3, a 4, a 5] : Fin 8 → ℕ) i
  have hOut (i : Fin 8) : HasProgram (out i) := by
    fin_cases i
    · exact hCap
    · exact hTime
    all_goals apply argument
  obtain ⟨emit, hEmit, he⟩ := repack_polytime out hOut
  refine ⟨fun w => tup [emit (parameters w), h w], (hEmit.comp hParams).tup2 hh, ?_⟩
  intro d
  have hCode : d.serialInput = tup (List.ofFn
      (![unary d.data, unary d.gates, unary d.reports, unary d.packetSize, unary d.circuit.k, d.circuit.code] : Fin 6 → Str)) :=
    rfl
  have hPublic : h d.serialInput = d.header := by
    simp only [h, hCode, hF]
    rfl
  have hP : parameters d.serialInput =
      input (![d.data, d.gates, d.reports, d.packetSize, d.circuit.k, d.header.length] : Fin 6 → ℕ) := by
    have hLength : count (h d.serialInput) = unary d.header.length := congrArg count hPublic
    simp only [parameters]
    rw [hLength]
    simp only [hCode, hF]
    rfl
  change tup [emit (parameters d.serialInput), h d.serialInput] = _
  rw [hPublic, hP, he]
  rfl

end

end QSampVerif.HonestSourceEval

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNBellProjectionSoundness


set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

def bellPairMask (shifted : Bool) (i : Fin (bellCount 9 shifted)) : Qubits 9 :=
  let pair := bellRows 9 shifted i
  fun j => xor (coordinateMask pair.1 j) (coordinateMask pair.2 j)

def bellRecordedBit (shifted component : Bool) (i : Fin (bellCount 9 shifted)) (lab : Str) : Bool :=
  lab.getD (component.toNat * bellCount 9 shifted + i.val) false

theorem bellPairMask_reads {w : ℕ} (shifted : Bool) (i : Fin (bellCount 9 shifted)) (raw : Str) (hOut : 9 ≤ w) :
    parityReport ((reportMask (w := w) (bellPairMask shifted i)).map Fin.val) raw =
      xor (raw.getD (bellRows 9 shifted i).1.val false) (raw.getD (bellRows 9 shifted i).2.val false) := by
  let p := bellRows 9 shifted i
  have hDot (a : Qubits 9) (j : Fin 9) : dotBits a (coordinateMask j) = a j := by
    have he : dotBits a (coordinateMask j) = dotBits (coordinateMask j) a := by
      unfold dotBits
      exact Finset.sum_congr rfl fun i _ => Bool.and_comm _ _
    rw [he, dotBits_coordinate_left]
  change parityReport ((reportMask (w := w) (fun j => xor (coordinateMask p.1 j) (coordinateMask p.2 j))).map Fin.val) raw = _
  rw [reportMask_parity_xor, reportMask_parity_eq_dot (coordinateMask p.1) raw hOut,
    reportMask_parity_eq_dot (coordinateMask p.2) raw hOut, hDot, hDot]

private theorem cvqcPrivate4_bellTrial_report_check {w : ℕ} (shifted component : Bool) (i : Fin (bellCount 9 shifted))
    (lab raw : Str) (hOut : 9 ≤ w) (h : (bellBasis 9 shifted component).acceptsReport lab raw = true) :
    parityReport ((reportMask (w := w) (bellPairMask shifted i)).map Fin.val) raw = bellRecordedBit shifted component i lab := by
  let p := bellRows 9 shifted i
  let index := component.toNat * bellCount 9 shifted + i.val
  have hi : index < 2 * bellCount 9 shifted := by
    have ht := i.isLt
    cases component
    · change 0 * bellCount 9 shifted + i.val < 2 * bellCount 9 shifted
      omega
    · change 1 * bellCount 9 shifted + i.val < 2 * bellCount 9 shifted
      omega
  unfold Trial.acceptsReport Trial.accepts at h
  rw [Bool.and_eq_true] at h
  have hc := of_decide_eq_true h.2 i
  change xor ((raw.take 9).getD p.1.val false) ((raw.take 9).getD p.2.val false) =
    (lab.take (2 * bellCount 9 shifted)).getD index false at hc
  rw [reportPrefix_getD raw p.1.val 9 p.1.isLt, reportPrefix_getD raw p.2.val 9 p.2.isLt,
    reportPrefix_getD lab index _ hi] at hc
  rw [bellPairMask_reads shifted i raw hOut]
  exact hc

/-- A literal X/X or Z/Z Bell comparison certifies the corresponding
projector of the exact signed representation on every first report. -/
theorem bellCoordinateProjection_missing_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) (shifted component : Bool)
    (i : Fin (bellCount 9 shifted)) :
    let ℓ := Question.frameWidth 9
    let q : Question 9 := .bell shifted
    let W := if component then Z else X
    let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
    let V := sourceSignedDilation B j
    let T := minusSectorAction (A := Qubits n) (pauliAxisWord W (bellPairMask shifted i))
    let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
      bellRecordedBit shifted component i (decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode)
    (∑ r, bornWeight (((1 - controlProjection T (label r)) *ₘ V) *ᵥ φ r)) ≤
      3005000000002 * sourceLocalLoss bits ε η + 751100000000 * η := by
  let ℓ := Question.frameWidth 9
  let q : Question 9 := .bell shifted
  let W := if component then Z else X
  let trial := bellBasis 9 shifted component
  let V := sourceSignedDilation B j
  let mask := bellPairMask shifted i
  let T := minusSectorAction (A := Qubits n) (pauliAxisWord W mask)
  let read := parityReport ((reportMask (w := B.outW.length) mask).map Fin.val)
  let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    bellRecordedBit shifted component i (decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode)
  let δ := sourceLocalLoss bits ε η
  let rigidity := 6010000000000 * δ + 1502200000000 * η
  let ψ := runLayered prep (zeroState n)
  let msg := trial.second.code
  have hFit : q.jointSize ≤ 3 := Nat.zero_le _
  have hRigid : refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ B.responseSign msg read - T *ₘ V) ≤ rigidity :=
    sourcePureParity_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb wire hOut q hFit j W mask
  have hLoss : bornWeight ψ - (trial.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    let seed := sampleSourceCoins 0 (fun k => k.elim0)
    let c : SourceTestCoins := { seed with item := 1, pairing := shifted, component := component }
    exact ⟨c, by change (1 : Fin 6) ≠ 4; decide, rfl⟩
  have hMiss := fixedTrial_mismatch_defect_le trial S κ L ℓ first B ψ decode (fun a z =>
    decide (read z = bellRecordedBit shifted component i a)) (fun a z h =>
      decide_eq_true (cvqcPrivate4_bellTrial_report_check shifted component i a z hOut h))
  have hLen : (trial.first.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length q hFit
  dsimp only [fixedFirstState] at hMiss
  rw [hLen] at hMiss
  have h := sourceMeasuredProjection_missing_le S κ L first B prep q msg read T V (sourceSignedDilation_isometry B j)
    label rigidity δ hRigid (hMiss.trans hLoss)
  dsimp only at h
  change _ ≤ 3005000000002 * δ + 751100000000 * η
  exact h.trans (by dsimp only [rigidity]; linarith)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNMixedParityDecomposition


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def axisRestriction (axes : Fin 9 → Axis) (a : Qubits 9) (w : Axis) : Qubits 9 :=
  fun i => a i && decide (axes i = w)

def mixedBasisTestedParities (axes : Fin 9 → Axis) (a : Qubits 9) : List TestedParity :=
  [(false, 0, axisRestriction axes a X), (false, 1, axisRestriction axes a Y),
    (false, 2, axisRestriction axes a Z), (true, 1, axisRestriction axes a F), (true, 2, axisRestriction axes a G)]

def parityMaskXor : List TestedParity → Qubits 9
  | [] => fun _ => false
  | p :: ps => fun i => xor (p.factor.2 i) (parityMaskXor ps i)

theorem mixedBasisTestedParities_mask (axes : Fin 9 → Axis) (a : Qubits 9) :
    parityMaskXor (mixedBasisTestedParities axes a) = a := by
  funext i
  have hi : axes i = X ∨ axes i = Y ∨ axes i = Z ∨ axes i = F ∨ axes i = G := by
    have h : ∀ w : Axis, w = X ∨ w = Y ∨ w = Z ∨ w = F ∨ w = G := by decide
    exact h (axes i)
  rcases hi with h | h | h | h | h <;> cases ha : a i <;>
    simp [mixedBasisTestedParities, parityMaskXor, TestedParity.factor, axisRestriction, h, ha, X, Y, Z, F, G]

theorem mixedBasisTestedParities_align (axes : Fin 9 → Axis) (a : Qubits 9) (p : TestedParity)
    (hp : p ∈ mixedBasisTestedParities axes a) (i : Fin 9) (hi : p.factor.2 i = true) : axes i = p.factor.1 := by
  simp only [mixedBasisTestedParities, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp only [TestedParity.factor, axisRestriction, Bool.and_eq_true, decide_eq_true_eq] at hi <;> exact hi.2

noncomputable def mixedParityProduct {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) : List TestedParity → Matrix (Qubits n) (Qubits n) ℂ
  | [] => 1
  | p :: ps => mixedParityMatrix B axes p.factor.2 * mixedParityProduct B axes ps

private theorem cvqcPrivate5_mixedParityMatrix_zero {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) :
    mixedParityMatrix B axes (fun _ => false) = 1 := by
  have h : reportMask (w := B.outW.length) (fun _ : Fin 9 => false) = [] := by simp [reportMask]
  unfold mixedParityMatrix
  rw [h]
  simp [RoundStep.responseSign, RoundStep.responseEffect, parityReport]

theorem mixedParityProduct_xor {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (xs : List TestedParity) :
    mixedParityProduct B axes xs = mixedParityMatrix B axes (parityMaskXor xs) := by
  induction xs with
  | nil => exact (cvqcPrivate5_mixedParityMatrix_zero B axes).symm
  | cons p ps ih => simp only [mixedParityProduct, ih, mixedParityMatrix_xor, parityMaskXor]

noncomputable def mixedBasisDecompositionLoss (bits : ℕ) (ε η : ℝ) (count : ℕ) : ℝ :=
  (4 : ℝ)^count * (48 * sourceLocalLoss bits ε η + 16 * η)

theorem mixedParityProduct_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (axes : Fin 9 → Axis) (xs : List TestedParity) (hLen : xs.length ≤ 5)
    (hAlign : ∀ p ∈ xs, ∀ i, p.factor.2 i = true → axes i = p.factor.1) :
    sourceQuestionError S κ L first prep q (mixedParityProduct B axes xs - largeParityProduct B (xs.map TestedParity.factor)) ≤
      mixedBasisDecompositionLoss bits ε η xs.length := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let rLoss := 16 * δ + 4 * η
  let sLoss := 32 * δ + 12 * η
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hr : 0 ≤ rLoss := by dsimp only [rLoss]; positivity
  have hs : 0 ≤ sLoss := by dsimp only [sLoss]; positivity
  have hLoss : rLoss + sLoss = 48 * δ + 16 * η := by dsimp only [rLoss, sLoss]; ring
  have hLarge : largeParityGateBudget B ≤ mixedRigidityGateBudget B := by
    unfold mixedRigidityGateBudget rigidityGateBudget conjugationGateBudget
    omega
  induction xs with
  | nil =>
    change E (1 - 1) ≤ mixedBasisDecompositionLoss bits ε η 0
    rw [sub_self]
    have hZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
    rw [hZero]
    change 0 ≤ (4 : ℝ)^0 * (48 * δ + 16 * η)
    positivity
  | cons p ps ih =>
    let M := mixedParityMatrix B axes p.factor.2
    let W := pauliBasisMatrix B p.factor.1 p.factor.2
    let MP := mixedParityProduct B axes ps
    let WP := largeParityProduct B (ps.map TestedParity.factor)
    let D := M - W
    let k := (2 : ℝ)^ps.length
    let m := (4 : ℝ)^ps.length
    have hTail : ps.length ≤ 4 := by rw [List.length_cons] at hLen; omega
    have hNeg (D : Matrix (Qubits n) (Qubits n) ℂ) : E (-D) = E D := by
      simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q D true
    have hBase : E D ≤ rLoss := by
      have h : E (W - M) ≤ rLoss := mixedParity_error_of_score S κ L bits first B prep decode ε η hChsh hScore
        (hHide.mono hLarge) hOut q hFit p.factor.1 axes p.factor.2 (hAlign p (List.mem_cons_self ..))
      change E (M - W) ≤ _
      rwa [← neg_sub W M, hNeg]
    let u := mixedParityWord B axes p.factor.2
    let v := pauliBasisWord B p.factor.1 p.factor.2
    have hU : numInstr u ≤ parityFactorBudget B := mixedParityWord_numInstr_le _ _ _
    have hV : numInstr v ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
    have hCap : numInstr u + numInstr v + 2 * ps.length * parityFactorBudget B ≤ mixedRigidityGateBudget B := by
      have hh := Nat.mul_le_mul_right (parityFactorBudget B) (Nat.mul_le_mul_left 2 hTail)
      unfold mixedRigidityGateBudget
      omega
    have hRun (z : QState n) : runLayered u z - runLayered v z = D *ᵥ z := by
      simp only [u, v, D, M, W, mixedParityWord_run, pauliBasisWord_run, Matrix.sub_mulVec]
    have h := largeParity_suffix_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
      (mixedRigidityGateBudget B) hHide hOut q hFit ps u v D hRun hCap
    change E (D * WP) ≤ k * E D + (k - 1) * sLoss at h
    have hk₀ : 0 ≤ k := by dsimp [k]; positivity
    have hFactor : E (D * WP) ≤ k * (rLoss + sLoss) := by
      have hM := mul_le_mul_of_nonneg_left hBase hk₀
      linarith only [h, hM, hs]
    have hkm : k ≤ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hF : E (D * WP) ≤ m * (rLoss + sLoss) :=
      hFactor.trans (mul_le_mul_of_nonneg_right hkm (add_nonneg hr hs))
    have hRest := ih (hTail.trans (by decide)) (fun t ht => hAlign t (List.mem_cons_of_mem _ ht))
    have hR : E (MP - WP) ≤ m * (rLoss + sLoss) := by
      change E (MP - WP) ≤ m * (48 * δ + 16 * η) at hRest
      rwa [hLoss]
    have hIso : Mᴴ * M = 1 := mixedParityMatrix_isometry _ _ _
    have hLeft : E (M * (MP - WP)) = E (MP - WP) := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ hIso
    have hEq : M * MP - W * WP = D * WP + M * (MP - WP) := by unfold D; noncomm_ring
    have ht : E (D * WP + M * (MP - WP)) ≤ 2 * E (D * WP) + 2 * E (M * (MP - WP)) :=
      sourceQuestionError_add_le _ _ _ _ _ _ _ _
    change E (M * MP - W * WP) ≤ (4 : ℝ)^(ps.length + 1) * (48 * δ + 16 * η)
    rw [hEq, pow_succ, ← hLoss]
    rw [hLeft] at ht
    change E (D * WP + M * (MP - WP)) ≤ m * 4 * (rLoss + sLoss)
    linarith only [ht, hF, hR]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNProjectionIntersections


set_option autoImplicit false

namespace QSampVerif.HNTest

open scoped Matrix

section

variable {I J : Type*} [Fintype I] [DecidableEq I]

noncomputable def projectorProduct (P : J → Matrix I I ℂ) : List J → Matrix I I ℂ
  | [] => 1
  | j :: js => P j * projectorProduct P js

private theorem cvqcPrivate6_projection_complement {P : Matrix I I ℂ} (hP : Pᴴ = P) (hP₂ : P * P = P) :
    (1 - P)ᴴ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P := by
  constructor
  · simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP₂, sub_self, sub_zero]

theorem bornWeight_projection_le (P : Matrix I I ℂ) (hP : Pᴴ = P) (hP₂ : P * P = P) (x : I → ℂ) :
    bornWeight (P *ᵥ x) ≤ bornWeight x := by
  obtain ⟨hQ, hQ₂⟩ := cvqcPrivate6_projection_complement hP hP₂
  have h := bornWeight_control_projection_split (1 - P) P hQ hP hQ₂ hP₂ (sub_add_cancel 1 P) x
  have hNonneg : 0 ≤ bornWeight ((1 - P) *ᵥ x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h, hNonneg]

/-- Rejection by a sequence of projectors is bounded by the sum of its
individual rejection masses on the original vector. -/
theorem projectorProduct_missing_le (P : J → Matrix I I ℂ) (hAdj : ∀ i, (P i)ᴴ = P i) (hSq : ∀ i, P i * P i = P i)
    (js : List J) (x : I → ℂ) :
    bornWeight ((1 - projectorProduct P js) *ᵥ x) ≤ (js.map fun i => bornWeight ((1 - P i) *ᵥ x)).sum := by
  induction js with
  | nil => simp [projectorProduct, bornWeight]
  | cons j js ih =>
    let M := P j
    let T := projectorProduct P js
    have hEq : 1 - M * T = (1 - M) + M * (1 - T) := by simp only [Matrix.mul_sub, Matrix.mul_one]; abel
    obtain ⟨hQ, hQ₂⟩ := cvqcPrivate6_projection_complement (hAdj j) (hSq j)
    have hMix := bornWeight_control_projection_mix (1 - M) M hQ (hAdj j) hQ₂ (hSq j) (sub_add_cancel 1 M) x
      ((1 - T) *ᵥ x)
    change bornWeight ((1 - M * T) *ᵥ x) ≤ bornWeight ((1 - M) *ᵥ x) + _
    rw [hEq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hMix]
    exact add_le_add le_rfl ((bornWeight_projection_le M (hAdj j) (hSq j) ((1 - T) *ᵥ x)).trans ih)

theorem projectorProduct_fin_missing_le_rect {A : Type*} [Fintype A] {m : ℕ}
    (P : J → Matrix I I ℂ) (hAdj : ∀ i, (P i)ᴴ = P i) (hSq : ∀ i, P i * P i = P i)
    (index : Fin m → J) (V : Matrix I A ℂ) (x : A → ℂ) :
    bornWeight (((1 - projectorProduct P (List.ofFn index)) *ₘ V) *ᵥ x) ≤
      ∑ k, bornWeight (((1 - P (index k)) *ₘ V) *ᵥ x) := by
  have h := projectorProduct_missing_le P hAdj hSq (List.ofFn index) (V *ᵥ x)
  rw [List.map_ofFn, List.sum_ofFn] at h
  have hVec (M : Matrix I I ℂ) : (M *ₘ V) *ᵥ x = M *ᵥ (V *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
  simp only [hVec]
  exact h

private theorem cvqcPrivate6_projectorProduct_commutes (P : J → Matrix I I ℂ) (js : List J) (U : Matrix I I ℂ)
    (h : ∀ i, U * P i = P i * U) : U * projectorProduct P js = projectorProduct P js * U := by
  induction js with
  | nil => simp [projectorProduct]
  | cons i js ih =>
    calc
      U * projectorProduct P (i :: js) = (U * P i) * projectorProduct P js := by simp [projectorProduct, Matrix.mul_assoc]
      _ = P i * (U * projectorProduct P js) := by rw [h i, Matrix.mul_assoc]
      _ = projectorProduct P (i :: js) * U := by rw [ih]; simp [projectorProduct, Matrix.mul_assoc]

/-- Commuting spectral projectors have an exact joint projector. -/
theorem projectorProduct_projector (P : J → Matrix I I ℂ) (hAdj : ∀ i, (P i)ᴴ = P i) (hSq : ∀ i, P i * P i = P i)
    (hComm : ∀ i j, P i * P j = P j * P i) (js : List J) :
    (projectorProduct P js)ᴴ = projectorProduct P js ∧ projectorProduct P js * projectorProduct P js = projectorProduct P js := by
  induction js with
  | nil => simp [projectorProduct]
  | cons i js ih =>
    have hMove := cvqcPrivate6_projectorProduct_commutes P js (P i) (hComm i)
    change (P i * projectorProduct P js)ᴴ = P i * projectorProduct P js ∧
      (P i * projectorProduct P js) * (P i * projectorProduct P js) = P i * projectorProduct P js
    constructor
    · rw [Matrix.conjTranspose_mul, hAdj, ih.1, hMove]
    · calc
        (P i * projectorProduct P js) * (P i * projectorProduct P js) =
            P i * (projectorProduct P js * P i) * projectorProduct P js := by simp only [Matrix.mul_assoc]
        _ = (P i * P i) * (projectorProduct P js * projectorProduct P js) := by rw [← hMove]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hSq, ih.2]

theorem controlProjection_projector (T : Matrix I I ℂ) (hAdj : Tᴴ = T) (hSq : T * T = 1) (b : Bool) :
    (controlProjection T b)ᴴ = controlProjection T b ∧ controlProjection T b * controlProjection T b = controlProjection T b := by
  have h₀ : controlProjection T false = (1 / 2 : ℂ) • (1 + T) := by simp [controlProjection, answerSign]
  have h₁ : controlProjection T true = (1 / 2 : ℂ) • (1 - T) := by simp [controlProjection, answerSign, sub_eq_add_neg]
  have h := conjugation_control_half_projections T hAdj hSq
  dsimp only at h
  rw [← h₀, ← h₁] at h
  cases b
  · exact ⟨h.1, h.2.2.1⟩
  · exact ⟨h.2.1, h.2.2.2.1⟩

theorem controlProjection_commutes (T U : Matrix I I ℂ) (h : T * U = U * T) (a b : Bool) :
    controlProjection T a * controlProjection U b = controlProjection U b * controlProjection T a := by
  simp only [controlProjection, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, h]
  module

end

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSourcePreparationMarginal


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Trace out the complementary wires, retaining the ordered reference. -/
def referenceMarginal {n k : ℕ} (w : Fin k ↪ Fin n) (D : Matrix (Qubits n) (Qubits n) ℂ) :
    Matrix (Qubits k) (Qubits k) ℂ :=
  let e := wireSubsetBasisEquiv w
  Matrix.of fun u v => ∑ s, D (e.symm (u, s)) (e.symm (v, s))

/-- Trace out the Eval data from a joint Eval/reference vector. -/
def evalReferenceMarginal {n k : ℕ} (φ : JVec n k) : Matrix (Qubits k) (Qubits k) ℂ :=
  Matrix.of fun u v => ∑ y : Qubits n, φ (y, u) * star (φ (y, v))

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The entire source reference prefix, in the original ordered wire layout. -/
abbrev attachedReference (d : RoundBounds) (capacity : ℕ) : Fin d.source.k ↪ Fin (scheduleWidth A d capacity) :=
  (d.reference A).trans (firstBank A d capacity)

private abbrev cvqcPrivate7_observation (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (x : Qubits (scheduleWidth A d capacity)) : Qubits E.N :=
  (x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit

private abbrev cvqcPrivate7_firstReady (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (a : Qubits d.pipeline.reports) (x : Qubits (scheduleWidth A d capacity)) : Prop :=
  freshSuffix A d capacity x ∧ d.sameSpectators A E hFit base (x ∘ firstBank A d capacity) ∧
    (x ∘ firstBank A d capacity) ∘ d.reportWires A = a

private def cvqcPrivate7_packReferenceSector (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (a : Qubits d.pipeline.reports) (y : Qubits E.N) :
    Qubits (scheduleWidth A d capacity) :=
  Steane.replaceBits (firstBank A d capacity) (fun _ => false)
    (Steane.replaceBits (d.evalInput A E hFit) (Steane.replaceBits (d.reportWires A) base a) y)

private theorem cvqcPrivate7_packReferenceSector_first (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit)
    (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (y : Qubits E.N) :
    cvqcPrivate7_packReferenceSector A d capacity E hFit base a y ∘ firstBank A d capacity =
      Steane.replaceBits (d.evalInput A E hFit) (Steane.replaceBits (d.reportWires A) base a) y := by
  funext i
  exact Steane.replaceBits_inside (firstBank A d capacity) (fun _ => false) _ i

private theorem cvqcPrivate7_packReferenceSector_observe (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit)
    (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A)) (a : Qubits d.pipeline.reports) (y : Qubits E.N) :
    cvqcPrivate7_observation A d capacity E hFit (cvqcPrivate7_packReferenceSector A d capacity E hFit base a y) = y := by
  change (cvqcPrivate7_packReferenceSector A d capacity E hFit base a y ∘ firstBank A d capacity) ∘ d.evalInput A E hFit = y
  rw [cvqcPrivate7_packReferenceSector_first]
  funext i
  exact Steane.replaceBits_inside (d.evalInput A E hFit) _ y i

private theorem cvqcPrivate7_packReferenceSector_ready (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit)
    (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A)) (a : Qubits d.pipeline.reports) (y : Qubits E.N) :
    cvqcPrivate7_firstReady A d capacity E hFit base a (cvqcPrivate7_packReferenceSector A d capacity E hFit base a y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    unfold cvqcPrivate7_packReferenceSector
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    change i.val = d.width A + j.val at hv
    have h := i.isLt
    omega
  · intro i he hr ha
    rw [cvqcPrivate7_packReferenceSector_first, Steane.replaceBits_outside _ _ _ _ he, Steane.replaceBits_outside _ _ _ _ ha]
  · rw [cvqcPrivate7_packReferenceSector_first]
    funext i
    change Steane.replaceBits (d.evalInput A E hFit) _ y (d.reportWires A i) = a i
    rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => d.eval_off_report A E hFit j i hj),
      Steane.replaceBits_inside]

private theorem cvqcPrivate7_observe_ref_only (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit)
    (hFit : E.N ≤ d.pipeline.data) (x y : Qubits (scheduleWidth A d capacity))
    (hOff : ∀ i, i ∉ Set.range (attachedReference A d capacity) → x i = y i) :
    cvqcPrivate7_observation A d capacity E hFit x = cvqcPrivate7_observation A d capacity E hFit y := by
  funext i
  apply hOff
  rintro ⟨j, he⟩
  exact d.eval_off_reference A E hFit i j ((firstBank A d capacity).injective he).symm

private theorem cvqcPrivate7_firstReady_ref_only (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (a : Qubits d.pipeline.reports) (x y : Qubits (scheduleWidth A d capacity))
    (hOff : ∀ i, i ∉ Set.range (attachedReference A d capacity) → x i = y i)
    (hx : cvqcPrivate7_firstReady A d capacity E hFit base a x) : cvqcPrivate7_firstReady A d capacity E hFit base a y := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    refine (hOff _ ?_).symm.trans (hx.1 j)
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    change (d.reference A i).val = d.width A + j.val at hv
    have hi := (d.reference A i).isLt
    omega
  · intro j he hr ha
    exact (hx.2.1 j he hr ha).trans (hOff _ (fun ⟨i, hi⟩ => hr ⟨i, (firstBank A d capacity).injective hi⟩))
  · funext i
    refine (hOff _ ?_).symm.trans (congrFun hx.2.2 i)
    rintro ⟨j, hj⟩
    exact d.report_off_reference A i j ((firstBank A d capacity).injective hj).symm

private theorem cvqcPrivate7_firstReady_ext (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (a : Qubits d.pipeline.reports) (x y : Qubits (scheduleWidth A d capacity))
    (hx : cvqcPrivate7_firstReady A d capacity E hFit base a x) (hy : cvqcPrivate7_firstReady A d capacity E hFit base a y)
    (hData : cvqcPrivate7_observation A d capacity E hFit x = cvqcPrivate7_observation A d capacity E hFit y) :
    ∀ i, i ∉ Set.range (attachedReference A d capacity) → x i = y i := by
  intro i
  refine Fin.addCases (motive := fun z => z ∉ Set.range (attachedReference A d capacity) → x z = y z)
    (fun j hj => ?_) (fun j _ => (hx.1 j).trans (hy.1 j).symm) i
  change x (firstBank A d capacity j) = y (firstBank A d capacity j)
  have hr : ¬∃ l, d.reference A l = j := by
    rintro ⟨l, hl⟩
    exact hj ⟨l, congrArg (firstBank A d capacity) hl⟩
  by_cases he : ∃ l, d.evalInput A E hFit l = j
  · obtain ⟨l, rfl⟩ := he
    exact congrFun hData l
  by_cases ha : ∃ l, d.reportWires A l = j
  · obtain ⟨l, rfl⟩ := ha
    exact congrFun (hx.2.2.trans hy.2.2.symm) l
  exact (hx.2.1 j he hr ha).symm.trans (hy.2.1 j he hr ha)

private theorem cvqcPrivate7_afterFirstReport_reference_amplitude (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k)
    (hFirst : ∀ z,
      runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) z =
        if d.sameSpectators A E hFit base z ∧
            z ∘ d.reportWires A = evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) then
          φ (z ∘ d.evalInput A E hFit, z ∘ d.reference A)
        else 0)
    (a : Qubits (attachedFirst A d capacity).outW.length) (x : Qubits (scheduleWidth A d capacity)) :
    afterFirstReport A d capacity packet a x =
      if cvqcPrivate7_firstReady A d capacity E hFit base (firstReportEquiv A d capacity a) x then
        paddedProject E hReports (firstReportEquiv A d capacity a) φ
          (cvqcPrivate7_observation A d capacity E hFit x, x ∘ attachedReference A d capacity)
      else 0 := by
  let z := x ∘ firstBank A d capacity
  let α := firstReportEquiv A d capacity a
  let observed := paddedOutcome hReports (fun i => (z ∘ d.evalInput A E hFit) (E.outW.get i))
  rw [afterFirstReport_amplitude, hFirst (x ∘ firstBank A d capacity), evalReport_eq E _ hReports]
  by_cases hFresh : freshSuffix A d capacity x ∧ z ∘ d.reportWires A = α
  · rw [if_pos hFresh]
    by_cases hSpec : d.sameSpectators A E hFit base z
    · have hReady : cvqcPrivate7_firstReady A d capacity E hFit base α x := ⟨hFresh.1, hSpec, hFresh.2⟩
      rw [if_pos hReady, paddedProject]
      by_cases hEq : α = observed
      · have hr : z ∘ d.reportWires A = observed := hFresh.2.trans hEq
        rw [if_pos ⟨hSpec, hr⟩, if_pos hEq.symm]
        rfl
      · rw [if_neg (fun h => hEq (hFresh.2.symm.trans h.2)), if_neg (Ne.symm hEq)]
    · rw [if_neg (fun hh => hSpec hh.1), if_neg (fun hh => hSpec hh.2.1)]
  · rw [if_neg hFresh, if_neg (fun h => hFresh ⟨h.1, h.2.2⟩)]


/-- The retained physical density after each padded first report is exactly
the joint Eval density traced over the discarded Eval data. -/
theorem afterFirstReport_referenceMarginal (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k)
    (hFirst : ∀ z,
      runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) z =
        if d.sameSpectators A E hFit base z ∧
            z ∘ d.reportWires A = evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) then
          φ (z ∘ d.evalInput A E hFit, z ∘ d.reference A)
        else 0)
    (a : Qubits (attachedFirst A d capacity).outW.length) :
    let ψ := afterFirstReport A d capacity packet a
    referenceMarginal (attachedReference A d capacity) (Matrix.vecMulVec ψ (star ψ)) =
      evalReferenceMarginal (paddedProject E hReports (firstReportEquiv A d capacity a) φ) := by
  let α := firstReportEquiv A d capacity a
  let ψ := afterFirstReport A d capacity packet a
  let φa := paddedProject E hReports α φ
  let r := attachedReference A d capacity
  let F := wireSubsetBasisEquiv r
  let sector (y : Qubits E.N) := cvqcPrivate7_packReferenceSector A d capacity E hFit base α y
  let index (y : Qubits E.N) := (F (sector y)).2
  have hReady (y : Qubits E.N) : cvqcPrivate7_firstReady A d capacity E hFit base α (sector y) :=
    cvqcPrivate7_packReferenceSector_ready A d capacity E hFit base α y
  have hObs (y : Qubits E.N) : cvqcPrivate7_observation A d capacity E hFit (sector y) = y :=
    cvqcPrivate7_packReferenceSector_observe A d capacity E hFit base α y
  have hInj : Function.Injective index := by
    intro y z h
    have hOff (i : Fin (scheduleWidth A d capacity)) (hi : i ∉ Set.range r) :
        sector y i = sector z i := congrFun h ⟨i, hi⟩
    exact (hObs y).symm.trans ((cvqcPrivate7_observe_ref_only A d capacity E hFit _ _ hOff).trans (hObs z))
  let e : Qubits E.N ↪ ({i : Fin (scheduleWidth A d capacity) // i ∉ Set.range r} → Bool) := ⟨index, hInj⟩
  have hAt (y : Qubits E.N) (u : Qubits d.source.k) : ψ (F.symm (u, e y)) = φa (y, u) := by
    let x := F.symm (u, e y)
    have hx : F x = (u, e y) := F.apply_symm_apply _
    have hOff (i : Fin (scheduleWidth A d capacity)) (hi : i ∉ Set.range r) :
        sector y i = x i := (congrFun (congrArg Prod.snd hx) ⟨i, hi⟩).symm
    have hRef : x ∘ r = u := congrArg Prod.fst hx
    have hData : cvqcPrivate7_observation A d capacity E hFit x = y :=
      (cvqcPrivate7_observe_ref_only A d capacity E hFit _ _ hOff).symm.trans (hObs y)
    have hInside : cvqcPrivate7_firstReady A d capacity E hFit base α x :=
      cvqcPrivate7_firstReady_ref_only A d capacity E hFit base α _ _ hOff (hReady y)
    change ψ x = _
    rw [show ψ x = _ from cvqcPrivate7_afterFirstReport_reference_amplitude A d capacity packet E hFit hReports base φ hFirst a x,
      if_pos hInside, hData, hRef]
  have hOutside (s : {i : Fin (scheduleWidth A d capacity) // i ∉ Set.range r} → Bool)
      (hs : s ∉ Set.range e) (u : Qubits d.source.k) : ψ (F.symm (u, s)) = 0 := by
    let x := F.symm (u, s)
    have hx : F x = (u, s) := F.apply_symm_apply _
    have hEmpty : ¬cvqcPrivate7_firstReady A d capacity E hFit base α x := by
      intro hh
      let y := cvqcPrivate7_observation A d capacity E hFit x
      have hOff := cvqcPrivate7_firstReady_ext A d capacity E hFit base α (sector y) x
        (hReady y) hh (hObs y)
      apply hs
      refine ⟨y, funext fun i => ?_⟩
      exact (hOff i.1 i.property).trans (congrFun (congrArg Prod.snd hx) i)
    change ψ x = _
    rw [show ψ x = _ from cvqcPrivate7_afterFirstReport_reference_amplitude A d capacity packet E hFit hReports base φ hFirst a x,
      if_neg hEmpty]
  dsimp only
  ext u v
  let term (s : {i : Fin (scheduleWidth A d capacity) // i ∉ Set.range r} → Bool) :=
    ψ (F.symm (u, s)) * star (ψ (F.symm (v, s)))
  change (∑ s, term s) = ∑ y, φa (y, u) * star (φa (y, v))
  have hSum : (∑ s ∈ Finset.univ.map e, term s) = ∑ s, term s := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s _ hs
    have hs' : s ∉ Set.range e := by
      rintro ⟨y, rfl⟩
      exact hs (Finset.mem_map.mpr ⟨y, Finset.mem_univ _, rfl⟩)
    unfold term
    rw [hOutside s hs' u, zero_mul]
  rw [← hSum, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro y _
  simp only [term, hAt]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNChshResidualSoundness


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem compiledCliffordChshScore_lower {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε : ℝ)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode) :
    1 / 2 + Real.sqrt 2 / 4 - 6 * (ε + ((2 : ℝ)^bits)⁻¹) ≤
      compiledCliffordChshScore S κ L first B (runLayered prep (zeroState n)) decode := by
  let ψ := runLayered prep (zeroState n)
  let s (i : Fin 6) := cliffordItemScore S κ L first B ψ i decode
  have hψ : bornWeight ψ = 1 := (runLayered_preserves_born_weight prep _).trans (bornWeight_zeroState n)
  have hMass (i : Fin 6) : s i ≤ 1 := (cliffordItemScore_le_mass S κ L first B ψ i decode).trans (le_of_eq hψ)
  have hSwitch := (abs_le.mp (sampledCliffordScore_precision_error S κ L bits first B ψ decode)).2
  rw [hψ, mul_one, idealCliffordScore_eq_items (decode := decode)] at hSwitch
  have hMain : (22 + Real.sqrt 2) / 24 - ε ≤ (1 / 6 : ℝ) * (∑ i, s i) + ((2 : ℝ)^bits)⁻¹ :=
    hScore.trans ((sub_le_iff_le_add.mp hSwitch).trans_eq (add_comm _ _))
  rw [Fin.sum_univ_six] at hMain
  have hTarget : s 4 = compiledCliffordChshScore S κ L first B ψ decode := cliffordItemScore_chsh (decode := decode) _ _ _ _ _ _
  rw [← hTarget]
  linarith only [hMain, hMass 0, hMass 1, hMass 2, hMass 3, hMass 5]

/-- The lower bound on the literal source score also bounds the measured
CHSH sum of squares on its encrypted X question. -/
theorem compiledCliffordChshX_residual_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode) :
    let ℓ := Question.frameWidth 9
    let F := B.responseSign (chshSecondQuestion false) reportBit
    let G := B.responseSign (chshSecondQuestion true) reportBit
    let q := chshFirstQuestion true
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    (∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight (chshResidual F G (-1) (if compiledCHSHFirstBit S κ L ℓ reportBit r q decode then -1 else 1) *ᵥ φ r)) ≤
        2 * η + 48 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹) := by
  let ℓ := Question.frameWidth 9
  let F := B.responseSign (chshSecondQuestion false) reportBit
  let G := B.responseSign (chshSecondQuestion true) reportBit
  let ψ := runLayered prep (zeroState n)
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ (x : Bool) : R → QState n := compiledCHSHFirstState S κ L ℓ first (chshFirstQuestion x) ψ
  let lab (x : Bool) (r : R) := compiledCHSHFirstBit S κ L ℓ reportBit r (chshFirstQuestion x) decode
  let ρ (x : Bool) (r : R) := Matrix.vecMulVec (φ x r) (star (φ x r))
  let s (x : Bool) (r : R) : ℝ := if lab x r then -1 else 1
  let δ := ε + ((2 : ℝ)^bits)⁻¹
  let corr := (∑ i : R, s false i * chshExpect (G + F) (ρ false i)) +
    (∑ i : R, s true i * chshExpect (G - F) (ρ true i))
  have hψ : bornWeight ψ = 1 := (runLayered_preserves_born_weight prep _).trans (bornWeight_zeroState n)
  have hTotal (x : Bool) : (∑ r : R, bornWeight (φ x r)) = 1 :=
    (compiledCHSHFirstState_sum S κ L ℓ first (chshFirstQuestion x) ψ).trans hψ
  have hMass (x : Bool) (r : R) : (ρ x r).trace.re = bornWeight (φ x r) := by
    simpa only [ρ, refMass, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.one_mulVec, bornWeight] using
      refMass_ket (φ x r) (1 : Matrix (Qubits n) (Qubits n) ℂ)
  have hTrace (x : Bool) : (∑ r : R, ρ x r).trace.re = 1 := by simp only [Matrix.trace_sum, Complex.re_sum, hMass, hTotal]
  have hSign (x : Bool) (r : R) : s x r * s x r = 1 := by
    unfold s
    cases lab x r <;> norm_num
  have hLow := compiledCliffordChshScore_lower S κ L bits first B prep decode ε hScore
  have hWin : compiledCliffordChshScore S κ L first B ψ decode ≤ compiledCHSHReportWin B chshSecondQuestion reportBit lab φ := by
    unfold compiledCliffordChshScore compiledCHSHReportWin
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      compiledChshTrial_le_parity S κ L first B ψ x y decode
  have hRep := (hLow.trans hWin)
  rw [compiledCHSHReportWin_eq B chshSecondQuestion reportBit lab φ hTotal] at hRep
  change 1 / 2 + Real.sqrt 2 / 4 - 6 * δ ≤ 1 / 2 + corr / 8 at hRep
  have hCorr : 2 * Real.sqrt 2 - 48 * δ ≤ corr := by linarith only [hRep]
  have hSq := compiledCHSH_sum_of_squares F G (B.responseSign_hermitian _ _) (B.responseSign_hermitian _ _)
    (B.responseSign_square _ _) (B.responseSign_square _ _) (ρ false) (ρ true) (s false) (s true)
    (hSign false) (hSign true) (hTrace false) (hTrace true)
  let D := chshExpect (G * F + F * G) (∑ r : R, ρ false r) -
    chshExpect (G * F + F * G) (∑ r : R, ρ true r)
  have hD : D / 2 ≤ 2 * η := by
    have h : |chshExpect ((1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))) (∑ r : R, ρ false r) -
        chshExpect ((1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))) (∑ r : R, ρ true r)| ≤ η := hChsh
    simp only [chshExpect, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, hTrace] at h
    unfold D
    simp only [chshExpect, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    linarith only [(abs_le.mp h).2]
  have hGood : 0 ≤ ∑ r : R, refMass (ρ false r) (chshResidual F G 1 (s false r)) := by
    apply Finset.sum_nonneg
    intro r _
    unfold ρ
    rw [refMass_ket]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBound := mul_le_mul_of_nonneg_left hCorr (Real.sqrt_nonneg 2)
  have hRoot : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hTotalResidual :
      (∑ r : R, refMass (ρ true r) (chshResidual F G (-1) (s true r))) ≤ 2 * η + 48 * Real.sqrt 2 * δ := by
    change _ + _ = 4 + D / 2 - Real.sqrt 2 * corr at hSq
    nlinarith only [hSq, hD, hGood, hBound, hRoot]
  have hEach (r : R) : refMass (ρ true r) (chshResidual F G (-1) (s true r)) =
      bornWeight (chshResidual F G (-1) (s true r) *ᵥ φ true r) := refMass_ket _ _
  simp only [hEach] at hTotalResidual
  exact hTotalResidual

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNJointBellProjection


set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

abbrev BellCoordinate (shifted : Bool) := Bool × Fin (bellCount 9 shifted)

def bellPairWord (shifted : Bool) (k : BellCoordinate shifted) : ExtendedPauli 9 :=
  if k.1 then zWord (bellPairMask shifted k.2) else xWord (bellPairMask shifted k.2)

theorem bellPairWord_square (shifted : Bool) (k : BellCoordinate shifted) :
    bellPairWord shifted k * bellPairWord shifted k = 1 := by
  rcases k with ⟨c, i⟩
  cases c
  · change xWord (bellPairMask shifted i) * xWord (bellPairMask shifted i) = 1
    rw [xWord_mul]
    simp only [Bool.xor_self]
    rfl
  · change zWord (bellPairMask shifted i) * zWord (bellPairMask shifted i) = 1
    rw [zWord_mul]
    simp only [Bool.xor_self]
    rfl

theorem bellPairWord_commute (shifted : Bool) (k l : BellCoordinate shifted) :
    bellPairWord shifted k * bellPairWord shifted l = bellPairWord shifted l * bellPairWord shifted k := by
  let b := bellPairMask shifted
  have hEven (i j : Fin (bellCount 9 shifted)) : dotBits (b i) (b j) = false := by
    unfold b
    cases shifted <;> revert i j <;> decide
  have hCross (i j : Fin (bellCount 9 shifted)) : zWord (b i) * xWord (b j) = xWord (b j) * zWord (b i) := by
    rw [zWord_mul_xWord, overlapCentralPhase, hEven]
    rw [show central 9 ((2 * false.toNat : ℕ) : ZMod 4) = 1 from rfl, one_mul]
  rcases k with ⟨c, i⟩
  rcases l with ⟨d, j⟩
  cases c <;> cases d
  · change xWord (b i) * xWord (b j) = xWord (b j) * xWord (b i)
    simp only [xWord_mul, Bool.xor_comm]
  · exact (hCross j i).symm
  · exact hCross i j
  · change zWord (b i) * zWord (b j) = zWord (b j) * zWord (b i)
    simp only [zWord_mul, Bool.xor_comm]

noncomputable def bellPairEffect {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool)
    (lab : Str) (k : BellCoordinate shifted) : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  controlProjection (minusSectorAction (bellPairWord shifted k)) (bellRecordedBit shifted k.1 k.2 lab)

private theorem cvqcPrivate9_bellPairEffect_projector {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool)
    (lab : Str) (k : BellCoordinate shifted) :
    (bellPairEffect (A := A) shifted lab k)ᴴ = bellPairEffect shifted lab k ∧
      bellPairEffect (A := A) shifted lab k * bellPairEffect shifted lab k = bellPairEffect shifted lab k := by
  let g := bellPairWord shifted k
  let T := minusSectorAction (A := A) g
  have hg : g * g = 1 := bellPairWord_square shifted k
  have hAdj : Tᴴ = T := (minusSectorAction_adjoint g).trans (congrArg minusSectorAction (inv_eq_of_mul_eq_one_right hg))
  have hs : T * T = 1 := by
    calc
      _ = minusSectorAction (g * g) := (minusSectorAction_mul g g).symm
      _ = _ := by rw [hg, minusSectorAction_one]
  exact controlProjection_projector T hAdj hs _

private theorem cvqcPrivate9_bellPairEffect_commute {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool)
    (lab : Str) (k l : BellCoordinate shifted) :
    bellPairEffect (A := A) shifted lab k * bellPairEffect shifted lab l =
      bellPairEffect (A := A) shifted lab l * bellPairEffect shifted lab k := by
  have h := congrArg (minusSectorAction (A := A)) (bellPairWord_commute shifted k l)
  change minusSectorAction (bellPairWord shifted k * bellPairWord shifted l) =
    minusSectorAction (A := A) (bellPairWord shifted l * bellPairWord shifted k) at h
  rw [minusSectorAction_mul, minusSectorAction_mul] at h
  exact controlProjection_commutes _ _ h _ _

def bellProjectionIndex (shifted : Bool) : Fin 8 ≃ BellCoordinate shifted :=
  (finProdFinEquiv (m := 2) (n := 4)).symm.trans
    (finTwoEquiv.prodCongr (finCongr (by cases shifted <;> rfl)))

/-- The joint Bell projector of the exact signed regular representation,
indexed by the verifier's literal first report. -/
noncomputable def signedBellProjection {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool)
    (lab : Str) : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  projectorProduct (bellPairEffect shifted lab) (List.ofFn (bellProjectionIndex shifted))

theorem signedBellProjection_projector {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool) (lab : Str) :
    (signedBellProjection (A := A) shifted lab)ᴴ = signedBellProjection shifted lab ∧
      signedBellProjection (A := A) shifted lab * signedBellProjection shifted lab = signedBellProjection shifted lab :=
  projectorProduct_projector (bellPairEffect shifted lab) (fun k => (cvqcPrivate9_bellPairEffect_projector shifted lab k).1)
    (fun k => (cvqcPrivate9_bellPairEffect_projector shifted lab k).2) (cvqcPrivate9_bellPairEffect_commute shifted lab) _

/-- The state after the literal Bell first question is concentrated in the
joint eigenspace of its complete decoded report. -/
theorem signedBellProjection_missing_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) (shifted : Bool) :
    let ℓ := Question.frameWidth 9
    let q := (Question.bell shifted : Question 9).fixedCode ℓ
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    let V := sourceSignedDilation B j
    (∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length, bornWeight
      (((1 - signedBellProjection shifted (decodedLabel S κ L ℓ r q decode)) *ₘ V) *ᵥ φ r)) ≤
      24040000000016 * sourceLocalLoss bits ε η + 6008800000000 * η := by
  let ℓ := Question.frameWidth 9
  let q := (Question.bell shifted : Question 9).fixedCode ℓ
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
  let V := sourceSignedDilation B j
  let lab (r : R) := decodedLabel S κ L ℓ r q decode
  let P (r : R) := bellPairEffect (A := Qubits n) shifted (lab r)
  let w (r : R) (k : Fin 8) := bornWeight (((1 - P r (bellProjectionIndex shifted k)) *ₘ V) *ᵥ φ r)
  let bound := 3005000000002 * sourceLocalLoss bits ε η + 751100000000 * η
  have hIndividual (k : Fin 8) : (∑ r : R, w r k) ≤ bound := by
    let t := bellProjectionIndex shifted k
    have he : bellPairWord shifted t = pauliAxisWord (if t.1 then Z else X) (bellPairMask shifted t.2) := by
      rcases t with ⟨c, i⟩
      cases c <;> rfl
    have h := bellCoordinateProjection_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut j shifted t.1 t.2
    have hP (r : R) : P r (bellProjectionIndex shifted k) = controlProjection
        (minusSectorAction (pauliAxisWord (if t.1 then Z else X) (bellPairMask shifted t.2)))
        (bellRecordedBit shifted t.1 t.2 (lab r)) := by
      change bellPairEffect shifted (lab r) t = _
      unfold bellPairEffect
      rw [he]
    simpa only [w, hP] using h
  have hCombined (r : R) : bornWeight (((1 - signedBellProjection shifted (lab r)) *ₘ V) *ᵥ φ r) ≤
      ∑ k, w r k :=
    projectorProduct_fin_missing_le_rect (P r) (fun k => (cvqcPrivate9_bellPairEffect_projector shifted (lab r) k).1)
      (fun k => (cvqcPrivate9_bellPairEffect_projector shifted (lab r) k).2) (bellProjectionIndex shifted) V (φ r)
  change (∑ r : R, bornWeight (((1 - signedBellProjection shifted (lab r)) *ₘ V) *ᵥ φ r)) ≤ _
  calc
    _ ≤ ∑ r : R, ∑ k : Fin 8, w r k := Finset.sum_le_sum fun r _ => hCombined r
    _ = ∑ k : Fin 8, ∑ r : R, w r k := Finset.sum_comm
    _ ≤ ∑ _ : Fin 8, bound := Finset.sum_le_sum fun k _ => hIndividual k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, bound]; ring

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNLinearRigidity


set_option autoImplicit false
set_option maxRecDepth 1800

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem sourceDensity_operator_left_isometry {n : ℕ} {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (U : Matrix B A ℂ) (M : Matrix A (Qubits n) ℂ) (hU : Uᴴ *ₘ U = 1) :
    refMass (sourceQuestionDensity S κ L first prep q) (U *ₘ M) = refMass (sourceQuestionDensity S κ L first prep q) M := by
  rw [sourceQuestionDensity_mass, sourceQuestionDensity_mass]
  simp only [← Matrix.mulVec_mulVec, bornWeight_isometry U hU]

theorem sourceDensity_operator_sub_le {n : ℕ} {A : Type*} [Fintype A]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (M N : Matrix A (Qubits n) ℂ) :
    let ρ := sourceQuestionDensity S κ L first prep q
    refMass ρ (M - N) ≤ 2 * (refMass ρ M + refMass ρ N) := by
  dsimp only
  rw [sourceQuestionDensity_mass, sourceQuestionDensity_mass, sourceQuestionDensity_mass]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  rw [Matrix.sub_mulVec]
  exact bornWeight_sub_le _ _

private theorem cvqcPrivate10_bornWeight_realScale_le {A : Type*} [Fintype A] (c : ℝ) (h : |c| ≤ 1) (v : A → ℂ) :
    bornWeight ((c : ℂ) • v) ≤ bornWeight v := by
  have hExact : bornWeight ((c : ℂ) • v) = |c| ^ 2 * bornWeight v := by
    simp only [bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, Finset.mul_sum]
  rw [hExact]
  have hm : |c| ^ 2 ≤ 1 := (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (one_pow _)
  exact (mul_le_mul_of_nonneg_right hm (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (one_mul _)

/-- Uniform intertwining estimates for unit-coefficient terms extend to
real-weighted sums, keeping the literal compiled first-round ensemble. -/
theorem sourceDensity_linearCombination_rigidity_le {n : ℕ} {A J : Type*} [Fintype A] [Fintype J]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (c : J → ℝ) (M : J → Matrix (Qubits n) (Qubits n) ℂ) (T : J → Matrix A A ℂ)
    (V : Matrix A (Qubits n) ℂ) (hc : ∀ j, |c j| ≤ 1) (loss : J → ℝ)
    (hTerm : ∀ j, refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ M j - T j *ₘ V) ≤ loss j) :
    let D := ∑ j, (c j : ℂ) • M j
    let E := ∑ j, (c j : ℂ) • T j
    refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ D - E *ₘ V) ≤ (Fintype.card J : ℝ) * ∑ j, loss j := by
  let ℓ := Question.frameWidth 9
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
  let D := ∑ j, (c j : ℂ) • M j
  let E := ∑ j, (c j : ℂ) • T j
  let F (j : J) := V *ₘ M j - T j *ₘ V
  have hEq : V *ₘ D - E *ₘ V = ∑ j, (c j : ℂ) • F j := by
    unfold D E F
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_sub_distrib, smul_sub]
  change refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ D - E *ₘ V) ≤ _
  rw [hEq, sourceQuestionDensity_mass]
  have hLocal (r : R) : bornWeight ((∑ j, (c j : ℂ) • F j) *ᵥ φ r) ≤
      (Fintype.card J : ℝ) * ∑ j, bornWeight (F j *ᵥ φ r) := by
    rw [Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec]
    refine (bornWeight_sum_le_card (fun j => (c j : ℂ) • (F j *ᵥ φ r))).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => cvqcPrivate10_bornWeight_realScale_le (c j) (hc j) _)
      (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ r : R, (Fintype.card J : ℝ) * ∑ j, bornWeight (F j *ᵥ φ r) := Finset.sum_le_sum fun r _ => hLocal r
    _ = (Fintype.card J : ℝ) * ∑ j, refMass (sourceQuestionDensity S κ L first prep q) (F j) := by
      rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ (α := R))]
      simp only [sourceQuestionDensity_mass]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hTerm j) (Nat.cast_nonneg _)

/-- The native product of up to five tested parities intertwines the exact
action of their group product without introducing another hiding premise. -/
theorem testedParityWord_rigidity_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (xs : List TestedParity) (hLen : xs.length ≤ 5) :
    let V := sourceSignedDilation B j
    let W := largeParityProduct B (xs.map TestedParity.factor)
    let R := ExtendedPauli.minusSectorAction (testedParityGroupProduct xs)
    refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ W - R *ₘ V) ≤ 10 * parityWordLoss bits ε η xs.length := by
  have h := testedParityWord_bounds_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb
    wire hOut q hFit j xs hLen
  let l := parityWordLoss bits ε η xs.length
  have hR := sourceSignedDilation_measured_intertwining_le S κ L first B prep q j (testedParityGroupProduct xs)
    (largeParityProduct B (xs.map TestedParity.factor)) (4 * l) l h.2 h.1
  exact hR.trans (le_of_eq (by ring))

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNMixedRigidity


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

def mixedAxisWord (axes : Fin 9 → Axis) (a : Qubits 9) : ExtendedPauli 9 :=
  testedParityGroupProduct (mixedBasisTestedParities axes a)

noncomputable def mixedRigidityLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  12 * parityWordLoss bits ε η 5 + 4 * mixedBasisDecompositionLoss bits ε η 5

/-- The measured mixed basis parities intertwine the same signed dilation
as the pure basis parities, for every axis choice and first question. -/
theorem sourceMixedParity_rigidity_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (axes : Fin 9 → Axis) (a : Qubits 9) :
    let V := sourceSignedDilation B j
    refMass (sourceQuestionDensity S κ L first prep q)
      (V *ₘ mixedParityMatrix B axes a - minusSectorAction (mixedAxisWord axes a) *ₘ V) ≤ mixedRigidityLoss bits ε η := by
  let xs := mixedBasisTestedParities axes a
  let f := compiledPauliMatrix B j
  let g := mixedAxisWord axes a
  let M := mixedParityMatrix B axes a
  let P := largeParityProduct B (xs.map TestedParity.factor)
  let V := sourceSignedDilation B j
  let E := sourceQuestionError S κ L first prep q
  let rLoss := parityWordLoss bits ε η 5
  let dLoss := mixedBasisDecompositionLoss bits ε η 5
  have hLen : xs.length ≤ 5 := by change 5 ≤ 5; decide
  have hWords := testedParityWord_bounds_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit j xs hLen
  have hProd : E (f g - P) ≤ rLoss := hWords.1
  have hMul (h : ExtendedPauli 9) : E (f h * f g - f (h * g)) ≤ 4 * rLoss := hWords.2 h
  have hNative : mixedParityProduct B axes xs = M := (mixedParityProduct_xor B axes xs).trans
    (congrArg (mixedParityMatrix B axes) (mixedBasisTestedParities_mask axes a))
  have hd : E (mixedParityProduct B axes xs - P) ≤ dLoss :=
    mixedParityProduct_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hOut q hFit axes xs hLen (mixedBasisTestedParities_align axes a)
  rw [hNative] at hd
  have hNeg (D : Matrix (Qubits n) (Qubits n) ℂ) : E (-D) = E D := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q D true
  have hdiff : E (f g - M) ≤ 2 * (rLoss + dLoss) := by
    have h := sourceQuestionError_add_le S κ L first prep q (f g - P) (-(M - P))
    change E ((f g - P) + -(M - P)) ≤ 2 * E (f g - P) + 2 * E (-(M - P)) at h
    rw [hNeg] at h
    rw [show f g - M = (f g - P) + -(M - P) by abel]
    linarith only [h, hProd, hd]
  have h := sourceSignedDilation_measured_intertwining_le S κ L first B prep q j g M (4 * rLoss) (2 * (rLoss + dLoss))
    hMul hdiff
  change refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ M - minusSectorAction g *ₘ V) ≤
    12 * rLoss + 4 * dLoss
  exact h.trans (le_of_eq (by ring))

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNRealWeightedInterference


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem cvqcPrivate12_complex_sq_distance (x y : ℂ) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x.re * y.re + x.im * y.im) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem cvqcPrivate12_sum_mul_weight {J : Type*} [Fintype J] (c f g : J → ℝ) :
    (∑ i, c i * f i) * (∑ j, c j * g j) = ∑ i, ∑ j, c i * c j * (f i * g j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem cvqcPrivate12_realWeighted_scalar_energy {J : Type*} [Fintype J] (c : J → ℝ) (z : J → ℂ) :
    ‖∑ i, (c i : ℂ) * z i‖ ^ 2 +
      (1 / 2 : ℝ) * ∑ i, ∑ j, c i * c j * ‖z i - z j‖ ^ 2 =
    (∑ i, c i) * ∑ j, c j * ‖z j‖ ^ 2 := by
  let re (i : J) := (z i).re
  let im (i : J) := (z i).im
  let d (i : J) := ‖z i‖ ^ 2
  have hRe : (∑ i, (c i : ℂ) * z i).re = ∑ i, c i * re i := by
    simp [Complex.re_sum, re]
  have hIm : (∑ i, (c i : ℂ) * z i).im = ∑ i, c i * im i := by
    simp [Complex.im_sum, im]
  have hS : ‖∑ i, (c i : ℂ) * z i‖ ^ 2 =
      ∑ i, ∑ j, (c i * c j * (re i * re j) + c i * c j * (im i * im j)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hRe, hIm, cvqcPrivate12_sum_mul_weight c re re, cvqcPrivate12_sum_mul_weight c im im]
    simp only [Finset.sum_add_distrib]
  have hA : (∑ i, ∑ j, c i * c j * d i) = (∑ i, c i) * ∑ j, c j * d j := by
    have h := (cvqcPrivate12_sum_mul_weight c d (fun _ => 1)).symm
    simp only [mul_one] at h
    exact h.trans (mul_comm _ _)
  have hB : (∑ i, ∑ j, c i * c j * d j) = (∑ i, c i) * ∑ j, c j * d j := by
    simpa only [mul_one, one_mul] using (cvqcPrivate12_sum_mul_weight c (fun _ => 1) d).symm
  rw [hS]
  calc
    _ = ∑ i, ∑ j, (c i * c j * (re i * re j) + c i * c j * (im i * im j) +
        (1 / 2 : ℝ) * (c i * c j * ‖z i - z j‖ ^ 2)) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, (1 / 2 : ℝ) * (c i * c j * d i + c i * c j * d j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [cvqcPrivate12_complex_sq_distance]
      change _ + (1 / 2 : ℝ) * (c i * c j * (d i + d j - 2 * (re i * re j + im i * im j))) = _
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, hA, hB]
      change (1 / 2 : ℝ) * ((∑ i, c i) * ∑ j, c j * d j + (∑ i, c i) * ∑ j, c j * d j) = _
      ring

/-- Real-weighted interference can be estimated using pairwise word
comparisons and the mass of the original vector. -/
theorem realWeighted_bornWeight_energy {I J : Type*} [Fintype I] [Fintype J]
    (c : J → ℝ) (z : J → I → ℂ) :
    bornWeight (∑ i, (c i : ℂ) • z i) + (1 / 2 : ℝ) * ∑ i, ∑ j, c i * c j * bornWeight (z i - z j) =
      (∑ i, c i) * ∑ j, c j * bornWeight (z j) := by
  unfold bornWeight
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  have hPairs : (∑ i, ∑ j, c i * c j * ∑ x : I, ‖z i x - z j x‖ ^ 2) =
      ∑ x : I, ∑ i, ∑ j, c i * c j * ‖z i x - z j x‖ ^ 2 := by
    calc
      _ = ∑ i, ∑ j, ∑ x : I, c i * c j * ‖z i x - z j x‖ ^ 2 := by simp only [Finset.mul_sum]
      _ = ∑ i, ∑ x : I, ∑ j, c i * c j * ‖z i x - z j x‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hLinear : (∑ j, c j * ∑ x : I, ‖z j x‖ ^ 2) = ∑ x : I, ∑ j, c j * ‖z j x‖ ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hPairs, hLinear, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => cvqcPrivate12_realWeighted_scalar_energy c (fun j => z j x)


theorem sourceRealWeighted_energy {n : ℕ} {J : Type*} [Fintype J]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (c : J → ℝ) (M : J → Matrix (Qubits n) (Qubits n) ℂ)
    (hUnit : ∀ j z, bornWeight (M j *ᵥ z) = bornWeight z) :
    let E := sourceQuestionError S κ L first prep q
    E (∑ j, (c j : ℂ) • M j) + (1 / 2 : ℝ) * ∑ i, ∑ j, c i * c j * E (M i - M j) = (∑ j, c j) ^ 2 := by
  let ℓ := Question.frameWidth 9
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let ψ := runLayered prep (zeroState n)
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) ψ
  let D := ∑ j, (c j : ℂ) • M j
  let E := sourceQuestionError S κ L first prep q
  have hUnit' (r : R) : (∑ j, c j * bornWeight (M j *ᵥ φ r)) = (∑ j, c j) * bornWeight (φ r) := by
    simp only [hUnit, Finset.sum_mul]
  have hEach (r : R) : bornWeight (D *ᵥ φ r) + (1 / 2 : ℝ) * ∑ i, ∑ j,
      c i * c j * bornWeight ((M i - M j) *ᵥ φ r) = (∑ j, c j) ^ 2 * bornWeight (φ r) := by
    have h := realWeighted_bornWeight_energy c (fun j => M j *ᵥ φ r)
    rw [hUnit', ← mul_assoc, ← pow_two] at h
    simpa only [D, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec] using h
  have hSum : (∑ r : R, (bornWeight (D *ᵥ φ r) + (1 / 2 : ℝ) * ∑ i, ∑ j,
      c i * c j * bornWeight ((M i - M j) *ᵥ φ r))) = (∑ r : R, (∑ j, c j) ^ 2 * bornWeight (φ r)) :=
    Finset.sum_congr rfl fun r _ => hEach r
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  have hCross : (∑ r : R, ∑ i, ∑ j, c i * c j * bornWeight ((M i - M j) *ᵥ φ r)) =
      ∑ i, ∑ j, c i * c j * ∑ r : R, bornWeight ((M i - M j) *ᵥ φ r) := by
    calc
      _ = ∑ i, ∑ r : R, ∑ j, c i * c j * bornWeight ((M i - M j) *ᵥ φ r) := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ r : R, c i * c j * bornWeight ((M i - M j) *ᵥ φ r) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  rw [hCross] at hSum
  have hNorm : (∑ r : R, bornWeight (φ r)) = 1 :=
    (compiledCHSHFirstState_sum S κ L ℓ first (q.fixedCode ℓ) ψ).trans
      ((runLayered_preserves_born_weight prep _).trans (bornWeight_zeroState n))
  rw [hNorm, mul_one] at hSum
  exact hSum

/-- A real-weighted operator defect hides across two questions via their
native difference experiments. The coefficients need no circuit rotations. -/
theorem sourceRealWeighted_hiding {n : ℕ} {J : Type*} [Fintype J]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n)
    (q : Bool → Question 9) (hFit : ∀ b, (q b).jointSize ≤ 3) (η : ℝ) (gateBudget : ℕ)
    (hHide : SourceDifferenceHiding S κ L first prep gateBudget η)
    (c : J → ℝ) (words : J → Layered n) (M : J → Matrix (Qubits n) (Qubits n) ℂ)
    (hRun : ∀ j z, runLayered (words j) z = M j *ᵥ z)
    (hCap : ∀ i j, numInstr (words i) + numInstr (words j) ≤ gateBudget) :
    let D := ∑ j, (c j : ℂ) • M j
    |sourceQuestionError S κ L first prep (q false) D - sourceQuestionError S κ L first prep (q true) D| ≤
      2 * η * ∑ i, ∑ j, |c i * c j| := by
  let ℓ := Question.frameWidth 9
  let E (b : Bool) := sourceQuestionError S κ L first prep (q b)
  let D := ∑ j, (c j : ℂ) • M j
  let H (b : Bool) (i j : J) := E b (M i - M j)
  have hUnit (j : J) (z : QState n) : bornWeight (M j *ᵥ z) = bornWeight z := by
    rw [← hRun]
    exact runLayered_preserves_born_weight _ _
  have hE (b : Bool) : E b D + (1 / 2 : ℝ) * ∑ i, ∑ j, c i * c j * H b i j = (∑ j, c j) ^ 2 :=
    sourceRealWeighted_energy S κ L first prep (q b) c M hUnit
  have hEach (i j : J) : |H false i j - H true i j| ≤ 4 * η := by
    have h := hHide q hFit (words i) (words j) (hCap i j)
    change |encryptedDifferenceMass S κ L ℓ first prep (words i) (words j) ((q false).fixedCode ℓ) -
      encryptedDifferenceMass S κ L ℓ first prep (words i) (words j) ((q true).fixedCode ℓ)| ≤ 4 * η at h
    rw [framedDifferenceMass_eq, framedDifferenceMass_eq] at h
    simpa only [hRun, ← Matrix.sub_mulVec, E, H, sourceQuestionError] using h
  have hSub : (∑ i, ∑ j, c i * c j * (H false i j - H true i j)) =
      (∑ i, ∑ j, c i * c j * H false i j) - (∑ i, ∑ j, c i * c j * H true i j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hDia : E false D - E true D = -(1 / 2 : ℝ) * ∑ i, ∑ j, c i * c j * (H false i j - H true i j) := by
    rw [hSub]
    linarith only [hE false, hE true]
  have hAbs : |∑ i, ∑ j, c i * c j * (H false i j - H true i j)| ≤ ∑ i, ∑ j, |c i * c j| * (4 * η) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hEach i j) (abs_nonneg _)
  change |E false D - E true D| ≤ _
  rw [hDia, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left hAbs (by norm_num)).trans_eq ?_
  simp only [← Finset.sum_mul]
  ring

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNBellRepresentedSigns


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms ExtendedPauli
open scoped Matrix

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
variable (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)

private noncomputable abbrev cvqcPrivate13_axes (i : Fin n) := representedCoordinateAxes ρ hAdj hCentral i

private theorem cvqcPrivate13_map_commutes (ρ : ExtendedPauli n →* Matrix D D ℂ) {u v : ExtendedPauli n}
    (h : Commute u v) : Commute (ρ u) (ρ v) := by
  show ρ u * ρ v = ρ v * ρ u
  rw [← map_mul, ← map_mul, h.eq]

private theorem cvqcPrivate13_phase_commutes (ρ : ExtendedPauli n →* Matrix D D ℂ) (g : ExtendedPauli n) :
    Commute (ρ (central n 1)) (ρ g) :=
  cvqcPrivate13_map_commutes ρ (central_commutes 1 g)

private theorem cvqcPrivate13_phase_square (hCent : ρ (central n 2) = -1) : ρ (central n 1) * ρ (central n 1) = -1 := by
  rw [← map_mul, central_mul]
  exact hCent

private noncomputable abbrev cvqcPrivate13_scale : ℂ := (Real.sqrt 2 : ℂ)⁻¹

private theorem cvqcPrivate13_scale_square : cvqcPrivate13_scale * cvqcPrivate13_scale = 1 / 2 := by
  have h : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using congrArg Complex.ofReal h

private theorem cvqcPrivate13_factor_canonicalG (A : ExactCoordinateAxes D) :
    A.canonicalG = cvqcPrivate13_scale • (A.x * (1 + A.phase * A.z)) := by
  simp only [ExactCoordinateAxes.canonicalG, ExactCoordinateAxes.y, Matrix.mul_add, Matrix.mul_one,
    ← Matrix.mul_assoc A.x, ← A.phase_x.eq, Matrix.mul_assoc]
  rw [add_comm]

/-- The algebraic form of the canonical G/G product in an arbitrary
negative-central representation, before applying the Bell reports. -/
theorem representedCanonicalGG_expansion (j k : Fin n) (h : j ≠ k) :
    let A := cvqcPrivate13_axes ρ hAdj hCentral j
    let B := cvqcPrivate13_axes ρ hAdj hCentral k
    let J := ρ (central n 1)
    A.canonicalG * B.canonicalG =
      (1 / 2 : ℂ) • ((A.x * B.x) * (1 - A.z * B.z + J * (A.z + B.z))) := by
  let A := cvqcPrivate13_axes ρ hAdj hCentral j
  let B := cvqcPrivate13_axes ρ hAdj hCentral k
  let J := ρ (central n 1)
  have hJX : Commute J B.x := B.phase_x
  have hJZ : Commute J A.z := cvqcPrivate13_phase_commutes ρ _
  have hZX : Commute A.z B.x := cvqcPrivate13_map_commutes ρ (coordinateGenerators_commute j k h 1 0)
  have hCross : Commute (1 + J * A.z) B.x := (Commute.one_left _).add_left (hJX.mul_left hZX)
  have hTail : (J * A.z) * (J * B.z) = -(A.z * B.z) := by
    calc
      _ = J * ((A.z * J) * B.z) := by simp only [Matrix.mul_assoc]
      _ = (J * J) * (A.z * B.z) := by rw [hJZ.symm.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [cvqcPrivate13_phase_square ρ hCentral, Matrix.neg_mul, Matrix.one_mul]
  have hPair : (1 + J * A.z) * (1 + J * B.z) =
      1 - A.z * B.z + J * (A.z + B.z) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hTail]
    abel
  change A.canonicalG * B.canonicalG = (1 / 2 : ℂ) • ((A.x * B.x) * (1 - A.z * B.z + J * (A.z + B.z)))
  rw [cvqcPrivate13_factor_canonicalG, cvqcPrivate13_factor_canonicalG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, cvqcPrivate13_scale_square]
  change (1 / 2 : ℂ) • ((A.x * (1 + J * A.z)) * (B.x * (1 + J * B.z))) = _
  congr 1
  calc
    _ = A.x * (((1 + J * A.z) * B.x) * (1 + J * B.z)) := by simp only [Matrix.mul_assoc]
    _ = (A.x * B.x) * ((1 + J * A.z) * (1 + J * B.z)) := by rw [hCross.eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hPair]

theorem representedCanonicalGG_on_bell (j k : Fin n) (h : j ≠ k) (u : Bool) (P : Matrix D D ℂ)
    (hX : ((cvqcPrivate13_axes ρ hAdj hCentral j).x * (cvqcPrivate13_axes ρ hAdj hCentral k).x) * P = answerSign u • P)
    (hZ : ((cvqcPrivate13_axes ρ hAdj hCentral j).z * (cvqcPrivate13_axes ρ hAdj hCentral k).z) * P = -P) :
    ((cvqcPrivate13_axes ρ hAdj hCentral j).canonicalG * (cvqcPrivate13_axes ρ hAdj hCentral k).canonicalG) * P = answerSign u • P := by
  let A := cvqcPrivate13_axes ρ hAdj hCentral j
  let B := cvqcPrivate13_axes ρ hAdj hCentral k
  let J := ρ (central n 1)
  have hOpposite : B.z * P = -(A.z * P) := by
    calc
      _ = A.z * ((A.z * B.z) * P) := by
        rw [← Matrix.mul_assoc A.z (A.z * B.z), ← Matrix.mul_assoc A.z A.z, A.z_square, Matrix.one_mul]
      _ = _ := by rw [hZ, Matrix.mul_neg]
  have hDrop : (1 - A.z * B.z + J * (A.z + B.z)) * P = P + P := by
    have hSum : (A.z + B.z) * P = 0 := by rw [Matrix.add_mul, hOpposite, add_neg_cancel]
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hZ, Matrix.mul_assoc J, hSum,
      Matrix.mul_zero, add_zero, sub_neg_eq_add]
  rw [representedCanonicalGG_expansion ρ hAdj hCentral j k h]
  change ((1 / 2 : ℂ) • ((A.x * B.x) * (1 - A.z * B.z + J * (A.z + B.z)))) * P =
    answerSign u • P
  rw [Matrix.smul_mul, Matrix.mul_assoc, hDrop, Matrix.mul_add, hX]
  module

private theorem cvqcPrivate13_representedCanonicalGF_product (j k : Fin n) (h : j ≠ k) (swap : Bool) :
    let A := cvqcPrivate13_axes ρ hAdj hCentral j
    let B := cvqcPrivate13_axes ρ hAdj hCentral k
    let J := ρ (central n 1)
    (if swap then A.canonicalF * B.canonicalG else A.canonicalG * B.canonicalF) =
      J * ((A.canonicalG * B.canonicalG) * (if swap then A.z else B.z)) := by
  let A := cvqcPrivate13_axes ρ hAdj hCentral j
  let B := cvqcPrivate13_axes ρ hAdj hCentral k
  let J := ρ (central n 1)
  have hJ : Commute A.canonicalG J := A.canonicalG_commutes_of J
    (cvqcPrivate13_phase_commutes ρ _).symm (cvqcPrivate13_phase_commutes ρ _).symm (Commute.refl _)
  have hZ : Commute A.z B.canonicalG := (B.canonicalG_commutes_of A.z
    (cvqcPrivate13_map_commutes ρ (coordinateGenerators_commute k j h.symm 0 1))
    (cvqcPrivate13_map_commutes ρ (coordinateGenerators_commute k j h.symm 1 1))
    (cvqcPrivate13_phase_commutes ρ _)).symm
  cases swap
  · change A.canonicalG * (J * (B.canonicalG * B.z)) =
      J * ((A.canonicalG * B.canonicalG) * B.z)
    rw [← Matrix.mul_assoc A.canonicalG J, hJ.eq]
    simp only [Matrix.mul_assoc]
  · change (J * (A.canonicalG * A.z)) * B.canonicalG =
      J * ((A.canonicalG * B.canonicalG) * A.z)
    simp only [Matrix.mul_assoc, hZ.eq]

theorem representedCanonicalGF_on_bell (j k : Fin n) (h : j ≠ k) (swap u : Bool) (P : Matrix D D ℂ)
    (hX : ((cvqcPrivate13_axes ρ hAdj hCentral j).x * (cvqcPrivate13_axes ρ hAdj hCentral k).x) * P = answerSign u • P)
    (hZ : ((cvqcPrivate13_axes ρ hAdj hCentral j).z * (cvqcPrivate13_axes ρ hAdj hCentral k).z) * P = P) :
    (if swap then (cvqcPrivate13_axes ρ hAdj hCentral j).canonicalF * (cvqcPrivate13_axes ρ hAdj hCentral k).canonicalG
      else (cvqcPrivate13_axes ρ hAdj hCentral j).canonicalG * (cvqcPrivate13_axes ρ hAdj hCentral k).canonicalF) * P =
        answerSign (!u) • P := by
  let A := cvqcPrivate13_axes ρ hAdj hCentral j
  let B := cvqcPrivate13_axes ρ hAdj hCentral k
  let J := ρ (central n 1)
  let K := if swap then A.z else B.z
  let X₂ := A.x * B.x
  let Z₂ := A.z * B.z
  have hZcomm : Commute A.z B.z := cvqcPrivate13_map_commutes ρ (coordinateGenerators_commute j k h 1 1)
  have hKcomm : Commute Z₂ K := by
    cases swap
    · exact hZcomm.mul_left (Commute.refl _)
    · exact (Commute.refl _).mul_left hZcomm.symm
  have hZon : Z₂ * (K * P) = K * P := by
    rw [← Matrix.mul_assoc, hKcomm.eq, Matrix.mul_assoc, hZ]
  have hAddZ : (A.z + B.z) * (K * P) = P + P := by
    cases swap
    · change (A.z + B.z) * (B.z * P) = _
      rw [← Matrix.mul_assoc, Matrix.add_mul, B.z_square, Matrix.add_mul, Matrix.one_mul, hZ]
    · change (A.z + B.z) * (A.z * P) = _
      rw [← Matrix.mul_assoc, Matrix.add_mul, A.z_square, hZcomm.symm.eq, Matrix.add_mul, Matrix.one_mul, hZ]
  have hReduce : (1 - Z₂ + J * (A.z + B.z)) * (K * P) = J * P + J * P := by
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hZon, sub_self, zero_add, Matrix.mul_assoc, hAddZ, Matrix.mul_add]
  have hXphase : Commute J X₂ := (cvqcPrivate13_phase_commutes ρ _).mul_right (cvqcPrivate13_phase_commutes ρ _)
  have hInner : (A.canonicalG * B.canonicalG) * (K * P) = X₂ * (J * P) := by
    rw [representedCanonicalGG_expansion ρ hAdj hCentral j k h]
    change ((1 / 2 : ℂ) • (X₂ * (1 - Z₂ + J * (A.z + B.z)))) * (K * P) = _
    rw [Matrix.smul_mul, Matrix.mul_assoc, hReduce, Matrix.mul_add]
    module
  change (if swap then A.canonicalF * B.canonicalG else A.canonicalG * B.canonicalF) * P =
    answerSign (!u) • P
  rw [cvqcPrivate13_representedCanonicalGF_product ρ hAdj hCentral j k h swap]
  change (J * ((A.canonicalG * B.canonicalG) * K)) * P = _
  rw [Matrix.mul_assoc J, Matrix.mul_assoc (A.canonicalG * B.canonicalG), hInner]
  calc
    J * (X₂ * (J * P)) = X₂ * ((J * J) * P) := by
      rw [← Matrix.mul_assoc J X₂, hXphase.eq]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [cvqcPrivate13_phase_square ρ hCentral, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, hX]
      cases u <;> simp [answerSign]

/-- The represented F generator on a single coordinate. -/
noncomputable def representedBellF (j : Fin n) : Matrix D D ℂ :=
  ρ (central n 1 * gWord (axisMask j) * zWord (axisMask j))

private theorem cvqcPrivate13_representedBellF_factor (j : Fin n) :
    representedBellF ρ j = (cvqcPrivate13_axes ρ hAdj hCentral j).canonicalF * (cvqcPrivate13_axes ρ hAdj hCentral j).axisSign := by
  unfold representedBellF
  rw [map_mul, map_mul, Matrix.mul_assoc]
  exact (cvqcPrivate13_axes ρ hAdj hCentral j).f_factorization

private theorem cvqcPrivate13_signCommute_F (j k : Fin n) :
    Commute (cvqcPrivate13_axes ρ hAdj hCentral j).axisSign (cvqcPrivate13_axes ρ hAdj hCentral k).canonicalF := by
  unfold ExactCoordinateAxes.canonicalF
  exact (representedAxisSign_commutes_central ρ hAdj hCentral j 1).mul_right
    ((representedAxisSign_commutes_canonicalG ρ hAdj hCentral j k).mul_right
      (representedAxisSign_commutes_generator ρ hAdj hCentral j k 1))

omit [DecidableEq D] in
private theorem cvqcPrivate13_commute_pair_factors (A B S T : Matrix D D ℂ)
    (hSA : Commute S A) (hTB : Commute T B) (hTA : Commute T A) :
    (A * S) * (B * T) = (S * T) * (A * B) := by
  rw [hSA.symm.eq, hTB.symm.eq]
  calc
    _ = S * ((A * T) * B) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hTA.symm.eq]; simp only [Matrix.mul_assoc]

/-- The equal-sign projector of a pair, written directly on the
negative-central representation space. -/
noncomputable def representedEqualSigns (j k : Fin n) : Matrix D D ℂ :=
  controlProjection ((cvqcPrivate13_axes ρ hAdj hCentral j).axisSign * (cvqcPrivate13_axes ρ hAdj hCentral k).axisSign) false

/-- The two exact native group terms in one represented coordinate sign. -/
def axisSignChoice (j : Fin n) (useY : Bool) : ExtendedPauli n :=
  (if useY then central n 1 * (xWord (axisMask j) * zWord (axisMask j)) else xWord (axisMask j)) *
    gWord (axisMask j)

theorem representedAxisSign_eq_sum (j : Fin n) :
    (cvqcPrivate13_axes ρ hAdj hCentral j).axisSign = cvqcPrivate13_scale • ∑ b, ρ (axisSignChoice j b) := by
  let J := ρ (central n 1)
  let X := ρ (xWord (axisMask j))
  let Z := ρ (zWord (axisMask j))
  let G := ρ (gWord (axisMask j))
  change (cvqcPrivate13_scale • (J * (X * Z) + X)) * G = _
  simp only [Matrix.smul_mul, Matrix.add_mul, Fintype.sum_bool, axisSignChoice, if_true, Bool.false_eq_true,
    if_false, map_mul, J, X, Z, G, add_comm]

/-- The unscaled equal-sign defect is a real linear combination of
five exact represented group operators. -/
theorem representedAxisSign_pair_complement (j k : Fin n) :
    1 - (cvqcPrivate13_axes ρ hAdj hCentral j).axisSign * (cvqcPrivate13_axes ρ hAdj hCentral k).axisSign =
      1 - (1 / 2 : ℂ) • ∑ a : Bool, ∑ b : Bool, ρ (axisSignChoice j a * axisSignChoice k b) := by
  rw [representedAxisSign_eq_sum ρ hAdj hCentral j, representedAxisSign_eq_sum ρ hAdj hCentral k,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, cvqcPrivate13_scale_square, Matrix.sum_mul]
  simp only [Matrix.mul_sum, map_mul]

private theorem cvqcPrivate13_controlProjection_signed_product_on_bell (R T P : Matrix D D ℂ) (s : Bool)
    (h : T * P = answerSign s • (R * P)) :
    controlProjection T s * P = controlProjection R false * P := by
  have hs : answerSign s * answerSign s = 1 := by cases s <;> simp [answerSign]
  simp only [controlProjection, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, h,
    smul_smul, hs, show answerSign false = 1 from rfl, one_smul]

/-- The pure-G Bell-edge identity before changing to any concrete tensor
chart. Only the two specified X/Z eigenvalue equations are required of P. -/
theorem representedGG_bell_sign_identity (j k : Fin n) (hne : j ≠ k) (u : Bool) (P : Matrix D D ℂ)
    (hX : ((cvqcPrivate13_axes ρ hAdj hCentral j).x * (cvqcPrivate13_axes ρ hAdj hCentral k).x) * P = answerSign u • P)
    (hZ : ((cvqcPrivate13_axes ρ hAdj hCentral j).z * (cvqcPrivate13_axes ρ hAdj hCentral k).z) * P = -P) :
    controlProjection ((cvqcPrivate13_axes ρ hAdj hCentral j).g * (cvqcPrivate13_axes ρ hAdj hCentral k).g) u * P =
      representedEqualSigns ρ hAdj hCentral j k * P := by
  let A := cvqcPrivate13_axes ρ hAdj hCentral j
  let B := cvqcPrivate13_axes ρ hAdj hCentral k
  let R := A.axisSign * B.axisSign
  have hPair : A.g * B.g = R * (A.canonicalG * B.canonicalG) := by
    rw [A.g_factorization, B.g_factorization]
    exact cvqcPrivate13_commute_pair_factors _ _ _ _
      (representedAxisSign_commutes_canonicalG ρ hAdj hCentral j j)
      (representedAxisSign_commutes_canonicalG ρ hAdj hCentral k k)
      (representedAxisSign_commutes_canonicalG ρ hAdj hCentral k j)
  have hActual : (A.g * B.g) * P = answerSign u • (R * P) := by
    rw [hPair, Matrix.mul_assoc, representedCanonicalGG_on_bell ρ hAdj hCentral j k hne u P hX hZ, Matrix.mul_smul]
  exact cvqcPrivate13_controlProjection_signed_product_on_bell R _ P u hActual

/-- The alternating G/F Bell-edge identity on an even ZZ outcome,
with either orientation of the two physical axes. -/
theorem representedGF_bell_sign_identity (j k : Fin n) (hne : j ≠ k) (swap u : Bool) (P : Matrix D D ℂ)
    (hX : ((cvqcPrivate13_axes ρ hAdj hCentral j).x * (cvqcPrivate13_axes ρ hAdj hCentral k).x) * P = answerSign u • P)
    (hZ : ((cvqcPrivate13_axes ρ hAdj hCentral j).z * (cvqcPrivate13_axes ρ hAdj hCentral k).z) * P = P) :
    controlProjection (if swap then representedBellF ρ j * (cvqcPrivate13_axes ρ hAdj hCentral k).g
      else (cvqcPrivate13_axes ρ hAdj hCentral j).g * representedBellF ρ k) (!u) * P =
        representedEqualSigns ρ hAdj hCentral j k * P := by
  let A := cvqcPrivate13_axes ρ hAdj hCentral j
  let B := cvqcPrivate13_axes ρ hAdj hCentral k
  let R := A.axisSign * B.axisSign
  let T := if swap then representedBellF ρ j * B.g else A.g * representedBellF ρ k
  let M := if swap then A.canonicalF * B.canonicalG else A.canonicalG * B.canonicalF
  have hPair : T = R * M := by
    cases swap
    · change A.g * representedBellF ρ k = R * (A.canonicalG * B.canonicalF)
      rw [A.g_factorization, cvqcPrivate13_representedBellF_factor ρ hAdj hCentral k]
      exact cvqcPrivate13_commute_pair_factors _ _ _ _
        (representedAxisSign_commutes_canonicalG ρ hAdj hCentral j j)
        (cvqcPrivate13_signCommute_F ρ hAdj hCentral k k)
        (representedAxisSign_commutes_canonicalG ρ hAdj hCentral k j)
    · change representedBellF ρ j * B.g = R * (A.canonicalF * B.canonicalG)
      rw [cvqcPrivate13_representedBellF_factor ρ hAdj hCentral j, B.g_factorization]
      exact cvqcPrivate13_commute_pair_factors _ _ _ _
        (cvqcPrivate13_signCommute_F ρ hAdj hCentral j j)
        (representedAxisSign_commutes_canonicalG ρ hAdj hCentral k k)
        (cvqcPrivate13_signCommute_F ρ hAdj hCentral k j)
  have hM : M * P = answerSign (!u) • P :=
    representedCanonicalGF_on_bell ρ hAdj hCentral j k hne swap u P hX hZ
  have hActual : T * P = answerSign (!u) • (R * P) := by
    rw [hPair, Matrix.mul_assoc, hM, Matrix.mul_smul]
  exact cvqcPrivate13_controlProjection_signed_product_on_bell R T P (!u) hActual

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNChshAxisComparison


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem cvqcPrivate14_dotBits_coordinate_right {k : ℕ} (a : Qubits k) (i : Fin k) :
    dotBits a (coordinateMask i) = a i := by
  have he : dotBits a (coordinateMask i) = dotBits (coordinateMask i) a := by
    unfold dotBits
    exact Finset.sum_congr rfl fun _ _ => Bool.and_comm _ _
  rw [he, dotBits_coordinate_left]

theorem pauliCoordinateZero_responseSign {n : ℕ} (B : RoundStep n) (W : Axis) (hOut : 9 ≤ B.outW.length) :
    pauliBasisMatrix B W (coordinateMask (0 : Fin 9)) = B.responseSign (Question.basis (.pure W) : Question 9).code reportBit := by
  unfold pauliBasisMatrix
  congr 1
  funext r
  rw [reportMask_parity_eq_dot _ _ hOut, cvqcPrivate14_dotBits_coordinate_right]
  rfl

noncomputable def chshAxisComparison {n : ℕ} (B : RoundStep n) : Matrix (Qubits n) (Qubits n) ℂ :=
  let e := coordinateMask (0 : Fin 9)
  (Real.sqrt 2)⁻¹ • (pauliBasisMatrix B G e - pauliBasisMatrix B F e) - pauliBasisMatrix B X e

theorem chshAxisComparison_error_on_X {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hOut : 9 ≤ B.outW.length) :
    sourceQuestionError S κ L first prep (.basis (.pure X)) (chshAxisComparison B) ≤
      8 * sourceLocalLoss bits ε η + 4 * η + 96 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹) := by
  let ℓ := Question.frameWidth 9
  let q : Question 9 := .basis (.pure X)
  let ψ := runLayered prep (zeroState n)
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) ψ
  let lab (r : R) := reportBit (decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode)
  let e := coordinateMask (0 : Fin 9)
  let X' := pauliBasisMatrix B X e
  let F' := pauliBasisMatrix B F e
  let G' := pauliBasisMatrix B G e
  let δ := sourceLocalLoss bits ε η
  let U := (Real.sqrt 2)⁻¹ • (G' - F')
  let C := wrapConsistency (smallLarge (.pure X) e) true true
  have hLoss : bornWeight ψ - (C.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨coins, hi, ht⟩ := sourceTrial_smallLarge (sampleSourceCoins 0 (fun i => i.elim0)) false 0 e true true
    exact ⟨coins, by rw [hi]; decide, ht⟩
  have hMatch := (pureParity_marginal_loss S κ L first B prep decode X e hOut).trans hLoss
  have hRead (r : Str) : parityReport ((reportMask (w := B.outW.length) e).map Fin.val) r = reportBit r := by
    rw [reportMask_parity_eq_dot _ _ hOut, cvqcPrivate14_dotBits_coordinate_right]
    rfl
  have hLabel (r : Str) : dotBits (fun i : Fin 9 => r.getD i.val false) e = reportBit r := cvqcPrivate14_dotBits_coordinate_right _ _
  have hM : (∑ r : R, bornWeight ((1 - B.responseEffect q.code (fun s => decide (reportBit s = lab r))) *ᵥ φ r)) ≤ δ := by
    dsimp only at hMatch
    simp only [hRead, hLabel] at hMatch
    exact hMatch
  have hLocal (r : R) : bornWeight (X' *ᵥ φ r - answerSign (lab r) • φ r) =
      4 * bornWeight ((1 - B.responseEffect q.code (fun s => decide (reportBit s = lab r))) *ᵥ φ r) := by
    have hX : X' = B.responseSign q.code reportBit := pauliCoordinateZero_responseSign B X hOut
    rw [hX]
    exact B.responseSign_bit_branch_defect q.code (lab r) reportBit (φ r)
  have hX : (∑ r : R, bornWeight (X' *ᵥ φ r - answerSign (lab r) • φ r)) ≤ 4 * δ := by
    simp only [hLocal, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hM (by norm_num)
  have hR := compiledCliffordChshX_residual_of_score S κ L bits first B prep decode ε η hChsh hScore
  have hRF : B.responseSign (chshSecondQuestion false) reportBit = F' := (pauliCoordinateZero_responseSign B F hOut).symm
  have hRG : B.responseSign (chshSecondQuestion true) reportBit = G' := (pauliCoordinateZero_responseSign B G hOut).symm
  dsimp only at hR
  rw [hRF, hRG] at hR
  have hRes (r : R) : chshResidual F' G' (-1) (if lab r then -1 else 1) *ᵥ φ r =
      U *ᵥ φ r - answerSign (lab r) • φ r := by
    unfold chshResidual U
    simp only [neg_one_smul, ← sub_eq_add_neg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    cases h : lab r <;> simp [h, answerSign]
  have hRR : (∑ r : R, bornWeight (U *ᵥ φ r - answerSign (lab r) • φ r)) ≤ 2 * η + 48 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹) := by
    change (∑ r : R, bornWeight (chshResidual F' G' (-1) (if lab r then -1 else 1) *ᵥ φ r)) ≤ _ at hR
    simpa only [hRes] using hR
  have hEach (r : R) : bornWeight ((U - X') *ᵥ φ r) ≤
      2 * bornWeight (U *ᵥ φ r - answerSign (lab r) • φ r) + 2 * bornWeight (X' *ᵥ φ r - answerSign (lab r) • φ r) := by
    have h := bornWeight_sub_le (U *ᵥ φ r - answerSign (lab r) • φ r) (X' *ᵥ φ r - answerSign (lab r) • φ r)
    simpa only [sub_sub_sub_cancel_right, ← Matrix.sub_mulVec] using h
  have hSum := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hEach r
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  change (∑ r : R, bornWeight ((U - X') *ᵥ φ r)) ≤ 8 * δ + 4 * η + 96 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹)
  linarith only [hSum, hRR, hX]


noncomputable def chshAxisWeight : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, -1]

theorem chshAxisWeight_abs_le (i : Fin 3) : |chshAxisWeight i| ≤ 1 := by
  let t := (Real.sqrt 2)⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 := (inv_le_one₀ (Real.sqrt_pos.2 (by norm_num : 0 < (2:ℝ)))).2 (Real.one_le_sqrt.2 (by norm_num))
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · change |t| ≤ 1
    rwa [abs_of_nonneg ht]
  · change |-t| ≤ 1
    rwa [abs_neg, abs_of_nonneg ht]
  · change |(-1 : ℝ)| ≤ 1
    norm_num

theorem chshAxisCombination_eq {I : Type*} (M : Fin 3 → Matrix I I ℂ) :
    (∑ i, (chshAxisWeight i : ℂ) • M i) = (Real.sqrt 2)⁻¹ • (M 0 - M 1) - M 2 := by
  let t := (Real.sqrt 2)⁻¹
  have hScale (r : ℝ) (A : Matrix I I ℂ) : ((r : ℂ) • A) = r • A := by
    ext x y
    simp [Complex.real_smul, smul_eq_mul]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change ((t : ℝ) : ℂ) • M 0 + (((-t : ℝ) : ℂ) • M 1 + ((-1 : ℝ) : ℂ) • M 2) = _
  rw [hScale, hScale, hScale]
  change t • M 0 + ((-t) • M 1 + (-1 : ℝ) • M 2) = t • (M 0 - M 1) - M 2
  module

/-- Outcome-forgotten CPA comparisons move the measured X/CHSH relation
from the X question to every framed source question. -/
theorem chshAxisComparison_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) :
    sourceQuestionError S κ L first prep q (chshAxisComparison B) ≤
      8 * sourceLocalLoss bits ε η + 22 * η + 96 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹) := by
  let Q : Bool → Question 9 := fun b => if b then .basis (.pure X) else q
  let e := coordinateMask (0 : Fin 9)
  let W : Fin 3 → Axis := ![G, F, X]
  let c := chshAxisWeight
  let M (i : Fin 3) := pauliBasisMatrix B (W i) e
  let w (i : Fin 3) := pauliBasisWord B (W i) e
  have hD : (∑ i, (c i : ℂ) • M i) = chshAxisComparison B := chshAxisCombination_eq M
  have hCap (i j : Fin 3) : numInstr (w i) + numInstr (w j) ≤ mixedRigidityGateBudget B := by
    have h₁ : numInstr (w i) ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
    have h₂ : numInstr (w j) ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
    unfold mixedRigidityGateBudget
    omega
  have hCmp := sourceRealWeighted_hiding S κ L first prep Q (by intro b; cases b; exact hFit; exact Nat.zero_le _)
    η (mixedRigidityGateBudget B) hHide c w M (fun i z => pauliBasisWord_run B (W i) e z) hCap
  dsimp only at hCmp
  rw [hD] at hCmp
  have hc : ∀ i, |c i| ≤ 1 := chshAxisWeight_abs_le
  have hSum : (∑ i, ∑ j, |c i * c j|) ≤ 9 := by
    calc
      _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact (mul_le_mul (hc i) (hc j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by norm_num
  have h18 := mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ 2 * η)
  have hB := chshAxisComparison_error_on_X S κ L bits first B prep decode ε η hChsh hScore hOut
  change |sourceQuestionError S κ L first prep q (chshAxisComparison B) -
    sourceQuestionError S κ L first prep (.basis (.pure X)) (chshAxisComparison B)| ≤ _ at hCmp
  linarith only [(abs_le.mp hCmp).2, h18, hB]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNExactChshSign


set_option autoImplicit false
set_option maxRecDepth 1800

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

private theorem cvqcPrivate15_exactCoordinate_chsh_gap {I : Type*} [Fintype I] [DecidableEq I]
    (A : ExactCoordinateAxes I) (hPhase : A.phase * A.phase = -1) :
    (Real.sqrt 2)⁻¹ • (A.g - A.phase * (A.g * A.z)) - A.x = A.x * (A.axisSign - 1) := by
  let t := (Real.sqrt 2)⁻¹
  let β : ℂ := ((Real.sqrt 2 : ℂ)⁻¹)
  have hβ : (t : ℂ) = β := by simp [t, β]
  have hScale : β * β = (1 / 2 : ℂ) := by
    have h : t * t = 1 / 2 := by
      dsimp only [t]
      rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, hβ] using congrArg Complex.ofReal h
  have hY : A.phase * (A.y * A.z) = -A.x := by
    calc
      _ = (A.phase * A.phase) * (A.x * (A.z * A.z)) := by simp only [ExactCoordinateAxes.y, Matrix.mul_assoc]
      _ = _ := by rw [hPhase, A.z_square, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul]
  have hF : A.canonicalF = β • (A.y - A.x) := by
    unfold ExactCoordinateAxes.canonicalF ExactCoordinateAxes.canonicalG
    change A.phase * ((β • (A.y + A.x)) * A.z) = _
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, hY]
    change β • (-A.x + A.y) = _
    rw [sub_eq_add_neg, add_comm]
  have hCanon : A.canonicalG - A.canonicalF = β • (A.x + A.x) := by
    rw [hF]
    change β • (A.y + A.x) - β • (A.y - A.x) = _
    module
  have hDiff : A.g - A.phase * (A.g * A.z) = (A.canonicalG - A.canonicalF) * A.axisSign := by
    rw [A.f_factorization, A.g_factorization, Matrix.sub_mul]
  have hCasts (M : Matrix I I ℂ) : t • M = β • M := by
    ext i j
    simp [Complex.real_smul, smul_eq_mul, hβ]
  rw [hDiff, hCanon, hCasts, Matrix.smul_mul, smul_smul, hScale, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one]
  module

theorem fWord_coordinate_normal {k : ℕ} (j : Fin k) :
    fWord (coordinateMask j) = central k 1 * (gWord (coordinateMask j) * zWord (coordinateMask j)) := by
  have hw : hammingWeight (coordinateMask j) = 1 := by
    unfold hammingWeight
    have h : (Finset.univ.filter fun i => coordinateMask j i = true) = {j} := by
      ext i
      simp [coordinateMask]
    rw [h, Finset.card_singleton]
  apply ExtendedPauli.ext
  · simp [fWord, hw, ExtendedPauli.mul_phase, central, gWord, zWord, ExtendedPauliLetter.phaseTwist, ExtendedPauliLetter.identity]
  · funext i
    simp [fWord, central, gWord, zWord, ExtendedPauliLetter.product, ExtendedPauliLetter.identity]

noncomputable def signedCoordinateAxes {k : ℕ} (A : Type*) [Fintype A] [DecidableEq A] (j : Fin k) :
    ExactCoordinateAxes (MinusBasis k A) := by
  let ρ : ExtendedPauli k →* Matrix (MinusBasis k A) (MinusBasis k A) ℂ := minusSectorRepresentation
  have hAdj (g : ExtendedPauli k) : (ρ g)ᴴ = ρ g⁻¹ := minusSectorAction_adjoint (A := A) g
  have hCentral : ρ (central k 2) = -1 := minusSectorAction_centralTwo
  exact representedCoordinateAxes ρ hAdj hCentral j

theorem signedCoordinate_chsh_word_gap {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (j : Fin k) :
    let e := coordinateMask j
    let M := signedCoordinateAxes A j
    let R := minusSectorAction (A := A) (n := k)
    (Real.sqrt 2)⁻¹ • (R (gWord e) - R (fWord e)) - R (xWord e) = R (xWord e) * (M.axisSign - 1) := by
  let M := signedCoordinateAxes A j
  let ρ : ExtendedPauli k →* Matrix (MinusBasis k A) (MinusBasis k A) ℂ := minusSectorRepresentation
  have hPhase : M.phase * M.phase = -1 := by
    change ρ (central k 1) * ρ (central k 1) = -1
    rw [← map_mul, central_mul, show (1 : ZMod 4) + 1 = 2 by decide]
    exact minusSectorAction_centralTwo
  have hF : ρ (fWord (coordinateMask j)) = M.phase * (M.g * M.z) := by
    rw [fWord_coordinate_normal, map_mul, map_mul]
    rfl
  have h := cvqcPrivate15_exactCoordinate_chsh_gap M hPhase
  rw [← hF] at h
  exact h

theorem signedCoordinate_chsh_gap {A : Type*} [Fintype A] [DecidableEq A] (j : Fin 9) :
    let e := coordinateMask j
    let M := signedCoordinateAxes A j
    let T (w : Axis) := minusSectorAction (A := A) (pauliAxisWord w e)
    (Real.sqrt 2)⁻¹ • (T G - T F) - T X = T X * (M.axisSign - 1) :=
  signedCoordinate_chsh_word_gap (A := A) j

theorem signedSectorAction_isometry {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (g : ExtendedPauli k) :
    (minusSectorAction (A := A) g)ᴴ *ₘ minusSectorAction g = 1 := by
  rw [minusSectorAction_adjoint]
  calc
    _ = minusSectorAction (g⁻¹ * g) := (minusSectorAction_mul _ _).symm
    _ = _ := by rw [inv_mul_cancel, minusSectorAction_one]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNPreparedSourceDensity


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate16_bankPrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)

private def cvqcPrivate16_fixedBit (a : Qubits 9) (j : Fin 11) (b : Bool) : Bool :=
  if h : j.val < 9 then b == a ⟨j.val, h⟩ else true

private theorem cvqcPrivate16_fixedBit_bank (a : Qubits 9) (j : Fin 9) (b : Bool) :
    cvqcPrivate16_fixedBit a (cvqcPrivate16_bankPrefix j) b = (b == a j) := dif_pos j.isLt

private theorem cvqcPrivate16_fixedBit_tail (a : Qubits 9) (j : Fin 2) (b : Bool) :
    cvqcPrivate16_fixedBit a (Fin.natAdd 9 j) b = true :=
  dif_neg (by change ¬9 + j.val < 9; omega)

private theorem cvqcPrivate16_fixedBit_report (a : Qubits 9) (x : Qubits 11) :
    bodyReport (basisOutcome x) = List.ofFn a ↔ ∀ j, cvqcPrivate16_fixedBit a j (x j) = true := by
  rw [basisOutcome_report, List.ofFn_injective.eq_iff]
  constructor
  · intro h j
    by_cases hj : j.val < 9
    · let i : Fin 9 := ⟨j.val, hj⟩
      have he : cvqcPrivate16_bankPrefix i = j := Fin.ext rfl
      rw [← he, cvqcPrivate16_fixedBit_bank]
      exact beq_iff_eq.mpr (congrFun h i)
    · exact dif_neg hj
  · intro h
    funext i
    have he := h (cvqcPrivate16_bankPrefix i)
    rw [cvqcPrivate16_fixedBit_bank] at he
    exact beq_iff_eq.mp he

/-- The native mixed-basis readout's branch effect is the product of the
nine selected source projectors and the identity on the two shared auxiliaries. -/
theorem mixedBasis_label_effect (w : Fin 9 → Axis) (a : Qubits 9) (i j : Qubits 11) :
    nativeSeedEffect basisBodyFit (basisCircuit fixedBasisLayout (.mixed w))
      (fun x => decide (bodyReport x = List.ofFn a)) i j =
    sourceBankState w a (i ∘ cvqcPrivate16_bankPrefix) (j ∘ cvqcPrivate16_bankPrefix) *
      ∏ t : Fin 2, (1 : Matrix Bool Bool ℂ) (i (Fin.natAdd 9 t)) (j (Fin.natAdd 9 t)) := by
  let b : Basis 9 := .mixed w
  let U := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b)
  let f (x : Qubits secondBodyWidth) :=
    if bodyReport x = List.ofFn a then star (U x i) * U x j else 0
  have hView : nativeSeedEffect basisBodyFit (basisCircuit fixedBasisLayout b)
      (fun x => decide (bodyReport x = List.ofFn a)) i j = ∑ x, f x := by
    simp only [nativeSeedEffect, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [reportRows, Matrix.of_apply, f, decide_eq_true_eq]
    by_cases hx : bodyReport x = List.ofFn a
    · simp only [if_pos hx]
      rfl
    · simp only [if_neg hx, star_zero, zero_mul]
  let image := Finset.univ.map basisOutcome
  have hImage : (∑ x ∈ image, f x) = ∑ x, f x := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro x _ hx
    have hNot : x ∉ Set.range basisOutcome := by
      rintro ⟨r, rfl⟩
      exact hx (Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    have hi : U x i = 0 := basisSeed_outside b x i hNot
    simp [f, hi]
  let F (t : Fin 11) (z : Bool) :=
    if cvqcPrivate16_fixedBit a t z then star (basisLocal b t z (i t)) * basisLocal b t z (j t) else 0
  have hRow (x : Qubits 11) : f (basisOutcome x) = ∏ t, F t (x t) := by
    unfold f
    rw [show U (basisOutcome x) i = _ from basisSeed_tensor b x i,
      show U (basisOutcome x) j = _ from basisSeed_tensor b x j]
    by_cases hx : bodyReport (basisOutcome x) = List.ofFn a
    · rw [if_pos hx, star_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro t _
      exact (if_pos ((cvqcPrivate16_fixedBit_report a x).mp hx t)).symm
    · rw [if_neg hx]
      obtain ⟨t, ht⟩ := not_forall.mp (fun hp => hx ((cvqcPrivate16_fixedBit_report a x).mpr hp))
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)
  rw [hView, ← hImage, Finset.sum_map]
  change (∑ x : Qubits 11, f (basisOutcome x)) = _
  simp_rw [hRow]
  rw [← Fintype.prod_sum F, Fin.prod_univ_add (a := 9) (b := 2) (fun t => ∑ z, F t z)]
  change (∏ t : Fin 9, ∑ z, F (cvqcPrivate16_bankPrefix t) z) * (∏ t : Fin 2, ∑ z, F (Fin.natAdd 9 t) z) = _
  apply congrArg₂ (· * ·)
  · simp only [sourceBankState, Matrix.of_apply, Function.comp_apply]
    apply Finset.prod_congr rfl
    intro t _
    have hLocal : basisLocal b (cvqcPrivate16_bankPrefix t) = bobLocalMeasurement (w t) := basisLocal_bank b t
    simp only [F, hLocal, cvqcPrivate16_fixedBit_bank, beq_iff_eq]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    rw [← bobLocalMeasurement_dyad (w t) (a t)]
    rfl
  · apply Finset.prod_congr rfl
    intro t _
    have h := congrFun (congrFun (basisLocal_unitary b (Fin.natAdd 9 t)) (i (Fin.natAdd 9 t))) (j (Fin.natAdd 9 t))
    simpa only [F, cvqcPrivate16_fixedBit_tail, if_true, Matrix.mul_apply, Matrix.conjTranspose_apply] using h

private def cvqcPrivate16_appendAux (a : Qubits 9) (r : Qubits 2) : Qubits 11 :=
  @Fin.addCases 9 2 (fun _ => Bool) a r

/-- Trace out only the two auxiliary EPR halves on the honest source side. -/
def traceSourceAux (D : Matrix (Qubits 11) (Qubits 11) ℂ) : Matrix (Qubits 9) (Qubits 9) ℂ :=
  Matrix.of fun i j => ∑ a : Qubits 2, D (cvqcPrivate16_appendAux i a) (cvqcPrivate16_appendAux j a)

/-- The actual fixed preparation circuit yields the original nine-qubit
source bank in each outcome branch with the exact uniform branch weight. -/
theorem sourcePreparation_density (w : Fin 9 → Axis) (a : Qubits 9) :
    traceSourceAux (sourceReportDensity (preparationQuestion 9 w) (List.ofFn a)) =
      ((2 : ℂ)⁻¹ ^ 9) • sourceBankState w a := by
  have hSize : (preparationQuestion 9 w).jointSize ≤ 3 := by change 0 ≤ 3; decide
  rw [sourceReportDensity_eq _ hSize]
  ext i j
  simp only [traceSourceAux, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  change (∑ r : Qubits 2, ((2 : ℂ)⁻¹ ^ 11) *
    nativeSeedEffect basisBodyFit (basisCircuit fixedBasisLayout (.mixed w))
      (fun x => decide (bodyReport x = List.ofFn a)) (cvqcPrivate16_appendAux i r) (cvqcPrivate16_appendAux j r)) =
    (2 : ℂ)⁻¹ ^ 9 * sourceBankState w a i j
  simp_rw [mixedBasis_label_effect w a]
  have hRestrict (x : Qubits 9) (r : Qubits 2) : cvqcPrivate16_appendAux x r ∘ cvqcPrivate16_bankPrefix = x := by
    funext t
    exact @Fin.addCases_left 9 2 (fun _ => Bool) x r t
  simp only [hRestrict]
  have hTail (x y : Qubits 9) (r : Qubits 2) :
      (∏ t : Fin 2, (1 : Matrix Bool Bool ℂ) (cvqcPrivate16_appendAux x r (Fin.natAdd 9 t))
        (cvqcPrivate16_appendAux y r (Fin.natAdd 9 t))) = 1 := by
    simp [cvqcPrivate16_appendAux, Fin.addCases_right, Matrix.one_apply]
  simp only [hTail, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  norm_num
  ring

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNSignBellProjection


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

def signBellChecked (shifted mixed : Bool) (i : Fin (bellCount 9 shifted)) (lab : Str) : Bool :=
  decide (bellRecordedBit shifted true i lab ≠ mixed)

def signBellExpected (shifted : Bool) (i : Fin (bellCount 9 shifted)) (lab : Str) : Bool :=
  !(xor (bellRecordedBit shifted false i lab) (bellRecordedBit shifted true i lab))

def signBellWord (shifted mixed : Bool) (i : Fin (bellCount 9 shifted)) : ExtendedPauli 9 :=
  if mixed then mixedAxisWord (alternatingGF 9) (bellPairMask shifted i) else pauliAxisWord G (bellPairMask shifted i)

private theorem cvqcPrivate17_signBellTrial_check {w : ℕ} (shifted mixed : Bool) (i : Fin (bellCount 9 shifted))
    (lab raw : Str) (hOut : 9 ≤ w) (h : (signConsistency 9 shifted mixed).acceptsReport lab raw = true) :
    (if signBellChecked shifted mixed i lab then
      decide (parityReport ((reportMask (w := w) (bellPairMask shifted i)).map Fin.val) raw = signBellExpected shifted i lab)
      else true) = true := by
  let p := bellRows 9 shifted i
  let count := bellCount 9 shifted
  let ix := false.toNat * count + i.val
  let iz := true.toNat * count + i.val
  have hx : ix < 2 * count := by
    have hi : i.val < count := i.isLt
    change 0 * count + i.val < 2 * count
    omega
  have hz : iz < 2 * count := by
    have hi : i.val < count := i.isLt
    change 1 * count + i.val < 2 * count
    omega
  by_cases hActive : bellRecordedBit shifted true i lab ≠ mixed
  · have hA : signBellChecked shifted mixed i lab = true := decide_eq_true hActive
    rw [hA, if_pos rfl]
    apply decide_eq_true
    unfold Trial.acceptsReport Trial.accepts at h
    rw [Bool.and_eq_true] at h
    have hTest := of_decide_eq_true h.2 i
    have hFirst : (signConsistency 9 shifted mixed).first.answerBits = 2 * count := rfl
    have hWidth : (signConsistency 9 shifted mixed).second.answerBits = 9 := by cases mixed <;> rfl
    rw [hFirst, hWidth] at hTest
    change ((lab.take (2 * count)).getD iz false ≠ mixed) →
      xor ((raw.take 9).getD p.1.val false) ((raw.take 9).getD p.2.val false) ≠
        xor ((lab.take (2 * count)).getD ix false) ((lab.take (2 * count)).getD iz false) at hTest
    rw [reportPrefix_getD lab _ _ hx, reportPrefix_getD lab _ _ hz,
      reportPrefix_getD raw _ _ p.1.isLt, reportPrefix_getD raw _ _ p.2.isLt] at hTest
    have he (b c : Bool) (hn : b ≠ c) : b = !c := by cases b <;> cases c <;> simp_all
    rw [bellPairMask_reads shifted i raw hOut]
    exact he _ _ (hTest hActive)
  · have hA : signBellChecked shifted mixed i lab = false := decide_eq_false hActive
    simp only [hA, Bool.false_eq_true, if_false]

/-- Each checked branch uses the verifier's original condition on the
decoded Z/Z bit. The mixed experiment checks exactly the complementary branches. -/
theorem signBellCoordinate_missing_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) (shifted mixed : Bool)
    (i : Fin (bellCount 9 shifted)) :
    let ℓ := Question.frameWidth 9
    let q := (Question.bell shifted : Question 9).fixedCode ℓ
    let V := sourceSignedDilation B j
    let T := minusSectorAction (A := Qubits n) (signBellWord shifted mixed i)
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    let rigidity := if mixed then mixedRigidityLoss bits ε η else pureRigidityLoss bits ε η
    (∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
      let lab := decodedLabel S κ L ℓ r q decode
      if signBellChecked shifted mixed i lab then
        bornWeight (((1 - controlProjection T (signBellExpected shifted i lab)) *ₘ V) *ᵥ φ r) else 0) ≤
      rigidity / 2 + 2 * sourceLocalLoss bits ε η := by
  let ℓ := Question.frameWidth 9
  let q : Question 9 := .bell shifted
  let msg := (signConsistency 9 shifted mixed).second.code
  let trial := signConsistency 9 shifted mixed
  let mask := bellPairMask shifted i
  let V := sourceSignedDilation B j
  let T := minusSectorAction (A := Qubits n) (signBellWord shifted mixed i)
  let read := parityReport ((reportMask (w := B.outW.length) mask).map Fin.val)
  let pass (lab raw : Str) := if signBellChecked shifted mixed i lab then decide (read raw = signBellExpected shifted i lab) else true
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let label (r : R) := decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode
  let keep (r : R) := signBellChecked shifted mixed i (label r)
  let expect (r : R) := signBellExpected shifted i (label r)
  let δ := sourceLocalLoss bits ε η
  let rigidity := if mixed then mixedRigidityLoss bits ε η else pureRigidityLoss bits ε η
  let ψ := runLayered prep (zeroState n)
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) ψ
  have hFit : q.jointSize ≤ 3 := Nat.zero_le _
  have hRigid : refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ B.responseSign msg read - T *ₘ V) ≤ rigidity := by
    cases mixed
    · exact sourcePureParity_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
        (hHide.mono (by unfold mixedRigidityGateBudget; omega)) hComb wire hOut q hFit j G mask
    · exact sourceMixedParity_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
        hHide hComb wire hOut q hFit j (alternatingGF 9) mask
  have hLoss : bornWeight ψ - (trial.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    let seed := sampleSourceCoins 0 (fun k => k.elim0)
    let c : SourceTestCoins := { seed with item := 2, pairing := shifted, component := mixed }
    exact ⟨c, by change (2 : Fin 6) ≠ 4; decide, rfl⟩
  have hMiss := fixedTrial_mismatch_defect_le trial S κ L ℓ first B ψ decode pass
    (fun a z h => cvqcPrivate17_signBellTrial_check shifted mixed i a z hOut h)
  have hLen : (trial.first.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length q hFit
  dsimp only [fixedFirstState] at hMiss
  rw [hLen] at hMiss
  have hFull : (∑ r : R, bornWeight ((1 - B.responseEffect msg (pass (label r))) *ᵥ φ r)) ≤ δ :=
    hMiss.trans hLoss
  have hEq (r : R) : bornWeight ((1 - B.responseEffect msg (pass (label r))) *ᵥ φ r) =
      if keep r then bornWeight ((1 - B.responseEffect msg (fun z => decide (read z = expect r))) *ᵥ φ r) else 0 := by
    cases he : keep r
    · have hp : pass (label r) = fun _ => true := by funext z; change (if keep r then _ else true) = _; simp [he]
      have hTrue : B.responseEffect msg (fun _ => true) = 1 := by
        simp [RoundStep.responseEffect, B.responseMatrix_unitary]
      rw [hp, hTrue]
      simp [bornWeight]
    · have hp : pass (label r) = fun z => decide (read z = expect r) := by
        funext z
        change (if keep r then _ else true) = _
        simp [he, expect]
      simp only [hp, if_true]
  simp only [hEq] at hFull
  exact sourceMeasuredProjection_missing_restricted_le S κ L first B prep q msg read T V (sourceSignedDilation_isometry B j)
    expect keep rigidity δ hRigid hFull

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNWeightedRigiditySwitch


set_option autoImplicit false
set_option maxRecDepth 1800

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem sourceDensity_operator_neg {n : ℕ} {A : Type*} [Fintype A]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (M : Matrix A (Qubits n) ℂ) :
    refMass (sourceQuestionDensity S κ L first prep q) (-M) = refMass (sourceQuestionDensity S κ L first prep q) M := by
  rw [sourceQuestionDensity_mass, sourceQuestionDensity_mass]
  simp only [Matrix.neg_mulVec, bornWeight, Pi.neg_apply, norm_neg]

theorem sourceDensity_operator_real_smul {n : ℕ} {A : Type*} [Fintype A]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (r : ℝ) (M : Matrix A (Qubits n) ℂ) :
    refMass (sourceQuestionDensity S κ L first prep q) ((r : ℂ) • M) =
      r ^ 2 * refMass (sourceQuestionDensity S κ L first prep q) M := by
  rw [sourceQuestionDensity_mass, sourceQuestionDensity_mass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro record _
  simp only [Matrix.smul_mulVec, bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

/-- An exact output operator can be switched between literal source
questions via a corresponding native real-weighted operator. -/
theorem sourceWeightedRigidity_switch_le {n : ℕ} {A J : Type*} [Fintype A] [Fintype J]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n)
    (q : Bool → Question 9) (hFit : ∀ b, (q b).jointSize ≤ 3) (η : ℝ) (gates : ℕ)
    (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (c : J → ℝ) (words : J → Layered n) (M : J → Matrix (Qubits n) (Qubits n) ℂ)
    (hRun : ∀ j z, runLayered (words j) z = M j *ᵥ z)
    (hCap : ∀ i j, numInstr (words i) + numInstr (words j) ≤ gates)
    (T : Matrix A A ℂ) (V : Matrix A (Qubits n) ℂ) (hV : Vᴴ *ₘ V = 1)
    (error : ℝ)
    (hTransfer : ∀ b, refMass (sourceQuestionDensity S κ L first prep (q b))
      (V *ₘ (∑ j, (c j : ℂ) • M j) - T *ₘ V) ≤ error) :
    refMass (sourceQuestionDensity S κ L first prep (q false)) (T *ₘ V) ≤
      4 * refMass (sourceQuestionDensity S κ L first prep (q true)) (T *ₘ V) +
      6 * error + 4 * η * ∑ i, ∑ j, |c i * c j| := by
  let D := ∑ j, (c j : ℂ) • M j
  let μ (b : Bool) (R : Matrix A (Qubits n) ℂ) :=
    refMass (sourceQuestionDensity S κ L first prep (q b)) R
  let A₀ := V *ₘ D
  let A₁ := T *ₘ V
  let P := A₀ - A₁
  have hEq (b : Bool) : μ b A₀ = sourceQuestionError S κ L first prep (q b) D := by
    change refMass (sourceQuestionDensity S κ L first prep (q b)) (V *ₘ D) = _
    rw [sourceDensity_operator_left_isometry S κ L first prep (q b) V D hV, sourceQuestionDensity_error]
  have hSwitch := sourceRealWeighted_hiding S κ L first prep q hFit η gates hHide c words M hRun hCap
  change |sourceQuestionError S κ L first prep (q false) D - sourceQuestionError S κ L first prep (q true) D| ≤ _ at hSwitch
  rw [← hEq false, ← hEq true] at hSwitch
  have hBack : μ false A₁ ≤ 2 * (μ false A₀ + error) := by
    have h := sourceDensity_operator_sub_le S κ L first prep (q false) A₀ P
    change μ false (A₀ - P) ≤ 2 * (μ false A₀ + μ false P) at h
    rw [show A₀ - P = A₁ by unfold P; abel] at h
    have ht : μ false P ≤ error := hTransfer false
    linarith only [h, ht]
  have hFwd : μ true A₀ ≤ 2 * (μ true A₁ + error) := by
    have h := sourceDensity_operator_sub_le S κ L first prep (q true) A₁ (-P)
    change μ true (A₁ - (-P)) ≤ 2 * (μ true A₁ + μ true (-P)) at h
    have hn : μ true (-P) = μ true P := sourceDensity_operator_neg S κ L first prep (q true) P
    rw [show A₁ - (-P) = A₀ by unfold P; abel, hn] at h
    have ht : μ true P ≤ error := hTransfer true
    linarith only [h, ht]
  change μ false A₁ ≤ 4 * μ true A₁ + 6 * error + 4 * η * ∑ i, ∑ j, |c i * c j|
  linarith only [hBack, hFwd, (abs_le.mp hSwitch).2]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestSourceEvalResources


set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity BoundedStackExecution UnaryTupleArithmetic

/-- Public values which determine bounds for one honest source evaluation. -/
structure Request where
  security : ℕ
  level : ℕ
  plaintextSize : ℕ
  circuit : COCircuit

def Request.serialInput (d : Request) : Str :=
  tup [unary d.security, unary d.level, unary d.plaintextSize, unary d.circuit.k, d.circuit.code]

set_option maxHeartbeats 2000000 in
/-- All generated keys and encryptions for the stated plaintext bound fit
the same uniformly computable source interpreter resources. -/
theorem schemeBounds_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ source : Request → PublicSource,
      (∀ d, (source d).circuit = d.circuit) ∧
      (∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d, f d.serialInput = (source d).serialInput) ∧
      ∀ d (g x e : Str), g.length = S.genCoins d.security d.level →
        x.length ≤ d.plaintextSize → e.length = S.encCoins d.security x.length →
        let keys := S.gen d.security d.level g
        let ct := S.enc d.security keys.1 x e
        let E := S.eval keys.2 d.circuit.code ct
        (tup [keys.2, ct]).length ≤ (source d).packetSize ∧
          E.N ≤ (source d).data ∧ E.circ.flatten.length ≤ (source d).gates ∧
            E.outW.length ≤ (source d).reports := by
  obtain ⟨keySize, hKey⟩ := hS.key_lengths_polynomial
  obtain ⟨encSize, hEnc⟩ := hS.encryption_length_polynomial
  obtain ⟨evalSize, hEval⟩ := hS.eval_size_polynomial
  let key (d : Request) := keySize.eval (d.security + d.level)
  let encrypted (d : Request) := encSize.eval (d.security + key d + d.plaintextSize)
  let budget (d : Request) := evalSize.eval (key d + d.circuit.code.length + encrypted d)
  let source (d : Request) : PublicSource := {
    circuit := d.circuit
    packetSize := 2 * (key d + encrypted d) + 2
    data := budget d + d.circuit.k
    gates := budget d
    reports := budget d
    inputFits := Nat.le_add_left .. }
  refine ⟨source, fun _ => rfl, ?_, ?_⟩
  · choose field hField hFs using (fun i : Fin 5 => tupField_polytime i)
    let count := fun w : Str => unary w.length
    have hCount : PolyTimeComputable count := unaryLength_polytime
    let prepare := fun w => tup [field 0 w, field 1 w, field 2 w, field 3 w, count (field 4 w)]
    have hPrepare : PolyTimeComputable prepare := by
      apply tuple_polytime [field 0, field 1, field 2, field 3, count ∘ field 4]
      intro f h
      simp at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      all_goals first | apply hField | exact hCount.comp (hField 4)
    let k (a : Fin 5 → ℕ) := keySize.eval (a 0 + a 1)
    let c (a : Fin 5 → ℕ) := encSize.eval (a 0 + k a + a 2)
    let p (a : Fin 5 → ℕ) := evalSize.eval (k a + a 4 + c a)
    have hk : HasProgram k := Padded.polynomial_hasProgram (add (argument 0) (argument 1)) keySize
    have hc : HasProgram c := Padded.polynomial_hasProgram (add (add (argument 0) hk) (argument 2)) encSize
    have hp : HasProgram p := Padded.polynomial_hasProgram (add (add hk (argument 4)) hc) evalSize
    let out (i : Fin 5) (a : Fin 5 → ℕ) :=
      (![p a + a 3, p a, p a, 2 * (k a + c a) + 2, a 3] : Fin 5 → ℕ) i
    have hOut (i : Fin 5) : HasProgram (out i) := by
      fin_cases i
      · exact add hp (argument 3)
      · exact hp
      · exact hp
      · exact add (mul (constant 2) (add hk hc)) (constant 2)
      · exact argument 3
    obtain ⟨emit, hEmit, he⟩ := repack_polytime out hOut
    let output := fun w => emit (prepare w) ++ selfDelim (field 4 w)
    refine ⟨output, (hEmit.comp hPrepare).append (StringTransducers.selfDelim_polytime.comp (hField 4)), ?_⟩
    intro d
    have hFields : d.serialInput = tup (List.ofFn
        (![unary d.security, unary d.level, unary d.plaintextSize, unary d.circuit.k, d.circuit.code] : Fin 5 → Str)) := rfl
    have hCode : field 4 d.serialInput = d.circuit.code := by simp only [hFields, hFs]; rfl
    have hArgs : prepare d.serialInput = input
        (![d.security, d.level, d.plaintextSize, d.circuit.k, d.circuit.code.length] : Fin 5 → ℕ) := by
      have hSize : count (field 4 d.serialInput) = unary d.circuit.code.length := congrArg count hCode
      simp only [prepare]
      rw [hSize]
      simp only [hFields, hFs]
      rfl
    change emit (prepare d.serialInput) ++ selfDelim (field 4 d.serialInput) = _
    rw [hArgs, he, hCode]
    simp only [PublicSource.serialInput, source, unary, input, List.ofFn_succ, tup,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  · intro d g x e hg hx he
    dsimp only
    let keys := S.gen d.security d.level g
    let ct := S.enc d.security keys.1 x e
    let E := S.eval keys.2 d.circuit.code ct
    have hKey' : keys.1.length + keys.2.length ≤ key d := hKey d.security d.level g hg
    have hCt : ct.length ≤ encrypted d := by
      apply (hEnc d.security keys.1 x e he).trans
      exact evalNat_monotone encSize (by omega)
    have hTotals : E.N + numInstr E.circ + E.outW.length ≤ budget d := by
      apply (hEval keys.2 d.circuit.code ct).trans
      exact evalNat_monotone evalSize (by omega)
    have hPacket : (tup [keys.2, ct]).length = 2 * (keys.2.length + ct.length) + 2 := by
      simp only [tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, selfDelim_length]
      omega
    have hInstr : E.circ.flatten.length = numInstr E.circ := by simp [numInstr]
    change (tup [keys.2, ct]).length ≤ 2 * (key d + encrypted d) + 2 ∧
      E.N ≤ budget d + d.circuit.k ∧ E.circ.flatten.length ≤ budget d ∧ E.outW.length ≤ budget d
    rw [hPacket, hInstr]
    omega

end QSampVerif.HonestSourceEval

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNBellSignRepresentation


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

private theorem cvqcPrivate20_projectorProduct_left_eigen {I J : Type*} [Fintype I] [DecidableEq I]
    (A : J → Matrix I I ℂ) (T : Matrix I I ℂ) (j : J) (s : ℂ)
    (hc : ∀ i, T * A i = A i * T) (he : T * A j = s • A j)
    (l : List J) (hj : j ∈ l) :
    T * projectorProduct A l = s • projectorProduct A l := by
  induction l with
  | nil => exact (List.not_mem_nil hj).elim
  | cons i l ih =>
    change T * (A i * projectorProduct A l) = s • (A i * projectorProduct A l)
    rcases List.mem_cons.mp hj with rfl | ht
    · rw [← Matrix.mul_assoc, he, Matrix.smul_mul]
    · rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, ih ht, Matrix.mul_smul]

private theorem cvqcPrivate20_controlProjection_left_eigen {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℂ) (hT : T * T = 1) (b : Bool) :
    T * controlProjection T b = answerSign b • controlProjection T b := by
  cases b <;> simp [controlProjection, answerSign, Matrix.mul_add, hT] <;> module

/-- The complete decoded Bell projector satisfies each original per-pair
XX or ZZ eigenvalue equation, with the literal decoded bit. -/
theorem signedBellProjection_eigen {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool)
    (lab : Str) (k : BellCoordinate shifted) :
    minusSectorAction (A := A) (bellPairWord shifted k) * signedBellProjection shifted lab =
      answerSign (bellRecordedBit shifted k.1 k.2 lab) • signedBellProjection (A := A) shifted lab := by
  let T := minusSectorAction (A := A) (bellPairWord shifted k)
  have hTsq : T * T = 1 := by
    calc
      _ = minusSectorAction (A := A) (bellPairWord shifted k * bellPairWord shifted k) :=
        (minusSectorAction_mul _ _).symm
      _ = _ := by rw [bellPairWord_square, minusSectorAction_one]
  have hComm (l : BellCoordinate shifted) : T * bellPairEffect shifted lab l = bellPairEffect shifted lab l * T := by
    let R := minusSectorAction (A := A) (bellPairWord shifted l)
    have hTR : T * R = R * T := by
      calc
        _ = minusSectorAction (A := A) (bellPairWord shifted k * bellPairWord shifted l) :=
          (minusSectorAction_mul _ _).symm
        _ = minusSectorAction (A := A) (bellPairWord shifted l * bellPairWord shifted k) := by rw [bellPairWord_commute]
        _ = _ := minusSectorAction_mul _ _
    change T * controlProjection R (bellRecordedBit shifted l.1 l.2 lab) =
      controlProjection R (bellRecordedBit shifted l.1 l.2 lab) * T
    simp only [controlProjection, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hTR]
  apply cvqcPrivate20_projectorProduct_left_eigen (bellPairEffect shifted lab) T k (answerSign (bellRecordedBit shifted k.1 k.2 lab))
    hComm (cvqcPrivate20_controlProjection_left_eigen T hTsq _)
  exact List.mem_ofFn.mpr ⟨(bellProjectionIndex shifted).symm k, (bellProjectionIndex shifted).apply_symm_apply k⟩

theorem bellPairWord_coordinates (shifted : Bool) (i : Fin (bellCount 9 shifted)) (zAxis : Bool) :
    let p := bellRows 9 shifted i
    bellPairWord shifted (zAxis, i) =
      if zAxis then zWord (axisMask p.1) * zWord (axisMask p.2)
      else xWord (axisMask p.1) * xWord (axisMask p.2) := by
  dsimp only
  cases zAxis
  · exact (xWord_mul _ _).symm
  · exact (zWord_mul _ _).symm

private def cvqcPrivate20_bellLocalFWord (j : Fin 9) : ExtendedPauli 9 :=
  central 9 1 * gWord (axisMask j) * zWord (axisMask j)

theorem signBellWord_coordinates (shifted mixed : Bool) (i : Fin (bellCount 9 shifted)) :
    let p := bellRows 9 shifted i
    signBellWord shifted mixed i =
      if mixed then
        if shifted then cvqcPrivate20_bellLocalFWord p.1 * gWord (axisMask p.2)
        else gWord (axisMask p.1) * cvqcPrivate20_bellLocalFWord p.2
      else gWord (axisMask p.1) * gWord (axisMask p.2) := by
  cases mixed
  · exact (gWord_mul _ _).symm
  · cases shifted <;> fin_cases i <;> apply ExtendedPauli.ext
    all_goals first | rfl | (funext j; fin_cases j <;> rfl)

private theorem cvqcPrivate20_signBellWord_square (shifted mixed : Bool) (i : Fin (bellCount 9 shifted)) :
    signBellWord shifted mixed i * signBellWord shifted mixed i = 1 := by
  cases shifted <;> cases mixed <;> fin_cases i <;> apply ExtendedPauli.ext
  all_goals first | rfl | (funext j; fin_cases j <;> rfl)

private theorem cvqcPrivate20_bellRows_ne (shifted : Bool) (i : Fin (bellCount 9 shifted)) :
    (bellRows 9 shifted i).1 ≠ (bellRows 9 shifted i).2 := by
  cases shifted <;> revert i <;> decide

private noncomputable abbrev cvqcPrivate20_bellRepresentation (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    ExtendedPauli k →* Matrix (MinusBasis k A) (MinusBasis k A) ℂ :=
  minusSectorRepresentation (n := k) (A := A)

private theorem cvqcPrivate20_bellRepresentation_apply (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A]
    (g : ExtendedPauli k) : (cvqcPrivate20_bellRepresentation k A) g = minusSectorAction (A := A) g := rfl

private theorem cvqcPrivate20_bellRepresentedAdjoint (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] (g : ExtendedPauli k) :
    ((cvqcPrivate20_bellRepresentation k A) g)ᴴ = (cvqcPrivate20_bellRepresentation k A) g⁻¹ :=
  minusSectorAction_adjoint (n := k) (A := A) g

private theorem cvqcPrivate20_bellRepresentedCentral (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    (cvqcPrivate20_bellRepresentation k A) (central k 2) = -1 :=
  minusSectorAction_centralTwo (n := k) (A := A)

/-- Paired signs in the same signed regular space as the measured
Bell and mixed-basis rigidity estimates. -/
noncomputable def sourceBellEdgeSigns (A : Type*) [Fintype A] [DecidableEq A] (shifted : Bool)
    (i : Fin (bellCount 9 shifted)) : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  let p := bellRows 9 shifted i
  representedEqualSigns (cvqcPrivate20_bellRepresentation 9 A) (cvqcPrivate20_bellRepresentedAdjoint 9 A)
    (cvqcPrivate20_bellRepresentedCentral 9 A) p.1 p.2

theorem sourceBellEdgeSigns_complement (A : Type*) [Fintype A] [DecidableEq A] (shifted : Bool)
    (i : Fin (bellCount 9 shifted)) :
    let p := bellRows 9 shifted i
    (2 : ℂ) • (1 - sourceBellEdgeSigns A shifted i) =
      1 - (1 / 2 : ℂ) • ∑ a : Bool, ∑ b : Bool,
        minusSectorAction (A := A) (axisSignChoice p.1 a * axisSignChoice p.2 b) := by
  let p := bellRows 9 shifted i
  let ρ := cvqcPrivate20_bellRepresentation 9 A
  let K (j : Fin 9) := (representedCoordinateAxes ρ (cvqcPrivate20_bellRepresentedAdjoint 9 A) (cvqcPrivate20_bellRepresentedCentral 9 A) j).axisSign
  have h : (2 : ℂ) • (1 - sourceBellEdgeSigns A shifted i) = 1 - K p.1 * K p.2 := by
    change (2 : ℂ) • (1 - controlProjection (K p.1 * K p.2) false) = _
    simp only [controlProjection, show answerSign false = 1 from rfl, one_smul]
    module
  rw [h]
  have hCom := representedAxisSign_pair_complement ρ (cvqcPrivate20_bellRepresentedAdjoint 9 A) (cvqcPrivate20_bellRepresentedCentral 9 A) p.1 p.2
  change 1 - K p.1 * K p.2 = 1 - (1 / 2 : ℂ) • ∑ a, ∑ b, ρ (axisSignChoice p.1 a * axisSignChoice p.2 b) at hCom
  simpa only [ρ, cvqcPrivate20_bellRepresentation_apply] using hCom

theorem sourceBellEdgeSigns_projector (A : Type*) [Fintype A] [DecidableEq A] (shifted : Bool)
    (i : Fin (bellCount 9 shifted)) :
    (sourceBellEdgeSigns A shifted i)ᴴ = sourceBellEdgeSigns A shifted i ∧
      sourceBellEdgeSigns A shifted i * sourceBellEdgeSigns A shifted i = sourceBellEdgeSigns A shifted i := by
  let p := bellRows 9 shifted i
  let ρ := cvqcPrivate20_bellRepresentation 9 A
  let K (j : Fin 9) := (representedCoordinateAxes ρ (cvqcPrivate20_bellRepresentedAdjoint 9 A) (cvqcPrivate20_bellRepresentedCentral 9 A) j).axisSign
  have hComm : Commute (K p.1) (K p.2) :=
    representedAxisSigns_commute ρ (cvqcPrivate20_bellRepresentedAdjoint 9 A) (cvqcPrivate20_bellRepresentedCentral 9 A) p.1 p.2
  have hAdj (j : Fin 9) : (K j)ᴴ = K j := ExactCoordinateAxes.axisSign_adjoint _
  have hSq (j : Fin 9) : K j * K j = 1 := ExactCoordinateAxes.axisSign_square _
  have hAdj₂ : (K p.1 * K p.2)ᴴ = K p.1 * K p.2 := by
    rw [Matrix.conjTranspose_mul, hAdj, hAdj, hComm.eq]
  have hSq₂ : (K p.1 * K p.2) * (K p.1 * K p.2) = 1 := by
    calc
      _ = K p.1 * ((K p.2 * K p.1) * K p.2) := by simp only [Matrix.mul_assoc]
      _ = (K p.1 * K p.1) * (K p.2 * K p.2) := by rw [hComm.symm.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSq, hSq, Matrix.mul_one]
  exact controlProjection_projector _ hAdj₂ hSq₂ false

/-- On the complete decoded Bell space, the active verifier choice measures
precisely equality of the edge's two sign coordinates. -/
theorem sourceBellEdgeSigns_exact (A : Type*) [Fintype A] [DecidableEq A] (shifted : Bool)
    (i : Fin (bellCount 9 shifted)) (lab : Str) :
    let activeMixed := !(bellRecordedBit shifted true i lab)
    controlProjection (minusSectorAction (A := A) (signBellWord shifted activeMixed i)) (signBellExpected shifted i lab) *
        signedBellProjection shifted lab =
      sourceBellEdgeSigns A shifted i * signedBellProjection shifted lab := by
  let p := bellRows 9 shifted i
  let ρ := cvqcPrivate20_bellRepresentation 9 A
  let U (j : Fin 9) := representedCoordinateAxes ρ (cvqcPrivate20_bellRepresentedAdjoint 9 A) (cvqcPrivate20_bellRepresentedCentral 9 A) j
  let P := signedBellProjection (A := A) shifted lab
  let u := bellRecordedBit shifted false i lab
  let v := bellRecordedBit shifted true i lab
  have hX : (U p.1).x * (U p.2).x * P = answerSign u • P := by
    have h := signedBellProjection_eigen (A := A) shifted lab (false, i)
    rw [← cvqcPrivate20_bellRepresentation_apply 9 A (bellPairWord shifted (false, i))] at h
    rw [bellPairWord_coordinates, if_neg Bool.false_ne_true, map_mul] at h
    change ρ (xWord (axisMask p.1)) * ρ (xWord (axisMask p.2)) * P = answerSign u • P
    exact h
  have hZ : (U p.1).z * (U p.2).z * P = answerSign v • P := by
    have h := signedBellProjection_eigen (A := A) shifted lab (true, i)
    rw [← cvqcPrivate20_bellRepresentation_apply 9 A (bellPairWord shifted (true, i))] at h
    rw [bellPairWord_coordinates, if_pos rfl, map_mul] at h
    change ρ (zWord (axisMask p.1)) * ρ (zWord (axisMask p.2)) * P = answerSign v • P
    exact h
  have hne : p.1 ≠ p.2 := cvqcPrivate20_bellRows_ne shifted i
  dsimp only
  rw [← cvqcPrivate20_bellRepresentation_apply 9 A (signBellWord shifted (!(bellRecordedBit shifted true i lab)) i)]
  change controlProjection (ρ (signBellWord shifted (!v) i)) (signBellExpected shifted i lab) * P =
    representedEqualSigns ρ (cvqcPrivate20_bellRepresentedAdjoint 9 A) (cvqcPrivate20_bellRepresentedCentral 9 A) p.1 p.2 * P
  cases hV : v
  · have hE : signBellExpected shifted i lab = !u := by simp [signBellExpected, u, v, hV]
    have hZ' : (U p.1).z * (U p.2).z * P = P := by simpa only [hV, show answerSign false = 1 from rfl, one_smul] using hZ
    rw [Bool.not_false, hE, signBellWord_coordinates]
    cases shifted
    · change controlProjection (ρ (gWord (axisMask p.1) * cvqcPrivate20_bellLocalFWord p.2)) (!u) * P = _
      rw [map_mul]
      exact representedGF_bell_sign_identity ρ (cvqcPrivate20_bellRepresentedAdjoint 9 A) (cvqcPrivate20_bellRepresentedCentral 9 A) p.1 p.2 hne false u P hX hZ'
    · change controlProjection (ρ (cvqcPrivate20_bellLocalFWord p.1 * gWord (axisMask p.2))) (!u) * P = _
      rw [map_mul]
      exact representedGF_bell_sign_identity ρ (cvqcPrivate20_bellRepresentedAdjoint 9 A) (cvqcPrivate20_bellRepresentedCentral 9 A) p.1 p.2 hne true u P hX hZ'
  · have hE : signBellExpected shifted i lab = u := by simp [signBellExpected, u, v, hV]
    have hZ' : (U p.1).z * (U p.2).z * P = -P := by
      simpa only [hV, show answerSign true = -1 from rfl, neg_one_smul] using hZ
    rw [Bool.not_true, hE, signBellWord_coordinates, if_neg Bool.false_ne_true, map_mul]
    exact representedGG_bell_sign_identity ρ (cvqcPrivate20_bellRepresentedAdjoint 9 A) (cvqcPrivate20_bellRepresentedCentral 9 A) p.1 p.2 hne u P hX hZ'

private theorem cvqcPrivate20_sourceActiveBellSign_projector {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool)
    (i : Fin (bellCount 9 shifted)) (lab : Str) :
    let g := signBellWord shifted (!(bellRecordedBit shifted true i lab)) i
    let T := controlProjection (minusSectorAction (A := A) g) (signBellExpected shifted i lab)
    Tᴴ = T ∧ T * T = T := by
  let g := signBellWord shifted (!(bellRecordedBit shifted true i lab)) i
  have hG : g * g = 1 := cvqcPrivate20_signBellWord_square _ _ _
  have hT : (minusSectorAction (A := A) g)ᴴ = minusSectorAction g := by
    rw [minusSectorAction_adjoint, inv_eq_of_mul_eq_one_right hG]
  have hSq : minusSectorAction (A := A) g * minusSectorAction g = 1 := by
    calc
      _ = minusSectorAction (A := A) (g * g) := (minusSectorAction_mul _ _).symm
      _ = _ := by rw [hG, minusSectorAction_one]
  exact controlProjection_projector _ hT hSq _

private theorem cvqcPrivate20_complement_projector_contraction {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hAdj : Pᴴ = P) (hSq : P * P = P) (ψ : I → ℂ) :
    bornWeight ((1 - P) *ᵥ ψ) ≤ bornWeight ψ := by
  apply bornWeight_projection_le
  · simp [hAdj]
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hSq, sub_self, sub_zero]

private theorem cvqcPrivate20_sign_missing_from_bell_support {I : Type*} [Fintype I] [DecidableEq I]
    (P Q R : Matrix I I ℂ) (hQ : Qᴴ = Q) (hQ₂ : Q * Q = Q) (hR : Rᴴ = R) (hR₂ : R * R = R)
    (h : Q * P = R * P) (ψ : I → ℂ) :
    bornWeight ((1 - R) *ᵥ ψ) ≤ 6 * bornWeight ((1 - P) *ᵥ ψ) + 4 * bornWeight ((1 - Q) *ᵥ ψ) := by
  let d := (1 - P) *ᵥ ψ
  have hOne : (1 - R) * P = (1 - Q) * P := by
    simp only [Matrix.sub_mul, Matrix.one_mul, h]
  have hMatrix : (1 - R : Matrix I I ℂ) = (1 - R) * (1 - P) + (1 - Q) * P := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← hOne, sub_add_cancel]
  have hAux : (1 - Q) * P = (1 - Q) - (1 - Q) * (1 - P) := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
  have h1 := bornWeight_add_le ((1 - R) *ᵥ d) ((1 - Q) *ᵥ (P *ᵥ ψ))
  have h2 := bornWeight_add_le ((1 - Q) *ᵥ ψ) (-((1 - Q) *ᵥ d))
  have hNeg : bornWeight (-((1 - Q) *ᵥ d)) = bornWeight ((1 - Q) *ᵥ d) := by
    simp [bornWeight, Pi.neg_apply, norm_neg]
  have hcR := cvqcPrivate20_complement_projector_contraction R hR hR₂ d
  have hcQ := cvqcPrivate20_complement_projector_contraction Q hQ hQ₂ d
  have hEq1 : (1 - R) *ᵥ ψ = (1 - R) *ᵥ d + (1 - Q) *ᵥ (P *ᵥ ψ) := by
    conv_lhs => rw [hMatrix]
    rw [Matrix.add_mulVec]
    simp only [Matrix.mulVec_mulVec, d]
  have hEq2 : (1 - Q) *ᵥ (P *ᵥ ψ) = (1 - Q) *ᵥ ψ + -((1 - Q) *ᵥ d) := by
    rw [Matrix.mulVec_mulVec, hAux, Matrix.sub_mulVec, sub_eq_add_neg]
    simp only [Matrix.mulVec_mulVec, d]
  rw [← hEq1] at h1
  rw [← hEq2, hNeg] at h2
  change bornWeight ((1 - R) *ᵥ ψ) ≤ 6 * bornWeight d + 4 * bornWeight ((1 - Q) *ᵥ ψ)
  linarith only [h1, h2, hcR, hcQ]

set_option maxHeartbeats 1000000 in
/-- Evidence for both literal sign subtests, on the same Bell first
question, bounds the original edge's sign mismatch. The decoded ZZ bit
selects which sign subtest contributes for each individual first report. -/
theorem sourceBellEdgeSigns_missing_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) (shifted : Bool)
    (i : Fin (bellCount 9 shifted)) :
    let ℓ := Question.frameWidth 9
    let q := (Question.bell shifted : Question 9).fixedCode ℓ
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    let V := sourceSignedDilation B j
    let δ := sourceLocalLoss bits ε η
    (∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight (((1 - sourceBellEdgeSigns (Qubits n) shifted i) *ₘ V) *ᵥ φ r)) ≤
      6 * (24040000000016 * δ + 6008800000000 * η) +
        2 * pureRigidityLoss bits ε η + 2 * mixedRigidityLoss bits ε η + 16 * δ := by
  let ℓ := Question.frameWidth 9
  let q := (Question.bell shifted : Question 9).fixedCode ℓ
  let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
  let V := sourceSignedDilation B j
  let Z := CompiledCHSHRecord S κ L ℓ first.outW.length
  let ψ (r : Z) := V *ᵥ φ r
  let lab (r : Z) := decodedLabel S κ L ℓ r q decode
  let P (r : Z) := signedBellProjection (A := Qubits n) shifted (lab r)
  let R := sourceBellEdgeSigns (Qubits n) shifted i
  let δ := sourceLocalLoss bits ε η
  let v (r : Z) := bellRecordedBit shifted true i (lab r)
  let T (mixed : Bool) (r : Z) :=
    controlProjection (minusSectorAction (A := Qubits n) (signBellWord shifted mixed i)) (signBellExpected shifted i (lab r))
  let Q (r : Z) := T (!(v r)) r
  let g (mixed : Bool) (r : Z) :=
    if signBellChecked shifted mixed i (lab r) then bornWeight ((1 - T mixed r) *ᵥ ψ r) else 0
  have hSumP : (∑ r, bornWeight ((1 - P r) *ᵥ ψ r)) ≤ 24040000000016 * δ + 6008800000000 * η := by
    have h := signedBellProjection_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono (by unfold mixedRigidityGateBudget; omega)) hComb wire hOut j shifted
    simpa only [P, lab, ψ, φ, ℓ, q, V, δ, Matrix.mulVec_mulVec] using h
  have hSumG (mixed : Bool) : (∑ r, g mixed r) ≤
      (if mixed then mixedRigidityLoss bits ε η else pureRigidityLoss bits ε η) / 2 + 2 * δ := by
    have h := signBellCoordinate_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut j shifted mixed i
    simpa only [g, T, ψ, V, φ, lab, q, ℓ, δ, Matrix.mulVec_mulVec] using h
  have hChoose (r : Z) : bornWeight ((1 - Q r) *ᵥ ψ r) = g false r + g true r := by
    cases hv : v r
    · simp [Q, g, signBellChecked, v, hv]
    · simp [Q, g, signBellChecked, v, hv]
  have hSumQ : (∑ r, bornWeight ((1 - Q r) *ᵥ ψ r)) ≤
      pureRigidityLoss bits ε η / 2 + mixedRigidityLoss bits ε η / 2 + 4 * δ := by
    simp only [hChoose, Finset.sum_add_distrib]
    have h₀ := hSumG false
    have h₁ := hSumG true
    simp only [Bool.false_eq_true, if_false, if_true] at h₀ h₁
    linarith
  have hProjR : Rᴴ = R ∧ R * R = R := sourceBellEdgeSigns_projector (Qubits n) shifted i
  have hLocal (r : Z) : bornWeight ((1 - R) *ᵥ ψ r) ≤
      6 * bornWeight ((1 - P r) *ᵥ ψ r) + 4 * bornWeight ((1 - Q r) *ᵥ ψ r) := by
    have hProjQ : (Q r)ᴴ = Q r ∧ Q r * Q r = Q r := cvqcPrivate20_sourceActiveBellSign_projector shifted i (lab r)
    have hEq : Q r * P r = R * P r := sourceBellEdgeSigns_exact (Qubits n) shifted i (lab r)
    exact cvqcPrivate20_sign_missing_from_bell_support (P r) (Q r) R hProjQ.1 hProjQ.2 hProjR.1 hProjR.2 hEq (ψ r)
  have hSum := Finset.sum_le_sum (s := Finset.univ (α := Z)) fun r _ => hLocal r
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
  simp only [← Matrix.mulVec_mulVec]
  change (∑ r, bornWeight ((1 - R) *ᵥ ψ r)) ≤ _
  linarith only [hSum, hSumP, hSumQ]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNChshSignSoundness


set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

/-- The exact coordinate sign at the CHSH coordinate is positive on the
source ensemble up to the measured rigid and CHSH deficits. -/
theorem sourceFirstCoordinateSign_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (j : Fin 9) :
    refMass (sourceQuestionDensity S κ L first prep q)
      (((signedCoordinateAxes (Qubits n) (0 : Fin 9)).axisSign - 1) *ₘ sourceSignedDilation B j) ≤
      18 * pureRigidityLoss bits ε η + 16 * sourceLocalLoss bits ε η + 44 * η +
        192 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹) := by
  let I := MinusBasis 9 (Qubits n)
  let V := sourceSignedDilation B j
  let ρ := sourceQuestionDensity S κ L first prep q
  let e := coordinateMask (0 : Fin 9)
  let M := signedCoordinateAxes (Qubits n) (0 : Fin 9)
  let W : Fin 3 → Axis := ![G, F, X]
  let N (i : Fin 3) := pauliBasisMatrix B (W i) e
  let T (i : Fin 3) : Matrix I I ℂ := minusSectorAction (pauliAxisWord (W i) e)
  let D := chshAxisComparison B
  let A := ∑ i, (chshAxisWeight i : ℂ) • T i
  let gap := 8 * sourceLocalLoss bits ε η + 22 * η + 96 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹)
  let loss := pureRigidityLoss bits ε η
  have hPure : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η := hHide.mono (by unfold mixedRigidityGateBudget; omega)
  have hTerm (i : Fin 3) : refMass ρ (V *ₘ N i - T i *ₘ V) ≤ loss :=
    sourcePureParity_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hPure hComb wire hOut q hFit j (W i) e
  have hEq : (∑ i, (chshAxisWeight i : ℂ) • N i) = D := chshAxisCombination_eq N
  have hRigidity := sourceDensity_linearCombination_rigidity_le S κ L first prep q chshAxisWeight N T V chshAxisWeight_abs_le
    (fun _ => loss) hTerm
  dsimp only at hRigidity
  rw [hEq] at hRigidity
  have hLoss : refMass ρ (V *ₘ D - A *ₘ V) ≤ 9 * loss := by
    change refMass ρ (V *ₘ D - A *ₘ V) ≤ _ at hRigidity
    refine hRigidity.trans (le_of_eq ?_)
    simp only [Finset.sum_const, Fintype.card_fin, Finset.card_univ, Nat.cast_ofNat, nsmul_eq_mul]
    ring
  have hGap : refMass ρ (V *ₘ D) ≤ gap := by
    have h := chshAxisComparison_error_of_score S κ L bits first B prep decode ε η hη hChsh hScore hHide hOut q hFit
    unfold ρ
    rw [sourceDensity_operator_left_isometry S κ L first prep q V D (sourceSignedDilation_isometry B j),
      sourceQuestionDensity_error]
    exact h
  have hA : A = T 2 *ₘ (M.axisSign - 1) := (chshAxisCombination_eq T).trans (signedCoordinate_chsh_gap (A := Qubits n) 0)
  have hComp : A *ₘ V = V *ₘ D - (V *ₘ D - A *ₘ V) := by abel
  have ht := sourceDensity_operator_sub_le S κ L first prep q (V *ₘ D) (V *ₘ D - A *ₘ V)
  dsimp only at ht
  rw [← hComp] at ht
  change refMass ρ (A *ₘ V) ≤ 2 * (refMass ρ (V *ₘ D) + refMass ρ (V *ₘ D - A *ₘ V)) at ht
  have hx : (T 2)ᴴ *ₘ T 2 = 1 := signedSectorAction_isometry (A := Qubits n) (pauliAxisWord (W 2) e)
  have hTarget : refMass ρ (A *ₘ V) = refMass ρ ((M.axisSign - 1) *ₘ V) := by
    have hAssoc : (T 2 *ₘ (M.axisSign - 1)) *ₘ V = T 2 *ₘ ((M.axisSign - 1) *ₘ V) :=
      Matrix.mul_assoc (T 2) (M.axisSign - 1) V
    rw [hA, hAssoc]
    exact sourceDensity_operator_left_isometry S κ L first prep q (T 2) ((M.axisSign - 1) *ₘ V) hx
  rw [hTarget] at ht
  change refMass ρ ((M.axisSign - 1) *ₘ V) ≤ _
  unfold gap at hGap
  linarith only [ht, hGap, hLoss]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNEdgeSignProxy


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

abbrev EdgeSignTerm := Option (Bool × Bool)

noncomputable def edgeSignCoefficient : EdgeSignTerm → ℝ
  | none => 1 / 2
  | some _ => -1 / 4

def edgeSignFactors (i j : Fin 9) : EdgeSignTerm → List TestedParity
  | none => []
  | some (a, b) =>
    [(false, if a then 1 else 0, coordinateMask i), (true, 2, coordinateMask i),
      (false, if b then 1 else 0, coordinateMask j), (true, 2, coordinateMask j)]

noncomputable def edgeSignReference {A : Type*} [Fintype A] [DecidableEq A] (i j : Fin 9) :
    Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  ∑ t, (edgeSignCoefficient t : ℂ) • minusSectorAction (testedParityGroupProduct (edgeSignFactors i j t))

private theorem cvqcPrivate22_edgeSignCoordinateWord (i : Fin 9) (useY : Bool) :
    testedParityWord (false, if useY then 1 else 0, coordinateMask i) *
      testedParityWord (true, 2, coordinateMask i) = axisSignChoice i useY := by
  cases useY
  · rfl
  · change yWord (coordinateMask i) * gWord (coordinateMask i) =
      (central 9 1 * (xWord (coordinateMask i) * zWord (coordinateMask i))) * gWord (coordinateMask i)
    congr 1
    have hw : hammingWeight (coordinateMask i) = 1 := by
      unfold hammingWeight
      have h : (Finset.univ.filter fun k => coordinateMask i k = true) = {i} := by
        ext k
        simp [coordinateMask]
      rw [h, Finset.card_singleton]
    apply ExtendedPauli.ext
    · simp [yWord, hw, ExtendedPauli.mul_phase, central, xWord, zWord, ExtendedPauliLetter.phaseTwist,
        ExtendedPauliLetter.identity]
    · funext k
      simp [yWord, central, xWord, zWord, ExtendedPauliLetter.product, ExtendedPauliLetter.identity]

private theorem cvqcPrivate22_edgeSignFactors_word (i j : Fin 9) (a b : Bool) :
    testedParityGroupProduct (edgeSignFactors i j (some (a, b))) = axisSignChoice i a * axisSignChoice j b := by
  simp only [testedParityGroupProduct, edgeSignFactors, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← cvqcPrivate22_edgeSignCoordinateWord, mul_assoc]

theorem edgeSignReference_eq_groupSum {A : Type*} [Fintype A] [DecidableEq A] (i j : Fin 9) :
    edgeSignReference (A := A) i j =
      (1 / 2 : ℂ) • (1 - (1 / 2 : ℂ) • ∑ a : Bool, ∑ b : Bool,
        minusSectorAction (A := A) (axisSignChoice i a * axisSignChoice j b)) := by
  unfold edgeSignReference
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [cvqcPrivate22_edgeSignFactors_word]
  simp only [edgeSignCoefficient, edgeSignFactors, testedParityGroupProduct, List.map_nil,
    List.prod_nil, minusSectorAction_one, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat, Fintype.sum_bool]
  module

theorem edgeSignFactors_length_le (i j : Fin 9) (t : EdgeSignTerm) : (edgeSignFactors i j t).length ≤ 4 := by
  cases t with
  | none => change 0 ≤ 4; decide
  | some p => rcases p with ⟨a, b⟩; change 4 ≤ 4; decide

private theorem cvqcPrivate22_edgeSignCoefficient_abs_le (t : EdgeSignTerm) : |edgeSignCoefficient t| ≤ 1 := by
  cases t <;> norm_num [edgeSignCoefficient]

theorem edgeSignReference_switch_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Bool → Question 9) (hFit : ∀ b, (q b).jointSize ≤ 3)
    (anchor i j : Fin 9) :
    let V := sourceSignedDilation B anchor
    let T := edgeSignReference (A := Qubits n) i j
    refMass (sourceQuestionDensity S κ L first prep (q false)) (T *ₘ V) ≤
      4 * refMass (sourceQuestionDensity S κ L first prep (q true)) (T *ₘ V) +
      1500 * parityWordLoss bits ε η 4 + 100 * η := by
  let I := MinusBasis 9 (Qubits n)
  let c := edgeSignCoefficient
  let V := sourceSignedDilation B anchor
  let parities := edgeSignFactors i j
  let w (t : EdgeSignTerm) := largeParityProductWord B ((parities t).map TestedParity.factor)
  let M (t : EdgeSignTerm) := largeParityProduct B ((parities t).map TestedParity.factor)
  let T (t : EdgeSignTerm) : Matrix I I ℂ := minusSectorAction (testedParityGroupProduct (parities t))
  let C := edgeSignReference (A := Qubits n) i j
  let loss := parityWordLoss bits ε η 4
  have hδ : 0 ≤ sourceLocalLoss bits ε η := by unfold sourceLocalLoss; positivity
  have hTail : 0 ≤ pureRigidityLoss bits ε η + (32 * sourceLocalLoss bits ε η + 12 * η) := by unfold pureRigidityLoss; positivity
  have hWord (t : EdgeSignTerm) : numInstr (w t) ≤ 4 * parityFactorBudget B := by
    have h := largeParityProductWord_numInstr_le B ((parities t).map TestedParity.factor)
    rw [List.length_map] at h
    exact h.trans (Nat.mul_le_mul_right _ (edgeSignFactors_length_le i j t))
  have hCap (p r : EdgeSignTerm) : numInstr (w p) + numInstr (w r) ≤ mixedRigidityGateBudget B := by
    have h₁ := hWord p
    have h₂ := hWord r
    unfold mixedRigidityGateBudget
    omega
  have hTerm (b : Bool) (t : EdgeSignTerm) : refMass (sourceQuestionDensity S κ L first prep (q b))
      (V *ₘ M t - T t *ₘ V) ≤ 10 * loss := by
    have hLen : (parities t).length ≤ 4 := edgeSignFactors_length_le i j t
    have h := testedParityWord_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb
      wire hOut (q b) (hFit b) anchor (parities t) (hLen.trans (by decide))
    have hSize : (4 : ℝ)^(parities t).length ≤ (4 : ℝ)^4 := pow_le_pow_right₀ (by norm_num) hLen
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSize hTail) (by norm_num))
  have hTransfer (b : Bool) : refMass (sourceQuestionDensity S κ L first prep (q b))
      (V *ₘ (∑ t, (c t : ℂ) • M t) - C *ₘ V) ≤ 250 * loss := by
    have h := sourceDensity_linearCombination_rigidity_le S κ L first prep (q b) c M T V
      cvqcPrivate22_edgeSignCoefficient_abs_le (fun _ => 10 * loss) (hTerm b)
    change refMass (sourceQuestionDensity S κ L first prep (q b)) (V *ₘ (∑ t, (c t : ℂ) • M t) - C *ₘ V) ≤ _ at h
    refine h.trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_option, Fintype.card_prod, Fintype.card_bool]
    norm_num
    ring
  have hCount : (∑ p, ∑ r, |c p * c r|) ≤ 25 := by
    calc
      _ ≤ ∑ _ : EdgeSignTerm, ∑ _ : EdgeSignTerm, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p _
        apply Finset.sum_le_sum
        intro r _
        rw [abs_mul]
        exact (mul_le_mul (cvqcPrivate22_edgeSignCoefficient_abs_le p) (cvqcPrivate22_edgeSignCoefficient_abs_le r) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp [Fintype.card_option, Fintype.card_prod, Fintype.card_bool]; norm_num
  have hBound := sourceWeightedRigidity_switch_le S κ L first prep q hFit η (mixedRigidityGateBudget B) hHide c w M
    (fun t z => largeParityProductWord_run B ((parities t).map TestedParity.factor) z) hCap C V
    (sourceSignedDilation_isometry B anchor) (250 * loss) hTransfer
  have h100 := mul_le_mul_of_nonneg_left hCount (by positivity : 0 ≤ 4 * η)
  change refMass (sourceQuestionDensity S κ L first prep (q false)) (C *ₘ V) ≤
    4 * refMass (sourceQuestionDensity S κ L first prep (q true)) (C *ₘ V) + 1500 * loss + 100 * η
  linarith only [hBound, h100]

end QSampVerif.HNTest

end


