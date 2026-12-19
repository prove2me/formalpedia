-- Prove2me | Definitions.hex_7b.hex_8f.Def_CVQC_GraphState_b433f16e2a
-- name    : CVQC_GraphState_b433f16e2a
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T07:20:52.627643+00:00
-- url     : https://prove2.me/theorems/7b8f80d1-dc49-5efa-a2cc-4e9fe6c45809
-- title:
--   Pristine Pauli Sectors
-- statement:
--   - **Pristine Pauli Sectors.** The sign on the shared minority Pauli tape. The low-source guard ensures the fixed tape can address all minority computation qubits.
--   - **Graph Source Pauli Readout.** The original source coefficient after moving the sampled minority Pauli onto the ciphertext. The same Pauli tape acts on both signed arms and the physical prover follows the recorded majority.
--   - **Pristine Source Realization.** A realizing source transcript at a fixed post-source tape uses the same original graph roster and the same source setup as the signed fold. The roster fits in the computation part of that original setup.
--   - **Pristine Physical Source.** At a fixed canonical raw source branch and one shared Pauli tape, read the literal Bell and later verifier on the two physical arms.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativePristinePauliSectors](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristinePauliSectors.lean), [Lem_QSampVerif_ProtocolNativeGraphSourcePauliReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphSourcePauliReadout.lean), [Lem_QSampVerif_ProtocolNativePristineSourceRealization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineSourceRealization.lean), [Lem_QSampVerif_ProtocolNativePristinePhysicalSource](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristinePhysicalSource.lean), [Lem_QSampVerif_ProtocolNativePristineMarkedAmplitude](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineMarkedAmplitude.lean), [Lem_QSampVerif_ProtocolNativePristineMarkedRosterAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineMarkedRosterAverage.lean), [Lem_QSampVerif_ProtocolNativePristineMarkedSectors](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineMarkedSectors.lean), [Lem_QSampVerif_ProtocolNativePristineRosterCentered](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRosterCentered.lean), [Lem_QSampVerif_ProtocolNativeGraphReferenceCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphReferenceCell.lean), [Lem_QSampVerif_ProtocolNativeGraphSourcePauliEntry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphSourcePauliEntry.lean), [Lem_QSampVerif_ProtocolNativePristineAxisChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineAxisChart.lean), [Lem_QSampVerif_ProtocolNativePristineRankedGraphGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankedGraphGeometry.lean), [Lem_QSampVerif_ProtocolNativePristineRankedSectors](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankedSectors.lean), [Lem_QSampVerif_ProtocolNativeGraphSourcePauliReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphSourcePauliReplay.lean), [Lem_QSampVerif_ProtocolNativePristinePhysicalReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristinePhysicalReplay.lean), [Lem_QSampVerif_ProtocolNativePristineRankedSectorPlan](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankedSectorPlan.lean), [Lem_QSampVerif_ProtocolNativeGraphPauliTicketInverse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphPauliTicketInverse.lean), [Lem_QSampVerif_ProtocolNativePristineMarkedRawRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineMarkedRawRecord.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristinePauliSectors.lean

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

import Definitions.hex_34.hex_3a.Def_CVQC_GraphState_6142690a28
import Definitions.hex_f6.hex_79.Def_CVQC_StatePreparation_b141ed48fe
import Definitions.hex_ce.hex_ab.Def_CVQC_GraphState_078557653b
import Definitions.hex_91.hex_b6.Def_CVQC_GraphState_62cbf6787a
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_91.hex_a9.Def_CVQC_GraphState_7cacd7add2
import Definitions.hex_5e.hex_93.Def_CVQC_StatePreparation_e8164a8c07
import Definitions.hex_66.hex_77.Def_CVQC_StatePreparation_a368411a46
import Definitions.hex_60.hex_c7.Def_CVQC_StatePreparation_cd1dcdb30d
import Definitions.hex_cb.hex_f8.Def_CVQC_StatePreparation_71260a9ae4


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristinePauliSectors


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12800

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

noncomputable section

/-- The sign on the shared minority Pauli tape. The low-source guard
ensures the fixed tape can address all minority computation qubits. -/
def nativeSourceMinorityPauliSign {A : Type*} {t : ℕ} (U : Finset A) (q : Fin t → Fin 4) : ℂ :=
  if h : U.card ≤ t then ∏ v : U, orientationPauliSign ((minorityOrientationTape U h q).1 v) else 1

private theorem cvqcPrivate1_orientationPauliSigns_eq {A : Type*} (s : Finset A) (f : A → Fin 4) :
    (∏ a ∈ s, orientationPauliSign (f a)) = 1 ∨ (∏ a ∈ s, orientationPauliSign (f a)) = -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,orientationPauliSign]
    by_cases h : f a = 2 <;> rcases ih with hTail | hTail <;> simp [h,hTail]

theorem nativeSourceMinorityPauliSign_eq {A : Type*} {t : ℕ} (U : Finset A) (q : Fin t → Fin 4) :
    nativeSourceMinorityPauliSign U q =
      if nativeSourceMinorityPauliSign U q = -1 then -1 else 1 := by
  have hSign : nativeSourceMinorityPauliSign U q = 1 ∨ nativeSourceMinorityPauliSign U q = -1 := by
    unfold nativeSourceMinorityPauliSign
    split
    · rename_i h
      exact cvqcPrivate1_orientationPauliSigns_eq Finset.univ (minorityOrientationTape U h q).1
    · exact Or.inl rfl
  rcases hSign with h | h <;> simp [h]

/-- Marked-source replacement can set either supplied orientation at
marked sites without changing the minority set or its Pauli sign. -/
theorem NativeSourceOrientationHistory.graphBankOrientation_minoritySites
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r)) (b : Bool) :
    nativeSourceMinoritySites r marks (X.graphBankOrientation marks b) =
      nativeSourceMinoritySites r marks (X.orientation marks) := by
  unfold nativeSourceMinoritySites
  rw [X.graphBankOrientation_majority marks b]
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : v ∈ marks <;> simp [h,NativeSourceOrientationHistory.graphBankOrientation]

/-- All finite branch choices can be taken outside the original
canonical source fold, with their common raw branch retained. -/
theorem nativeSourceCanonicalPristineLowReadout_sum {S : QFHEScheme} {B J : Type*}
    [AddCommMonoid B] [Module ℝ B] [Fintype J]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : J → NativeSourceCanonicalBranchReader (S := S) P p N B) :
    nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
      (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
        ∑ j, read j pick marks hFull modes hMarked path hKeep s a log ρ) =
      ∑ j, nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f (read j) := by
  let coord (j : J) : (J → B) →ₗ[ℝ] B := LinearMap.proj j
  let total : (J → B) →ₗ[ℝ] B := ∑ j, coord j
  let row : NativeSourceCanonicalBranchReader (S := S) P p N (J → B) :=
    fun pick marks hFull modes hMarked path hKeep s a log ρ j => read j pick marks hFull modes hMarked path hKeep s a log ρ
  let W := nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f row
  have hTotal := nativeSourceCanonicalPristineLowReadout_map P p N hK setupCoins cipher reference anchor t T f row total
  have hCoord (j : J) : coord j W =
      nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f (read j) :=
    nativeSourceCanonicalPristineLowReadout_map P p N hK setupCoins cipher reference anchor t T f row (coord j)
  have hSum : total W = ∑ j, coord j W := by simp only [total,LinearMap.sum_apply]
  rw [hSum] at hTotal
  simp only [hCoord] at hTotal
  simpa only [total,LinearMap.sum_apply,coord,LinearMap.proj_apply,row] using hTotal.symm

/-- The actual Pauli sign, majority and proposed marked answers can be
recorded in separate sums. A conjugated cut contributes the same real
value after taking the real part of the accepted signed output. -/
theorem nativeSourceCanonicalPristineLowReadout_pauliSectors {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℕ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (physical : (Fin t → Fin 4) → NativeSourceCanonicalBranchReader (S := S) P p N ℂ) :
    let majority := nativeSourceCanonicalMajority (S := S) P p N
    let answers := nativeSourceCanonicalMarkedAnswers (S := S) P p N hK T
    let phase (marks : Finset (RSPTagVertex p.side)) (s : Fin (p.side*p.side) → Bool) :=
      nativeSourceMinorityPauliSign (nativeSourceMinoritySites p.side marks (nativeSourceCopiedOrientation marks s))
    let scale : ℝ := 2^t/(4 : ℝ)^t
    let low := nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
    (low (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
      let Y := (scale : ℂ) * ∑ q, phase marks s q * physical q pick marks hFull modes hMarked path hKeep s a log ρ
      if majority pick marks hFull modes hMarked path hKeep s a log ρ then star Y else Y)).re =
      scale * ∑ b : Bool, ∑ q : Fin t → Fin 4, ∑ word : ↥T → Qubits 9, ∑ neg : Bool,
        (if neg then -1 else 1) *
          (low (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
            if (majority pick marks hFull modes hMarked path hKeep s a log ρ,
                answers pick marks hFull modes hMarked path hKeep s a log ρ, decide (phase marks s q = -1)) = (b,word,neg)
            then physical q pick marks hFull modes hMarked path hKeep s a log ρ else 0)).re := by
  intro majority answers phase scale low
  let lowR := nativeSourceCanonicalPristineLowReadout (B := ℝ) P p N hK setupCoins cipher reference anchor t T f
  let cut (q : Fin t → Fin 4) (b : Bool) (word : ↥T → Qubits 9) (neg : Bool) :
      NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
    fun pick marks hFull modes hMarked path hKeep s a log ρ =>
      if (majority pick marks hFull modes hMarked path hKeep s a log ρ,
          answers pick marks hFull modes hMarked path hKeep s a log ρ, decide (phase marks s q = -1)) = (b,word,neg)
      then physical q pick marks hFull modes hMarked path hKeep s a log ρ else 0
  have hLinear (read : NativeSourceCanonicalBranchReader (S := S) P p N ℂ) (c : ℝ) :
      c * (low read).re = lowR (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
        c*(read pick marks hFull modes hMarked path hKeep s a log ρ).re) := by
    simpa only [low,lowR,LinearMap.smul_apply,smul_eq_mul,Complex.reLm_coe] using
      nativeSourceCanonicalPristineLowReadout_map P p N hK setupCoins cipher reference anchor t T f read (c • Complex.reLm)
  change _ = scale * ∑ b : Bool, ∑ q : Fin t → Fin 4, ∑ word : ↥T → Qubits 9, ∑ neg : Bool,
    (if neg then -1 else 1) * (low (cut q b word neg)).re
  simp only [hLinear,lowR]
  simp_rw [← nativeSourceCanonicalPristineLowReadout_sum P p N hK setupCoins cipher reference anchor (t : ℝ) T f]
  let read : NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
    fun pick marks hFull modes hMarked path hKeep s a log ρ =>
      let Y := (scale : ℂ) * ∑ q, phase marks s q * physical q pick marks hFull modes hMarked path hKeep s a log ρ
      if majority pick marks hFull modes hMarked path hKeep s a log ρ then star Y else Y
  have hReal := hLinear read 1
  have hScale := nativeSourceCanonicalPristineLowReadout_map P p N hK setupCoins cipher reference anchor (t : ℝ) T f
    (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
      ∑ b, ∑ q, ∑ word, ∑ neg, (if neg then -1 else 1) *
        (cut q b word neg pick marks hFull modes hMarked path hKeep s a log ρ).re)
    (scale • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  simp only [one_mul] at hReal
  change (low read).re = _
  rw [hReal]
  have hScale' : (scale • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (lowR (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
      ∑ b, ∑ q, ∑ word, ∑ neg, (if neg then -1 else 1) *
        (cut q b word neg pick marks hFull modes hMarked path hKeep s a log ρ).re)) = _ := hScale
  simp only [LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul] at hScale'
  rw [hScale']
  apply nativeSourceCanonicalPristineLowReadout_congr
  intro pick marks hFull modes hMarked path hKeep s a log ρ _
  let b₀ := majority pick marks hFull modes hMarked path hKeep s a log ρ
  let word₀ := answers pick marks hFull modes hMarked path hKeep s a log ρ
  let value (q : Fin t → Fin 4) := physical q pick marks hFull modes hMarked path hKeep s a log ρ
  have hCut (q : Fin t → Fin 4) (b : Bool) (word : ↥T → Qubits 9) (neg : Bool) :
      (cut q b word neg pick marks hFull modes hMarked path hKeep s a log ρ).re =
        if (b₀,word₀,decide (phase marks s q = -1)) = (b,word,neg) then (value q).re else 0 := by
    change (if (b₀,word₀,decide (phase marks s q = -1)) = (b,word,neg) then value q else 0).re = _
    split <;> rfl
  simp only [read,hCut]
  rw [show (if b₀ then star ((scale : ℂ)*∑ q, phase marks s q*value q) else
      (scale : ℂ)*∑ q, phase marks s q*value q).re = ((scale : ℂ)*∑ q, phase marks s q*value q).re by
    cases b₀ <;> simp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Bool))]
  refine congrArg (scale * ·) (Finset.sum_congr rfl fun q _ => ?_)
  let z := decide (phase marks s q = -1)
  have hSign : phase marks s q = ((if z then -1 else 1 : ℝ) : ℂ) := by
    have h := nativeSourceMinorityPauliSign_eq
      (nativeSourceMinoritySites p.side marks (nativeSourceCopiedOrientation marks s)) q
    change phase marks s q = (if phase marks s q = -1 then -1 else 1) at h
    by_cases hz : phase marks s q = -1
    · simp [z,hz]
    · rw [h,if_neg hz]
      simp [z,hz]
  change (phase marks s q).re * (value q).re - (phase marks s q).im * (value q).im =
    ∑ b : Bool, ∑ word : ↥T → Qubits 9, ∑ neg : Bool,
      (if neg then -1 else 1) * (if (b₀,word₀,z) = (b,word,neg) then (value q).re else 0)
  conv_lhs => rw [hSign]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  cases b₀ <;> cases z <;> simp [Prod.mk.injEq, mul_ite]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePauliReadout


set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 14800

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation RSPMBQCSharedReplay
open scoped Matrix Kronecker Classical

noncomputable section

attribute [local irreducible] protocolRosterPlansFromTape protocolPreparationFrontSetup

private abbrev cvqcPrivate2_Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev cvqcPrivate2_GraphRef (n r m : ℕ) := Qubits (r*r-m) × cvqcPrivate2_Workspace n r

/-- The original source coefficient after moving the sampled minority
Pauli onto the ciphertext. The same Pauli tape acts on both signed
arms and the physical prover follows the recorded majority. -/
def protocolNativeGraphSourcePhysicalPauliReadout {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L r t : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (stop bits : ℕ) (history : Transcript) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (X : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
    (hSmall : tagMinority marks (X.orientation marks) ≤ t) (ψ₀ : QState P.n)
    (conjugate : Bool) (q : Fin t → Fin 4) : ℂ :=
  let x := commonInput lam C
  let m := mbqcPlanVertices plans
  let R := cvqcPrivate2_GraphRef P.n r m
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let E := nativeSourceMajorityOperatorBasis P.n r
  let F := mbqcOriginalRosterInputEquiv plans R
  let addr := nativeSourceGraphPrefixAddresses hSize
  let s := match conjugate with
    | false => X.orientation marks
    | true => X.graphBankOrientation marks true
  let U := nativeSourceMinoritySites r marks s
  let hU : U.card ≤ t := by
    change (nativeSourceMinoritySites r marks s).card ≤ t
    cases conjugate
    · exact (nativeSourceMinoritySites_card r marks (X.orientation marks)).trans_le hSmall
    · exact (nativeSourceMinoritySites_card r marks (X.graphBankOrientation marks true)).trans_le
        ((X.graphBankOrientation_minority marks true).trans_le hSmall)
  let qOf := (minorityOrientationTape U hU q).1
  let Q : RSPTagVertex r → Fin 4 := fun v => if h : v ∈ U then qOf ⟨v,h⟩ else 0
  let cipher op z := (nativeSourceOrientationPathOperator X.calls D I op X.copied trailing z).submatrix id E
  let arm op z :=
    let A := ((Real.sqrt ((2 : ℝ)^U.card / (2 : ℝ)^t) : ℂ)) •
      (cipher op z * (orientationPauliProduct Q ⊗ₖ (1 : Matrix (cvqcPrivate2_Workspace P.n r) (cvqcPrivate2_Workspace P.n r) ℂ)))
    let chart := mbqcOriginalSourcePrefixBasis plans hSize (cvqcPrivate2_Workspace P.n r)
    match conjugate with
    | false => A.submatrix id chart
    | true => (A.map star).submatrix id chart
  let labels := X.graphLabels marks a
  let ψ (w : Qubits m) := ∏ i : Fin m,
    (computationSiteLabel (labels (addr (.inl i)) 0).1 (labels (addr (.inl i)) 0).2).unpadded (w i)
  let η := nativeSourceGraphSpectatorKet hSize marks s labels ψ₀
  let log := X.log.withCheckedTags r marks a
  let seed := originalRSPGraphSeed plans log tape bits
  let next := retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape tape bits m)) (mbqcMaskTape tape bits m) front x
  match conjugate with
  | true =>
    protocolNativeGraphSourceBellReadout front prior V P.conjugated lam C tape stop r history log decode o plans next seed
      F ψ ψ (Matrix.replicateCol Unit (star η)) (1 : Matrix R R ℂ) (arm X.defect) (arm right)
  | false =>
    protocolNativeGraphSourceBellReadout front prior V P lam C tape stop r history log decode o plans next seed
      F ψ ψ (Matrix.replicateCol Unit η) (1 : Matrix R R ℂ) (arm X.defect) (arm right)

/-- One realized original source branch contributes the scored signed
sum of its physical Pauli readouts, with either majority convention. -/
theorem protocolNativeTargetCutOutput_sourcePauliReadout {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (history : Transcript)
    (decode : Str → Option O) (o : O) (t : ℕ) (plans : List MBQCCopyPlan)
    (hPlans : plans = protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length tape) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    ∀ (side : NeZero r),
    let _ : NeZero r := side
    ∀ {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
      (X : NativeSourceOrientationHistory S p.security p.depth P.n r I) (marks : Finset (RSPTagVertex r))
      (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
      (trailing : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
      (hSize : mbqcPlanVertices plans ≤ r*r) (hSmall : tagMinority marks (X.orientation marks) ≤ t)
      (ψ₀ : QState P.n), X.input = amplitudeDensity ψ₀ → bornWeight ψ₀ = 1 →
    let log := X.log.withCheckedTags r marks a
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,history) →
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    let b := nativeSourceMajority r marks (X.orientation marks)
    let U := nativeSourceMinoritySites r marks (X.orientation marks)
    let Y := ((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) * ∑ q : Fin t → Fin 4, nativeSourceMinorityPauliSign U q *
      protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C tape stop bits history decode o plans hSize
        X marks a right trailing hSmall ψ₀ b q
    protocolNativeTargetCutOutput front prior V P lam C tape stop history decode (X.signedCoreDensity marks a right trailing) o =
      if rspAttemptChecks p.calibration p.defect p.modes.length log then (if b then star Y else Y) else 0 := by
  subst plans
  intro x p r N stop bits side _ I _ X marks a right trailing hSize hSmall ψ₀ hInput hNorm log
    hReal hTime hClock hPrior majority U Y
  let plans := protocolRosterPlansFromTape lam C (offset x).length tape
  cases hScore : rspAttemptChecks p.calibration p.defect p.modes.length log
  · simp only [if_false,Bool.false_eq_true]
    exact protocolNativeTargetCutOutput_zero_of_sourceScore hFront hSuffix hCap hAcceptFront P lam C tape later history
      log decode (X.signedCoreDensity marks a right trailing) o hReal hScore hTime hClock hPrior
  · simp only [if_true]
    have hU : U.card ≤ t := (nativeSourceMinoritySites_card r marks (X.orientation marks)).trans_le hSmall
    have hSites : nativeSourceMinoritySites r marks (X.graphBankOrientation marks true) = U :=
      NativeSourceOrientationHistory.graphBankOrientation_minoritySites X marks true
    have hU' : (nativeSourceMinoritySites r marks (X.graphBankOrientation marks true)).card ≤ t := by
      rw [hSites]
      exact hU
    let sign (A : Finset (RSPTagVertex r)) (h : A.card ≤ t) (q : Fin t → Fin 4) :=
      ∏ i : A, orientationPauliSign ((minorityOrientationTape A h q).1 i)
    have hSign (q : Fin t → Fin 4) : nativeSourceMinorityPauliSign U q = sign U hU q := dif_pos hU
    have hSign' (q : Fin t → Fin 4) : nativeSourceMinorityPauliSign U q =
        sign (nativeSourceMinoritySites r marks (X.graphBankOrientation marks true)) hU' q := by
      calc
        _ = nativeSourceMinorityPauliSign (nativeSourceMinoritySites r marks (X.graphBankOrientation marks true)) q :=
          congrArg (fun A => nativeSourceMinorityPauliSign A q) hSites.symm
        _ = _ := dif_pos hU'
    let read (b : Bool) (q : Fin t → Fin 4) := protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C tape
      stop bits history decode o plans hSize X marks a right trailing hSmall ψ₀ b q
    let value (b : Bool) := ((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) * ∑ q, nativeSourceMinorityPauliSign U q * read b q
    have hValue : value majority = Y := rfl
    cases hb : majority
    · change _ = Y
      have h := protocolNativeTargetCutOutput_originalSourceGraph hFront hCap hAcceptFront hNext P lam C tape later
        history decode o t side X marks a right trailing hSize hSmall hb ψ₀ hInput hNorm hReal hScore hTime hClock hPrior
      refine h.trans ((?_ : _ = value false).trans ((congrArg value hb).symm.trans hValue))
      apply congrArg (((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) * ·)
      refine Finset.sum_congr rfl fun q _ => ?_
      exact congrArg (fun c => c * read false q) (hSign q).symm
    · change _ = star Y
      have h := protocolNativeTargetCutOutput_conjugatedSourceGraph hFront hCap hAcceptFront hNext P lam C tape later
        history decode o t side X marks a right trailing hSize hSmall hb ψ₀ hInput hNorm hReal hScore hTime hClock hPrior
      refine h.trans (congrArg star ((?_ : _ = value true).trans ((congrArg value hb).symm.trans hValue)))
      apply congrArg (((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) * ·)
      refine Finset.sum_congr rfl fun q _ => ?_
      exact congrArg (fun c => c * read true q) (hSign' q).symm

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineSourceRealization


set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12400

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass Distillation TriorthogonalCCZ
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- A realizing source transcript at a fixed post-source tape uses the
same original graph roster and the same source setup as the signed fold.
The roster fits in the computation part of that original setup. -/
theorem protocolNativePristineSourceRealized_plans
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (later : Str) (log : RSPAttemptLog) (w : Str × Transcript) :
    let x := commonInput lam C
    let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    ProtocolSourceLogRealized S p (V.msgBound x) later log w →
    plans = protocolRosterPlansFromTape lam C (offset x).length w.1 ∧
      mbqcPlanVertices plans ≤ p.side*p.side ∧ 2*N < front.rounds x := by
  intro x base plans p N hReal
  let count := N*rspAttemptCoinWidth S p.security p.depth p.bits
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  have hSizes := protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo
  have hN : N = protocolPreparationPublicAttempts lam C := hSizes.2.symm
  have hCount : count = protocolNativeSourceCoinWidth S b lam C := by
    unfold count
    rw [hN]
    unfold p protocolPreparationFrontSetup
    rfl
  let blank := List.replicate (protocolNativeSourceCoinWidth S b lam C) false
  have hBlank : blank.length = protocolNativeSourceCoinWidth S b lam C := List.length_replicate
  have hDrop : base.drop count = later := by
    change (blank++later).drop count = later
    exact (congrArg (fun n => (blank++later).drop n) (hCount.trans hBlank.symm)).trans List.drop_left
  have hBoundary : count ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C base
  refine ⟨protocolRosterPlansFromTape_eq_of_drop lam C count (offset x).length base w.1 hBoundary
    (hDrop.trans hReal.2.1.symm), ?_, ?_⟩
  · have hVertices : mbqcPlanVertices plans = mbqcVertexCount (protocolPreparationGeometry lam C) :=
      congrArg mbqcVertexCount hGeo
    rw [← hSizes.1, hVertices]
    exact protocolPreparationPublic_fits lam C
  · have hTime := (hFront lam C base).2.2.2.2.2.2.1
    change front.rounds x = (2*N+1)+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at hTime
    omega

/-- The branch of the canonical source readout is one original coherent
orientation history. Its log, choice of majority and normalized input
are the inputs needed by the literal Bell and graph replay. -/
theorem NativeSourceLowFixedPath.canonicalOrientationDensity_entry
    {S : QFHEScheme} {r κ L : ℕ} [NeZero r] {P : Prover}
    {windows : RSPKeepWindows} {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (marks : Finset (RSPTagVertex r)) (s : Fin (r*r) → Bool)
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) :
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let X₀ := path.orientationHistory hLen hKeep input hInput false
    let X := {X₀ with copied := s}
    let right (i : Fin (r*r)) := (path.retained (Fin.cast hLen.symm i) true).marked
    let trailing := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
      hLen) path.trailing.2
    NativeSourceLowFixedPath.canonicalOrientationDensity path hLen hKeep marks s a = X.signedCoreDensity marks a right trailing ∧
      X.log.withCheckedTags r marks a = (path.log (r*r)).withCheckedTags r marks a ∧
      X.orientation marks = nativeSourceCopiedOrientation marks s ∧
      X.input = amplitudeDensity (zeroState P.n) ∧ bornWeight (zeroState P.n) = 1 := by
  intro input hInput X₀ X right trailing
  exact ⟨rfl, rfl, rfl, rfl, bornWeight_zeroState P.n⟩

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristinePhysicalSource


set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 15300

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- At a fixed canonical raw source branch and one shared Pauli tape,
read the literal Bell and later verifier on the two physical arms. -/
def protocolNativePristinePhysicalSourceBranch {S : QFHEScheme} {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ p.side*p.side)
    (later : Str) (decode : Str → Option O) (weight : O → ℝ) (t : ℕ) (q : Fin t → Fin 4) :
    NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
  fun _ marks hFull _modes _hMarked path hKeep s a log _ =>
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let X₀ := path.orientationHistory hFull hKeep input hInput false
    let X := {X₀ with copied := s}
    let right (i : Fin (p.side*p.side)) := (path.retained (Fin.cast hFull.symm i) true).marked
    let trailing := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
      hFull) path.trailing.2
    let x := commonInput lam C
    let b := nativeSourceMajority p.side marks (X.orientation marks)
    if hSmall : tagMinority marks (X.orientation marks) ≤ t then
      if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
        if rspAttemptChecks p.calibration p.defect p.modes.length log then
          ∑ o, (weight o : ℂ) * protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C h.choose.1 (2*N)
            (N*rspAttemptCoinWidth S p.security p.depth p.bits) h.choose.2 decode o plans hFit X marks a right trailing hSmall
            (zeroState P.n) b q
        else 0
      else 0
    else 0

private theorem cvqcPrivate4_sourcePauliWeightedSum {O Q : Type*} [Fintype O] [Fintype Q] (w : O → ℝ)
    (c : ℝ) (b : Bool) (phase : Q → ℂ) (Y : Q → O → ℂ) :
    (∑ o, (w o : ℂ) * (if b then star ((c : ℂ) * ∑ q, phase q * Y q o)
      else (c : ℂ) * ∑ q, phase q * Y q o)) =
    let Z := (c : ℂ) * ∑ q, phase q * ∑ o, (w o : ℂ) * Y q o
    if b then star Z else Z := by
  dsimp only
  have h : (∑ o, (w o : ℂ)*((c : ℂ)*∑ q, phase q*Y q o)) =
      (c : ℂ)*∑ q, phase q*∑ o, (w o : ℂ)*Y q o := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset O))]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun o _ => ?_
    ring
  cases b
  · exact h
  · calc
      _ = star (∑ o, (w o : ℂ)*((c : ℂ)*∑ q, phase q*Y q o)) := by
        rw [show star (∑ o, (w o : ℂ)*((c : ℂ)*∑ q, phase q*Y q o)) =
          ∑ o, (starRingEnd ℂ) ((w o : ℂ)*((c : ℂ)*∑ q, phase q*Y q o)) from map_sum (starRingEnd ℂ) _ _]
        refine Finset.sum_congr rfl fun o _ => ?_
        let z := (c : ℂ)*∑ q, phase q*Y q o
        have hReal : star (w o : ℂ) = (w o : ℂ) := Complex.conj_ofReal (w o)
        change (w o : ℂ) * star z = star ((w o : ℂ)*z)
        exact (mul_comm _ _).trans ((congrArg (star z * ·) hReal.symm).trans (star_mul _ _).symm)
      _ = _ := congrArg star h

/-- On each admitted branch the score-weighted signed sum of the
physical Pauli terms equals the original cut read by the verifier. -/
theorem protocolNativePristinePhysicalSourceBranch_amplitude
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (plans : List MBQCCopyPlan)
    (later : Str) (decode : Str → Option O) (weight : O → ℝ) (t : ℕ) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    (∀ log w, ProtocolSourceLogRealized S p (V.msgBound x) later log w →
      plans = protocolRosterPlansFromTape lam C (offset x).length w.1) →
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    ∀ (side : NeZero p.side) (hFit : mbqcPlanVertices plans ≤ p.side*p.side),
    let _ : NeZero p.side := side
    let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hFit later decode weight t
    let read (log : RSPAttemptLog) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :=
      if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
        ∑ o, (weight o : ℂ) * protocolNativeTargetCutOutput front prior V P lam C h.choose.1 (2*N) h.choose.2 decode ρ o
      else 0
    ∀ (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
      (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
      (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks)
      (path : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) modes)
      (hKeep : p.side*p.side ≤ (path.log (p.side*p.side)).retained.length)
      (s : Fin (p.side*p.side) → Bool) (a : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel),
      tagMinority marks (nativeSourceCopiedOrientation marks s) ≤ t →
      let log := (path.log (p.side*p.side)).withCheckedTags p.side marks a
      let ρ := NativeSourceLowFixedPath.canonicalOrientationDensity path hFull hKeep marks s a
      let b := nativeSourceMajority p.side marks (nativeSourceCopiedOrientation marks s)
      let U := nativeSourceMinoritySites p.side marks (nativeSourceCopiedOrientation marks s)
      let scale : ℝ := 2^t/(4 : ℝ)^t
      let Y := (scale : ℂ) * ∑ q, nativeSourceMinorityPauliSign U q *
        physical q pick marks hFull modes hMarked path hKeep s a log ρ
      read log ρ = if b then star Y else Y := by
  intro x p N hPlans hTime hClock hPrior side hFit _ physical read pick marks hFull modes hMarked path hKeep s a hAdmit
    log ρ majority U scale Y
  let R := ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w
  by_cases h : R
  · let w := h.choose
    have hReal : ProtocolSourceLogRealized S p (V.msgBound x) later log w := h.choose_spec
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let X₀ := path.orientationHistory hFull hKeep input hInput false
    let X := {X₀ with copied := s}
    let right (i : Fin (p.side*p.side)) := (path.retained (Fin.cast hFull.symm i) true).marked
    let trailing := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
      hFull) path.trailing.2
    have hChart := NativeSourceLowFixedPath.canonicalOrientationDensity_entry path hFull hKeep marks s a
    obtain ⟨hDen,hLog,hOrientation,hStart,hNorm⟩ := hChart
    change ρ = X.signedCoreDensity marks a right trailing at hDen
    have hSmall : tagMinority marks (X.orientation marks) ≤ t := hAdmit
    let score := rspAttemptChecks p.calibration p.defect p.modes.length log
    let branch (q : Fin t → Fin 4) (o : O) := protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C
      w.1 (2*N) (N*rspAttemptCoinWidth S p.security p.depth p.bits) w.2 decode o plans hFit X marks a right trailing hSmall
      (zeroState P.n) majority q
    have hBranch (q : Fin t → Fin 4) : physical q pick marks hFull modes hMarked path hKeep s a log ρ =
        if score then ∑ o, (weight o : ℂ)*branch q o else 0 := by
      unfold physical protocolNativePristinePhysicalSourceBranch
      dsimp only
      rw [dif_pos hSmall,dif_pos h]
      rfl
    have hScale : (scale : ℂ) = (2 : ℂ)^t * ((4 : ℂ)^t)⁻¹ := by simp [scale,div_eq_mul_inv]
    have hCut (o : O) : protocolNativeTargetCutOutput front prior V P lam C w.1 (2*N) w.2 decode ρ o =
        if score then (if majority then star ((scale : ℂ)*∑ q, nativeSourceMinorityPauliSign U q * branch q o)
          else (scale : ℂ)*∑ q, nativeSourceMinorityPauliSign U q * branch q o) else 0 := by
      rw [hDen,hScale]
      exact protocolNativeTargetCutOutput_sourcePauliReadout hFront hSuffix hCap hAcceptFront hNext P lam C w.1 later
        w.2 decode o t plans (hPlans log w hReal) side X marks a right trailing hFit hSmall (zeroState P.n) hStart hNorm
        hReal hTime hClock (hPrior w.1)
    unfold read
    rw [dif_pos h]
    simp only [show h.choose = w from rfl,hCut,Y,hBranch]
    cases score
    · simp
    · simp only [if_true]
      exact cvqcPrivate4_sourcePauliWeightedSum weight scale majority (nativeSourceMinorityPauliSign U) branch
  · have hZero (q : Fin t → Fin 4) : physical q pick marks hFull modes hMarked path hKeep s a log ρ = 0 := by
      unfold physical protocolNativePristinePhysicalSourceBranch
      dsimp only
      split <;> rfl
    have hRead : read log ρ = 0 := dif_neg h
    rw [hRead]
    simp only [Y,hZero,mul_zero,Finset.sum_const_zero,star_zero,ite_self]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineMarkedAmplitude


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 17000
set_option maxRecDepth 11100
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass TriorthogonalCCZ
open scoped Classical

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

private abbrev cvqcPrivate5_SourceFamily (K : ℕ) := Σ marks : Finset (Fin K), ↥marks → SourceDefectFamily

/-- Transport the public marked support and its defect choices to the
grid of the current original verifier setup. -/
def nativeSourceCastFamily {K K' : ℕ} (h : K = K') (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
    Σ marks : Finset (Fin K'), ↥marks → SourceDefectFamily :=
  h ▸ (⟨T,f⟩ : cvqcPrivate5_SourceFamily K)

private theorem cvqcPrivate5_sum_sourceFamily_cast {K K' : ℕ} (h : K = K') (j : ℕ)
    (value : cvqcPrivate5_SourceFamily K' → ℂ) :
    (∑ T ∈ (Finset.univ : Finset (Fin K')).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, (((∏ i : ↥T, sourceDefectCoefficient (f i)) : ℝ) : ℂ) * value ⟨T,f⟩) =
    ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
      (((∏ i : ↥T, sourceDefectCoefficient (f i)) : ℝ) : ℂ) * value (nativeSourceCastFamily h T f) := by
  subst K'
  rfl

private noncomputable def cvqcPrivate5_sourceFamilyReadout {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (read : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → ℂ) (M : cvqcPrivate5_SourceFamily p.modes.length) : ℂ :=
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let w := (Fintype.card B : ℝ)⁻¹
  w • ∑ setup : B,
    nativeSourceCanonicalPristineLowReadout P p N hK setup cipher reference anchor (256*(p.defect : ℝ))
      M.1 M.2 (fun _ _ _ _ _ _ _ _ _ => read)

private theorem cvqcPrivate5_sourceFamilyReadout_reindex {S : QFHEScheme} {K d : ℕ}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (read : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → ℂ)
    (hPublic : K = p.modes.length) (hDefect : p.defect = d) :
    protocolNativePristineLowAmplitude P p N hK reference anchor cipher read =
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (((∏ i : ↥T, sourceDefectCoefficient (f i)) : ℝ) : ℂ) *
          cvqcPrivate5_sourceFamilyReadout P p N hK reference anchor cipher read (nativeSourceCastFamily hPublic T f) := by
  subst d
  unfold protocolNativePristineLowAmplitude
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [Complex.real_smul]
  simpa only [cvqcPrivate5_sourceFamilyReadout,Complex.real_smul] using
    cvqcPrivate5_sum_sourceFamily_cast hPublic j (cvqcPrivate5_sourceFamilyReadout P p N hK reference anchor cipher read)

/-- One marked component of the original signed source tail, indexed by
the common public grid so its support can be fixed while averaging all
private preparation tapes. -/
noncomputable def protocolNativePristineTailMarkedAmplitude (S : QFHEScheme) (b : ℕ)
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) : ℂ :=
  let x := commonInput lam C
  let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  let plans := protocolRosterPlansFromTape lam C (offset x).length base
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  letI : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  let hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
  let hK := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let decode (s : Str) := nativeOutputWord width (some s)
  cvqcPrivate5_sourceFamilyReadout (S := S) P p N h.2.2.2.2 reference (fun _ => 0) (fun _ => default)
    (fun log ρ => if ha : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
      let w := ha.choose
      ∑ o, (weight o : ℂ) * protocolNativeTargetCutOutput front prior V P lam C w.1 (2*N) w.2 decode ρ o
      else 0) (nativeSourceCastFamily hK T f)

/-- Replace the original readout of one public marked family on its
actual low-minority paths. The private-tape source chart and the
specific chronological checked log remain available to each branch. -/
theorem protocolNativePristineTailMarkedAmplitude_branchwise
    (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) :
    let x := commonInput lam C
    let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
    let hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
    let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
    let hK := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
    let marks := nativeSourceCastFamily hK T f
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let B := Fin N → NativeSourceSetupWithoutTags p.bits
    let decode (s : Str) := nativeOutputWord width (some s)
    let read (log : RSPAttemptLog) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :=
      if hh : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
        let w := hh.choose
        ∑ o, (weight o : ℂ) * protocolNativeTargetCutOutput front prior V P lam C w.1 (2*N) w.2 decode ρ o
      else 0
    ∀ (branch : B → NativeSourceCanonicalBranchReader (S := S) P p N ℂ),
      (∀ (setup : B) (pick : ℕ → Bool) (T₀ : Finset (RSPTagVertex p.side))
        (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
        (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
        (hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ T₀)
        (path : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) modes)
        (hKeep : p.side*p.side ≤ (path.log (p.side*p.side)).retained.length)
        (s : Fin (p.side*p.side) → Bool) (a : Fin (NativeSourceCheckedCount p.side T₀) → RSPTagPairLabel),
        (tagMinority T₀ (nativeSourceCopiedOrientation (r := p.side) T₀ s) : ℝ) < 256*(p.defect : ℝ) →
        let log := (path.log (p.side*p.side)).withCheckedTags p.side T₀ a
        let ρ := NativeSourceLowFixedPath.canonicalOrientationDensity path hFull hKeep T₀ s a
        read log ρ = branch setup pick T₀ hFull modes hMarked path hKeep s a log ρ) →
    protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width later weight T f =
      ((Fintype.card B : ℝ)⁻¹) • ∑ setup : B,
        nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 setup (fun _ => default)
          reference (fun _ => 0) (256*(p.defect : ℝ)) marks.1 marks.2 (branch setup) := by
  intro x base plans p h side hGeo hs hK marks N B decode read branch agree
  unfold protocolNativePristineTailMarkedAmplitude cvqcPrivate5_sourceFamilyReadout
  dsimp only
  apply congrArg ((((Fintype.card B : ℝ)⁻¹)) • ·)
  refine Finset.sum_congr rfl fun setup _ => ?_
  exact nativeSourceCanonicalPristineLowReadout_congr_density P p N h.2.2.2.2 setup (fun _ => default)
    reference (fun _ => 0) (256*(p.defect : ℝ)) marks.1 marks.2
    (fun _ _ _ _ _ _ _ _ _ => read) (branch setup) (agree setup)

/-- One original public marked term equals the physical Pauli sum on
the selected source setup, with exact majority, proposed answers and
minority signs. Each term uses the original verifier's accepted output. -/
theorem protocolNativePristineTailMarkedAmplitude_pauliReadout
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) (later : Str)
    (weight : Qubits width → ℝ)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) :
    let x := commonInput lam C
    let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
    let hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
    let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
    let hK := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
    let hSize : mbqcPlanVertices plans ≤ p.side*p.side := by
      have hVertices : mbqcPlanVertices plans = mbqcVertexCount (protocolPreparationGeometry lam C) :=
        congrArg mbqcVertexCount hGeo
      rw [← hs,hVertices]
      exact protocolPreparationPublic_fits lam C
    let marks := nativeSourceCastFamily hK T f
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let t : ℕ := 256*p.defect
    let B := Fin N → NativeSourceSetupWithoutTags p.bits
    let decode (s : Str) := nativeOutputWord width (some s)
    let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hSize later decode weight t
    let majority := nativeSourceCanonicalMajority (S := S) P p N
    let answers := nativeSourceCanonicalMarkedAnswers (S := S) P p N h.2.2.2.2 marks.1
    let phase (T₀ : Finset (RSPTagVertex p.side)) (s : Fin (p.side*p.side) → Bool) :=
      nativeSourceMinorityPauliSign (nativeSourceMinoritySites p.side T₀ (nativeSourceCopiedOrientation T₀ s))
    let scale : ℝ := 2^t/(4 : ℝ)^t
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    (protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width later weight T f).re =
      (Fintype.card B : ℝ)⁻¹ * ∑ setup : B, scale * ∑ b : Bool, ∑ q : Fin t → Fin 4,
        ∑ word : ↥marks.1 → Qubits 9, ∑ neg : Bool, (if neg then -1 else 1) *
          (nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 setup (fun _ => default) reference (fun _ => 0)
            t marks.1 marks.2 (fun pick T₀ hFull modes hMarked path hKeep s a log ρ =>
              if (majority pick T₀ hFull modes hMarked path hKeep s a log ρ,
                  answers pick T₀ hFull modes hMarked path hKeep s a log ρ, decide (phase T₀ s q = -1)) = (b,word,neg)
              then physical q pick T₀ hFull modes hMarked path hKeep s a log ρ else 0)).re := by
  intro x base plans p h side hGeo hs hK hSize marks N t B decode physical majority answers phase scale hTime hClock hPrior
  let read : NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
    fun pick T₀ hFull modes hMarked path hKeep s a log ρ =>
      let Y := (scale : ℂ)*∑ q, phase T₀ s q*physical q pick T₀ hFull modes hMarked path hKeep s a log ρ
      if majority pick T₀ hFull modes hMarked path hKeep s a log ρ then star Y else Y
  have hPlans (log : RSPAttemptLog) (w : Str × Transcript) (hReal :
      ProtocolSourceLogRealized S p (V.msgBound x) later log w) :
      plans = protocolRosterPlansFromTape lam C (offset x).length w.1 :=
    (protocolNativePristineSourceRealized_plans (V := V) hFront lam C later log w hReal).1
  have hEntry := protocolNativePristinePhysicalSourceBranch_amplitude hFront hSuffix hCap hAcceptFront hNext P lam C
    plans later decode weight t hPlans hTime hClock hPrior side hSize
  have hMarkedRead := protocolNativePristineTailMarkedAmplitude_branchwise S b front prior V suffix offset family lam C P
    reference width later weight T f (fun _ : B => read) (by
      intro _ pick T₀ hFull modes hMarked path hKeep s a hSmall
      have hSmall' : tagMinority T₀ (nativeSourceCopiedOrientation T₀ s) < t := by exact_mod_cast hSmall
      exact hEntry pick T₀ hFull modes hMarked path hKeep s a hSmall'.le)
  have hCast : (t : ℝ) = 256*(p.defect : ℝ) := by simp [t,Nat.cast_mul]
  rw [hMarkedRead,Complex.smul_re,Complex.re_sum]
  simp only [smul_eq_mul]
  apply congrArg (((Fintype.card B : ℝ)⁻¹) * ·)
  refine Finset.sum_congr rfl fun setup _ => ?_
  have hSectors := nativeSourceCanonicalPristineLowReadout_pauliSectors P p N h.2.2.2.2 setup (fun _ => default)
    reference (fun _ => 0) t marks.1 marks.2 physical
  have hLow : nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 setup (fun _ => default)
      reference (fun _ => 0) (256*(p.defect : ℝ)) marks.1 marks.2 read =
      nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 setup (fun _ => default)
        reference (fun _ => 0) t marks.1 marks.2 read := (congrArg (fun η : ℝ =>
          nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 setup (fun _ => default)
            reference (fun _ => 0) η marks.1 marks.2 read) hCast).symm
  exact (congrArg Complex.re hLow).trans hSectors

/-- The signed original tail uses exactly the public support sizes and
the original defect coefficients on every private preparation tape. -/
theorem protocolNativePristineTailAmplitude_marked
    (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ) :
    let μ := protocolScale lam C.encode.length
    let pu := protocolPreparationPublicSetup lam C
    let K := pu.side*pu.side
    protocolNativePristineTailAmplitude S b front prior V suffix offset family lam C P reference width later weight =
      ∑ j ∈ Finset.range (8*μ), ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (((∏ i : ↥T, sourceDefectCoefficient (f i)) : ℝ) : ℂ) *
          protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width later weight T f := by
  intro μ pu K
  let x := commonInput lam C
  let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  let plans := protocolRosterPlansFromTape lam C (offset x).length base
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  let hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
  let hK : K = p.modes.length := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let decode (s : Str) := nativeOutputWord width (some s)
  let read (log : RSPAttemptLog) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :=
    if ha : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
      let w := ha.choose
      ∑ o, (weight o : ℂ) * protocolNativeTargetCutOutput front prior V P lam C w.1 (2*N) w.2 decode ρ o
    else 0
  have hD : p.defect = 8*μ := by
    unfold p protocolPreparationFrontSetup
    rfl
  unfold protocolNativePristineTailAmplitude protocolNativePristineTailMarkedAmplitude
  exact cvqcPrivate5_sourceFamilyReadout_reindex P p N h.2.2.2.2 reference (fun _ => 0) (fun _ => default) read hK hD


/-- The original ranked preparation coins are independent of the public
marked-family index, so each marked component can average all literal
keys, masks, exact choices and permutations within its own summand. -/
theorem protocolNativePristineRankAmplitude_marked
    (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) (o : Qubits width) :
    let μ := protocolScale lam C.encode.length
    let pu := protocolPreparationPublicSetup lam C
    let K := pu.side*pu.side
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    let bits := protocolCoinPrecision μ
    let slots := protocolPreparationCoinSlots lam C
    let Coins := Qubits (4*vertices) × Qubits vertices × PreparationExactCoins slots × PreparationPermutations slots
    let α := ((2 : ℝ)^(4*vertices))⁻¹ * ((2 : ℝ)^vertices)⁻¹ *
      (Fintype.card (PreparationExactCoins slots) : ℝ)⁻¹ * (Fintype.card (PreparationPermutations slots) : ℝ)⁻¹
    let tape (u : Coins) := List.ofFn u.1++List.ofFn u.2.1++List.ofFn (encodePreparationCoins slots bits u.2.2.1 u.2.2.2)
    let weight (i : Qubits width) : ℝ := if i = o then 1 else 0
    protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference width o =
      ∑ j ∈ Finset.range (8*μ), ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (((∏ i : ↥T, sourceDefectCoefficient (f i)) : ℝ) : ℂ) *
          ((α : ℂ) * ∑ u : Coins,
            protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width
              (tape u) weight T f) := by
  intro μ pu K vertices bits slots Coins α tape weight
  let tail (u : Coins) := protocolNativePristineTailAmplitude S b front prior V suffix offset family lam C P reference width
    (tape u) weight
  let part (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (u : Coins) :=
    protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width (tape u) weight T f
  let coeff (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) : ℂ := (∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ)
  have hSum : protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference width o =
      (α : ℂ) * ∑ u : Coins, tail u := by
    unfold protocolNativePristineRankAmplitude
    simp only [Coins,Fintype.sum_prod_type,Complex.real_smul]
    rfl
  rw [hSum]
  have hTail (u : Coins) : tail u = ∑ j ∈ Finset.range (8*μ),
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily, coeff T f * part T f u :=
    protocolNativePristineTailAmplitude_marked S b front prior V suffix offset family lam C P reference width (tape u) weight
  simp only [hTail]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Coins)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset Coins)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset Coins)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  change (α : ℂ) * (∑ u : Coins, coeff T f * part T f u) = coeff T f * ((α : ℂ) * ∑ u : Coins, part T f u)
  rw [← Finset.mul_sum,mul_left_comm]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineMarkedRosterAverage


set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 13900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

attribute [local irreducible] protocolNativePristineRankAmplitude protocolNativePristineTailMarkedAmplitude
  protocolPreparationGeometry protocolPreparationCoinSlots protocolPreparationPublicSetup protocolCoinPrecision protocolScale

/-- In each original marked term, fix the independent authenticated
roster first. The remaining literal graph coins are the original
uniform table of four-bit pads and the original uniform edge masks. -/
theorem protocolNativePristineRankAmplitude_markedRosterFirst
    (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) (o : Qubits width) :
    let μ := protocolScale lam C.encode.length
    let pu := protocolPreparationPublicSetup lam C
    let K := pu.side*pu.side
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    let bits := protocolCoinPrecision μ
    let slots := protocolPreparationCoinSlots lam C
    let Roster := PreparationExactCoins slots × PreparationPermutations slots
    let Pad := Fin vertices → Qubits 4
    let Mask := Qubits vertices
    let tape (u : Roster) (pad : Pad) (mask : Mask) :=
      List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++List.ofFn (encodePreparationCoins slots bits u.1 u.2)
    let weight (i : Qubits width) : ℝ := if i = o then 1 else 0
    protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference width o =
      ∑ j ∈ Finset.range (8*μ), ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (((∏ i : ↥T, sourceDefectCoefficient (f i)) : ℝ) : ℂ) *
          ((Fintype.card Roster : ℂ)⁻¹ • ∑ u : Roster,
            (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad,
              (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask,
                protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width
                  (tape u pad mask) weight T f) := by
  intro μ pu K vertices bits slots Roster Pad Mask tape weight
  let Coins := Qubits (4*vertices) × Qubits vertices × PreparationExactCoins slots × PreparationPermutations slots
  let α : ℝ := ((2 : ℝ)^(4*vertices))⁻¹ * ((2 : ℝ)^vertices)⁻¹ *
    (Fintype.card (PreparationExactCoins slots) : ℝ)⁻¹ * (Fintype.card (PreparationPermutations slots) : ℝ)⁻¹
  let literal (u : Coins) := List.ofFn u.1++List.ofFn u.2.1++List.ofFn (encodePreparationCoins slots bits u.2.2.1 u.2.2.2)
  let E₀ : Coins ≃ Roster × Qubits (4*vertices) × Mask :=
    ⟨fun u => (u.2.2,u.1,u.2.1),fun u => (u.2.1,u.2.2,u.1),fun _ => rfl,fun _ => rfl⟩
  let E : Coins ≃ Roster × Pad × Mask :=
    E₀.trans ((Equiv.refl Roster).prodCongr ((originalRSPGraphSeedWordEquiv vertices).symm.prodCongr (Equiv.refl Mask)))
  have hTape (u : Roster × Pad × Mask) : literal (E.symm u) = tape u.1 u.2.1 u.2.2 := rfl
  have hSize (n : ℕ) : Fintype.card (Qubits n) = 2^n := by
    simp only [Qubits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have hPad : Fintype.card Pad = 2^(4*vertices) :=
    (Fintype.card_congr (originalRSPGraphSeedWordEquiv vertices)).trans (hSize _)
  have hScale : (α : ℂ) = (Fintype.card Roster : ℂ)⁻¹ * ((Fintype.card Pad : ℂ)⁻¹ * (Fintype.card Mask : ℂ)⁻¹) := by
    simp only [α,Roster,Mask,Fintype.card_prod,hPad,hSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_ofNat,Complex.ofReal_pow,Complex.ofReal_natCast,mul_inv_rev]
    ring
  rw [protocolNativePristineRankAmplitude_marked]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun f _ => ?_
  let pay (later : Str) := protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference
    width later weight T f
  have hSum : (∑ u : Coins, pay (literal u)) = ∑ u : Roster × Pad × Mask, pay (tape u.1 u.2.1 u.2.2) := by
    simpa only [Function.comp_def,hTape] using (E.symm.sum_comp (fun u : Coins => pay (literal u))).symm
  change _ * ((α : ℂ) * ∑ u : Coins, pay (literal u)) = _ *
    ((Fintype.card Roster : ℂ)⁻¹ • ∑ u : Roster, (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad,
      (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask, pay (tape u pad mask))
  rw [hSum,hScale]
  simp only [Fintype.sum_prod_type,smul_eq_mul,← Finset.mul_sum,mul_assoc]
  apply congrArg (fun value : ℂ => ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) *
    ((Fintype.card Roster : ℂ)⁻¹ * ((Fintype.card Pad : ℂ)⁻¹ * ((Fintype.card Mask : ℂ)⁻¹ * value))))
  exact Finset.sum_congr (by ext u; simp) (fun u _ =>
    Finset.sum_congr (by ext pad; simp) (fun pad _ => Finset.sum_congr (by ext mask; simp) (fun _ _ => rfl)))

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineMarkedSectors


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass TriorthogonalCCZ
open scoped Classical

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape
  protocolNativePristineTailMarkedAmplitude protocolNativePristinePhysicalSourceBranch
  protocolNativeSourceCoinWidth protocolPreparationPublicSetup protocolPreparationGeometry protocolScale commonInput TargetCircuit.encode

private abbrev cvqcPrivate7_SourceFamily (K : ℕ) := Σ marks : Finset (Fin K), ↥marks → SourceDefectFamily

/-- Carry the proposed raw reply word along the original marked grid
transport. -/
def nativeSourceCastFamilyReply {K K' : ℕ} (h : K = K') (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
    (↥T → Qubits 9) ≃ (↥(nativeSourceCastFamily h T f).1 → Qubits 9) := by
  subst K'
  exact Equiv.refl _

/-- Restrict the canonical raw source reader to one original majority,
marked reply word and minority Pauli sign. -/
noncomputable def nativeSourcePristineMarkedSectorBranch {S : QFHEScheme} (P : Prover) (p : RSPPublicSetup) [NeZero p.side]
    (N : ℕ) (hK : p.modes.length = p.side*p.side) (marks : Finset (Fin p.modes.length))
    {t : ℕ} (q : Fin t → Fin 4)
    (physical : NativeSourceCanonicalBranchReader (S := S) P p N ℂ)
    (majority : Bool) (word : ↥marks → Qubits 9) (neg : Bool) : NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
  fun pick T₀ hFull modes hMarked path hKeep s a log ρ =>
    let side := nativeSourceCanonicalMajority (S := S) P p N
    let answers := nativeSourceCanonicalMarkedAnswers (S := S) P p N hK marks
    let phase := nativeSourceMinorityPauliSign
      (nativeSourceMinoritySites p.side T₀ (nativeSourceCopiedOrientation T₀ s)) q
    let record : Bool × (↥marks → Qubits 9) × Bool :=
      (side pick T₀ hFull modes hMarked path hKeep s a log ρ,
        answers pick T₀ hFull modes hMarked path hKeep s a log ρ,decide (phase = -1))
    if record = (majority,word,neg) then physical pick T₀ hFull modes hMarked path hKeep s a log ρ else 0

/-- Read one original marked source sector with the compiled plans
specified by the physical roster. -/
noncomputable def protocolNativePristineMarkedSectorForPlans (S : QFHEScheme) (b : ℕ)
    (front prior V : ClassicalVerifier) (suffix : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (plans : List MBQCCopyPlan) (hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C)
    (later : Str) (weight : Qubits width → ℝ)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (t : ℕ) (majority : Bool) (q : Fin t → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) : ℂ :=
  let x := commonInput lam C
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
  let K := (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
  let hK : K = p.modes.length := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
  let hSize : mbqcPlanVertices plans ≤ p.side*p.side := by
    have hVertices : mbqcPlanVertices plans = mbqcVertexCount (protocolPreparationGeometry lam C) :=
      congrArg mbqcVertexCount hGeo
    rw [← hs,hVertices]
    exact protocolPreparationPublic_fits lam C
  let marks : cvqcPrivate7_SourceFamily p.modes.length := nativeSourceCastFamily hK T f
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let decode (s : Str) := nativeOutputWord width (some s)
  let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hSize later decode weight t
  let actualWord : ↥marks.1 → Qubits 9 := nativeSourceCastFamilyReply (K := K) (K' := p.modes.length) hK T f word
  let read := nativeSourcePristineMarkedSectorBranch (S := S) P p N h.2.2.2.2 marks.1 q (physical q) majority actualWord neg
  (Fintype.card B : ℝ)⁻¹ • ∑ setup : B,
    nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 setup (fun _ => default) reference (fun _ => 0)
      t marks.1 marks.2 read

/-- A single actual marked source sector before combining the original
minority signs. Its first-reply classification and verifier readout
are exactly those of the original raw source records. -/
noncomputable def protocolNativePristineTailMarkedSector (S : QFHEScheme) (b : ℕ)
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (t : ℕ) (majority : Bool) (q : Fin t → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) : ℂ :=
  let boundary := (offset (commonInput lam C)).length
  let tape := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  protocolNativePristineMarkedSectorForPlans S b front prior V suffix family lam C P reference width
    (protocolRosterPlansFromTape lam C boundary tape) (protocolRosterPlansFromTape_geometry lam C boundary tape)
    later weight T f t majority q word neg

private theorem cvqcPrivate7_markedSector_read_real {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (w scale : ℝ) (read : A → B → C → D → Bool → ℂ) :
    w * (∑ u, scale * ∑ b, ∑ q, ∑ word, ∑ neg : Bool, (if neg then (-1 : ℝ) else 1) * (read u b q word neg).re) =
    (scale • ∑ b, ∑ q, ∑ word, ∑ neg : Bool,
      (if neg then (-1 : ℂ) else 1) • (w • ∑ u, read u b q word neg)).re := by
  have hSign (b : Bool) (z : ℂ) : ((if b then (-1 : ℂ) else 1) • z).re = (if b then (-1 : ℝ) else 1) * z.re := by
    cases b <;> simp [smul_eq_mul]
  simp only [Complex.smul_re,Complex.re_sum,hSign]
  simp only [smul_eq_mul,Finset.mul_sum]
  let value (u : A) (b : B) (q : C) (word : D) (neg : Bool) :=
    w*(scale*((if neg then (-1 : ℝ) else 1)*(read u b q word neg).re))
  calc
    _ = ∑ u : A, ∑ b : B, ∑ q : C, ∑ word : D, ∑ neg : Bool, value u b q word neg := rfl
    _ = ∑ b : B, ∑ q : C, ∑ word : D, ∑ neg : Bool, ∑ u : A, value u b q word neg := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
      refine Finset.sum_congr rfl fun word _ => ?_
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun word _ =>
        Finset.sum_congr rfl fun neg _ => Finset.sum_congr rfl fun u _ => ?_
      unfold value
      ring

/-- The real original marked amplitude is the exact signed sum of its
physical majority and marked-reply sectors on the public source grid. -/
theorem protocolNativePristineTailMarkedAmplitude_re_sectors
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) (later : Str)
    (weight : Qubits width → ℝ)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) :
    let x := commonInput lam C
    let t : ℕ := 256*(8*protocolScale lam C.encode.length)
    let scale : ℝ := (2 : ℝ)^t/(4 : ℝ)^t
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    (protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width later weight T f).re =
      (scale • ∑ side : Bool, ∑ q : Fin t → Fin 4, ∑ word : ↥T → Qubits 9, ∑ neg : Bool,
        (if neg then (-1 : ℂ) else 1) • protocolNativePristineTailMarkedSector S b front prior V suffix offset family lam C P
          reference width later weight T f t side q word neg).re := by
  intro x t scale hTime hClock hPrior
  let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  let plans := protocolRosterPlansFromTape lam C (offset x).length base
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  have hT : 256*p.defect = t := by unfold p t protocolPreparationFrontSetup; rfl
  let sectorSum (k : ℕ) := (((2 : ℝ)^k/(4 : ℝ)^k) • ∑ side : Bool, ∑ q : Fin k → Fin 4, ∑ word : ↥T → Qubits 9,
    ∑ neg : Bool, (if neg then (-1 : ℂ) else 1) • protocolNativePristineTailMarkedSector S b front prior V suffix offset family
      lam C P reference width later weight T f k side q word neg).re
  change _ = sectorSum t
  rw [← hT]
  let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  let hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
  let hK := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
  let marks := nativeSourceCastFamily hK T f
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let Tapes := Fin (256*p.defect) → Fin 4
  let Words := ↥marks.1 → Qubits 9
  let wordEquiv : (↥T → Qubits 9) ≃ Words := nativeSourceCastFamilyReply hK T f
  have hPauli := protocolNativePristineTailMarkedAmplitude_pauliReadout hFront hSuffix hCap hAcceptFront hNext
    lam C P reference width later weight T f hTime hClock hPrior
  rw [hPauli]
  unfold sectorSum
  let part := protocolNativePristineTailMarkedSector S b front prior V suffix offset family lam C P reference width later weight T f (256*p.defect)
  let value (u : B) (side : Bool) (q : Tapes) (word : Words) (neg : Bool) :=
    let hSize : mbqcPlanVertices plans ≤ p.side*p.side := by
      have hVertices : mbqcPlanVertices plans = mbqcVertexCount (protocolPreparationGeometry lam C) :=
        congrArg mbqcVertexCount hGeo
      rw [← hs,hVertices]
      exact protocolPreparationPublic_fits lam C
    let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hSize later
      (fun s => nativeOutputWord width (some s)) weight (256*p.defect)
    nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 u (fun _ => default) reference (fun _ => 0)
      ((256*p.defect : ℕ) : ℝ) marks.1 marks.2
        (nativeSourcePristineMarkedSectorBranch P p N h.2.2.2.2 marks.1 q (physical q) side word neg)
  have hPart (side : Bool) (q : Tapes) (word : ↥T → Qubits 9) (neg : Bool) :
      part side q word neg = (Fintype.card B : ℝ)⁻¹ • ∑ u : B, value u side q (wordEquiv word) neg := by
    unfold part protocolNativePristineTailMarkedSector protocolNativePristineMarkedSectorForPlans value wordEquiv
    rfl
  change (Fintype.card B : ℝ)⁻¹ * ∑ u : B, ((2 : ℝ)^(256*p.defect)/(4 : ℝ)^(256*p.defect)) *
    ∑ side : Bool, ∑ q : Tapes, ∑ word : Words, ∑ neg : Bool,
      (if neg then (-1 : ℝ) else 1) * (value u side q word neg).re = _
  refine (cvqcPrivate7_markedSector_read_real (Fintype.card B : ℝ)⁻¹ ((2 : ℝ)^(256*p.defect)/(4 : ℝ)^(256*p.defect)) value).trans ?_
  apply congrArg Complex.re
  apply congrArg (((2 : ℝ)^(256*p.defect)/(4 : ℝ)^(256*p.defect)) • ·)
  refine Finset.sum_congr rfl fun side _ => Finset.sum_congr rfl fun q _ => ?_
  refine (wordEquiv.sum_comp (fun word => ∑ neg : Bool, (if neg then (-1 : ℂ) else 1) •
    ((Fintype.card B : ℝ)⁻¹ • ∑ u : B, value u side q word neg))).symm.trans ?_
  exact Finset.sum_congr rfl fun word _ => Finset.sum_congr rfl fun neg _ =>
    congrArg ((if neg then (-1 : ℂ) else 1) • ·) (hPart side q word neg).symm

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRosterCentered


set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 14400
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

attribute [local irreducible] protocolNativePristineRankAmplitude protocolNativePristineTailMarkedAmplitude
  protocolPreparationGeometry protocolPreparationCoinSlots protocolPreparationPublicSetup protocolCoinPrecision protocolScale

/-- Reduce the actual ranked output estimate to the physical sectors
of each fixed original authenticated roster. All private graph pads,
choices, permutations, and marked replies retain their original weights. -/
theorem protocolNativePristineRankAmplitude_centered_of_rosters
    (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (target : Qubits width → ℝ) (J M distance : ℕ) (h : ℝ) :
    let μ := protocolScale lam C.encode.length
    let pu := protocolPreparationPublicSetup lam C
    let K := pu.side*pu.side
    let d := 8*μ
    let t := 256*d
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    let bits := protocolCoinPrecision μ
    let slots := protocolPreparationCoinSlots lam C
    let Roster := PreparationExactCoins slots × PreparationPermutations slots
    let Pad := Fin vertices → Qubits 4
    let Mask := Qubits vertices
    let tape (u : Roster) (pad : Pad) (mask : Mask) :=
      List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++List.ofFn (encodePreparationCoins slots bits u.1 u.2)
    let scale : ℝ := (2 : ℝ)^t/(4 : ℝ)^t
    ∀ (sector : Roster → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (↥T → Qubits 9) → Bool → Qubits width → ℂ)
      (weight : (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (↥T → Qubits 9) → Bool → ℝ),
    let value (u : Roster) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (o : Qubits width) :=
      (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask,
        protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width
          (tape u pad mask) (fun i => if i = o then 1 else 0) T f
    let averaged (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin t → Fin 4)
        (answers : ↥T → Qubits 9) (sign : Bool) :=
      (Fintype.card Roster : ℂ)⁻¹ • ∑ u : Roster, sector u T f majority q answers sign
    (∀ u (T : Finset (Fin K)), T.card < d → ∀ f o, (value u T f o).re =
      (scale • ∑ majority : Bool, ∑ q : Fin t → Fin 4, ∑ answers : ↥T → Qubits 9, ∑ sign : Bool,
        (if sign then (-1 : ℂ) else 1) • sector u T f majority q answers sign o).re) →
    (∀ (T : Finset (Fin K)), T.card < d → ∀ f majority q answers,
      (∑ sign : Bool, weight T f majority q answers sign) ≤ (100 : ℝ)^T.card) →
    (∀ (T : Finset (Fin K)), T.card < d → ∀ f majority q answers sign,
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (averaged T f majority q answers sign)) ≤
        (4*(16 : ℝ)^d*nativeFactorizableError J M distance h)*weight T f majority q answers sign) →
    let Z := protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference width
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => ((Z o).re : ℂ))) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M distance h := by
  intro μ pu K d t vertices bits slots Roster Pad Mask tape scale sector weight value averaged hValue hWeight hOutput Z
  let coefficient (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) : ℝ := ∏ i : ↥T, sourceDefectCoefficient (f i)
  let term (u : Roster) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    ∑ majority : Bool, ∑ q : Fin t → Fin 4, ∑ answers : ↥T → Qubits 9, ∑ sign : Bool,
      (if sign then (-1 : ℂ) else 1) • sector u T f majority q answers sign
  let Y (u : Roster) : Qubits width → ℂ :=
    ∑ j ∈ Finset.range d, (scale : ℂ) • ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) • term u T f
  let a := (Fintype.card Roster : ℂ)⁻¹
  let ar := (Fintype.card Roster : ℝ)⁻¹
  have ha : a = (ar : ℂ) := by simp only [a,ar,Complex.ofReal_inv,Complex.ofReal_natCast]
  have hRank (o : Qubits width) : Z o = a • ∑ u : Roster,
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * value u T f o := by
    have h := protocolNativePristineRankAmplitude_markedRosterFirst S b front prior V suffix offset family lam C P reference width o
    change Z o = ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * (a • ∑ u : Roster, value u T f o) at h
    rw [h]
    simp only [smul_eq_mul,mul_left_comm (coefficient _ _ : ℂ) a,← Finset.mul_sum]
    congr 1
    have hF (T : Finset (Fin K)) :
        (∑ f : ↥T → SourceDefectFamily, ∑ u : Roster, (coefficient T f : ℂ) * value u T f o) =
        ∑ u : Roster, ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * value u T f o := Finset.sum_comm
    have hT (j : ℕ) :
        (∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ u : Roster,
          ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * value u T f o) =
        ∑ u : Roster, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
          ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * value u T f o := Finset.sum_comm
    simp only [Finset.mul_sum,hF,hT]
    exact Finset.sum_comm
  have hY (u : Roster) (o : Qubits width) :
      (∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * value u T f o).re = (Y u o).re := by
    simp only [Y,Finset.smul_sum,Finset.sum_apply,Pi.smul_apply,Complex.re_sum,← Complex.real_smul,
      Complex.smul_re,smul_eq_mul]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl fun f _ => ?_
    have hCard : T.card < d := (Finset.mem_powersetCard.mp hT).2.symm ▸ Finset.mem_range.mp hj
    have hHere := hValue u T hCard f o
    simp only [term,Complex.re_sum,Complex.smul_re,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hHere ⊢
    rw [hHere]
    ring
  have hActual : (fun o => ((Z o).re : ℂ)) = a • ∑ u : Roster, fun o => ((Y u o).re : ℂ) := by
    funext o
    rw [hRank,ha]
    change (( (ar • ∑ u : Roster, ∑ j ∈ Finset.range d,
        ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
          ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * value u T f o).re : ℝ) : ℂ) = _
    rw [Complex.smul_re,Complex.re_sum]
    simp only [hY,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_sum]
  let combined : Qubits width → ℂ :=
    ∑ j ∈ Finset.range d, (scale : ℂ) • ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) • ∑ majority : Bool, ∑ q : Fin t → Fin 4,
        ∑ answers : ↥T → Qubits 9, ∑ sign : Bool, (if sign then (-1 : ℂ) else 1) • averaged T f majority q answers sign
  have hCombine : a • (∑ u : Roster, Y u) = combined := by
    simp only [Y,combined,term,averaged,Finset.smul_sum,smul_smul]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Roster))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun majority _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun answers _ =>
        Finset.sum_congr rfl fun sign _ => Finset.sum_congr rfl fun u _ => ?_
    apply congrArg (· • sector u T f majority q answers sign)
    change a*((scale : ℂ)*_) = (scale : ℂ)*_
    ring
  have hMean : (a • ∑ u : Roster, fun o => ((Y u o).re : ℂ)) = fun o => ((combined o).re : ℂ) := by
    rw [← hCombine,ha]
    funext o
    simp only [Pi.smul_apply,Finset.sum_apply,← Complex.real_smul,Complex.smul_re,Complex.re_sum,smul_eq_mul,
      Complex.ofReal_mul,Complex.ofReal_sum]
  rw [hActual,hMean]
  exact nativePhysicalCanonicalMarkedAnswersCentered_le K d t J M distance h target averaged weight hWeight hOutput

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphReferenceCell


set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14300

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel MarkedSourcePrepass NativeFixedTranscript
open RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

private abbrev cvqcPrivate9_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev cvqcPrivate9_Ticket := (Qubits 2 × Bool) × Qubits 4

/-- A passing original source cell supplies one complete family of
physical graph witnesses with the authenticated roster of the reference
tape. Every compatible reticketing has an original realization and can
use the reader of its exact seed, including if the caller chooses a
different realization of the same log and post-source tape. -/
theorem protocolNativeGraphSourceBellReadout_referenceCell {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P₀ : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let after := referenceTape.drop boundary
    let read (P : Prover) (w : Str × Transcript) (log : RSPAttemptLog) (seed : cvqcPrivate9_Seed plans) (o : O)
        (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
        (aux : Matrix R R ℂ) (F G : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :=
      let next := retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape w.1 bits m)) (mbqcMaskTape w.1 bits m) front x
      protocolNativeGraphSourceBellReadout front prior V P lam C w.1 (2*N) p.side w.2 log decode o plans next seed E ψ φ U aux F G
    ∀ (_A : RSPPreparedSourceAdvice S p.security p.depth cap) (_hCode : p.evalCode = sourceCircuit.code)
      {packetSize data gates reports : ℕ} (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (marks : Finset (RSPTagVertex p.side)) (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel)
      (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let coins := rspSourceSectionCoins setup cipher
    let pick := rspIndexedChoice p.calibration K p.defect coins
    let windows := rspSourceKeepWindows pick K N
    ∀ {defects : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P₀ S p.security p.depth windows defects)
      (hSlots : m ≤ windows.before.length) (_hFull : windows.before.length = p.side*p.side),
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let priorLog := (path.log K).withCheckedTags p.side marks tags
    path.request = rspIndexedRequest p.calibration p.defect p.modes coins →
    path.decode = sourceFirstDecoder p.evalCode → rspAttemptChecks p.calibration p.defect K (path.log K) = true →
    ∃ (representativeLog : cvqcPrivate9_Seed plans → RSPAttemptLog) (representative : cvqcPrivate9_Seed plans → Str × Transcript),
      (∀ seed, ProtocolSourceLogRealized S p cap ((representative seed).1.drop bits) (representativeLog seed) (representative seed) ∧
        (representative seed).1.drop boundary = after ∧
        protocolRosterPlansFromTape lam C boundary (representative seed).1 = plans ∧
        originalRSPGraphSeed plans (representativeLog seed) (representative seed).1 bits = seed ∧
        K ≤ (representativeLog seed).retained.length ∧ rspAttemptChecks p.calibration p.defect K (representativeLog seed) = true ∧
        rspVerifierTagMessage p.side (representativeLog seed) = rspVerifierTagMessage p.side priorLog ∧
        ∀ raw, rspTagReplyAccepted p.side (representativeLog seed) raw = rspTagReplyAccepted p.side priorLog raw) ∧
      ∀ (tickets : Fin m → cvqcPrivate9_Ticket) (unused : Fin windows.before.length → Bool) (mask : Fin m → Bool),
      let request := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site tickets coins)
      let answer (i : Fin windows.before.length) := if hi : i.val < m then (tickets ⟨i.val,hi⟩).1.2 else unused i
      let path' := path.withFreshLabels request (path.computationReplies answer)
      let log := (path'.log K).withCheckedTags p.side marks tags
      let later := List.ofFn (originalRSPGraphSeedWord (fun j => (tickets j).2))++List.ofFn mask++after
      let seed := ((nativeSourceComputationKeyTableRegroup mode tickets).1,mask)
      (∀ j : Fin m, let i := j.castLE hSlots; (defects i).isSome = true →
        nativeSourceLowActiveKeptLabel (defects i) (path.raw i).2 0 = (tickets j).1.2) →
      (∃ actual, ProtocolSourceLogRealized S p cap later log actual) ∧
      ∀ actual, ProtocolSourceLogRealized S p cap later log actual →
      ∀ (P : Prover) (o : O) (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
        (aux : Matrix R R ℂ) (F G : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ),
      read P actual log (originalRSPGraphSeed plans log actual.1 bits) o E ψ φ U aux F G =
        read P (representative seed) (representativeLog seed) seed o E ψ φ U aux F G := by
  intro x boundary plans p inst K N bits m cap after read A hCode packetSize data gates reports hPackets hReport hNine
    marks tags setupCoins cipher coins pick windows defects path hSlots hFull hFit site mode priorLog hRequest hDecode hScore
  let _ : NeZero p.side := inst
  have hMode : K = p.side*p.side := (protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.2
  have hPrior : rspAttemptChecks p.calibration p.defect K priorLog = true := by
    unfold priorLog
    rw [RSPAttemptLog.withCheckedTags_score]
    exact hScore
  have hBoundary : boundary = bits+(4*m+m) := by
    have hOffset : offset x = unary (rspFrontPreparationOffset S p plans) := (hFront lam C referenceTape).2.2.2.2.1
    have h := (congrArg List.length hOffset).trans List.length_replicate
    change boundary = bits+4*m+m at h
    exact h.trans (Nat.add_assoc ..)
  obtain ⟨representativeLog,representative,hFamily⟩ := path.originalGraphSeedFamily p P₀ cap A hCode hPackets hReport hNine
    plans after marks tags setupCoins cipher hRequest hDecode hSlots hFull.ge hScore
  refine ⟨representativeLog,representative,?_,?_⟩
  · intro seed
    obtain ⟨hReal,hAfter,hSeed,hKeep,hScore,hMessage,hReplies⟩ := hFamily seed
    have hDrop : (representative seed).1.drop boundary = after := hBoundary.symm ▸ hAfter
    have hPlans : protocolRosterPlansFromTape lam C boundary (representative seed).1 = plans :=
      protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary (representative seed).1 referenceTape le_rfl hDrop
    exact ⟨hReal,hDrop,hPlans,hSeed,hKeep,hScore,hMessage,hReplies⟩
  · intro tickets unused mask request answer path' log later seed hCompatible
    have hOpened := path.graphTickets_realized p P₀ cap A hCode hPackets hReport hNine plans after marks tags
      setupCoins cipher hSlots hFull tickets unused mask hMode hRequest hDecode hCompatible
    have hData := hOpened
    obtain ⟨opened,hOpen,hAfter,_,_,_,_,_⟩ := hData
    refine ⟨⟨opened,hOpen⟩,?_⟩
    intro actual hActual P o E ψ φ U aux F G
    have hTail : actual.1.drop bits = opened.1.drop bits := hActual.2.1.trans hOpen.2.1.symm
    have hDrop : actual.1.drop boundary = after := by
      rw [hBoundary,← List.drop_drop,hTail,List.drop_drop,hAfter]
    have hPlans : plans = protocolRosterPlansFromTape lam C boundary actual.1 :=
      (protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary actual.1 referenceTape le_rfl hDrop).symm
    exact protocolNativeGraphSourceBellReadout_ticketRepresentative hFront hAuth hLayout hRun hFour hCCZ hTarget
      hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode o actual later after log priorLog plans hPlans
      seed representative representativeLog E ψ φ U aux F G hActual hOpened hFamily hPrior

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePauliEntry


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation RSPMBQCSharedReplay
open scoped Matrix Kronecker Classical

attribute [local irreducible] protocolNativeGraphSourceBellReadout commonInput

private abbrev cvqcPrivate10_Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)

private theorem cvqcPrivate10_matrixOne_classical {A : Type*} (d : DecidableEq A) :
    @OfNat.ofNat (Matrix A A ℂ) 1 (@One.toOfNat1 _ (@Matrix.one A ℂ d _ _)) =
      @OfNat.ofNat (Matrix A A ℂ) 1 (@One.toOfNat1 _ (@Matrix.one A ℂ (fun a b => Classical.propDecidable (a = b)) _ _)) :=
  congrArg (fun d' : DecidableEq A => @OfNat.ofNat (Matrix A A ℂ) 1 (@One.toOfNat1 _ (@Matrix.one A ℂ d' _ _)))
    (Subsingleton.elim _ _)

/-- The actual Pauli readout uses the normalized original ciphertext
entry on each arm. The prescribed graph vector and the unused source
spectator keep their physical positions in either majority sector. -/
theorem protocolNativeGraphSourcePhysicalPauliReadout_entry {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L r t : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (stop bits : ℕ) (history : Transcript) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (X : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
    (hSmall : tagMinority marks (X.orientation marks) ≤ t) (ψ₀ : QState P.n)
    (conjugate : Bool) (q : Fin t → Fin 4) :
    let x := commonInput lam C
    let m := mbqcPlanVertices plans
    let R := Qubits (r*r-m) × cvqcPrivate10_Workspace P.n r
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let E := nativeSourceMajorityOperatorBasis P.n r
    let F := mbqcOriginalRosterInputEquiv plans R
    let addr := nativeSourceGraphPrefixAddresses hSize
    let s := match conjugate with
      | false => X.orientation marks
      | true => X.graphBankOrientation marks true
    let U := nativeSourceMinoritySites r marks s
    let hU : U.card ≤ t := by
      change (nativeSourceMinoritySites r marks s).card ≤ t
      cases conjugate
      · exact (nativeSourceMinoritySites_card r marks (X.orientation marks)).trans_le hSmall
      · exact (nativeSourceMinoritySites_card r marks (X.graphBankOrientation marks true)).trans_le
          ((X.graphBankOrientation_minority marks true).trans_le hSmall)
    let qOf := (minorityOrientationTape U hU q).1
    let Q : RSPTagVertex r → Fin 4 := fun v => if h : v ∈ U then qOf ⟨v,h⟩ else 0
    let cipher op z := (nativeSourceOrientationPathOperator X.calls D I op X.copied trailing z).submatrix id E
    let arm op z := protocolNativeGraphSourceEntryCipher plans hSize conjugate Q U.card t (cipher op z)
    let labels := X.graphLabels marks a
    let ψ (w : Qubits m) := ∏ i : Fin m,
      (computationSiteLabel (labels (addr (.inl i)) 0).1 (labels (addr (.inl i)) 0).2).unpadded (w i)
    let η := nativeSourceGraphSpectatorKet hSize marks s labels ψ₀
    let log := X.log.withCheckedTags r marks a
    let seed := originalRSPGraphSeed plans log tape bits
    let next := retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape tape bits m)) (mbqcMaskTape tape bits m) front x
    protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C tape stop bits history decode o plans hSize
      X marks a right trailing hSmall ψ₀ conjugate q =
    match conjugate with
    | true =>
      protocolNativeGraphSourceBellReadout front prior V P.conjugated lam C tape stop r history log decode o plans next seed
        F ψ ψ (Matrix.replicateCol Unit (star η)) (1 : Matrix R R ℂ) (arm X.defect) (arm right)
    | false =>
      protocolNativeGraphSourceBellReadout front prior V P lam C tape stop r history log decode o plans next seed
        F ψ ψ (Matrix.replicateCol Unit η) (1 : Matrix R R ℂ) (arm X.defect) (arm right) := by
  cases conjugate <;>
    simp only [protocolNativeGraphSourcePhysicalPauliReadout,protocolNativeGraphSourceEntryCipher,
      Bool.false_eq_true,if_false,if_true,cvqcPrivate10_matrixOne_classical]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineAxisChart


set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 13900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- The canonical marked low term on a specified original keep
schedule and its actual verifier requests. -/
noncomputable def nativeSourceCanonicalPristineLowReadoutOnSchedule {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (pick : ℕ → Bool) (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ tags, sourceRequestPrepares (request tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N Y) : Y :=
  let K := p.side*p.side
  let windows := rspSourceKeepWindows pick K N
  if hFull : windows.before.length = K then
    let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    have hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let start := zeroState P.n
    let input := Matrix.vecMulVec start (star start)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star start).nonneg
    let initial : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    nativeSourcePristineLowFold P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode)
      (nativeSourceWindowKeptAnchor windows anchor) request hRequest family hMarked initial fun path hKeep =>
      path.smallOrientationFold hFull hKeep input hInput marks t (read pick marks hFull family hMarked path hKeep)
  else 0

/-- Read a canonical marked source term using the same fixed kept
schedule for every original first-axis tape with a given keep/test
background. Only the literal original requests change across its
first-axis samples. -/
theorem nativeSourceCanonicalPristineLowReadout_axisChart {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (bg : Fin N → Qubits p.bits × Qubits (p.bits+120)) (axis baseline : Fin N → Qubits 2)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let base := fun i => (bg i,baseline i)
    let coins (tags : Fin N → Fin 8 → Axis) := rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axis i)) tags) cipher
    let pick := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N base (fun _ _ => Z)) cipher)
    let request (tags : Fin N → Fin 8 → Axis) := rspIndexedRequest p.calibration p.defect p.modes (coins tags)
    let hRequest : ∀ tags, sourceRequestPrepares (request tags) = pick := fun tags =>
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        ((nativeSourceOriginalComputationSetup_controls bg axis baseline tags cipher p.calibration p.defect p.modes).1.trans
          (nativeSourceOriginalTagSetup_controls base tags (fun _ _ => Z) cipher p.calibration p.defect p.modes).1)
    nativeSourceCanonicalPristineLowReadout P p N hK (fun i => (bg i,axis i)) cipher reference anchor t T f read =
      nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK pick request hRequest reference anchor t T f read := by
  intro base coins pick request hRequest
  let axisPick := rspIndexedChoice p.calibration p.modes.length p.defect (coins (fun _ _ => Z))
  have hPick : axisPick = pick :=
    (nativeSourceOriginalComputationSetup_controls bg axis baseline (fun _ _ => Z) cipher p.calibration p.defect p.modes).1
  have hActual : ∀ tags, sourceRequestPrepares (request tags) = axisPick := fun tags =>
    (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
      (nativeSourceOriginalTagSetup_controls (fun i => (bg i,axis i)) tags (fun _ _ => Z) cipher
        p.calibration p.defect p.modes).1
  have hCongr (x y : ℕ → Bool) (hx : ∀ tags, sourceRequestPrepares (request tags) = x)
      (hy : ∀ tags, sourceRequestPrepares (request tags) = y) (h : x = y) :
      nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK x request hx reference anchor t T f read =
        nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK y request hy reference anchor t T f read := by
    subst y
    rfl
  change nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK axisPick request hActual reference anchor t T f read = _
  exact hCongr axisPick pick hActual hRequest hPick

/-- Split the actual canonical source setup average at the original
graph clocks. The keep/test sample and the complement of those
first-axis coins are held outside the independent active-axis average. -/
theorem nativeSourceCanonicalPristineLowReadout_graphAxes {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N m : ℕ) (hK : p.modes.length = p.side*p.side)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9) (anchor : Fin N → Fin 9)
    (t : ℝ) (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily)
    (read : NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let B := Fin N → Qubits p.bits × Qubits (p.bits+120)
    let pick (bg : B) := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)
    let I (bg : B) := Fin (min m (rspSourceKeepWindows (pick bg) p.modes.length N).before.length)
    let e (bg : B) := nativeSourceOriginalGraphAxisClock (pick bg) p.modes.length N m
    let E (bg : B) := nativeSourceComputationTicketSplit (e bg)
    let Other (bg : B) := {j : Fin N // j ∉ Set.range (e bg)}
    let request (bg : B) (axis : Fin N → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes
        (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axis i)) tags) cipher)
    let hRequest (bg : B) (axis : Fin N → Qubits 2) : ∀ tags, sourceRequestPrepares (request bg axis tags) = pick bg :=
      fun tags => (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        ((nativeSourceOriginalComputationSetup_controls bg axis (fun _ _ => false) tags cipher p.calibration p.defect p.modes).1.trans
          (nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) tags (fun _ _ => Z) cipher p.calibration p.defect p.modes).1)
    (Fintype.card (Fin N → NativeSourceSetupWithoutTags p.bits) : ℂ)⁻¹ • ∑ setup,
      nativeSourceCanonicalPristineLowReadout P p N hK setup cipher reference anchor t T f read =
    (Fintype.card B : ℂ)⁻¹ • ∑ bg : B,
      (Fintype.card (Other bg → Qubits 2) : ℂ)⁻¹ • ∑ outside : Other bg → Qubits 2,
        (Fintype.card (I bg → Qubits 2) : ℂ)⁻¹ • ∑ active : I bg → Qubits 2,
          let axis := (E bg).symm (active,outside)
          nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK (pick bg) (request bg axis) (hRequest bg axis)
            reference anchor t T f read := by
  intro B pick I e E Other request hRequest
  let value (bg : B) (a : I bg → Qubits 2) (b : Other bg → Qubits 2) :=
    nativeSourceCanonicalPristineLowReadout P p N hK (fun i => (bg i,(E bg).symm (a,b) i)) cipher reference anchor t T f read
  have h := nativeSourceSetupComputation_originalGraphAverage p.calibration p.defect m p.modes cipher (fun _ _ => Z)
    (fun setup => nativeSourceCanonicalPristineLowReadout P p N hK setup cipher reference anchor t T f read)
  refine h.trans ?_
  apply congrArg (((Fintype.card B : ℂ)⁻¹) • ·)
  refine Finset.sum_congr rfl fun bg _ => ?_
  let c := (Fintype.card (I bg → Qubits 2) : ℂ)⁻¹
  let d := (Fintype.card (Other bg → Qubits 2) : ℂ)⁻¹
  have hComm : c • ∑ a : I bg → Qubits 2, d • ∑ b : Other bg → Qubits 2, value bg a b =
      d • ∑ b : Other bg → Qubits 2, c • ∑ a : I bg → Qubits 2, value bg a b := by
    simp only [← Finset.smul_sum,smul_smul]
    rw [mul_comm c d,Finset.sum_comm (s := (Finset.univ : Finset (I bg → Qubits 2)))]
  refine hComm.trans (congrArg (d • ·) (Finset.sum_congr rfl fun b _ => ?_))
  refine congrArg (c • ·) (Finset.sum_congr rfl fun a _ => ?_)
  exact nativeSourceCanonicalPristineLowReadout_axisChart P p N hK bg ((E bg).symm (a,b)) (fun _ _ => false)
    cipher reference anchor t T f read

/-- Only full retained original schedules contribute to the pristine
graph readout. Each contributing schedule uses the actual graph
vertex ordinals for its independent first axis mean. -/
theorem nativeSourceCanonicalPristineLowReadout_graphAxesOnFull {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N m : ℕ) (hK : p.modes.length = p.side*p.side)
    (hSize : m ≤ p.side*p.side)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9) (anchor : Fin N → Fin 9)
    (t : ℝ) (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily)
    (read : NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let B := Fin N → Qubits p.bits × Qubits (p.bits+120)
    let pick (bg : B) := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)
    let request (bg : B) (axis : Fin N → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes
        (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axis i)) tags) cipher)
    let hRequest (bg : B) (axis : Fin N → Qubits 2) : ∀ tags, sourceRequestPrepares (request bg axis tags) = pick bg :=
      fun tags => (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        ((nativeSourceOriginalComputationSetup_controls bg axis (fun _ _ => false) tags cipher p.calibration p.defect p.modes).1.trans
          (nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) tags (fun _ _ => Z) cipher p.calibration p.defect p.modes).1)
    (Fintype.card (Fin N → NativeSourceSetupWithoutTags p.bits) : ℂ)⁻¹ • ∑ setup,
      nativeSourceCanonicalPristineLowReadout P p N hK setup cipher reference anchor t T f read =
    (Fintype.card B : ℂ)⁻¹ • ∑ bg : B,
      if hFull : (rspSourceKeepWindows (pick bg) (p.side*p.side) N).before.length = p.side*p.side then
        let hSlot : m ≤ (rspSourceKeepWindows (pick bg) p.modes.length N).before.length := by rw [hK,hFull]; exact hSize
        let old := nativeSourceOriginalGraphAxisClock (pick bg) p.modes.length N m
        let relabel := finCongr (Nat.min_eq_left hSlot).symm
        let clock := relabel.toEmbedding.trans old
        let Other := {j : Fin N // j ∉ Set.range clock}
        (Fintype.card (Other → Qubits 2) : ℝ)⁻¹ • ∑ outside : Other → Qubits 2,
          (Fintype.card (Fin m → Qubits 2) : ℝ)⁻¹ • ∑ active : Fin m → Qubits 2,
            let axis := (nativeSourceComputationTicketSplit clock).symm (active,outside)
            nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK (pick bg) (request bg axis) (hRequest bg axis)
              reference anchor t T f read
      else 0 := by
  intro B pick request hRequest
  refine (nativeSourceCanonicalPristineLowReadout_graphAxes P p N m hK cipher reference anchor t T f read).trans ?_
  apply congrArg ((Fintype.card B : ℂ)⁻¹ • ·)
  refine Finset.sum_congr rfl fun bg _ => ?_
  let val (axis : Fin N → Qubits 2) := nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK (pick bg)
    (request bg axis) (hRequest bg axis) reference anchor t T f read
  by_cases hFull : (rspSourceKeepWindows (pick bg) (p.side*p.side) N).before.length = p.side*p.side
  · rw [dif_pos hFull]
    have hSlot : m ≤ (rspSourceKeepWindows (pick bg) p.modes.length N).before.length := by rw [hK,hFull]; exact hSize
    have h := nativeSourceOriginalGraphAxisAverage_full (pick bg) p.modes.length N m hSlot val
    have hMean (n : ℕ) (y : Y) : ((n : ℂ)⁻¹) • y = ((n : ℝ)⁻¹) • y := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
      have hUnit : Complex.ofReal ((n : ℝ)⁻¹) = ((n : ℝ)⁻¹) • (1 : ℂ) := by rw [Complex.real_smul,mul_one]
      rw [hUnit,smul_assoc,one_smul]
    simpa only [hMean] using h
  · rw [dif_neg hFull]
    have hFail := hFull
    dsimp only [pick] at hFail
    simp only [nativeSourceCanonicalPristineLowReadoutOnSchedule,dif_neg hFail,Finset.sum_const_zero,smul_zero]

/-- Resolve the canonical source term on a full original schedule
into common raw cells, with the original first-axis and pristine
first-reply averages taken inside each cell. -/
theorem nativeSourceCanonicalPristineLowReadoutOnSchedule_axisAndComputationLast
    {S : QFHEScheme} {A Y : Type*} [Fintype A] [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (pick : ℕ → Bool) (request : A → (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ x tags, sourceRequestPrepares (request x tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let r := p.side
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ hFull : windows.before.length = r*r,
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let kept := nativeSourceWindowKeptAnchor windows anchor
    let input := Matrix.vecMulVec (zeroState P.n) (star (zeroState P.n))
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
      (first i.val) (next i.val) reference (windows.before.get i).1 (family i)
    let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
    let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
    let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
    let Comp := NativeSourcePristineSite r marks → Bool
    let aWeight := (Fintype.card A : ℝ)⁻¹
    let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
    aWeight • ∑ x : A, nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK pick (request x) (hRequest x)
      reference anchor t T f read =
    w • ∑ raw : ∀ i, Background i, ∑ outside : Other, ∑ unchecked : Unchecked, ∑ tail : Tail,
      aWeight • ∑ x : A, ∑ comp : Comp,
        let path := nativeSourcePristineComputationCell P pick reference marks hFull (sourceFirstDecoder p.evalCode)
          kept (request x) family hMarked raw tail outside unchecked initial comp
        have hPrep : sourceRequestPrepares path.request = pick := hRequest x _
        have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares path.request) (r*r) N := by
          rw [hPrep]
          exact (rspSourceKeepWindows_spec pick (r*r) N).1
        let hKeep := (((path.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hFull)).ge
        path.smallOrientationFold hFull hKeep input hInput marks t (read pick marks hFull family hMarked path hKeep) := by
  intro r windows hFull marks family hMarked kept input hInput initial first next e Background Tail Other Unchecked Comp aWeight w
  have hFold (x : A) : nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK pick (request x) (hRequest x)
      reference anchor t T f read =
      nativeSourcePristineLowFold P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode) kept
        (request x) (hRequest x) family hMarked initial (fun path hKeep =>
          path.smallOrientationFold hFull hKeep input hInput marks t (read pick marks hFull family hMarked path hKeep)) := by
    unfold nativeSourceCanonicalPristineLowReadoutOnSchedule
    rw [dif_pos hFull]
  simp only [hFold]
  exact nativeSourcePristineLowFold_axisAndComputationLast P S p.security p.depth pick reference marks hFull
    (sourceFirstDecoder p.evalCode) kept request hRequest family hMarked initial (fun _ path hKeep =>
      path.smallOrientationFold hFull hKeep input hInput marks t (read pick marks hFull family hMarked path hKeep))

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRankedGraphGeometry


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 11400

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

attribute [local irreducible] protocolNativeSourceCoinWidth protocolPreparationGeometry protocolRosterPlansFromTape
  protocolPreparationFrontSetup commonInput

/-- The original setup fields and padded source length are common
across private rosters. Only the active mode word uses the private
copy choices and colors. -/
theorem protocolNativePristineGraphSetup_modes (b lam : ℕ) (C : TargetCircuit)
    (source : PublicSource) (suffixCap boundary : ℕ) (left right : Str) :
    let plans (tape : Str) := protocolRosterPlansFromTape lam C boundary tape
    let p (tape : Str) := protocolPreparationFrontSetup source b lam C suffixCap (plans tape)
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    {p left with modes := (p right).modes} = p right ∧
      (p left).modes.length = (p right).modes.length ∧
      (p left).modes.drop m = (p right).modes.drop m := by
  intro plans p m
  let modes (tape : Str) := rspCopyModes ((plans tape).map MBQCCopyPlan.shape)
  have hWidth (tape : Str) : (modes tape).length = m := by
    unfold modes
    rw [mbqcSourceModes_width]
    simpa only [plans,m,mbqcVertexCount,List.map_map,MBQCCopyPlan.dimensions,Function.comp_def] using
      congrArg mbqcVertexCount (protocolRosterPlansFromTape_geometry lam C boundary tape)
  let d := 8*protocolScale lam C.encode.length
  have hSideRaw : rspGridSide (max d (modes left).length) = rspGridSide (max d (modes right).length) :=
    congrArg (fun N => rspGridSide (max d N)) ((hWidth left).trans (hWidth right).symm)
  have hSide : (p left).side = (p right).side := by
    unfold p protocolPreparationFrontSetup rspSetupFromModes
    exact hSideRaw
  constructor
  · unfold p protocolPreparationFrontSetup rspSetupFromModes
    dsimp only
    rw [show rspGridSide (max d (rspCopyModes ((plans left).map MBQCCopyPlan.shape)).length) =
      rspGridSide (max d (rspCopyModes ((plans right).map MBQCCopyPlan.shape)).length) from hSideRaw]
  · constructor
    · rw [show (p left).modes.length = (p left).side*(p left).side from
        (protocolPreparationFrontSetup_valid source b lam C suffixCap (plans left)).2.2.2.2,
        show (p right).modes.length = (p right).side*(p right).side from
        (protocolPreparationFrontSetup_valid source b lam C suffixCap (plans right)).2.2.2.2]
      exact congrArg (fun j : ℕ => j*j) hSide
    · unfold p protocolPreparationFrontSetup rspSetupFromModes
      change (rspPaddedModes d (modes left)).drop m = (rspPaddedModes d (modes right)).drop m
      unfold rspPaddedModes
      rw [List.drop_left' (hWidth left),List.drop_left' (hWidth right),hWidth left,hWidth right]

/-- On the original compiled verifier, the private roster begins just
after the original source words, initial pad words and sweep-mask words. -/
theorem protocolNativePristineGraphBoundary_eq {S : QFHEScheme} {b : ℕ} {front : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) :
    let x := commonInput lam C
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    (offset x).length = protocolNativeSourceCoinWidth S b lam C+(4*m+m) := by
  intro x m
  let boundary := (offset x).length
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let count := N*rspAttemptCoinWidth S p.security p.depth p.bits
  have hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
  have hSizes := protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo
  have hN : N = protocolPreparationPublicAttempts lam C := hSizes.2.symm
  have hCount : count = protocolNativeSourceCoinWidth S b lam C := by
    unfold count
    rw [hN]
    unfold p protocolPreparationFrontSetup protocolNativeSourceCoinWidth
    rfl
  have hM : mbqcPlanVertices plans = m := congrArg mbqcVertexCount hGeo
  have hOffset : offset x = unary (rspFrontPreparationOffset S p plans) := (hFront lam C tape).2.2.2.2.1
  have hLength := (congrArg List.length hOffset).trans List.length_replicate
  change boundary = count+4*mbqcPlanVertices plans+mbqcPlanVertices plans at hLength
  rw [hCount,hM] at hLength
  exact hLength.trans (Nat.add_assoc ..)

/-- For one original private roster, replacing the exact raw graph pad
and sweep-mask words keeps the common public graph plans and compiled
source mode list. The roster parser reads precisely the same suffix. -/
theorem protocolNativePristineGraphPlans_of_roster {S : QFHEScheme} {b : ℕ} {front : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (after : Str) :
    let x := commonInput lam C
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    let boundary := (offset x).length
    let referenceTape := List.replicate boundary false++after
    ∀ (pad : Fin m → Qubits 4) (mask : Qubits m),
    let tape := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++
      List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
    tape.drop boundary = after ∧
      protocolRosterPlansFromTape lam C boundary tape = protocolRosterPlansFromTape lam C boundary referenceTape := by
  intro x m boundary referenceTape pad mask tape
  let pre := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++
    List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask
  have hBoundary : boundary = protocolNativeSourceCoinWidth S b lam C+(4*m+m) :=
    protocolNativePristineGraphBoundary_eq hFront lam C referenceTape
  have hPre : pre.length = boundary := by
    simp only [pre,List.length_append,List.length_replicate,List.length_ofFn,hBoundary,Nat.add_assoc]
  have hDrop : tape.drop boundary = after := by
    rw [show tape = pre++after from rfl,← hPre,List.drop_left]
  have hRef : referenceTape.drop boundary = after := by
    change (List.replicate boundary false++after).drop boundary = after
    exact List.drop_left' List.length_replicate
  exact ⟨hDrop,TriorthogonalCCZ.protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary tape referenceTape le_rfl
    (hDrop.trans hRef.symm)⟩

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRankedSectors


set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 14500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

attribute [local irreducible] protocolNativePristineRankAmplitude protocolNativePristineTailMarkedAmplitude
  protocolNativePristineTailMarkedSector protocolPreparationGeometry protocolPreparationCoinSlots
  protocolPreparationPublicSetup protocolCoinPrecision protocolScale

/-- Physical marked sectors at one exact original preparation roster.
Only its literal raw graph pad and sweep-mask coordinates are averaged
here; the actual signed source experiment is evaluated at each tape. -/
noncomputable def protocolNativePristineRankedMarkedSector (S : QFHEScheme) (b : ℕ)
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (roster : PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C))
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin (256*(8*protocolScale lam C.encode.length)) → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) (o : Qubits width) : ℂ :=
  let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
  let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
  let slots := protocolPreparationCoinSlots lam C
  let Pad := Fin vertices → Qubits 4
  let Mask := Qubits vertices
  (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask,
    protocolNativePristineTailMarkedSector S b front prior V suffix offset family lam C P reference width
      (List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++List.ofFn (encodePreparationCoins slots bits roster.1 roster.2))
      (fun i => if i = o then 1 else 0) T f (256*(8*protocolScale lam C.encode.length)) majority q word neg

private theorem cvqcPrivate13_markedSector_real_average {A B Q D : Type*} [Fintype A] [Fintype B] [Fintype Q] [Fintype D]
    (scale : ℝ) (value : A → B → ℂ) (sector : A → B → Bool → Q → D → Bool → ℂ)
    (h : ∀ a b, (value a b).re =
      (scale • ∑ majority : Bool, ∑ q : Q, ∑ word : D, ∑ neg : Bool,
        (if neg then (-1 : ℂ) else 1) • sector a b majority q word neg).re) :
    ((Fintype.card A : ℂ)⁻¹ • ∑ a, (Fintype.card B : ℂ)⁻¹ • ∑ b, value a b).re =
    (scale • ∑ majority : Bool, ∑ q : Q, ∑ word : D, ∑ neg : Bool, (if neg then (-1 : ℂ) else 1) •
      ((Fintype.card A : ℂ)⁻¹ • ∑ a, (Fintype.card B : ℂ)⁻¹ • ∑ b, sector a b majority q word neg)).re := by
  let I := Bool × Q × D × Bool
  let phase (i : I) : ℂ := if i.2.2.2 then -1 else 1
  let extract : (I → ℂ) →ₗ[ℂ] ℂ := (scale : ℂ) • ∑ i : I, phase i • LinearMap.proj i
  let cell (a : A) (b : B) (i : I) := sector a b i.1 i.2.1 i.2.2.1 i.2.2.2
  let cA := (Fintype.card A : ℂ)⁻¹
  let cB := (Fintype.card B : ℂ)⁻¹
  have hExtract (v : I → ℂ) : extract v =
      scale • ∑ majority : Bool, ∑ q : Q, ∑ word : D, ∑ neg : Bool,
        (if neg then (-1 : ℂ) else 1) • v (majority,q,word,neg) := by
    simp only [extract,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.proj_apply,I,Fintype.sum_prod_type,
      phase,Complex.real_smul,smul_eq_mul]
  have hReal (a : A) (b : B) : (value a b).re = (extract (cell a b)).re := by
    rw [hExtract]
    exact h a b
  have hMean : (cA • ∑ a, cB • ∑ b, value a b).re = (cA • ∑ a, cB • ∑ b, extract (cell a b)).re := by
    simp only [cA,cB,smul_eq_mul,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.real_smul,
      Complex.smul_re,Complex.re_sum,hReal]
  change (cA • ∑ a, cB • ∑ b, value a b).re = _
  rw [hMean]
  have hLin : cA • (∑ a, cB • ∑ b, extract (cell a b)) = extract (cA • ∑ a, cB • ∑ b, cell a b) := by
    simp only [map_smul,map_sum]
  rw [hLin,hExtract]
  simp only [Pi.smul_apply,Finset.sum_apply,cell,cA,cB]

/-- Use the actual physical marked sectors as the fixed-roster terms of
the centered ranked reconstruction. The only remaining estimates are
their joint reference budgets and their centered physical readouts. -/
theorem protocolNativePristineRankAmplitude_centered_of_rankedMarkedSectors
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (target : Qubits width → ℝ) (J M distance : ℕ) (h : ℝ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let pu := protocolPreparationPublicSetup lam C
    let K := pu.side*pu.side
    let d := 8*μ
    let t := 256*d
    let slots := protocolPreparationCoinSlots lam C
    let Roster := PreparationExactCoins slots × PreparationPermutations slots
    let sector := protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    ∀ (weight : (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (↥T → Qubits 9) → Bool → ℝ),
    (∀ (T : Finset (Fin K)), T.card < d → ∀ f majority q answers,
      (∑ sign : Bool, weight T f majority q answers sign) ≤ (100 : ℝ)^T.card) →
    (∀ (T : Finset (Fin K)), T.card < d → ∀ f majority q answers sign,
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) ((Fintype.card Roster : ℂ)⁻¹ •
        ∑ u : Roster, sector u T f majority q answers sign)) ≤
        (4*(16 : ℝ)^d*nativeFactorizableError J M distance h)*weight T f majority q answers sign) →
    let Z := protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference width
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => ((Z o).re : ℂ))) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M distance h := by
  intro x μ pu K d t slots Roster sector hTime hClock hPrior weight hWeight hSector Z
  apply protocolNativePristineRankAmplitude_centered_of_rosters S b front prior V suffix offset family lam C P reference width
    target J M distance h sector weight _ hWeight hSector
  intro u T hT f o
  let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
  let bits := protocolCoinPrecision μ
  let Pad := Fin vertices → Qubits 4
  let Mask := Qubits vertices
  let tape (pad : Pad) (mask : Mask) := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++
    List.ofFn (encodePreparationCoins slots bits u.1 u.2)
  let value (pad : Pad) (mask : Mask) := protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family
    lam C P reference width (tape pad mask) (fun i => if i = o then 1 else 0) T f
  let part (pad : Pad) (mask : Mask) := protocolNativePristineTailMarkedSector S b front prior V suffix offset family
    lam C P reference width (tape pad mask) (fun i => if i = o then 1 else 0) T f t
  exact cvqcPrivate13_markedSector_real_average ((2 : ℝ)^t/(4 : ℝ)^t) value (fun pad mask majority q word neg => part pad mask majority q word neg)
    (fun pad mask => protocolNativePristineTailMarkedAmplitude_re_sectors hFront hSuffix hCap hAcceptFront hNext
      lam C P reference width (tape pad mask) (fun i => if i = o then 1 else 0) T f hTime hClock hPrior)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePauliReplay


set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 13900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation RSPMBQCSharedReplay
open scoped Matrix Kronecker Classical

attribute [local irreducible] protocolNativeGraphSourceBellReadout commonInput

private abbrev cvqcPrivate14_Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev cvqcPrivate14_GraphRef (n r m : ℕ) := Qubits (r*r-m) × cvqcPrivate14_Workspace n r
private abbrev cvqcPrivate14_RawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

/-- The sampled minority Paulis on the original source grid, with
identity on all remaining source ciphertext columns. -/
noncomputable def nativeSourcePauliReadoutWord {r t : ℕ} (U : Finset (RSPTagVertex r)) (hU : U.card ≤ t)
    (q : Fin t → Fin 4) (v : RSPTagVertex r) : Fin 4 :=
  if h : v ∈ U then (minorityOrientationTape U hU q).1 ⟨v,h⟩ else 0

theorem nativeSourcePauliReadoutWord_congr {r t : ℕ} {U V : Finset (RSPTagVertex r)}
    (hU : U.card ≤ t) (hV : V.card ≤ t) (q : Fin t → Fin 4) (h : U = V) :
    nativeSourcePauliReadoutWord U hU q = nativeSourcePauliReadoutWord V hV q := by
  subst V
  rfl

/-- Read the literal Bell and graph for a fixed original authenticated
log and long seed. The graph input still carries the original
source-side spectator column. -/
noncomputable def protocolNativeGraphSourcePauliSeedReadout {O A R B : Type*}
    [Fintype O] [DecidableEq O] [Fintype A] [Fintype R] [DecidableEq R]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop bits r : ℕ) [NeZero r] (decode : Str → Option O) (o : O) (plans : List MBQCCopyPlan)
    (w : Str × Transcript) (log : RSPAttemptLog) (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R)
    (ψ : B → ℂ) (η : R → ℂ)
    (K L : A → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) : ℂ :=
  let m := mbqcPlanVertices plans
  let next := retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape w.1 bits m)) (mbqcMaskTape w.1 bits m)
    front (commonInput lam C)
  protocolNativeGraphSourceBellReadout front prior V P lam C w.1 stop r w.2 log decode o plans next
    (originalRSPGraphSeed plans log w.1 bits) E ψ ψ (Matrix.replicateCol Unit η) (1 : Matrix R R ℂ) K L

/-- Evaluate the original signed source data on an authenticated
representative of its long graph seed. -/
noncomputable def protocolNativeGraphSourcePauliOnSeed {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L r t : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop bits : ℕ) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (X : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
    (hSmall : tagMinority marks (X.orientation marks) ≤ t) (ψ₀ : QState P.n)
    (conjugate : Bool) (q : Fin t → Fin 4) (representative : Str × Transcript) (representativeLog : RSPAttemptLog) : ℂ :=
    let m := mbqcPlanVertices plans
    let R := cvqcPrivate14_GraphRef P.n r m
    let A := cvqcPrivate14_RawArm P.n r I
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let E := nativeSourceMajorityOperatorBasis P.n r
    let F := mbqcOriginalRosterInputEquiv plans R
    let addr := nativeSourceGraphPrefixAddresses hSize
    let s := match conjugate with
      | false => X.orientation marks
      | true => X.graphBankOrientation marks true
    let U := nativeSourceMinoritySites r marks s
    let hU : U.card ≤ t := by
      change (nativeSourceMinoritySites r marks s).card ≤ t
      cases conjugate
      · exact (nativeSourceMinoritySites_card r marks (X.orientation marks)).trans_le hSmall
      · exact (nativeSourceMinoritySites_card r marks (X.graphBankOrientation marks true)).trans_le
          ((X.graphBankOrientation_minority marks true).trans_le hSmall)
    let Q := nativeSourcePauliReadoutWord U hU q
    let cipher op (z : A) := (nativeSourceOrientationPathOperator X.calls D I op X.copied trailing z).submatrix id E
    let arm op z := protocolNativeGraphSourceEntryCipher plans hSize conjugate Q U.card t (cipher op z)
    let labels := X.graphLabels marks a
    let ψ (w : Qubits m) := ∏ i : Fin m,
      (computationSiteLabel (labels (addr (.inl i)) 0).1 (labels (addr (.inl i)) 0).2).unpadded (w i)
    let η := nativeSourceGraphSpectatorKet hSize marks s labels ψ₀
    match conjugate with
    | true => protocolNativeGraphSourcePauliSeedReadout front prior V P.conjugated lam C stop bits r decode o plans
        representative representativeLog F ψ (star η) (arm X.defect) (arm right)
    | false => protocolNativeGraphSourcePauliSeedReadout front prior V P lam C stop bits r decode o plans
        representative representativeLog F ψ η (arm X.defect) (arm right)

/-- Replacing the authenticated raw transcript by its common graph
seed representative carries the same physical Pauli source data in
both majority cases. The unchanged data include the two rectangular
arms, the prescribed clear graph input, and the pure spectator. -/
theorem protocolNativeGraphSourcePhysicalPauliReadout_representative {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L r t : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (stop bits : ℕ) (history : Transcript) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (X : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
    (hSmall : tagMinority marks (X.orientation marks) ≤ t) (ψ₀ : QState P.n)
    (conjugate : Bool) (q : Fin t → Fin 4) (representative : Str × Transcript) (representativeLog : RSPAttemptLog) :
    let m := mbqcPlanVertices plans
    let R := cvqcPrivate14_GraphRef P.n r m
    let A := cvqcPrivate14_RawArm P.n r I
    let F := mbqcOriginalRosterInputEquiv plans R
    let log := X.log.withCheckedTags r marks a
    let read (P' : Prover) (w : Str × Transcript) (l : RSPAttemptLog) (f : Qubits m → ℂ) (u : R → ℂ)
        (K L : A → Matrix (Qubits P'.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :=
      protocolNativeGraphSourcePauliSeedReadout front prior V P' lam C stop bits r decode o plans w l F f u K L
    (∀ P' f u K L, read P' (tape,history) log f u K L = read P' representative representativeLog f u K L) →
    protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C tape stop bits history decode o plans hSize
      X marks a right trailing hSmall ψ₀ conjugate q =
    protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop bits decode o plans hSize
      X marks a right trailing hSmall ψ₀ conjugate q representative representativeLog := by
  intro m R A F log read hRead
  have hEntry := protocolNativeGraphSourcePhysicalPauliReadout_entry front prior V P lam C tape stop bits history decode o
    plans hSize X marks a right trailing hSmall ψ₀ conjugate q
  refine hEntry.trans ?_
  unfold protocolNativeGraphSourcePauliOnSeed nativeSourcePauliReadoutWord
  cases conjugate
  · exact hRead P _ _ _ _
  · exact hRead P.conjugated _ _ _ _

/-- On a common authenticated seed, equality of the original source
rectangles, the clear graph ket and the unused spectator suffices for
the entire Pauli replay. The two raw paths may use different spare
coins or different realizations of the source requests. -/
theorem protocolNativeGraphSourcePauliOnSeed_congr {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L r t : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop bits : ℕ) (decode : Str → Option O) (o : O) (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (X Y : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (rightX rightY : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
    (tailX tailY : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
    (hSmallX : tagMinority marks (X.orientation marks) ≤ t) (hSmallY : tagMinority marks (Y.orientation marks) ≤ t)
    (ψ₀ : QState P.n) (conjugate : Bool) (q : Fin t → Fin 4) (w : Str × Transcript) (log : RSPAttemptLog)
    (hOrient : X.orientation marks = Y.orientation marks)
    (hL : X.computationReferenceOperator marks tailX = Y.computationReferenceOperator marks tailY)
    (hR : ({X with defect := rightX} : NativeSourceOrientationHistory S κ L P.n r I).computationReferenceOperator marks tailX =
      ({Y with defect := rightY} : NativeSourceOrientationHistory S κ L P.n r I).computationReferenceOperator marks tailY)
    (hSpectator : ∀ s, nativeSourceGraphSpectatorKet hSize marks s (X.graphLabels marks a) ψ₀ =
      nativeSourceGraphSpectatorKet hSize marks s (Y.graphLabels marks a) ψ₀) :
    let addr := nativeSourceGraphPrefixAddresses hSize
    let clear (Z : NativeSourceOrientationHistory S κ L P.n r I) (u : Qubits (mbqcPlanVertices plans)) := ∏ i,
      (computationSiteLabel (Z.graphLabels marks a (addr (.inl i)) 0).1
        (Z.graphLabels marks a (addr (.inl i)) 0).2).unpadded (u i)
    clear X = clear Y →
    protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop bits decode o plans hSize
      X marks a rightX tailX hSmallX ψ₀ conjugate q w log =
    protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop bits decode o plans hSize
      Y marks a rightY tailY hSmallY ψ₀ conjugate q w log := by
  intro addr clear hClear
  have hGraph : X.graphBankOrientation marks true = Y.graphBankOrientation marks true := by
    funext v
    unfold NativeSourceOrientationHistory.graphBankOrientation
    rw [hOrient]
  have hPauli (hX : (nativeSourceMinoritySites r marks (X.orientation marks)).card ≤ t)
      (hY : (nativeSourceMinoritySites r marks (Y.orientation marks)).card ≤ t) :
      nativeSourcePauliReadoutWord _ hX q = nativeSourcePauliReadoutWord _ hY q :=
    nativeSourcePauliReadoutWord_congr hX hY q (congrArg (nativeSourceMinoritySites r marks) hOrient)
  have hGraphPauli (hX : (nativeSourceMinoritySites r marks (X.graphBankOrientation marks true)).card ≤ t)
      (hY : (nativeSourceMinoritySites r marks (Y.graphBankOrientation marks true)).card ≤ t) :
      nativeSourcePauliReadoutWord _ hX q = nativeSourcePauliReadoutWord _ hY q :=
    nativeSourcePauliReadoutWord_congr hX hY q (congrArg (nativeSourceMinoritySites r marks) hGraph)
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let E := nativeSourceMajorityOperatorBasis P.n r
  have hLeft (z : cvqcPrivate14_RawArm P.n r I) :
      (nativeSourceOrientationPathOperator X.calls D I X.defect X.copied tailX z).submatrix id E =
        (nativeSourceOrientationPathOperator Y.calls D I Y.defect Y.copied tailY z).submatrix id E :=
    congrFun hL z
  have hRight (z : cvqcPrivate14_RawArm P.n r I) :
      (nativeSourceOrientationPathOperator X.calls D I rightX X.copied tailX z).submatrix id E =
        (nativeSourceOrientationPathOperator Y.calls D I rightY Y.copied tailY z).submatrix id E :=
    congrFun hR z
  have hKets (u : Qubits (mbqcPlanVertices plans)) :
      (∏ i, (computationSiteLabel (X.graphLabels marks a (nativeSourceGraphPrefixAddresses hSize (.inl i)) 0).1
          (X.graphLabels marks a (nativeSourceGraphPrefixAddresses hSize (.inl i)) 0).2).unpadded (u i)) =
      (∏ i, (computationSiteLabel (Y.graphLabels marks a (nativeSourceGraphPrefixAddresses hSize (.inl i)) 0).1
          (Y.graphLabels marks a (nativeSourceGraphPrefixAddresses hSize (.inl i)) 0).2).unpadded (u i)) :=
    congrFun hClear u
  dsimp only [D,E] at hLeft hRight
  cases conjugate
  · simp only [protocolNativeGraphSourcePauliOnSeed,hOrient,hLeft,hRight,hSpectator,hKets]
    rw [hPauli _ ((nativeSourceMinoritySites_card r marks (Y.orientation marks)).trans_le hSmallY)]
  · simp only [protocolNativeGraphSourcePauliOnSeed,hGraph,hLeft,hRight,hSpectator,hKets]
    rw [hGraphPauli _ ((nativeSourceMinoritySites_card r marks (Y.graphBankOrientation marks true)).trans_le
      ((Y.graphBankOrientation_minority marks true).trans_le hSmallY))]


end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristinePhysicalReplay


set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativeGraphSourcePhysicalPauliReadout commonInput

/-- Evaluate an admitted original raw source branch at one target
outcome. A certified common replay may use any authenticated witness
of the same raw source log. -/
theorem protocolNativePristinePhysicalSourceBranch_replay {S : QFHEScheme}
    {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (p : RSPPublicSetup) [NeZero p.side] (N : ℕ)
    (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ p.side*p.side)
    (later : Str) (decode : Str → Option O) (t : ℕ) (q : Fin t → Fin 4) (o : O)
    (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
    (hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks)
    (path : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) modes)
    (hKeep : p.side*p.side ≤ (path.log (p.side*p.side)).retained.length) (copied : Fin (p.side*p.side) → Bool)
    (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel)
    (log : RSPAttemptLog) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let x := commonInput lam C
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let X := {path.orientationHistory (r := p.side) hFull hKeep input hInput false with copied := copied}
    let right (i : Fin (p.side*p.side)) := (path.retained (Fin.cast hFull.symm i) true).marked
    let trailing := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
      hFull) path.trailing.2
    let majority := nativeSourceMajority p.side marks (X.orientation marks)
    ∀ (hSmall : tagMinority marks (X.orientation marks) ≤ t),
      rspAttemptChecks p.calibration p.defect p.modes.length log = true →
      (∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w) →
      ∀ (read : ℂ),
      (∀ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w →
        protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C w.1 (2*N)
          (N*rspAttemptCoinWidth S p.security p.depth p.bits) w.2 decode o plans hFit X marks tags right trailing hSmall
          (zeroState P.n) majority q = read) →
      protocolNativePristinePhysicalSourceBranch front prior V P lam C p N plans hFit later decode
        (fun i => if i = o then 1 else 0) t q pick marks hFull modes hMarked path hKeep copied tags log ρ = read := by
  intro x input hInput X right trailing majority hSmall hScore hExists read hRead
  unfold protocolNativePristinePhysicalSourceBranch
  dsimp only
  rw [dif_pos hSmall,dif_pos hExists,if_pos hScore]
  have hWeight (cell : O → ℂ) : (∑ i, (((if i = o then 1 else 0) : ℝ) : ℂ) * cell i) = cell o := by
    rw [Finset.sum_eq_single o]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  exact (hWeight _).trans (hRead hExists.choose hExists.choose_spec)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRankedSectorPlan


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

attribute [local irreducible] protocolNativePristineTailMarkedSector protocolNativePristineMarkedSectorForPlans
  protocolRosterPlansFromTape protocolPreparationFrontSetup protocolPreparationPublicSetup
  protocolPreparationGeometry protocolCoinPrecision protocolScale commonInput TargetCircuit.encode

/-- At a fixed private original roster, the same authenticated plans
are used at every pad and mask in the physical marked sector. -/
theorem protocolNativePristineRankedMarkedSector_commonPlans
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (roster : PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C))
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin (256*(8*protocolScale lam C.encode.length)) → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) (o : Qubits width) :
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let after := List.ofFn (encodePreparationCoins slots bits roster.1 roster.2)
    let boundary := (offset (commonInput lam C)).length
    let tape := List.replicate boundary false++after
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
    protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
      roster T f majority q word neg o =
    (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask,
      protocolNativePristineMarkedSectorForPlans S b front prior V suffix family lam C P reference width
        plans hGeo (List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after)
        (fun i => if i = o then 1 else 0) T f (256*(8*protocolScale lam C.encode.length)) majority q word neg := by
  intro m bits slots Pad Mask after boundary tape plans hGeo
  unfold protocolNativePristineRankedMarkedSector
  apply congrArg (((Fintype.card Pad : ℂ)⁻¹) • ·)
  refine Finset.sum_congr rfl fun pad _ => congrArg (((Fintype.card Mask : ℂ)⁻¹) • ·) ?_
  refine Finset.sum_congr rfl fun mask _ => ?_
  let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
  have hPlan := (protocolNativePristineGraphPlans_of_roster hFront lam C after pad mask).2
  let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  have hBase : base =
      List.replicate (protocolNativeSourceCoinWidth S b lam C) false++
        List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after := by
    simp only [base,later,List.append_assoc]
  have hSame : protocolRosterPlansFromTape lam C boundary base = plans := by
    rw [hBase]
    exact hPlan
  unfold protocolNativePristineTailMarkedSector
  change protocolNativePristineMarkedSectorForPlans S b front prior V suffix family lam C P reference width
    (protocolRosterPlansFromTape lam C boundary base) (protocolRosterPlansFromTape_geometry lam C boundary base)
    later (fun i => if i = o then 1 else 0) T f (256*(8*protocolScale lam C.encode.length)) majority q word neg = _
  let read (ps : List MBQCCopyPlan) (hps : ps.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C) :=
    protocolNativePristineMarkedSectorForPlans S b front prior V suffix family lam C P reference width
      ps hps later (fun i => if i = o then 1 else 0) T f (256*(8*protocolScale lam C.encode.length)) majority q word neg
  have hRead (ps₁ ps₂ : List MBQCCopyPlan)
      (h₁ : ps₁.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C)
      (h₂ : ps₂.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C)
      (he : ps₁ = ps₂) : read ps₁ h₁ = read ps₂ h₂ := by subst ps₂; rfl
  exact hRead _ _ _ _ hSame

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliTicketInverse


set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14400
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate17_Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev cvqcPrivate17_Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- On a fixed authenticated graph seed, inverting the original long
key preserves the entire physical Pauli readout of the actual source
ticket cell, including both ciphertext arms and the same spectator. -/
theorem protocolNativeGraphSourcePauliOnSeed_ticketInverse {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L bits N r t : ℕ} [NeZero r]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (stop : ℕ)
    (decode : Str → Option O) (o : O) (plans : List MBQCCopyPlan)
    (calibration defect : ℕ) (modes : List RSPComputationMode) (hModes : modes.length = r*r)
    (coins : ℕ → RSPAttemptCoins S κ L bits)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (copied : Fin (r*r) → Bool) (ψ₀ : QState P.n) (conjugate : Bool) (q : Fin t → Fin 4)
    (w : Str × Transcript) (log : RSPAttemptLog) (sourceBits : ℕ) :
    let m := mbqcPlanVertices plans
    let K := modes.length
    let pick := rspIndexedChoice calibration K defect coins
    let windows := rspSourceKeepWindows pick K N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlot : m ≤ windows.before.length)
      (hFull : windows.before.length = r*r),
    let marked := marks.map (rspTagVertexOrder r).toEmbedding
    (∀ j : Fin (r*r), j ∈ marked ↔ (family (Fin.cast hFull.symm j)).isSome = true) →
    path.request = rspIndexedRequest calibration defect modes coins →
    let hSize : m ≤ r*r := hSlot.trans hFull.le
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    let mode (j : Fin m) := decide (modes.getD j.val .computational = .computational)
    ∀ (tickets : Fin m → cvqcPrivate17_Ticket) (unused : Fin windows.before.length → Bool),
    let inverse := originalRSPGraphSeedTickets mode (nativeSourceComputationKeyTableRegroup mode tickets).1
    let request (c : Fin m → cvqcPrivate17_Ticket) := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site c coins)
    let answer (c : Fin m → cvqcPrivate17_Ticket) (i : Fin windows.before.length) :=
      if hi : i.val < m then (c ⟨i.val,hi⟩).1.2 else unused i
    let refill (c : Fin m → cvqcPrivate17_Ticket) := path.withFreshLabels (request c) (path.computationReplies (answer c))
    ∀ (hKeep : ∀ c, r*r ≤ ((refill c).log (r*r)).retained.length),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let Index (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let X (c : Fin m → cvqcPrivate17_Ticket) : NativeSourceOrientationHistory S κ L P.n r Index :=
      {(refill c).orientationHistory hFull (hKeep c) input hInput false with copied := copied}
    let other (c : Fin m → cvqcPrivate17_Ticket) (i : Fin (r*r)) := ((refill c).retained (Fin.cast hFull.symm i) true).marked
    let tail (c : Fin m → cvqcPrivate17_Ticket) := cast (congrArg (cvqcPrivate17_Density P.n) hFull) (refill c).trailing.2
    ∀ (hSmall : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t),
    protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop sourceBits decode o plans hSize
      (X tickets) marks tags (other tickets) (tail tickets) hSmall ψ₀ conjugate q w log =
    protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop sourceBits decode o plans hSize
      (X inverse) marks tags (other inverse) (tail inverse) hSmall ψ₀ conjugate q w log := by
  intro m K pick windows family path hSlot hFull marked hMarked hRequest hSize hFit site mode tickets unused inverse
    request answer refill hKeep input hInput Index X other tail hSmall
  have hOperator (side : Bool) := path.reticketGraph_seedInverse_orientationPathOperator P calibration defect modes coins
    hSlot hFull marked hMarked tickets (path.computationReplies (answer tickets)) (path.computationReplies (answer inverse)) copied side
  have hL : (X tickets).computationReferenceOperator marks (tail tickets) =
      (X inverse).computationReferenceOperator marks (tail inverse) := by
    as_aux_lemma =>
      funext z
      exact congrArg (fun (f : _ → _) => (f z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)) (hOperator false)
  have hR :
      ({X tickets with defect := other tickets} : NativeSourceOrientationHistory S κ L P.n r Index).computationReferenceOperator
        marks (tail tickets) =
      ({X inverse with defect := other inverse} : NativeSourceOrientationHistory S κ L P.n r Index).computationReferenceOperator
        marks (tail inverse) := by
    as_aux_lemma =>
      funext z
      have hReference (c : Fin m → cvqcPrivate17_Ticket) :
          (fun i : Fin (r*r) => ((refill c).retained (Fin.cast hFull.symm i) false).ideal) =
            fun i : Fin (r*r) => ((refill c).retained (Fin.cast hFull.symm i) true).ideal :=
        funext fun i => ((refill c).retained_ideal_side (Fin.cast hFull.symm i)).symm
      unfold NativeSourceOrientationHistory.computationReferenceOperator
      dsimp only [X,NativeSourceLowFixedPath.orientationHistory]
      rw [hReference tickets,hReference inverse]
      exact congrArg (fun (f : _ → _) => (f z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)) (hOperator true)
  let Label := RSPTagVertex r → Fin 9 → Axis × Bool
  let clear (label : Label) (u : Qubits m) := ∏ i,
    let read := label (nativeSourceGraphPrefixAddresses hSize (.inl i)) 0
    (computationSiteLabel read.1 read.2).unpadded (u i)
  let ref (u : Qubits m) := ∏ j : Fin m,
    (computationSiteLabel ((modes.getD j.val .computational).axis 0) false).unpadded (u j)
  have hSpec : (∀ s, nativeSourceGraphSpectatorKet hSize marks s ((X tickets).graphLabels marks tags) ψ₀ =
        nativeSourceGraphSpectatorKet hSize marks s ((X inverse).graphLabels marks tags) ψ₀) ∧
      (X tickets).computationReferenceAux marks tags = (X inverse).computationReferenceAux marks tags ∧
      clear ((X tickets).graphLabels marks tags) = ref ∧ clear ((X inverse).graphLabels marks tags) = ref := by
    exact path.graphTickets_spectator P calibration defect modes hModes coins plans marks tags input hInput
      false copied ψ₀ hSlot hFull tickets inverse unused hRequest (hKeep tickets) (hKeep inverse)
  obtain ⟨hSpectator,_,hActive,hActiveInverse⟩ := hSpec
  have hClear := hActive.trans hActiveInverse.symm
  have hOrient : (X tickets).orientation marks = (X inverse).orientation marks := by
    change nativeSourceCopiedOrientation marks copied = nativeSourceCopiedOrientation marks copied
    rfl
  have hConsequent := protocolNativeGraphSourcePauliOnSeed_congr front prior V P lam C stop sourceBits decode o plans hSize
    (X tickets) (X inverse) marks tags (other tickets) (other inverse) (tail tickets) (tail inverse)
    hSmall hSmall ψ₀ conjugate q w log hOrient hL hR hSpectator
  exact hConsequent hClear

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineMarkedRawRecord


set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

/-- Refilling the canonical first axes and unmarked first replies
keeps the entire nine-bit answer word of the marked raw replies. -/
theorem nativeSourceCanonicalMarkedAnswers_refill {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (T : Finset (Fin p.modes.length)) (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
    (hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks)
    (hRawMarked : ∀ i : ↥T, (modes (Fin.cast (hK.trans hFull.symm) i.val)).isSome = true)
    (path : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) modes)
    (request : ℕ → RSPAttemptRequest) (fresh : ∀ i, NativeSourceLowFreshLabel (modes i))
    (hKeep : p.side*p.side ≤ (path.log (p.side*p.side)).retained.length)
    (hRefill : p.side*p.side ≤ ((path.withFreshLabels request fresh).log (p.side*p.side)).retained.length)
    (copied : Fin (p.side*p.side) → Bool) (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel)
    (log refilledLog : RSPAttemptLog) (density refilledDensity : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    nativeSourceCanonicalMarkedAnswers P p N hK T pick marks hFull modes hMarked
      (path.withFreshLabels request fresh) hRefill copied tags refilledLog refilledDensity =
    nativeSourceCanonicalMarkedAnswers P p N hK T pick marks hFull modes hMarked path hKeep copied tags log density := by
  funext i
  exact congrArg (fun raw => nativeSourceLowActiveKeptLabel (modes _) raw.2)
    (path.withFreshLabels_raw_marked request fresh _ (hRawMarked i))

/-- The majority, complete marked reply word, and minority Pauli sign
select a common raw cell across the original first-axis and pristine
first-reply coordinates. -/
theorem nativeSourcePristineMarkedSectorBranch_refill {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (T : Finset (Fin p.modes.length)) (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
    (hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks)
    (hRawMarked : ∀ i : ↥T, (modes (Fin.cast (hK.trans hFull.symm) i.val)).isSome = true)
    (path : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) modes)
    (request : ℕ → RSPAttemptRequest) (fresh : ∀ i, NativeSourceLowFreshLabel (modes i))
    (hKeep : p.side*p.side ≤ (path.log (p.side*p.side)).retained.length)
    (hRefill : p.side*p.side ≤ ((path.withFreshLabels request fresh).log (p.side*p.side)).retained.length)
    (copied : Fin (p.side*p.side) → Bool) (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel)
    (log refilledLog : RSPAttemptLog) (density refilledDensity : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    {t : ℕ} (q : Fin t → Fin 4) (physical : NativeSourceCanonicalBranchReader (S := S) P p N ℂ)
    (majority : Bool) (word : ↥T → Qubits 9) (neg : Bool) :
    let record := (nativeSourceCanonicalMajority (S := S) P p N pick marks hFull modes hMarked path hKeep copied tags log density,
      nativeSourceCanonicalMarkedAnswers P p N hK T pick marks hFull modes hMarked path hKeep copied tags log density,
      decide (nativeSourceMinorityPauliSign (nativeSourceMinoritySites p.side marks (nativeSourceCopiedOrientation marks copied)) q = -1))
    nativeSourcePristineMarkedSectorBranch P p N hK T q physical majority word neg pick marks hFull modes hMarked
      (path.withFreshLabels request fresh) hRefill copied tags refilledLog refilledDensity =
    if record = (majority,word,neg) then physical pick marks hFull modes hMarked (path.withFreshLabels request fresh)
      hRefill copied tags refilledLog refilledDensity else 0 := by
  intro record
  have hAnswers := nativeSourceCanonicalMarkedAnswers_refill P p N hK T pick marks hFull modes hMarked hRawMarked
    path request fresh hKeep hRefill copied tags log refilledLog density refilledDensity
  unfold nativeSourcePristineMarkedSectorBranch
  dsimp only
  rw [hAnswers]
  rfl

end QSampVerif.HNTest.NativeMeasurement

end


