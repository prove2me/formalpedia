-- Prove2me | Definitions.hex_fe.hex_71.Def_CVQC_CCZ_ac59585a1c
-- name    : CVQC_CCZ_ac59585a1c
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:31:11.151243+00:00
-- url     : https://prove2.me/theorems/fe712daf-d346-5094-92da-cb417ee7a564
-- title:
--   CCZ Native Original Syndrome After Use
-- statement:
--   - **CCZ Native Original Syndrome After Use.** Append the original independently twirled syndrome round to any complete original use history. The same outer response includes the literal complete native reply and carries all 84 retired lower packets.
--   - **CCZ Native Original Node Reference.** The original full native syndrome reply and all its measured Pauli coefficients conserve exactly the joint input reference.
--   - **CCZ Native Original Decoder Retained Average.** Original packets left in the live decoder register at its final boundary, along with the distinction between old data and receivers.
--   - **CCZ Native Original Syndrome Reference.** The entire original syndrome Clifford and Fourier read acts independently of every external original wire kept through the command.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalSyndromeAfterUse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalSyndromeAfterUse.lean), [Lem_QSampVerif_CCZNativeOriginalNodeReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeReference.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderRetainedAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderRetainedAverage.lean), [Lem_QSampVerif_CCZNativeOriginalSyndromeReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalSyndromeReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalSyndromeAfterUse.lean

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

import Definitions.hex_f0.hex_d7.Def_CVQC_CCZ_c8875151a0
import Definitions.hex_42.hex_97.Def_CVQC_CCZ_f2ce0f32ad
import Definitions.hex_17.hex_3f.Def_CVQC_CCZ_da06bf9690
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_fb.hex_45.Def_CVQC_CCZ_270b2e02ec
import Definitions.hex_fd.hex_9e.Def_CVQC_TargetCircuit_4f37e8d6ba
import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeAfterUse


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] nativeOriginalSyndromePadTape nativeOriginalSyndromePrepare

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate1_Keys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev cvqcPrivate1_Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

/-- Append the original independently twirled syndrome round to any
complete original use history. The same outer response includes the
literal complete native reply and carries all 84 retired lower packets. -/
theorem originalSyndromeBorn_afterUse {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (step : RoundStep n) (msg : QAlgorithms.Complexity.Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.OriginalUseSyndromeJointRef node member)) ℂ)
    (φ : RegisterBasis v 78 → P.cvqcPrivate1_Ref node member → ℂ) (d : RegisterKeys v 42) :
    let place := P.syndromePlace node member
    let E := P.originalUseSyndromeJointBoundary node member split tr
    letI := Fintype.ofEquiv (Qubits ambient) E.symm
    let e := nativeOriginalSyndromePadTape v
    let m := nativeOriginalSyndromeMaskEquiv v
    let p (q : cvqcPrivate1_Keys v) := e.symm (m q,d)
    let select := nativeOriginalSyndromeSelector v cap
    let G' := G.submatrix id E.symm
    let K := G' * (nativeOriginalSyndromePrepare place)ᴴ
    let F := nativeOriginalSyndromeRetainedInput place π d φ
    let ξ (q : cvqcPrivate1_Keys v) := ambientPacketState place (applyRegisterPads π (p q) φ) ∘ E
    (Fintype.card (cvqcPrivate1_Keys v) : ℂ)⁻¹ • (∑ q : cvqcPrivate1_Keys v,
      if 36*(3*7^v) ≤ ((List.ofFn raw).take cap).length ∧
        zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (p q))) (nativeOriginalSyndromeWord v (select raw)) then
        amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ ξ q))
      else 0) =
    if 36*(3*7^v) ≤ ((List.ofFn raw).take cap).length then
      ∑ q : cvqcPrivate1_Word v × cvqcPrivate1_Word v, ∑ y ∈ nativeOriginalSyndromeAccept v π,
        amplitudeDensity (retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) y q *ᵥ F)
    else 0 := by
  intro place E e m p select G' K F ξ
  let _ : Fintype _ := Fintype.ofEquiv (Qubits ambient) E.symm
  have hG (q : cvqcPrivate1_Keys v) : G' *ᵥ ambientPacketState place (applyRegisterPads π (p q) φ) = G *ᵥ ξ q := by
    have h := Matrix.submatrix_mulVec_equiv G (ambientPacketState place (applyRegisterPads π (p q) φ))
      (Equiv.refl (Qubits n)) E.symm
    change G' *ᵥ ambientPacketState place (applyRegisterPads π (p q) φ) = (G *ᵥ ξ q) ∘ id at h
    simpa only [Function.comp_id] using h
  simp only [← hG]
  exact nativeOriginalSyndromeBorn_conditioned place π cap step msg raw G' φ d

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalNodeReference


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate2_Width (v : ℕ) := 36*(3*7^v)
private abbrev cvqcPrivate2_Word (v : ℕ) := NativeMeasuredWord (cvqcPrivate2_Width v)
private abbrev cvqcPrivate2_Place (v ambient : ℕ) := Fin 78 × Fin (3*7^v) ↪ Fin ambient

/-- The original full native syndrome reply and all its measured Pauli
coefficients conserve exactly the joint input reference. -/
theorem originalSyndromeResponse_reference {v ambient n : ℕ} (place : cvqcPrivate2_Place v ambient)
    (cap : ℕ) (step : RoundStep n) (msg : Str)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (Ω : Matrix (RegisterBasis v 42 × AmbientPacketReference place)
      (RegisterBasis v 42 × AmbientPacketReference place) ℂ) :
    let W := nativeOriginalSyndromePrepare place
    let K := G * Wᴴ
    (∑ raw : Qubits step.outW.length, ∑ q : cvqcPrivate2_Word v × cvqcPrivate2_Word v,
      refMass Ω (nativePacketResponsePauli step (nativeOriginalSyndromeSelector v cap) msg K raw q)) =
      refMass (Wᴴ * extendMeasuredReference (cvqcPrivate2_Width v) Ω * W) G := by
  intro W K
  have h := nativePacketResponsePauli_reference step (nativeOriginalSyndromeSelector v cap) msg K Ω
  dsimp only at h
  rw [h]
  unfold refMass K extendMeasuredReference
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

private theorem cvqcPrivate2_answerOperator_conjugation_trace {n : ℕ} (step : RoundStep n) (msg : Str)
    (Ω : Matrix (Qubits n) (Qubits n) ℂ) :
    ∑ raw : Qubits step.outW.length, ((answerOperator step msg raw)*Ω*(answerOperator step msg raw)ᴴ).trace.re =
      Ω.trace.re := by
  let A := answerOperator step msg
  have h (raw : Qubits step.outW.length) : (A raw * Ω * (A raw)ᴴ).trace.re =
      (Ω * ((A raw)ᴴ * A raw)).trace.re := by
    rw [Matrix.trace_mul_cycle,Matrix.trace_mul_comm]
  simp only [show answerOperator step msg = A from rfl,h,← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum]
  rw [show (∑ x, (A x)ᴴ * A x) = 1 from answerOperator_gram step msg,Matrix.mul_one]

/-- The original inverse-CNOT answer preserves the exact carried
reference budget after summing its full raw reply. Its actual command
need not request an authenticated measured packet. -/
theorem originalInverseDecoderResponse_reference {v n ambient depth : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (step : RoundStep n) (msg : Str)
    (G : Matrix (Qubits n) (RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)) ℂ)
    (Ω : Matrix (OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0)
      (OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0) ℂ) :
    let W := P.originalDecoderFullSyndromePrepare node member
    (∑ raw : Qubits step.outW.length, refMass Ω (answerOperator step msg raw * G * Wᴴ)) =
      refMass (Wᴴ * Ω * W) G := by
  intro W
  unfold refMass
  let D := G * (Wᴴ * Ω * W) * Gᴴ
  have h (raw : Qubits step.outW.length) :
      (((answerOperator step msg raw * G * Wᴴ) * Ω * (answerOperator step msg raw * G * Wᴴ)ᴴ).trace).re =
        ((answerOperator step msg raw * D * (answerOperator step msg raw)ᴴ).trace).re := by
    simp only [D,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  simp only [h]
  exact cvqcPrivate2_answerOperator_conjugation_trace step msg D

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRetainedAverage


set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary
open scoped Classical Matrix Kronecker

/-- Original packets left in the live decoder register at its final
boundary, along with the distinction between old data and receivers. -/
abbrev OriginalDecoderRetainedPacket := OriginalDecoderOutsideData ⊕ Fin 11

/-- The original retained pad book is exactly the independent pads on
the old data packets and fresh receivers in the final physical chart. -/
def originalDecoderRetainedKeyEquiv (v : ℕ) :
    OriginalDecoderOutsidePads v ≃ (OriginalDecoderRetainedPacket → Pad (Positions v)) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm

def originalDecoderRetainedReportEquiv (v : ℕ) (Ref : Type*) :
    OriginalDecoderPadReference v Ref ≃ (OriginalDecoderRetainedPacket → Report v) × Ref :=
  (Equiv.prodAssoc (OriginalDecoderOutsideData → Report v) (Fin 11 → Report v) Ref).symm.trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.prodCongr (Equiv.refl _))

theorem originalDecoderRetainedPad_packetBank {v : ℕ} {Ref : Type*} [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (T : Matrix Ref Ref ℂ) :
    let E := originalDecoderRetainedReportEquiv v Ref
    originalDecoderRetainedPad π o T =
      (packetBankPadMatrix π (originalDecoderRetainedKeyEquiv v o) ⊗ₖ T).submatrix E E := by
  intro E
  let P := originalDecoderRetainedKeyEquiv v o
  let aKey (x : OriginalDecoderPadReference v Ref) (i : OriginalDecoderRetainedPacket) :=
    rawZIndex π (P i) ((E x).1 i)
  let phase (x : OriginalDecoderPadReference v Ref) (i : OriginalDecoderRetainedPacket) :=
    sign ((P i).z ⬝ᵥ ((E x).1 i+(P i).x))
  ext x y
  have hPull : (E y).1 = aKey x ↔
      y.1 = (fun i => rawZIndex π (o.1 i) (x.1 i)) ∧
        y.2.1 = (fun j => rawZIndex π (o.2 j) (x.2.1 j)) := by
    constructor
    · intro h
      exact ⟨funext (fun i => congrFun h (.inl i)),funext (fun j => congrFun h (.inr j))⟩
    · rintro ⟨h₁,h₂⟩
      funext i
      cases i with
      | inl i => exact congrFun h₁ i
      | inr i => exact congrFun h₂ i
  have hPhase : (∏ i, phase x i) =
      (∏ i : OriginalDecoderOutsideData, sign ((o.1 i).z ⬝ᵥ (x.1 i+(o.1 i).x))) *
        (∏ j : Fin 11, sign ((o.2 j).z ⬝ᵥ (x.2.1 j+(o.2 j).x))) := by
    rw [Fintype.prod_sum_type]
    rfl
  unfold originalDecoderRetainedPad
  simp only [Matrix.of_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,packetBankPadMatrix]
  change (if y.1 = _ ∧ y.2.1 = _ then _ else 0) =
    (if (E y).1 = aKey x then ∏ i, phase x i else 0) * T x.2.2 y.2.2
  rw [hPhase,ite_mul,zero_mul]
  exact if_congr hPull.symm rfl rfl

/-- Averaging only the original retained decoder pad book gives the
physical maximally mixed packet reference, with the exact external
partial trace. The shared trap permutation disappears from this law. -/
theorem originalDecoderRetainedPad_average {v : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v))
    (ρ : Matrix (OriginalDecoderPadReference v Ref) (OriginalDecoderPadReference v Ref) ℂ) :
    let E := originalDecoderRetainedReportEquiv v Ref
    let U (o : OriginalDecoderOutsidePads v) := originalDecoderRetainedPad π o (1 : Matrix Ref Ref ℂ)
    (Fintype.card (OriginalDecoderOutsidePads v) : ℂ)⁻¹ •
      (∑ o : OriginalDecoderOutsidePads v, U o * ρ * (U o)ᴴ) =
      (liveReference (OriginalDecoderRetainedPacket → Report v)
        (traceExtracted (ρ.submatrix E.symm E.symm))).submatrix E E := by
  intro E U
  unfold U
  simp only [originalDecoderRetainedPad_packetBank]
  exact packetBankPadMatrix_indexed_average_on π E (originalDecoderRetainedKeyEquiv v) ρ

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeReference


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate4_Width (v : ℕ) := 36*(3*7^v)
private abbrev cvqcPrivate4_Word (v : ℕ) := NativeMeasuredWord (cvqcPrivate4_Width v)
private abbrev cvqcPrivate4_Place (v ambient : ℕ) := Fin 78 × Fin (3*7^v) ↪ Fin ambient

private theorem cvqcPrivate4_runCnotWord_mulVec_external {v n : ℕ} {R : Type*} [Fintype R]
    (gs : List (Fin 2 ↪ Fin n)) (Ω : Matrix R R ℂ) (φ : RegisterBasis v n → R → ℂ) :
    runAddressedCnotCipher id gs (fun a => Ω *ᵥ φ a) = fun a => Ω *ᵥ runAddressedCnotCipher id gs φ a := by
  induction gs generalizing φ with
  | nil => rfl
  | cons g gs ih =>
    change runAddressedCnotCipher id gs (physicalCNOTAt g (fun a => Ω *ᵥ φ a)) =
      fun a => Ω *ᵥ runAddressedCnotCipher id gs (physicalCNOTAt g φ) a
    exact ih (physicalCNOTAt g φ)

private theorem cvqcPrivate4_physicalSyndromeRead_mulVec_external {v : ℕ} {R : Type*} [Fintype R]
    (Ω : Matrix R R ℂ) (φ : RegisterBasis v 78 → R → ℂ)
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) :
    physicalSyndromeRead (fun t => Ω *ᵥ φ t) raw a = Ω *ᵥ physicalSyndromeRead φ raw a := by
  funext r
  unfold physicalSyndromeRead Matrix.mulVec dotProduct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

/-- The entire original syndrome Clifford and Fourier read acts
independently of every external original wire kept through the command. -/
theorem originalSyndromeRead_mulVec_external {v : ℕ} {R : Type*} [Fintype R]
    (Ω : Matrix R R ℂ) (φ : RegisterBasis v 78 → R → ℂ)
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) :
    physicalSyndromeRead (runSyndromeCipher (fun t => Ω *ᵥ φ t)) raw a =
      Ω *ᵥ physicalSyndromeRead (runSyndromeCipher φ) raw a := by
  rw [runSyndromeCipher_eq_word,runSyndromeCipher_eq_word,cvqcPrivate4_runCnotWord_mulVec_external,
    cvqcPrivate4_physicalSyndromeRead_mulVec_external]

/-- The original syndrome preparation intertwines every joint
external operator under its exact placed chart, preserving the
unmeasured lower packets even for a coherent reference. -/
theorem originalSyndromePrepare_intertwinesExternal {v ambient : ℕ} (place : cvqcPrivate4_Place v ambient)
    (Ω : Matrix (AmbientPacketReference place) (AmbientPacketReference place) ℂ) :
    let E := ambientPacketBasis place
    let V := (1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ Ω
    let U := (1 : Matrix (cvqcPrivate4_Word v) (cvqcPrivate4_Word v) ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 42) (RegisterBasis v 42) ℂ) ⊗ₖ Ω)
    let W := nativeOriginalSyndromePrepare place
    U * W = W * V.submatrix E E := by
  intro E V U W
  apply Matrix.mulVec_injective
  funext ξ ⟨z,a,r⟩
  let B (u : RegisterBasis v 78) (s : AmbientPacketReference place) := ξ (E.symm (u,s))
  let c := nativeSyndromeRawEquiv v (bitsEquiv (cvqcPrivate4_Width v) z)
  have hξ : ambientPacketState place B = ξ := ambientPacketState_complete place ξ
  have hV : (V.submatrix E E) *ᵥ ξ = ambientPacketState place (fun j => Ω *ᵥ B j) := by
    have h := Matrix.submatrix_mulVec_equiv V ξ E E
    change (V.submatrix E E) *ᵥ ξ = (V *ᵥ (ξ ∘ E.symm)) ∘ E at h
    rw [h]
    funext t
    change (V *ᵥ (ξ ∘ E.symm)) (E t) = (Ω *ᵥ B (E t).1) (E t).2
    unfold V
    rw [identity_kronecker_mulVec_fiber]
    rfl
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hV]
  have hL : (U *ᵥ (W *ᵥ ξ)) (z,a,r) = (Ω *ᵥ fun s => (W *ᵥ ξ) (z,a,s)) r := by
    unfold U
    rw [identity_kronecker_mulVec_fiber,identity_kronecker_mulVec_fiber]
  rw [hL,nativeOriginalSyndromePrepare_apply]
  have hW (s : AmbientPacketReference place) :
      (W *ᵥ ξ) (z,a,s) = physicalSyndromeRead (runSyndromeCipher B) c a s := by
    rw [← hξ]
    exact nativeOriginalSyndromePrepare_apply place B (z,a,s)
  simp only [hW]
  exact (congrFun (originalSyndromeRead_mulVec_external Ω B c a) r).symm

/-- The original syndrome command spends exactly the maximally mixed
78-packet reference, carrying an arbitrary outside density on the
same 42 live packets after its Fourier read. -/
theorem originalSyndromePrepared_reference {v ambient : ℕ} (place : cvqcPrivate4_Place v ambient)
    (Ω : Matrix (AmbientPacketReference place) (AmbientPacketReference place) ℂ) :
    let E := ambientPacketBasis place
    let W := nativeOriginalSyndromePrepare place
    Wᴴ * extendMeasuredReference (cvqcPrivate4_Width v) (liveReference (RegisterBasis v 42) Ω) * W =
      (liveReference (RegisterBasis v 78) Ω).submatrix E E := by
  intro E W
  let p : ℂ := (Fintype.card (cvqcPrivate4_Word v) : ℂ)⁻¹
  let q : ℂ := (Fintype.card (RegisterBasis v 42) : ℂ)⁻¹
  let U := (1 : Matrix (cvqcPrivate4_Word v) (cvqcPrivate4_Word v) ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 42) (RegisterBasis v 42) ℂ) ⊗ₖ Ω)
  let V := (1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ Ω
  have hW : Wᴴ * W = 1 := nativeOriginalSyndromePrepare_isometry place
  have hU : U * W = W * V.submatrix E E := originalSyndromePrepare_intertwinesExternal place Ω
  have hCard : (Fintype.card (RegisterBasis v 78) : ℂ)⁻¹ = p * q := by
    unfold p q
    rw [nativeOriginalSyndromeChart_card,Nat.cast_mul,mul_inv_rev,mul_comm]
  have hScale : extendMeasuredReference (cvqcPrivate4_Width v) (liveReference (RegisterBasis v 42) Ω) = (p*q) • U := by
    change (p • (1 : Matrix (cvqcPrivate4_Word v) (cvqcPrivate4_Word v) ℂ)) ⊗ₖ
      ((q • (1 : Matrix (RegisterBasis v 42) (RegisterBasis v 42) ℂ)) ⊗ₖ Ω) = _
    rw [Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul,smul_smul]
  have hFull : (liveReference (RegisterBasis v 78) Ω).submatrix E E = (p*q) • V.submatrix E E := by
    change (((Fintype.card (RegisterBasis v 78) : ℂ)⁻¹ • (1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ))
      ⊗ₖ Ω).submatrix E E = _
    rw [Matrix.smul_kronecker,hCard]
    rfl
  rw [hScale,hFull,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,hU,← Matrix.mul_assoc,hW,Matrix.one_mul]

end QSampVerif.TriorthogonalCCZ

end


