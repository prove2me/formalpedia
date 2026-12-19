-- Prove2me | Definitions.hex_19.hex_ad.Def_CVQC_CCZ_017667deef
-- name    : CVQC_CCZ_017667deef
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:50:59.590959+00:00
-- url     : https://prove2.me/theorems/19ad2290-1712-57ee-8527-0923774793e9
-- title:
--   CCZ Native Original Decoder Good Output
-- statement:
--   - **CCZ Native Original Decoder Good Output.** The ideal physical first magic triple under its original live keys, tensored with the unchanged external column.
--   - **CCZ Native Original Encoder Response.** The literal original round-zero public encoder, prior to any child use or controlled resource choice.
--   - **CCZ Native Original Initial Arbitrary.** The original working pad acts jointly on the 84 initial working packets. Their amplitude can contain any coherently correlated child columns and any untouched external reference.
--   - **CCZ Native Original Lower Key Transport.** The complete complement of the original lower bank consists of the original decoder H endpoints and the remaining external reference.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderGoodOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderGoodOutput.lean), [Lem_QSampVerif_CCZNativeOriginalEncoderResponse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalEncoderResponse.lean), [Lem_QSampVerif_CCZNativeOriginalInitialArbitrary](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalInitialArbitrary.lean), [Lem_QSampVerif_CCZNativeOriginalLowerKeyTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLowerKeyTransport.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderGoodOutput.lean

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

import Definitions.hex_49.hex_10.Def_CVQC_CCZ_86be581496
import Definitions.hex_b9.hex_fe.Def_CVQC_CCZ_7f5201bdb0
import Definitions.hex_43.hex_24.Def_CVQC_CCZ_9f02187161
import Definitions.hex_ce.hex_33.Def_CVQC_CCZ_826aa7c2f6
import Definitions.hex_62.hex_fc.Def_CVQC_CCZ_dc498d2dcb
import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91
import Definitions.hex_04.hex_30.Def_CVQC_CCZ_c03914bed3
import Definitions.hex_10.hex_d1.Def_CVQC_CCZ_d7e8704494


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderGoodOutput


set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 1100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

attribute [local irreducible] originalDecoderWorkingOutputEquiv originalDecoderWorkingOutput
  originalDecoderFinalOutsidePads originalDecoderFinalKeys originalDecoderRetainedPad

private noncomputable def cvqcPrivate1_magic : Qubits 3 → ℂ := fun b => (magicState (b 0,b 1,b 2) : ℂ)

/-- The ideal physical first magic triple under its original live keys,
tensored with the unchanged external column. -/
noncomputable def originalDecoderLiveMagicColumn {v : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3) (η : R → ℂ)
    (x : RegisterBasis v 3 × R) : ℂ := authenticatedMagicColumn π k x.1 * η x.2

/-- The original clear output before its final retained pad, on the
actual original physical decoder chart and arbitrary outside reference. -/
noncomputable def originalDecoderPlainMagicColumn {v : ℕ} {R : Type*} (η : R → ℂ)
    (x : OriginalDecoderPadReference v R) : ℂ :=
  encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (decodedColumns cvqcPrivate1_magic cvqcPrivate1_magic η) (originalDecoderWorkingOutput x) x.2.2

/-- The actual accepted original magic column is exactly the clear
physical output followed by the final retained pads. -/
theorem originalDecoderMagicColumn_finalPad {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) (η : R → ℂ) :
    originalDecoderMagicColumn π o b η =
      originalDecoderRetainedPad π (originalDecoderFinalOutsidePads π o b) (1 : Matrix R R ℂ) *ᵥ
        originalDecoderPlainMagicColumn η := by
  let E := originalDecoderWorkingOutputEquiv v R
  let k := originalDecoderFinalKeys π o b
  let f (x : RegisterBasis v 42 × R) := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (decodedColumns cvqcPrivate1_magic cvqcPrivate1_magic η) x.1 x.2
  have hPlain (a : OriginalDecoderPadReference v R) :
      originalDecoderPlainMagicColumn η a = f (originalDecoderWorkingOutput a,a.2.2) := rfl
  have hΞ : originalDecoderPlainMagicColumn η ∘ E.symm = f := by
    funext x
    have h := originalDecoderWorkingOutputEquiv_apply (E.symm x)
    change E (E.symm x) = _ at h
    rw [Equiv.apply_symm_apply] at h
    simpa only [Function.comp_apply,hPlain] using congrArg f h.symm
  funext x
  have hPad := originalDecoderFinalOutsidePads_matrix π o b (1 : Matrix R R ℂ)
  dsimp only at hPad
  calc
    _ = encodeRegister v 42 π k (decodedColumns cvqcPrivate1_magic cvqcPrivate1_magic η) (E x).1 (E x).2 := by
      rw [originalDecoderWorkingOutputEquiv_apply]
      rfl
    _ = applyRegisterPads π k (encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩)
        (decodedColumns cvqcPrivate1_magic cvqcPrivate1_magic η)) (E x).1 (E x).2 :=
      (applyRegisterPads_encodeRegister π k _ _ _).symm
    _ = ((packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ f) (E x) := by
      rw [matrixTensorIdentity_mulVec,packetBankPadMatrix_mulVec]
      rfl
    _ = _ := by
      have h := Matrix.submatrix_mulVec_equiv (packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ))
        (originalDecoderPlainMagicColumn η) E E
      rw [hΞ] at h
      rw [hPad]
      exact (congrFun h x).symm


/-- Tracing the exact retired original decoder slots leaves the first
magic triple with precisely its retained pads and its joint reference. -/
theorem originalDecoderDecodedColumn_traceInactive {v : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (η : R → ℂ) :
    let E := originalDecoderActiveBasis v R
    let C (x : OriginalDecoderPadReference v R) :=
      encodeRegister v 42 π k (decodedColumns cvqcPrivate1_magic cvqcPrivate1_magic η) (originalDecoderWorkingOutput x) x.2.2
    traceExtracted ((amplitudeDensity C).submatrix E.symm E.symm) =
      amplitudeDensity (originalDecoderLiveMagicColumn π (k ∘ firstCandidateAddress) η) := by
  intro E C
  let F := Equiv.arrowCongr originalDecoderInactiveWorkingEquiv (Equiv.refl (Report v))
  let S := selectedRegister firstCandidateAddress (Report v)
  have hx (o : OriginalDecoderInactiveSlot → Report v) (x : RegisterBasis v 3 × R) :
      originalDecoderWorkingOutput (E.symm (o,x)) = S.symm (x.1,F o) := by
    apply S.injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · have h := originalDecoderActiveBasis_report (E.symm (o,x))
      change (E (E.symm (o,x))).2.1 = _ at h
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    · have h := originalDecoderActiveBasis_inactive (E.symm (o,x))
      change (E (E.symm (o,x))).1 ∘ originalDecoderInactiveWorkingEquiv.symm = _ at h
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
  have hr (o : OriginalDecoderInactiveSlot → Report v) (x : RegisterBasis v 3 × R) :
      (E.symm (o,x)).2.2 = x.2 := by
    have h := congrArg (fun y => y.2.2) (E.apply_symm_apply (o,x))
    exact h
  ext x y
  let g (o : OutsideSelection firstCandidateAddress → Report v) :=
    let W := encodeRegister v 42 π k (decodedColumns cvqcPrivate1_magic cvqcPrivate1_magic η)
    W (S.symm (x.1,o)) x.2 * star (W (S.symm (y.1,o)) y.2)
  change (∑ o, C (E.symm (o,x)) * star (C (E.symm (o,y)))) = _
  have hg (o : OriginalDecoderInactiveSlot → Report v) :
      C (E.symm (o,x)) * star (C (E.symm (o,y))) = g (F o) := by
    simp only [C,g,hx,hr]
  simp only [hg]
  rw [F.sum_comp]
  exact traceDecodedSecondAndAncillas π k η x.1 y.1 x.2 y.2

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalEncoderResponse


set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate2_Ref := P.OriginalNodeLoadedReference node member

private noncomputable def cvqcPrivate2_originalNodeEncoderStep : RoundStep ambient :=
  ⟨[],(nativeOuterEncoderEval (CCZTreeNode.placePackets (cczEncoderPacket node) P.place)).circ,[]⟩

/-- The literal original round-zero public encoder, prior to any
child use or controlled resource choice. -/
noncomputable def originalNodeEncoderMatrix : Matrix (Qubits ambient) (Qubits ambient) ℂ :=
  (P.cvqcPrivate2_originalNodeEncoderStep node).responseMatrix []

theorem originalNodeEncoderMatrix_apply (ψ : QState ambient) :
    P.originalNodeEncoderMatrix node *ᵥ ψ =
      runLayered (nativeOuterEncoderEval (CCZTreeNode.placePackets (cczEncoderPacket node) P.place)).circ ψ := by
  unfold originalNodeEncoderMatrix
  rw [RoundStep.responseMatrix_mulVec]
  change runLayered (nativeOuterEncoderEval (CCZTreeNode.placePackets (cczEncoderPacket node) P.place)).circ
    (loadX [] (padEnc []) ψ) = _
  have hLoad : loadX [] (padEnc []) ψ = ψ := by
    unfold loadX
    have h (i : Fin ambient) : xmask [] (padEnc []) i = false := rfl
    simp only [h,Bool.xor_false]
  rw [hLoad]

theorem originalNodeEncoderMatrix_isometry :
    (P.originalNodeEncoderMatrix node)ᴴ * P.originalNodeEncoderMatrix node = 1 :=
  (P.cvqcPrivate2_originalNodeEncoderStep node).responseMatrix_unitary []

/-- The complete literal ciphertext reply at the original encoder,
with its output columns indexed by the next original physical chart. -/
noncomputable def originalNodeEncoderOuter {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.cvqcPrivate2_Ref node member)) ℂ :=
  (answerOperator (F.step 0) (F.msg 0) (F.raw 0) * G * (P.originalNodeEncoderMatrix node)ᴴ).submatrix id
    (P.originalNodeLoadedInputBasis node member split tr).symm

private theorem cvqcPrivate2_encoderResponse_mulVec {In Mid Out : Type*}
    [Fintype In] [Fintype Mid] [Fintype Out] [DecidableEq In]
    (W : Matrix In In ℂ) (K : Matrix Out Out ℂ) (G : Matrix Out In ℂ) (E : In ≃ Mid) (ψ : In → ℂ)
    (hW : Wᴴ * W = 1) :
    K *ᵥ (G *ᵥ ψ) = ((K * G * Wᴴ).submatrix id E.symm) *ᵥ ((W *ᵥ ψ) ∘ E.symm) := by
  let L := K * G * Wᴴ
  let ξ := W *ᵥ ψ
  have hv : (ξ ∘ E.symm) ∘ E = ξ := funext fun x => congrArg ξ (E.symm_apply_apply x)
  have h := Matrix.submatrix_mulVec_equiv L (ξ ∘ E.symm) (Equiv.refl Out) E.symm
  change (L.submatrix (Equiv.refl Out) E.symm) *ᵥ (ξ ∘ E.symm) = (L *ᵥ ((ξ ∘ E.symm) ∘ E)) ∘ id at h
  rw [hv,Function.comp_id] at h
  change K *ᵥ (G *ᵥ ψ) = (L.submatrix (Equiv.refl Out) E.symm) *ᵥ ((W *ᵥ ψ) ∘ E.symm)
  change K *ᵥ (G *ᵥ ψ) = (L.submatrix (Equiv.refl Out) E.symm) *ᵥ (ξ ∘ E.symm)
  rw [h]
  have hL : L * W = K * G := by
    unfold L
    rw [Matrix.mul_assoc (K*G),hW,Matrix.mul_one]
  unfold ξ
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hL]

/-- The collapsed original round-zero action can be attached to any
incoming joint ciphertext operator and the exact next carrier. -/
theorem originalNodeEncoderOuter_mulVec {n : ℕ} [Fintype (P.cvqcPrivate2_Ref node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ) (ψ : QState ambient) :
    let W := P.originalNodeEncoderMatrix node
    let K := answerOperator (F.step 0) (F.msg 0) (F.raw 0)
    let E := P.originalNodeLoadedInputBasis node member split tr
    K *ᵥ (G *ᵥ ψ) = P.originalNodeEncoderOuter node member split tr F G *ᵥ ((W *ᵥ ψ) ∘ E.symm) := by
  intro W K E
  exact cvqcPrivate2_encoderResponse_mulVec W K G E ψ (P.originalNodeEncoderMatrix_isometry node)

/-- The original round-zero reply acts on the physically loaded
encoded plus state, carrying any disjoint unopened resource or
external amplitude through the public encoder. -/
theorem originalNodeEncoderOuter_loaded {n : ℕ} [Fintype (P.cvqcPrivate2_Ref node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42) (resources : QState ambient)
    (hIndependent : ∀ x, let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
      resources ((ambientPacketBasis place).symm (0,(ambientPacketBasis place x).2)) = resources x) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let initial : QState ambient := fun x => encodeRegister v 42 π keys
      (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
      (ambientPacketBasis place x).1 () * resources x
    let encoded : QState ambient := fun x => encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates keys)
      (fun a (_ : Unit) => outerEncodedPlus a) (ambientPacketBasis place x).1 () * resources x
    let E := P.originalNodeLoadedInputBasis node member split tr
    answerOperator (F.step 0) (F.msg 0) (F.raw 0) *ᵥ (G *ᵥ initial) =
      P.originalNodeEncoderOuter node member split tr F G *ᵥ (encoded ∘ E.symm) := by
  intro place initial encoded E
  have h : P.originalNodeEncoderMatrix node *ᵥ initial = encoded :=
    (P.originalNodeEncoderMatrix_apply node initial).trans (P.outerEncoder_originalResourceProduct node π keys resources hIndependent)
  exact (P.originalNodeEncoderOuter_mulVec node member split tr F G initial).trans
    (congrArg (fun z => P.originalNodeEncoderOuter node member split tr F G *ᵥ (z ∘ E.symm)) h)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalInitialArbitrary


set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate3_Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseResourceTail v split tr 0 10

/-- The original working pad acts jointly on the 84 initial working
packets. Their amplitude can contain any coherently correlated child
columns and any untouched external reference. -/
noncomputable def nativeUseInitialWorkingPadMatrix {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) : Matrix (Fin 14 → RegisterBasis v 6) (Fin 14 → RegisterBasis v 6) ℂ :=
  Matrix.of fun a d => ∏ i, packetBankPadMatrix π (nativeUseOriginalWorkingPads (p i)) (a i) (d i)

private theorem cvqcPrivate3_tensorIdentity_slice {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (M : Matrix A A ℂ) (f : A × R → ℂ) (a : A) (r : R) :
    ((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ f) (a,r) = (M *ᵥ fun u => f (u,r)) a := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply,Matrix.one_apply,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- The actual entire original entry pad factors for arbitrary physical
working input, including a flagged child or entanglement with any
other original live packet. The selected prepared resource banks
retain exactly their separate original ciphertext columns. -/
theorem nativeUseLayerOriginalPadMatrix_initial_arbitrary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (ψ : (Fin 14 → RegisterBasis v 6) → Ref → ℂ) (x : NativeUseLayerRegister v split tr 0 Ref) :
    let E := nativeUseLayerInitialEquiv v split tr Ref
    let ξ (y : NativeUseLayerRegister v split tr 0 Ref) :=
      ψ (fun i => ((E y).1 i).1) (E y).2 *
        ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 ((E y).1 i).2
    let a (i : Fin 14) := ((E x).1 i).1
    let c (i : Fin 14) := ((E x).1 i).2
    (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ ξ) x =
      (nativeUseInitialWorkingPadMatrix π p *ᵥ (fun u => ψ u (E x).2)) a *
        ∏ i, nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (c i) := by
  intro E ξ a c
  let A := Fin 14 → RegisterBasis v 6
  let B := Fin 14 → cvqcPrivate3_Tail v split tr
  let S : (Fin 14 → RegisterBasis v 6 × cvqcPrivate3_Tail v split tr) ≃ A × B :=
    Equiv.arrowProdEquivProdArrow (Fin 14) _ _
  let J := E.trans (S.prodCongr (Equiv.refl Ref))
  let Q (i : Fin 14) := nativeUseResourceTailPadMatrix v split tr π (p i) 0 10
  let M := nativeUseInitialWorkingPadMatrix π p
  let H : Matrix B B ℂ := Matrix.of fun y z => ∏ i, Q i (y i) (z i)
  let N := M ⊗ₖ H
  let f (u : (A × B) × Ref) := ψ u.1.1 u.2 * ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 (u.1.2 i)
  have hP : nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b 0 = (N ⊗ₖ (1 : Matrix Ref Ref ℂ)).submatrix J J := by
    rw [nativeUseLayerOriginalPadMatrix_initial]
    ext u z
    simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.of_apply,Finset.prod_mul_distrib]
    rfl
  have hξ : ξ ∘ J.symm = f := by
    funext u
    obtain ⟨u,rfl⟩ := J.surjective u
    change ξ (J.symm (J u)) = f (J u)
    rw [Equiv.symm_apply_apply]
    rfl
  let r := (E x).2
  have hAt : J x = ((a,c),r) := rfl
  rw [hP,Matrix.submatrix_mulVec_equiv,hξ,Function.comp_apply,hAt,cvqcPrivate3_tensorIdentity_slice]
  let g (z : B) := ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 (z i)
  change ((M ⊗ₖ H) *ᵥ (fun y : A × B => ψ y.1 r * g y.2)) (a,c) = _
  refine (tensorColumn_mulVec M H (fun u => ψ u r) g a c).trans ?_
  apply congrArg ((M *ᵥ fun u => ψ u r) a * ·)
  have hc := matrixProductColumn_mulVec Q (fun i => nativeUseClearResourceTail v split tr (b i) 0 10) c
  change (H *ᵥ g) c = _ at hc
  exact hc.trans (Finset.prod_congr rfl fun i _ =>
    congrFun (nativeUseResourceTailPadMatrix_mulVec_clear v split tr π (p i) (b i) 0 10) (c i))

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalLowerKeyTransport


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate4_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate4_Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate4_RefW := {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member)}
private abbrev cvqcPrivate4_Rest := P.OriginalDecoderNoLowerReference node member
private abbrev cvqcPrivate4_Ret := P.OriginalDecoderRetainedBasis node member
private abbrev cvqcPrivate4_In := RegisterBasis v 42 × P.cvqcPrivate4_Ref node member
private abbrev cvqcPrivate4_Out := OriginalDecoderBasis v (P.cvqcPrivate4_Ret node member) 0
private abbrev cvqcPrivate4_Bank (v : ℕ) := OriginalDecoderRemaining 0 → BellRecord v
private abbrev cvqcPrivate4_Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev cvqcPrivate4_Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev cvqcPrivate4_Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

private theorem cvqcPrivate4_originalUseSyndromeReferenceBasis_eq_of_outsideLower
    (r s : P.cvqcPrivate4_Ref node member)
    (h : (P.originalUseSyndromeReferenceBasis node member r).2 = (P.originalUseSyndromeReferenceBasis node member s).2)
    (p : P.cvqcPrivate4_RefW node member) (hp : p ∉ Set.range (P.originalUseLowerPlace node member)) :
    r p = s p := congrFun h ⟨p,hp⟩

private noncomputable def cvqcPrivate4_originalSyndromeLowerFreshBasis :
    P.cvqcPrivate4_Ref node member ≃ SyndromeRetiredBank v × ((RegisterBasis v 11 × RegisterBasis v 11) × P.cvqcPrivate4_Rest node member) :=
  let E := P.originalNodeSyndromeDecoderExternalBasis node member
  let D := P.originalDecoderLowerBasis node member
  let swap : ((RegisterBasis v 11 × RegisterBasis v 11) × (SyndromeRetiredBank v × P.cvqcPrivate4_Rest node member)) ≃
      SyndromeRetiredBank v × ((RegisterBasis v 11 × RegisterBasis v 11) × P.cvqcPrivate4_Rest node member) :=
    ⟨fun a => (a.2.1,a.1,a.2.2),fun a => (a.2.1,a.1,a.2.2),fun _ => rfl,fun _ => rfl⟩
  E.trans (((Equiv.refl _).prodCongr D).trans swap)

private theorem cvqcPrivate4_originalSyndromeLowerFreshBasis_second
    (x y : P.cvqcPrivate4_Ref node member)
    (h : (P.originalUseSyndromeReferenceBasis node member x).2 = (P.originalUseSyndromeReferenceBasis node member y).2) :
    (P.cvqcPrivate4_originalSyndromeLowerFreshBasis node member x).2 = (P.cvqcPrivate4_originalSyndromeLowerFreshBasis node member y).2 := by
  let chart (r : P.cvqcPrivate4_Ref node member) := P.originalNodeSyndromeDecoderExternalBasis node member r
  let L := P.originalDecoderLowerBasis node member
  let D₁ := P.originalDecoderFirstFreshPlace node member
  let D₂ := P.originalDecoderSecondFreshPlace node member
  let readEq := P.cvqcPrivate4_originalUseSyndromeReferenceBasis_eq_of_outsideLower node member x y h
  change ((chart x).1,(L (chart x).2).2) = ((chart y).1,(L (chart y).2).2)
  apply Prod.ext
  · apply Prod.ext
    · funext j p
      change packetBit (x (D₁ (j,finProdFinEquiv p))) = packetBit (y (D₁ (j,finProdFinEquiv p)))
      apply congrArg packetBit
      refine readEq _ ?_
      rintro ⟨a,ha⟩
      exact P.originalUseLowerWire_ne_decoderFresh node member a j 0 _ (congrArg Subtype.val ha)
    · funext j p
      change packetBit (x (D₂ (j,finProdFinEquiv p)).val) = packetBit (y (D₂ (j,finProdFinEquiv p)).val)
      apply congrArg packetBit
      refine readEq _ ?_
      rintro ⟨a,ha⟩
      exact P.originalUseLowerWire_ne_decoderFresh node member a j 1 _ (congrArg Subtype.val ha)
  · funext j
    change x j.val.val.val = y j.val.val.val
    refine readEq _ ?_
    rintro ⟨p,hp⟩
    exact j.2 ⟨p,Subtype.ext (Subtype.ext hp)⟩

/-- The complete complement of the original lower bank consists of
the original decoder H endpoints and the remaining external reference. -/
theorem originalSyndromeLowerFreshComplement_eq_iff (a b : P.cvqcPrivate4_Ref node member) :
    let E := P.originalUseSyndromeReferenceBasis node member
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let L := P.originalDecoderLowerBasis node member
    (E a).2 = (E b).2 ↔ (J a).1 = (J b).1 ∧ (L (J a).2).2 = (L (J b).2).2 := by
  intro E J L
  let F := P.cvqcPrivate4_originalSyndromeLowerFreshBasis node member
  have h₁ (r : P.cvqcPrivate4_Ref node member) : (E r).1 = (F r).1 :=
    (P.originalDecoderLowerBasis_syndrome node member 0 r).symm
  exact (productCharts_second_eq_iff E F h₁ (P.cvqcPrivate4_originalSyndromeLowerFreshBasis_second node member) a b).trans
    Prod.ext_iff

/-- The original lower pad is a Pauli on the original carried lower
bank inside the decoder's external register. -/
noncomputable def originalDecoderExternalLowerPad
    (π : Equiv.Perm (Positions v)) (k : cvqcPrivate4_Lower v) : Matrix (P.cvqcPrivate4_Ext node member) (P.cvqcPrivate4_Ext node member) ℂ :=
  let E := P.originalDecoderLowerBasis node member
  (packetBankPadMatrix π (originalUseRetiredKeyEquiv v k) ⊗ₖ
    (1 : Matrix (P.cvqcPrivate4_Rest node member) (P.cvqcPrivate4_Rest node member) ℂ)).submatrix E E

/-- The lower key matrix entering the actual syndrome circuit is the
same operator on the external decoder wires, with both original
decoder supplies unchanged. -/
theorem originalNodeCompressedLowerPad_external
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : cvqcPrivate4_Lower v) :
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let Ω := P.originalDecoderExternalLowerPad node member π k
    P.originalNodeCompressedLowerPad node member split tr π k =
      ((1 : Matrix (RegisterBasis v 11 × RegisterBasis v 11) _ ℂ) ⊗ₖ Ω).submatrix J J := by
  intro J Ω
  let E := P.originalUseSyndromeReferenceBasis node member
  have hl (a : P.cvqcPrivate4_Ref node member) : (P.originalDecoderLowerBasis node member (J a).2).1 =
      (P.originalUseSyndromeReferenceBasis node member a).1 := P.originalDecoderLowerBasis_syndrome node member 0 a
  have hComplement (a b : P.cvqcPrivate4_Ref node member) :
      (P.originalUseSyndromeReferenceBasis node member a).2 = (P.originalUseSyndromeReferenceBasis node member b).2 ↔
        (J a).1 = (J b).1 ∧
        (P.originalDecoderLowerBasis node member (J a).2).2 = (P.originalDecoderLowerBasis node member (J b).2).2 :=
    P.originalSyndromeLowerFreshComplement_eq_iff node member a b
  rw [P.originalNodeCompressedLowerPad_physical]
  ext a b
  simp only [Ω,originalDecoderExternalLowerPad,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,hl,hComplement]
  by_cases hj : (J a).1 = (J b).1 <;>
    by_cases hr : (P.originalDecoderLowerBasis node member (J a).2).2 = (P.originalDecoderLowerBasis node member (J b).2).2 <;>
    simp only [hj,hr,and_true,and_false,if_true,if_false,one_mul,mul_one,mul_zero,zero_mul]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


