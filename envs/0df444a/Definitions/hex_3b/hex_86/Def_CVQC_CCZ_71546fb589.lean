-- Prove2me | Definitions.hex_3b.hex_86.Def_CVQC_CCZ_71546fb589
-- name    : CVQC_CCZ_71546fb589
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:19:31.88175+00:00
-- url     : https://prove2.me/theorems/3b862157-1c21-5bf7-962e-524c22ef5099
-- title:
--   CCZ Native Original Clipped Node Reports
-- statement:
--   - **CCZ Native Original Clipped Node Reports.** The strict typed node and its actual clipped original reply have exactly the same authenticated prefix in each of the 154 rounds.
--   - **CCZ Native Original Encoder Permutation.** The original encoder is a permutation of only its CNOT packet bank. Its matrix therefore acts by pulling back both fully mixed and coherent ciphertext inputs on this same physical chart.
--   - **CCZ Native Original First High Reference.** At one fixed original 154-round ciphertext history the first-high Bell reference is exactly the sum of the adaptive budget's two actual retired ciphertext bands, with the complete use reply fixed.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalClippedNodeReports](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalClippedNodeReports.lean), [Lem_QSampVerif_CCZNativeOriginalEncoderPermutation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalEncoderPermutation.lean), [Lem_QSampVerif_CCZNativeOriginalFirstHighReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFirstHighReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalClippedNodeReports.lean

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

import Definitions.hex_8d.hex_fc.Def_CVQC_CCZ_320db217f8
import Definitions.hex_c0.hex_75.Def_CVQC_CCZ_14aa5aeb80
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab
import Definitions.hex_19.hex_ad.Def_CVQC_CCZ_017667deef
import Definitions.hex_51.hex_a3.Def_CVQC_CCZ_9d90f37bbf
import Definitions.hex_65.hex_c2.Def_CVQC_CCZ_b00b75b3c6
import Definitions.hex_60.hex_db.Def_CVQC_CCZ_362f25dd13


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalClippedNodeReports


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9300
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation

private abbrev cvqcPrivate1_Rounds := cczDistillationNodeRounds

private theorem cvqcPrivate1_take_eq_of_report_prefix {n : ℕ} {a b : Str} (ha : n ≤ a.length) (hb : n ≤ b.length)
    (h : (fun j : Fin n => a.getD j.val false) = fun j => b.getD j.val false) : a.take n = b.take n := by
  apply List.ext_getElem
  · rw [List.length_take,List.length_take,Nat.min_eq_left ha,Nat.min_eq_left hb]
  · intro j hja hjb
    have hj : j < n := Nat.lt_of_lt_of_le hja (by rw [List.length_take]; exact Nat.min_le_left _ _)
    rw [List.getElem_take,List.getElem_take,← List.getD_eq_getElem _ _ (hj.trans_le ha),
      ← List.getD_eq_getElem _ _ (hj.trans_le hb)]
    exact congrFun h ⟨j,hj⟩

private theorem cvqcPrivate1_prefix_of_paddedReport {n reports : ℕ} (hReport : n ≤ reports) (a : Str) (ha : n ≤ a.length)
    (b : Qubits n) (h : (fun j : Fin n => a.getD j.val false) = b) :
    a.take n = (List.ofFn (paddedOutcome hReport b)).take n := by
  apply cvqcPrivate1_take_eq_of_report_prefix ha (by simpa only [List.length_ofFn] using hReport)
  exact h.trans (originalPaddedReply_prefix hReport b).symm

/-- The strict typed node and its actual clipped original reply have exactly
the same authenticated prefix in each of the 154 rounds. -/
theorem originalNodeClippedRecord_prefix {v reports : ℕ} (actual : Fin cvqcPrivate1_Rounds → Str)
    (hWidth : ∀ k, cczDistillationVerifiedWidth v k ≤ (actual k).length)
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    let r := originalNodeClippedRecord v actual
    ∀ k, (actual k).take (cczDistillationVerifiedWidth v k) =
      (List.ofFn (originalNodePaddedReply r.1 r.2.1 r.2.2 hUse hSyndrome hBell k)).take (cczDistillationVerifiedWidth v k) := by
  intro r k
  by_cases h0 : k.val = 0
  · have hk : k = ⟨0,by decide⟩ := Fin.ext h0
    rw [hk,cczDistillationVerifiedWidth,cczDistillationRoundAt_encoder]
    rfl
  by_cases hWindow : k.val < 141
  · let q : Fin (14*10) := ⟨k.val-1,by omega⟩
    let p := (finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin (14*10)).symm q
    have hp : (finProdFinEquiv p).val = q.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
    have hk : k = useNodeRound p.1 p.2 := by
      apply Fin.ext
      change k.val = 1+(finProdFinEquiv (p.1,p.2)).val
      rw [show (p.1,p.2) = p from Prod.eta p,hp]
      change k.val = 1+(k.val-1)
      omega
    rw [hk]
    have hRound : cczDistillationRoundAt (useNodeRound p.1 p.2) = .use p.1 p.2 :=
      cczDistillationRoundAt_use p.1 p.2
    have hLen := hWidth (useNodeRound p.1 p.2)
    rw [cczDistillationVerifiedWidth,hRound] at hLen ⊢
    dsimp only at hLen ⊢
    have hPackets : nativeCCZUseFeedbackPackets p.2 = (cczUseReadWord p.2).length := by
      let s := p.2
      change nativeCCZUseFeedbackPackets s = (cczUseReadWord s).length
      clear_value s
      fin_cases s <;> rfl
    rw [hPackets] at hLen
    rw [originalNodePaddedReply_use]
    exact targetCCZClippedBankReports_prefix v reports (fun s => actual (useNodeRound p.1 s)) p.2 hLen (hUse p.2)
  by_cases hSyn : k.val = 141
  · have hk : k = ⟨141,by decide⟩ := Fin.ext hSyn
    rw [hk,cczDistillationVerifiedWidth,cczDistillationRoundAt_syndrome,originalNodePaddedReply_syndrome]
    have hLen := hWidth ⟨141,by decide⟩
    rw [cczDistillationVerifiedWidth,cczDistillationRoundAt_syndrome] at hLen
    apply cvqcPrivate1_prefix_of_paddedReport hSyndrome _ hLen
    exact ((nativeSyndromeRawEquiv v).symm_apply_apply _).symm
  by_cases hDec : k.val = 142
  · have hk : k = ⟨142,by decide⟩ := Fin.ext hDec
    rw [hk,cczDistillationVerifiedWidth,cczDistillationRoundAt_decoder]
    rfl
  have hBound : k.val < 154 := k.isLt
  let g : Fin 11 := ⟨k.val-143,by omega⟩
  have hk : k = originalDecoderReadRound g := by
    apply Fin.ext
    change k.val = 143+(k.val-143)
    omega
  have hRound : cczDistillationRoundAt (originalDecoderReadRound g) = .decoderH g := cczDistillationRoundAt_hadamard g
  rw [hk,cczDistillationVerifiedWidth,hRound,originalNodePaddedReply_decoderH]
  have hLen := hWidth (originalDecoderReadRound g)
  rw [cczDistillationVerifiedWidth,hRound] at hLen
  apply cvqcPrivate1_prefix_of_paddedReport hBell _ hLen
  exact ((nativeSingleBellRawEquiv v).symm_apply_apply _).symm

/-- A strict set of clipped node reports determines the actual controller path on the complete replies. -/
theorem originalStrictNode_keyPath_onClipped {v depth ambient reports nodes : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes) (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (child : Fin 14 → RegisterKeys v 3) (seed : NativeCCZKeyState v)
    (hValid : seed.Valid ambient nodes)
    (hChild : ∀ i r, P.liveTreePad digits seed (node.childPacket member i r) = child i r)
    (hFresh : ∀ p, P.liveTreePad digits seed (.inr (node,p)) = P.originalPacketPad (.inr (node,p)) digits)
    (hCells : ∀ (i : Fin 14) (g : Fin 3),
      seed.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? = some [])
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first seed.verifierState u = member u)
    (actual : Fin cvqcPrivate1_Rounds → Str) (hWidth : ∀ k, cczDistillationVerifiedWidth v k ≤ (actual k).length)
    (final : RegisterKeys v 42) (scalar : ℂ) :
    let order (i : Fin 14) (g : Fin 3) := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) digits
    let raw := originalNodeClippedRecord v actual
    let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
    Nonempty (OriginalNodeLiteralInputs node member split tracks π order K child raw final scalar decoded) →
    Nonempty (P.HonestCCZNodeLiteralPath node member first digits (P.roundAdvance split tracks node first π orders digits)
      actual seed final) := by
  intro order K raw decoded hData
  obtain ⟨run⟩ := P.originalStrictNode_keyPath node member first hNode digits split tracks π orders order (fun _ _ => rfl)
    hUse hSyndrome hBell child seed hValid hChild hFresh hCells hEarlier raw final scalar hData
  have hPrefix := originalNodeClippedRecord_prefix actual hWidth hUse hSyndrome hBell
  have hSteps := P.nodeTrajectory_prefix_congr split tracks node first π orders digits actual
    (fun k => List.ofFn (originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell k)) run.state hPrefix run.step
  exact ⟨⟨run.state,run.start_eq,hSteps,run.known,run.inputs,run.static,run.finishMember,run.retained,run.away,run.control⟩⟩

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalEncoderPermutation


set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private noncomputable abbrev cvqcPrivate2_Encoder := CCZTreeNode.placePackets (cczEncoderPacket node) P.place

private def cvqcPrivate2_packetCnotPullPerm {v n : ℕ} (g : Fin 2 ↪ Fin n) : Equiv.Perm (RegisterBasis v n) :=
  let f (a : RegisterBasis v n) := Function.update a (g 1) (a (g 1) + a (g 0))
  have h : Function.Involutive f := by
    intro a
    funext j
    by_cases hj : j = g 1
    · subst j
      have hNe : g (0 : Fin 2) ≠ g 1 := fun he => (by decide : (0 : Fin 2) ≠ 1) (g.injective he)
      simp only [f,Function.update_self,Function.update_of_ne hNe]
      funext u
      exact (by decide : ∀ a b : ZMod 2, (a+b)+b=a) (a (g 1) u) (a (g 0) u)
    · simp only [f,Function.update_of_ne hj]
  h.toPerm f

private def cvqcPrivate2_packetCnotWordPullPerm (v n : ℕ) : List (Fin 2 ↪ Fin n) → Equiv.Perm (RegisterBasis v n)
  | [] => Equiv.refl _
  | g :: gs => (cvqcPrivate2_packetCnotWordPullPerm v n gs).trans (cvqcPrivate2_packetCnotPullPerm g)

private theorem cvqcPrivate2_packetCnotWordPullPerm_apply {v n : ℕ} {Ref : Type*}
    (gs : List (Fin 2 ↪ Fin n)) (φ : RegisterBasis v n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    runAddressedCnotCipher id gs φ a r = φ (cvqcPrivate2_packetCnotWordPullPerm v n gs a) r := by
  induction gs generalizing φ with
  | nil => rfl
  | cons g gs ih =>
    change runAddressedCnotCipher id gs (physicalCNOTAt g φ) a r = _
    exact ih (physicalCNOTAt g φ)

private noncomputable def cvqcPrivate2_placedPacketPerm {v n m : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin m)
    (u : Equiv.Perm (RegisterBasis v n)) : Equiv.Perm (Qubits m) :=
  let E := ambientPacketBasis place
  E.trans ((u.prodCongr (Equiv.refl _)).trans E.symm)

private theorem cvqcPrivate2_placedPacketPerm_chart {v n m : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin m)
    (u : Equiv.Perm (RegisterBasis v n)) (x : Qubits m) :
    let E := ambientPacketBasis place
    E (cvqcPrivate2_placedPacketPerm place u x) = (u (E x).1,(E x).2) := by
  intro E
  exact E.apply_symm_apply _

private theorem cvqcPrivate2_placedPacketPerm_entry {v n m : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin m)
    (u : Equiv.Perm (RegisterBasis v n)) (x : Qubits m) :
    let E := ambientPacketBasis place
    cvqcPrivate2_placedPacketPerm place u x = E.symm (u (E x).1,(E x).2) := rfl

private theorem cvqcPrivate2_placedPacketPerm_outside {v n m : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin m)
    (u : Equiv.Perm (RegisterBasis v n)) (x : Qubits m) (w : Fin m) (hw : w ∉ Set.range place) :
    cvqcPrivate2_placedPacketPerm place u x w = x w := by
  let y := cvqcPrivate2_placedPacketPerm place u x
  have h := congrArg Prod.snd (cvqcPrivate2_placedPacketPerm_chart place u x)
  exact (ambientPacketBasis_unused place y ⟨w,hw⟩).symm.trans
    ((congrFun h ⟨w,hw⟩).trans (ambientPacketBasis_unused place x ⟨w,hw⟩))

private theorem cvqcPrivate2_placedPacketPerm_inside {v n m : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin m)
    (u : Equiv.Perm (RegisterBasis v n)) (x y : Qubits m)
    (h : ((ambientPacketBasis place) x).1 = ((ambientPacketBasis place) y).1)
    (w : Fin m) (hw : w ∈ Set.range place) :
    cvqcPrivate2_placedPacketPerm place u x w = cvqcPrivate2_placedPacketPerm place u y w := by
  rcases hw with ⟨⟨j,w⟩,rfl⟩
  have hx := congrArg Prod.fst (cvqcPrivate2_placedPacketPerm_chart place u x)
  have hy := congrArg Prod.fst (cvqcPrivate2_placedPacketPerm_chart place u y)
  let p := (finProdFinEquiv : Positions v ≃ Fin (3*7^v)).symm w
  have hxy := congrFun (congrFun (hx.trans ((congrArg u h).trans hy.symm)) j) p
  simp only [ambientPacketBasis_used,p,Equiv.apply_symm_apply] at hxy
  exact (by decide : ∀ a b : Bool, packetBit a = packetBit b → a = b) _ _ hxy

/-- The original encoder is a permutation of only its CNOT packet bank.
Its matrix therefore acts by pulling back both fully mixed and coherent
ciphertext inputs on this same physical chart. -/
noncomputable def originalNodeEncoderPull : Equiv.Perm (Qubits ambient) :=
  cvqcPrivate2_placedPacketPerm (P.cvqcPrivate2_Encoder node) (cvqcPrivate2_packetCnotWordPullPerm v 42 (threeBlockCNOTWord outerEncoderGates))

theorem originalNodeEncoderMatrix_permMatrix :
    P.originalNodeEncoderMatrix node = (P.originalNodeEncoderPull node).permMatrix ℂ := by
  let p := P.cvqcPrivate2_Encoder node
  let E := ambientPacketBasis p
  have hAction (ψ : Qubits ambient → ℂ) :
      P.originalNodeEncoderMatrix node *ᵥ ψ = (P.originalNodeEncoderPull node).permMatrix ℂ *ᵥ ψ := by
    rw [Matrix.permMatrix_mulVec,P.originalNodeEncoderMatrix_apply]
    let φ (a : RegisterBasis v 42) (r : AmbientPacketReference p) := ψ (E.symm (a,r))
    have hψ : ambientPacketState p φ = ψ := by
      funext a
      change ψ (E.symm (E a)) = ψ a
      rw [E.symm_apply_apply]
    have hRun : runLayered (nativeOuterEncoderEval p).circ ψ =
        ambientPacketState p (runAddressedCnotCipher id (threeBlockCNOTWord outerEncoderGates) φ) := by
      exact (congrArg (runLayered (nativeOuterEncoderEval p).circ) hψ.symm).trans
        ((nativeOuterEncoderEval_run p φ).trans (congrArg (ambientPacketState p) (runThreeBlockCnot_eq_word _ φ)))
    change runLayered (nativeOuterEncoderEval p).circ ψ = _
    rw [hRun]
    funext a
    let gs := threeBlockCNOTWord outerEncoderGates
    let u := cvqcPrivate2_packetCnotWordPullPerm v 42 gs
    have hs : runAddressedCnotCipher id gs φ (E a).1 (E a).2 = φ (u (E a).1) (E a).2 :=
      cvqcPrivate2_packetCnotWordPullPerm_apply gs φ (E a).1 (E a).2
    change runAddressedCnotCipher id gs φ (E a).1 (E a).2 = ψ (cvqcPrivate2_placedPacketPerm p u a)
    rw [hs,cvqcPrivate2_placedPacketPerm_entry]
  ext a b
  have h := congrFun (hAction (Pi.single b 1)) a
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using h

theorem originalNodeEncoderPull_outside (x : Qubits ambient) (w : Fin ambient)
    (hw : w ∉ Set.range (P.cvqcPrivate2_Encoder node)) : P.originalNodeEncoderPull node x w = x w :=
  cvqcPrivate2_placedPacketPerm_outside (P.cvqcPrivate2_Encoder node) _ x w hw

theorem originalNodeEncoderPull_encoder (x y : Qubits ambient)
    (h : ((ambientPacketBasis (P.cvqcPrivate2_Encoder node)) x).1 = ((ambientPacketBasis (P.cvqcPrivate2_Encoder node)) y).1)
    (w : Fin ambient) (hw : w ∈ Set.range (P.cvqcPrivate2_Encoder node)) :
    P.originalNodeEncoderPull node x w = P.originalNodeEncoderPull node y w :=
  cvqcPrivate2_placedPacketPerm_inside (P.cvqcPrivate2_Encoder node) _ x y h w hw

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighReference


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate3_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate3_Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev cvqcPrivate3_Fresh (v : ℕ) := RegisterBasis v 11
private abbrev cvqcPrivate3_SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

private theorem cvqcPrivate3_decoderRightReference_eq {v : ℕ} {R B : Type*} [Fintype R]
    (I : Fintype (OriginalDecoderPadReference v R))
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (V : Matrix R R ℂ)
    (h : letI := I; G *((1 : Matrix (cvqcPrivate3_Old v) _ ℂ) ⊗ₖ ((1 : Matrix (cvqcPrivate3_Fresh v) _ ℂ) ⊗ₖ V)) = G) :
    originalDecoderWithExternalReference G V = G := by
  let body (J : Fintype (OriginalDecoderPadReference v R)) : Prop :=
    letI := J
    G *((1 : Matrix (cvqcPrivate3_Old v) _ ℂ) ⊗ₖ ((1 : Matrix (cvqcPrivate3_Fresh v) _ ℂ) ⊗ₖ V)) = G
  let J : Fintype (OriginalDecoderPadReference v R) := instFintypeProd (cvqcPrivate3_Old v) (cvqcPrivate3_Fresh v × R)
  have hEnum : I = J := Subsingleton.elim _ _
  change body J
  exact Eq.mp (congrArg body hEnum) h

theorem decoderInactiveResidual_reference {v : ℕ} {R B : Type*}
    [Fintype R] [DecidableEq R] [Fintype B]
    (Ω : Matrix (RegisterBasis v 3 × R) (RegisterBasis v 3 × R) ℂ)
    (Q : Matrix B (OriginalDecoderPadReference v R) ℂ) :
    let E := originalDecoderActiveBasis v R
    (∑ i : cvqcPrivate3_Inactive v, refMass Ω (discardedResourceResidual (Q.submatrix id E.symm) i)) =
      originalDecoderReferenceMass ((liveReference (cvqcPrivate3_Inactive v) Ω).submatrix E E) Q := by
  intro E
  let A := Q.submatrix id E.symm
  let T := liveReference (cvqcPrivate3_Inactive v) Ω
  have h := discardedResourceResidual_reconstruct A Ω
  simp only [Complex.ofReal_natCast] at h
  have hTrace : (∑ i : cvqcPrivate3_Inactive v, refMass Ω (discardedResourceResidual A i)) = refMass T A := by
    simpa only [refMass,T,liveReference,← Complex.re_sum,← Matrix.trace_sum] using
      congrArg (fun M => M.trace.re) h
  exact hTrace.trans (refMass_reindex_columns Q T E.symm)

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate3_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate3_Ret := P.OriginalDecoderRetainedBasis node member
private abbrev cvqcPrivate3_Rest := P.OriginalDecoderNoLowerReference node member
private abbrev cvqcPrivate3_Passive := P.OriginalNodePassiveSpectators node member
private abbrev cvqcPrivate3_Load := P.OriginalNodeLoadedReference node member

/-- At one fixed original 154-round ciphertext history the first-high
Bell reference is exactly the sum of the adaptive budget's two actual
retired ciphertext bands, with the complete use reply fixed. -/
theorem originalNodeFirstHighBell_reference {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.cvqcPrivate3_Load node member)) ℂ)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (s : cvqcPrivate3_SynWord v × cvqcPrivate3_SynWord v) (d : OriginalDecoderPauliTape v) (η : P.cvqcPrivate3_Passive node member → ℂ) :
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let G' := P.originalNodeUseTerminalOuter node member split tr raw G
    let W := P.originalDecoderFullSyndromePrepare node member
    let B := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (G'*Sᴴ) (F.raw 141) s
    let Q := originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) π decoded d ((B*K)*Wᴴ)
    let L := P.originalDecoderLowerBasis node member
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let ξ : P.cvqcPrivate3_Rest node member → ℂ := fun a => η (D a).2
    let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
      Matrix.of (fun a b => if a = raw ∧ b = raw then 1 else 0)
    let Ω := ((δ ⊗ₖ amplitudeDensity η).submatrix D D)
    let Ω₀ := (liveReference (SyndromeRetiredBank v) (amplitudeDensity ξ)).submatrix L L
    let A := originalDecoderActiveBasis v (P.cvqcPrivate3_Ext node member)
    let V := P.originalDecoderActiveLowerBasis node member
    let H (i : cvqcPrivate3_Inactive v) := discardedResourceResidual (Q.submatrix id A.symm) i
    originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) Ω₀)) Q =
      ∑ i : cvqcPrivate3_Inactive v, ∑ l : SyndromeRetiredBank v,
        refMass (liveReference (RegisterBasis v 3) Ω) (discardedResourceResidual ((H i).submatrix id V.symm) l) := by
  intro S G' W B K Q L D ξ δ Ω Ω₀ A V H
  let M := liveReference (RegisterBasis v 3) Ω
  let Ω₁ := (liveReference (SyndromeRetiredBank v) Ω).submatrix L L
  let N := (liveReference (SyndromeRetiredBank v) M).submatrix V V
  have hQ := P.originalNodeCiphertextTail_fixedUseRecord node member split tr raw G π cap F decoded s d
  dsimp only at hQ
  have hProj : originalDecoderWithExternalReference Q
      (P.originalNodeDecoderFixedUseRecord node member split tr raw) = Q :=
    cvqcPrivate3_decoderRightReference_eq (P.originalDecoderRetainedBasis_fintype node member) Q _ hQ
  have hReference : originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) Ω₀)) Q =
      originalDecoderReferenceMass (liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) Ω₁)) Q :=
    P.originalDecoderLowerRetained_fixedReference node member split tr raw η Q hProj
  have hLower (i : cvqcPrivate3_Inactive v) :
      (∑ l : SyndromeRetiredBank v, refMass M (discardedResourceResidual ((H i).submatrix id V.symm) l)) = refMass N (H i) :=
    P.originalDecoderLowerResidual_reference node member M (H i)
  have hN : N = liveReference (RegisterBasis v 3) Ω₁ :=
    P.originalDecoderActiveLowerBasis_uniformReference node member Ω
  have hRetained : (liveReference (cvqcPrivate3_Inactive v) N).submatrix A A =
      liveReference (cvqcPrivate3_Old v) (liveReference (cvqcPrivate3_Fresh v) Ω₁) := by
    rw [hN]
    exact originalDecoderActiveBasis_uniformReference v Ω₁
  rw [hReference]
  calc
    _ = ∑ i : cvqcPrivate3_Inactive v, refMass N (H i) :=
      ((decoderInactiveResidual_reference N Q).trans
        (congrArg (fun X => originalDecoderReferenceMass X Q) hRetained)).symm
    _ = _ := Finset.sum_congr rfl fun i _ => (hLower i).symm

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


