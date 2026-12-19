-- Prove2me | Definitions.hex_a6.hex_81.Def_CVQC_CCZ_5c9701cde7
-- name    : CVQC_CCZ_5c9701cde7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:33:39.664997+00:00
-- url     : https://prove2.me/theorems/a681a932-a931-5ff7-aca5-7e6b1abc0092
-- title:
--   CCZ Native Original Adaptive Frontier Tail
-- statement:
--   - **CCZ Native Original Adaptive Frontier Tail.** The joint mixed reference of an original retired Bell history can be restricted to its literal complete use report before accounting for the retained physical parent.
--   - **CCZ Native Original Adaptive Future High.** The original adaptive tail mass of first-high histories, including the uniform exterior and unused prepared keys.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalAdaptiveFrontierTail](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveFrontierTail.lean), [Lem_QSampVerif_CCZNativeOriginalAdaptiveFutureHigh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveFutureHigh.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveFrontierTail.lean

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

import Definitions.hex_09.hex_28.Def_CVQC_CCZ_e9bb6e57df
import Definitions.hex_82.hex_83.Def_CVQC_CCZ_6fd190a977


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptiveFrontierTail


set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 8700
set_option synthInstance.maxSize 512
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_N := 14*10
private abbrev cvqcPrivate1_Load := P.OriginalNodeLoadedReference node member
private abbrev cvqcPrivate1_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate1_Ref := P.OriginalDecoderRetainedBasis node member
private abbrev cvqcPrivate1_Passive := P.OriginalNodePassiveSpectators node member
private abbrev cvqcPrivate1_Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev cvqcPrivate1_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate1_SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate1_BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate1_BellHistory (v : ℕ) {n : ℕ} (step : ℕ → RoundStep n) :=
  NativePacketPauliHistory (fun _ => cvqcPrivate1_BellWidth v) (fun j => step (143+j)) 11

/-- The joint mixed reference of an original retired Bell history can
be restricted to its literal complete use report before accounting
for the retained physical parent. -/
theorem originalNodeFrontierBellOuter_reference {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v) (Q : Matrix (Qubits n) (P.cvqcPrivate1_Ref node member) ℂ)
    (hQ : Q * ((1 : Matrix (cvqcPrivate1_Old v) (cvqcPrivate1_Old v) ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ
        P.originalNodeDecoderFixedUseRecord node member split tr raw)) = Q)
    (Ω : Matrix (P.cvqcPrivate1_Passive node member) (P.cvqcPrivate1_Passive node member) ℂ)
    (i : cvqcPrivate1_Inactive v) (l : SyndromeRetiredBank v) :
    let A := originalDecoderActiveBasis v (P.cvqcPrivate1_Ext node member)
    let V := P.originalDecoderActiveLowerBasis node member
    let H := discardedResourceResidual (Q.submatrix id A.symm) i
    let G := discardedResourceResidual (H.submatrix id V.symm) l
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
      Matrix.of (fun a b => if a = raw ∧ b = raw then 1 else 0)
    refMass (liveReference (RegisterBasis v 3) ((δ ⊗ₖ Ω).submatrix D D)) G =
      refMass (liveReference (RegisterBasis v 3) Ω)
        (P.originalNodeFrontierBellOuter node member split tr raw Q i l) := by
  intro A V H G D δ
  let M := liveReference (RegisterBasis v 3) Ω
  let E := P.originalNodeRetiredParentChart node member split tr
  have hLift : (M ⊗ₖ δ).submatrix E E =
      liveReference (RegisterBasis v 3) ((δ ⊗ₖ Ω).submatrix D D) := by
    ext x y
    change (nativePacketUniformReference (RegisterBasis v 3) x.1 y.1 *
        Ω (D x.2).2 (D y.2).2) * δ (D x.2).1 (D y.2).1 =
      nativePacketUniformReference (RegisterBasis v 3) x.1 y.1 *
        (δ (D x.2).1 (D y.2).1 * Ω (D x.2).2 (D y.2).2)
    ring
  have hG := P.originalNodeRetiredOuter_fixedUseRecord node member split tr raw Q hQ i l
  have h := P.originalNodeRetiredParentOperator_reference node member split tr raw G hG M
  dsimp only at h
  change refMass ((M ⊗ₖ δ).submatrix E E) G = _ at h
  rw [hLift] at h
  exact h

/-- The native thirteen-round adaptive tail reference equals the sum
of the original complete public-history reference charges on the
reinstalled parent chart. -/
theorem originalNodeAdaptiveTailBudget_frontier {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (records : Fin 14 → UseBankReports v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr cvqcPrivate1_N (P.cvqcPrivate1_Load node member)) ℂ)
    (Ω : Matrix (P.cvqcPrivate1_Passive node member) (P.cvqcPrivate1_Passive node member) ℂ) :
    let bell (j : ℕ) := step (143+j)
    letI : Fintype (cvqcPrivate1_BellHistory v step) := nativePacketPauliHistoryFintype (fun _ => cvqcPrivate1_BellWidth v) bell 11
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
      Matrix.of (fun a b => if a = records ∧ b = records then 1 else 0)
    P.originalNodeAdaptiveTailBudget node member cap step next prior G'
      (liveReference (RegisterBasis v 3) ((δ ⊗ₖ Ω).submatrix D D)) =
    ∑ a : Qubits (step 141).outW.length, ∑ s : cvqcPrivate1_SynWord v × cvqcPrivate1_SynWord v, ∑ r : Qubits (step 142).outW.length,
      ∑ h : cvqcPrivate1_BellHistory v step,
        let F := originalNodeAdaptiveTailFields v cap step next prior a r h
        let d := originalDecoderAdaptivePauliTape v bell h
        let Q := P.originalNodeCiphertextTail node member cap F s d G'
        ∑ i : cvqcPrivate1_Inactive v, ∑ l : SyndromeRetiredBank v,
          refMass (liveReference (RegisterBasis v 3) Ω)
            (P.originalNodeFrontierBellOuter node member split tr records Q i l) := by
  intro bell G' D δ
  letI : Fintype (cvqcPrivate1_BellHistory v step) := nativePacketPauliHistoryFintype (fun _ => cvqcPrivate1_BellWidth v) bell 11
  unfold originalNodeAdaptiveTailBudget
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro h _
  let F := originalNodeAdaptiveTailFields v cap step next prior a r h
  let d := originalDecoderAdaptivePauliTape v bell h
  let BF := originalNodeFieldSuffix F 143
  let t := prior ++ [(next prior,List.ofFn a)]
  let u := t ++ [(next t,List.ofFn r)]
  let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
  let W := P.originalDecoderFullSyndromePrepare node member
  let K := answerOperator (step 142) (next t) r *
      nativePacketResponsePauli (step 141) (nativeOriginalSyndromeSelector v cap) (next prior) (G'*Sᴴ) a s * Wᴴ
  let Q := P.originalNodeCiphertextTail node member cap F s d G'
  have hQ : Q = originalDecoderDirectOuter cap BF (Equiv.refl _) (fun _ => (false,false)) d K := by
    have he := originalNodeAdaptiveTailFields_syndrome_inverse v cap step next prior a r h
    dsimp only at he
    unfold Q originalNodeCiphertextTail K
    dsimp only
    rw [he.1,he.2.1,he.2.2.1,he.2.2.2]
    rfl
  let E := originalDecoderFinalBasis v (P.cvqcPrivate1_Ref node member)
  let T := (nativePreparedPacketDirectHistoryOperator (fun _ => cvqcPrivate1_BellWidth v) bell
    (fun _ _ => originalDecoderBellSelector v cap) next u
    (fun j _ => originalDecoderPrepareAt v (P.cvqcPrivate1_Ref node member) (Equiv.refl _) j) K 11 h).submatrix id E.symm
  have hT : Q = T := by
    rw [hQ,show BF = originalDecoderAdaptiveFields v cap bell next u h from
      originalNodeAdaptiveTailFields_bell v cap step next prior a r h]
    exact originalDecoderDirectOuter_adaptive cap bell next u h (Equiv.refl _) (fun _ => (false,false)) K
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  let A := originalDecoderActiveBasis v (P.cvqcPrivate1_Ext node member)
  let V := P.originalDecoderActiveLowerBasis node member
  let calcCost (C : Matrix (Qubits n) (P.cvqcPrivate1_Ref node member) ℂ) :=
    let H := discardedResourceResidual (C.submatrix id A.symm) i
    refMass (liveReference (RegisterBasis v 3) ((δ ⊗ₖ Ω).submatrix D D))
      (discardedResourceResidual (H.submatrix id V.symm) l)
  change calcCost T =
    refMass (liveReference (RegisterBasis v 3) Ω) (P.originalNodeFrontierBellOuter node member split tr records Q i l)
  have hProj := P.originalNodeCiphertextTail_fixedUseRecord node member split tr records G (Equiv.refl _) cap F
    (fun _ => (false,false)) s d
  dsimp only at hProj
  rw [← hT]
  exact P.originalNodeFrontierBellOuter_reference node member split tr records Q hProj Ω i l

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptiveFutureHigh


set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 512
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate2_N := 14*10
private abbrev cvqcPrivate2_Load := P.OriginalNodeLoadedReference node member
private abbrev cvqcPrivate2_Passive := P.OriginalNodePassiveSpectators node member
private abbrev cvqcPrivate2_Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate2_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate2_SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate2_BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate2_BellHistory (v : ℕ) {n : ℕ} (step : ℕ → RoundStep n) :=
  NativePacketPauliHistory (fun _ => cvqcPrivate2_BellWidth v) (fun j => step (143+j)) 11
private abbrev cvqcPrivate2_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 cvqcPrivate2_N
private abbrev cvqcPrivate2_Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)

/-- The original adaptive tail mass of first-high histories, including
the uniform exterior and unused prepared keys. -/
noncomputable def originalNodeAdaptiveFutureHighMass {n roles total : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (use : NativePacketPathFields n) (bad : Fin 14) (q : cvqcPrivate2_Mask v)
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (opened : Equiv.Perm (Positions v) → OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (future : Fin roles × Fin (3*7^v) ↪ Fin ambient) (all : Fin total × Fin (3*7^v) ↪ Fin ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range future))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range future)
    (ψ : Equiv.Perm (Positions v) → RegisterBasis v roles → ℂ)
    (ξ : AmbientPacketReference all → ℂ)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr cvqcPrivate2_N (P.cvqcPrivate2_Load node member)) ℂ) : ℝ :=
    let p := P.fullBankPlace node member
    let D := originalCCZOutsideReferenceEquiv p future all hApart hAll
    let E := originalNodeKeyTapeEquiv node member tr
    let χ (π : Equiv.Perm (Positions v)) (k : RegisterKeys v roles) (r : AmbientPacketReference p) :=
      (packetBankPadMatrix π k *ᵥ ψ π) (D r).1 * ξ (D r).2
    let η (π : Equiv.Perm (Positions v)) (k : RegisterKeys v roles) (u : OriginalNodeUnopenedKeys v) (r : P.cvqcPrivate2_Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened π,u)).1 order r * χ π k r.2
    let bell (j : ℕ) := step (143+j)
    letI : Fintype (cvqcPrivate2_BellHistory v step) := nativePacketPauliHistoryFintype (fun _ => cvqcPrivate2_BellWidth v) bell 11
    let raw := nativeCCZOriginalLayerRaw v cap use
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    ∑ a : Qubits (step 141).outW.length, ∑ s : cvqcPrivate2_SynWord v × cvqcPrivate2_SynWord v, ∑ r : Qubits (step 142).outW.length,
    ∑ h : cvqcPrivate2_BellHistory v step,
      let F := originalNodeAdaptiveTailFields v cap step next prior a r h
      let BF := originalNodeFieldSuffix F 143
      let d := originalDecoderAdaptivePauliTape v bell h
      let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
      if (∀ k : Fin cvqcPrivate2_N, nativeUseLayerGroupWidth v k ≤ ((List.ofFn (use.raw k)).take cap).length) ∧
         (36*(3*7^v) ≤ ((List.ofFn a).take cap).length) ∧
         (∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (BF.raw j)).take cap).length) ∧
         (∃ j : cvqcPrivate2_Read split bad, firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
           (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some j) then
        let Q := P.originalNodeCiphertextTail node member cap F s d G'
        (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Positions v),
          (Fintype.card (RegisterKeys v roles) : ℝ)⁻¹ * ∑ k : RegisterKeys v roles,
          (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u : OriginalNodeUnopenedKeys v,
            P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
              (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad (magic π) (η π k u))) Q
      else 0

/-- The first-high exception summed over the entire original adaptive
tail spends at most one authentication factor of its exact original
reference. The early-use and Bell cases share the same bound and
retain the same complete literal future record. -/
theorem originalNodeAdaptiveFutureHighMass_le {n roles total : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (use : NativePacketPathFields n) (bad : Fin 14) (q : cvqcPrivate2_Mask v)
    (aux : Equiv.Perm (Positions v) → UseAuxiliaryPads (Pad (Positions v)))
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (opened : Equiv.Perm (Positions v) → OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (future : Fin roles × Fin (3*7^v) ↪ Fin ambient) (all : Fin total × Fin (3*7^v) ↪ Fin ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range future))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range future)
    (ψ : Equiv.Perm (Positions v) → RegisterBasis v roles → ℂ) (hNorm : ∀ π, nativePlainMass (ψ π) = 1)
    (ξ : AmbientPacketReference all → ℂ)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr cvqcPrivate2_N (P.cvqcPrivate2_Load node member)) ℂ)
    (hMagic : ∀ π, nativePlainMass (magic π) ≤ 1) :
    let p := P.fullBankPlace node member
    let D := originalCCZOutsideReferenceEquiv p future all hApart hAll
    let raw := nativeCCZOriginalLayerRaw v cap use
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    let L := P.originalNodeParentReferenceEquiv node member split tr
    let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
      Matrix.of (fun a b => if a = records ∧ b = records then 1 else 0)
    let Ω := (liveReference (RegisterBasis v roles) (amplitudeDensity ξ)).submatrix D D
    let ρ := liveReference (cvqcPrivate2_Alt v) Ω
    P.originalNodeAdaptiveFutureHighMass node member split tr cap step next prior use bad q magic opened
      order future all hApart hAll ψ ξ G ≤
      (2/3 : ℝ)^(3^v) * P.originalNodeAdaptiveTailBudget node member cap step next prior G'
        (liveReference (RegisterBasis v 3) ((δ ⊗ₖ ρ).submatrix L L)) := by
  intro p D raw records G' L δ Ω ρ
  let bell (j : ℕ) := step (143+j)
  letI : Fintype (cvqcPrivate2_BellHistory v step) := nativePacketPauliHistoryFintype (fun _ => cvqcPrivate2_BellWidth v) bell 11
  unfold originalNodeAdaptiveFutureHighMass
  dsimp only
  have hTail := P.originalNodeAdaptiveTailBudget_frontier node member split tr cap step next prior records G ρ
  dsimp only at hTail
  rw [hTail,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  split
  next hw =>
    obtain ⟨_,_,hWidth,j,hFirst⟩ := hw
    exact P.originalNodeRetiredFirstHigh_futurePad_permAverage node member split tr cap
      (originalNodeAdaptiveTailFields v cap step next prior a r h) bad q s
      (originalDecoderAdaptivePauliTape v bell h) aux magic opened order future all hApart hAll ψ hNorm ξ G
      hWidth hMagic j hFirst raw
  next _ =>
    have hΩ : Ω.PosSemidef :=
      (liveReference_pos (L := RegisterBasis v roles) _ (Matrix.posSemidef_vecMulVec_self_star ξ)).submatrix D
    have hρ : (liveReference (RegisterBasis v 3) ρ).PosSemidef :=
      liveReference_pos (L := RegisterBasis v 3) _ (liveReference_pos (L := cvqcPrivate2_Alt v) _ hΩ)
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
      (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same _).trace_nonneg).1

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


