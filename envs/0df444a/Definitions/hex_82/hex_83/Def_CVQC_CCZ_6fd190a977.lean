-- Prove2me | Definitions.hex_82.hex_83.Def_CVQC_CCZ_6fd190a977
-- name    : CVQC_CCZ_6fd190a977
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:21:25.453756+00:00
-- url     : https://prove2.me/theorems/82838ad9-9f81-5f55-847b-ec992c0053c5
-- title:
--   CCZ Native Original Adaptive Bell High
-- statement:
--   - **CCZ Native Original Adaptive Bell High.** The original high Bell continuation follows the exact syndrome, inverse and Bell path from the complete original use reply prefix. It sums the physical retired positive cells and averages the original trap permutation once over all complete native histories.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalAdaptiveBellHigh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveBellHigh.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveBellHigh.lean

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

import Definitions.hex_24.hex_e0.Def_CVQC_CCZ_82667fa513
import Definitions.hex_3e.hex_d3.Def_CVQC_CCZ_c7f45b72ea



set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8900
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker ComplexOrder

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ref := P.OriginalDecoderRetainedBasis node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev BellHistory {n : ℕ} (v : ℕ) (step : ℕ → RoundStep n) :=
  NativePacketPauliHistory (fun _ => BellWidth v) (fun j => step (143+j)) 11

/-- The original high Bell continuation follows the exact syndrome,
inverse and Bell path from the complete original use reply prefix.
It sums the physical retired positive cells and averages the original
trap permutation once over all complete native histories. -/
noncomputable def originalNodeAdaptiveBellHighMass {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (use : NativePacketPathFields n) (bad : Fin 14) (q : Mask v)
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (η : P.Passive node member → ℂ)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.Load node member)) ℂ) : ℝ :=
  let bell (j : ℕ) := step (143+j)
  letI : Fintype (BellHistory v step) := nativePacketPauliHistoryFintype (fun _ => BellWidth v) bell 11
  let raw := nativeCCZOriginalLayerRaw v cap use
  let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
  let G' := P.originalNodeUseTerminalOuter node member split tr records G
  ∑ a : Qubits (step 141).outW.length, ∑ s : SynWord v × SynWord v, ∑ r : Qubits (step 142).outW.length,
    ∑ h : BellHistory v step,
      let F := originalNodeAdaptiveTailFields v cap step next prior a r h
      let BF := originalNodeFieldSuffix F 143
      let d := originalDecoderAdaptivePauliTape v bell h
      let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
      if (∀ k : Fin (14*10), nativeUseLayerGroupWidth v k ≤ ((List.ofFn (use.raw k)).take cap).length) ∧
         (36*(3*7^v) ≤ ((List.ofFn a).take cap).length) ∧
         (∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (BF.raw j)).take cap).length) ∧
         (∃ j : Fin 11 × Fin 2, firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
           (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some (.inr j)) then
        let Q := P.originalNodeCiphertextTail node member cap F s d G'
        (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Positions v),
          P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
            (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad (magic π) η)) Q
      else 0

/-- The full adaptive original Bell continuation charges the same exact
original 13-round physical tail budget. All private strict Bell labels
are summed inside their deterministic accepted fibers. -/
theorem originalNodeAdaptiveBellHighMass_le {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (use : NativePacketPathFields n) (bad : Fin 14) (q : Mask v)
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (aux : Equiv.Perm (Positions v) → UseAuxiliaryPads (Pad (Positions v)))
    (η : P.Passive node member → ℂ)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.Load node member)) ℂ)
    (hMagic : ∀ π, nativePlainMass (magic π) ≤ 1) :
    let raw := nativeCCZOriginalLayerRaw v cap use
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
      Matrix.of (fun a b => if a = records ∧ b = records then 1 else 0)
    let Ω := (δ ⊗ₖ amplitudeDensity η).submatrix D D
    P.originalNodeAdaptiveBellHighMass node member split tr cap step next prior use bad q magic η G ≤
      (2/3 : ℝ)^(3^v) * P.originalNodeAdaptiveTailBudget node member cap step next prior
        (P.originalNodeUseTerminalOuter node member split tr records G) (liveReference (RegisterBasis v 3) Ω) := by
  intro raw records D δ Ω
  let bell (j : ℕ) := step (143+j)
  letI : Fintype (BellHistory v step) := nativePacketPauliHistoryFintype (fun _ => BellWidth v) bell 11
  let G' := P.originalNodeUseTerminalOuter node member split tr records G
  let V := P.originalDecoderActiveLowerBasis node member
  let A := originalDecoderActiveBasis v (P.Ext node member)
  let E := originalDecoderFinalBasis v (P.Ref node member)
  let M := liveReference (RegisterBasis v 3) Ω
  let F (a : Qubits (step 141).outW.length) (r : Qubits (step 142).outW.length) (h : BellHistory v step) :=
    originalNodeAdaptiveTailFields v cap step next prior a r h
  let t (a : Qubits (step 141).outW.length) := prior ++ [(next prior,List.ofFn a)]
  let u (a : Qubits (step 141).outW.length) (r : Qubits (step 142).outW.length) := t a ++ [(next (t a),List.ofFn r)]
  let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
  let W := P.originalDecoderFullSyndromePrepare node member
  let K (a : Qubits (step 141).outW.length) (s : SynWord v × SynWord v) (r : Qubits (step 142).outW.length) :=
    answerOperator (step 142) (next (t a)) r *
      nativePacketResponsePauli (step 141) (nativeOriginalSyndromeSelector v cap) (next prior) (G'*Sᴴ) a s * Wᴴ
  let Q (a : Qubits (step 141).outW.length) (s : SynWord v × SynWord v) (r : Qubits (step 142).outW.length) (h : BellHistory v step) :=
    let BF := originalNodeFieldSuffix (F a r h) 143
    originalDecoderDirectOuter cap BF (Equiv.refl _) (fun _ => (false,false))
      (originalDecoderAdaptivePauliTape v bell h) (K a s r)
  let adaptiveQ (a : Qubits (step 141).outW.length) (s : SynWord v × SynWord v)
      (r : Qubits (step 142).outW.length) (h : BellHistory v step) :=
    (nativePreparedPacketDirectHistoryOperator (fun _ => BellWidth v) bell
      (fun _ _ => originalDecoderBellSelector v cap) next (u a r)
      (fun j _ => originalDecoderPrepareAt v (P.Ref node member) (Equiv.refl _) j) (K a s r) 11 h).submatrix id E.symm
  have hQ (a : Qubits (step 141).outW.length) (s : SynWord v × SynWord v) (r : Qubits (step 142).outW.length) (h : BellHistory v step) :
      Q a s r h = adaptiveQ a s r h := by
    unfold Q
    rw [originalNodeAdaptiveTailFields_bell]
    exact originalDecoderDirectOuter_adaptive cap bell next (u a r) h (Equiv.refl _) (fun _ => (false,false)) (K a s r)
  have hCast (a : Qubits (step 141).outW.length) (s : SynWord v × SynWord v) (r : Qubits (step 142).outW.length) (h : BellHistory v step) :
      P.originalNodeCiphertextTail node member cap (F a r h) s (originalDecoderAdaptivePauliTape v bell h) G' = Q a s r h := by
    have he := originalNodeAdaptiveTailFields_syndrome_inverse v cap step next prior a r h
    dsimp only at he
    unfold originalNodeCiphertextTail Q K
    dsimp only
    rw [he.1,he.2.1,he.2.2.1,he.2.2.2]
    rfl
  let charge (X : Matrix (Qubits n) (P.Ref node member) ℂ) :=
    ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
      let H := discardedResourceResidual (X.submatrix id A.symm) i
      refMass M (discardedResourceResidual (H.submatrix id V.symm) l)
  have hM : M.PosSemidef := by
    have hδ : δ.PosSemidef := by
      let x (a : Fin 14 → UseBankReports v) : ℂ := if a = records then 1 else 0
      have he : δ = amplitudeDensity x := by
        ext a b
        by_cases ha : a = records <;> by_cases hb : b = records <;>
          simp [δ,x,ha,hb,amplitudeDensity,Matrix.vecMulVec_apply]
      rw [he]
      exact Matrix.posSemidef_vecMulVec_self_star x
    exact liveReference_pos _ ((hδ.kronecker (Matrix.posSemidef_vecMulVec_self_star η)).submatrix D)
  unfold originalNodeAdaptiveBellHighMass originalNodeAdaptiveTailBudget
  dsimp only
  rw [Finset.mul_sum]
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
  change _ ≤ (2/3 : ℝ)^(3^v) * charge (adaptiveQ a s r h)
  let BF := originalNodeFieldSuffix (F a r h) 143
  let d := originalDecoderAdaptivePauliTape v bell h
  let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
  let test := (∀ k : Fin (14*10), nativeUseLayerGroupWidth v k ≤ ((List.ofFn (use.raw k)).take cap).length) ∧
    (36*(3*7^v) ≤ ((List.ofFn a).take cap).length) ∧
    (∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (BF.raw j)).take cap).length) ∧
    (∃ j : Fin 11 × Fin 2, firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some (.inr j))
  change (if test then
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Positions v),
        P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
          (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad (magic π) η))
          (P.originalNodeCiphertextTail node member cap (F a r h) s d G')
    else 0) ≤ _
  by_cases ht : test
  · rw [if_pos ht,hCast]
    obtain ⟨_,_,hw,j,hj⟩ := ht
    simp only [P.originalNodeRetiredBellRefinementMass_oneBad]
    let L := P.originalDecoderLowerBasis node member
    let ξ : P.Rest node member → ℂ := fun a => η (D a).2
    let Ω₀ := (liveReference (SyndromeRetiredBank v) (amplitudeDensity ξ)).submatrix L L
    let μ := originalDecoderReferenceMass
      (liveReference (OriginalDecoderOutsideData → Report v) (liveReference (RegisterBasis v 11) Ω₀)) (Q a s r h)
    have hBudget : μ = charge (Q a s r h) := by
      have he := P.originalNodeFirstHighBell_reference node member split tr records G (Equiv.refl _) cap
        (F a r h) (fun _ => (false,false)) s d η
      dsimp only at he
      change originalDecoderReferenceMass _ (P.originalNodeCiphertextTail node member cap (F a r h) s d G') =
        charge (P.originalNodeCiphertextTail node member cap (F a r h) s d G') at he
      rwa [hCast] at he
    rw [← hQ,← hBudget,mul_comm ((2/3 : ℝ)^(3^v)) μ]
    exact P.originalNodeOneBadDecoderFirstHigh_permAverage node member split tr cap BF raw bad q syn d j aux magic η
      (Q a s r h) hw hMagic hj
  · rw [if_neg ht]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro l _
    exact (Complex.nonneg_iff.mp (hM.mul_mul_conjTranspose_same _).trace_nonneg).1

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


