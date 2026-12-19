-- Prove2me | Definitions.hex_65.hex_c2.Def_CVQC_CCZ_b00b75b3c6
-- name    : CVQC_CCZ_b00b75b3c6
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:15:30.12364+00:00
-- url     : https://prove2.me/theorems/65c29ba3-67c3-5888-988a-fb14105890cd
-- title:
--   CCZ Native Original Adaptive Node Reference
-- statement:
--   - **CCZ Native Original Adaptive Node Reference.** The exact summed budget of the original physical 13-round tail, carrying the original native transcript and both projected ciphertext banks forward on their own physical charts.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalAdaptiveNodeReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveNodeReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveNodeReference.lean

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

import Definitions.hex_00.hex_50.Def_CVQC_CCZ_01deb849ce
import Definitions.hex_d4.hex_38.Def_CVQC_CCZ_47baa1a343



set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ref := P.OriginalDecoderRetainedBasis node member
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Input := RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)
private abbrev Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Fresh (v : ℕ) := RegisterBasis v 11 × RegisterBasis v 11
private abbrev Check (v : ℕ) := (Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)
private abbrev End := 14*10

/-- The exact summed budget of the original physical 13-round tail,
carrying the original native transcript and both projected ciphertext
banks forward on their own physical charts. -/
noncomputable def originalNodeAdaptiveTailBudget {n : ℕ}
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (Ω : Matrix (RegisterBasis v 3 × P.Rest node member) (RegisterBasis v 3 × P.Rest node member) ℂ) : ℝ :=
  let V := P.originalDecoderActiveLowerBasis node member
  let s := step 141
  let i := step 142
  let bell (j : ℕ) := step (143+j)
  let m : ℕ → ℕ := fun _ => BellWidth v
  letI := nativePacketPauliHistoryFintype m bell 11
  let S : Matrix (Syn v × P.Input node member) (Qubits ambient) ℂ := nativeOriginalSyndromePrepare (P.syndromePlace node member)
  let W : Matrix (OriginalDecoderBasis v (P.Ref node member) 0) (P.Input node member) ℂ :=
    P.originalDecoderFullSyndromePrepare node member
  let E := originalDecoderFinalBasis v (P.Ref node member)
  let D := originalDecoderActiveBasis v (P.Ext node member)
  let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (bell j).outW.length => originalDecoderBellSelector v cap raw
  let prep (j : ℕ) (_ : Transcript) := originalDecoderPrepareAt v (P.Ref node member) (Equiv.refl _) j
  let syn (raw : Qubits s.outW.length) := initial ++ [(next initial,List.ofFn raw)]
  let inv (raw : Qubits s.outW.length) (r : Qubits i.outW.length) := syn raw ++ [(next (syn raw),List.ofFn r)]
  let K (raw : Qubits s.outW.length) (q : Syn v × Syn v) :=
    nativePacketResponsePauli s (nativeOriginalSyndromeSelector v cap) (next initial) (G*Sᴴ) raw q
  let A (raw : Qubits s.outW.length) (q : Syn v × Syn v) (r : Qubits i.outW.length) :=
    answerOperator i (next (syn raw)) r * K raw q * Wᴴ
  let endOp (raw : Qubits s.outW.length) (q : Syn v × Syn v) (r : Qubits i.outW.length)
      (hist : NativePacketPauliHistory m bell 11) :=
    nativePreparedPacketDirectHistoryOperator m bell select next (inv raw r) prep (A raw q r) 11 hist
  ∑ raw : Qubits s.outW.length, ∑ q : Syn v × Syn v, ∑ r : Qubits i.outW.length,
    ∑ hist : NativePacketPauliHistory m bell 11, ∑ a : Inactive v, ∑ l : SyndromeRetiredBank v,
      let K := discardedResourceResidual (((endOp raw q r hist).submatrix id E.symm).submatrix id D.symm) a
      refMass Ω (discardedResourceResidual (K.submatrix id V.symm) l)

/-- The original syndrome and decoder path sums spend precisely the
incoming compressed use reference once. The completed use report is
reinserted on its actual physical wire addresses. -/
theorem originalNodeAdaptiveTailBudget_eq {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Raw v) (Ω : Matrix (P.Passive node member) (P.Passive node member) ℂ)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr End (P.Load node member)) ℂ) :
    let F := P.originalNodeLoadedFreshBasis node member
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let δ : Matrix (Raw v) (Raw v) ℂ := Matrix.of fun a b => if a = records ∧ b = records then 1 else 0
    let Ω₀ : Matrix (P.Load node member) (P.Load node member) ℂ :=
      (liveReference (Check v × Fresh v) Ω).submatrix F F
    let Ω₁ := (δ ⊗ₖ Ω).submatrix D D
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    P.originalNodeAdaptiveTailBudget node member cap step next initial G'
      (liveReference (RegisterBasis v 3) Ω₁) =
      refMass (liveReference (NativeUseLayerLive v split tr End) Ω₀) G := by
  intro F D δ Ω₀ Ω₁ G'
  let E := P.originalNodeUseTerminalBasis node member split tr
  let Λ := liveReference (NativeUseLayerLive v split tr End) Ω₀
  have h := P.originalNodeAdaptiveTailRetired_reference node member cap step next initial G'
    (liveReference (RegisterBasis v 3) Ω₁)
  dsimp only at h
  have hR := P.originalNodeTail_uniformReference node member Ω₁
  dsimp only at hR
  have hΩ := P.originalNodeUseTail_uniformReference_eq node member split tr records Ω
  dsimp only at hΩ
  have hG := P.originalNodeUseTerminalOuter_reference node member split tr records G Λ
  dsimp only at hG
  unfold originalNodeAdaptiveTailBudget
  rw [h,hR,← hΩ]
  exact hG

set_option linter.style.haveILetI false in
/-- The complete original adaptive encoder, injection and decoder
reference budget is propagated inside one literal native transcript.
The complete 140-use responses determine the very same syndrome and
decoder prefix used by its tail budget. -/
theorem originalNodeAdaptiveReference_total {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (Ω : Matrix (P.Passive node member) (P.Passive node member) ℂ)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let m := nativeUseLayerGroupWidth v
    let s := step 0
    let use (j : ℕ) := step (1+j)
    letI := nativePacketPauliHistoryFintype m use End
    let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (use j).outW.length => nativeCCZOriginalLayerSelector v cap j raw
    let C (j : ℕ) := NativeUseLayerRegister v split tr j (P.Load node member)
    let fields (r : Qubits s.outW.length) : NativePacketPathFields n := ⟨fun _ => s,fun _ => next initial,fun _ => r⟩
    let G₀ (r : Qubits s.outW.length) := P.originalNodeEncoderOuter node member split tr (fields r) G
    let start (r : Qubits s.outW.length) := initial ++ [(next initial,List.ofFn r)]
    let K (r : Qubits s.outW.length) := nativePreparedPacketDirectHistoryOperator (C := C) m use select next (start r)
      (fun j _ => nativeUseLayerPrepareAt v split tr j) (G₀ r)
    let useFields (r : Qubits s.outW.length) (h : NativePacketPauliHistory m use End) : NativePacketPathFields n :=
      let path := nativePacketHistoryReadPath m use next (start r) h select (fun _ => ∅)
      ⟨path.step,path.msg,path.raw⟩
    let records (r : Qubits s.outW.length) (h : NativePacketPauliHistory m use End) (i : Fin 14) :=
      (useBankRawRecordEquiv v).symm (nativeCCZOriginalLayerRaw v cap (useFields r h) i)
    let tail (r : Qubits s.outW.length) (h : NativePacketPauliHistory m use End) :=
      nativePacketPauliTranscript m use next (start r) End h
    let F := P.originalNodeLoadedFreshBasis node member
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let Ω₀ : Matrix (P.Load node member) (P.Load node member) ℂ :=
      (liveReference (Check v × Fresh v) Ω).submatrix F F
    let Ω₁ (raw : Raw v) :=
      ((Matrix.of (fun a b => if a = raw ∧ b = raw then (1 : ℂ) else 0) ⊗ₖ Ω).submatrix D D)
    let E := P.originalNodeLoadedInputBasis node member split tr
    let W := P.originalNodeEncoderMatrix node
    let ρ := (liveReference (NativeUseLayerLive v split tr 0) Ω₀).submatrix E E
    (∑ r : Qubits s.outW.length, ∑ h : NativePacketPauliHistory m use End,
      P.originalNodeAdaptiveTailBudget node member cap step next (tail r h)
        (P.originalNodeUseTerminalOuter node member split tr (records r h) (K r End h))
        (liveReference (RegisterBasis v 3) (Ω₁ (records r h)))) = refMass (Wᴴ * ρ * W) G := by
  intro m s use select C fields G₀ start K useFields records tail F D Ω₀ Ω₁ E W ρ
  letI := nativePacketPauliHistoryFintype m use End
  let R := liveReference (NativeUseLayerLive v split tr End) Ω₀
  have hPoint (r : Qubits s.outW.length) (h : NativePacketPauliHistory m use End) :
      P.originalNodeAdaptiveTailBudget node member cap step next (tail r h)
        (P.originalNodeUseTerminalOuter node member split tr (records r h) (K r End h))
        (liveReference (RegisterBasis v 3) (Ω₁ (records r h))) = refMass R (K r End h) :=
    P.originalNodeAdaptiveTailBudget_eq node member split tr (records r h) Ω cap step next (tail r h) (K r End h)
  simp only [hPoint]
  exact P.originalNodeAdaptiveEncoderUse_reference node member split tr cap step next initial Ω₀ G

/-- Complete continuing transcript, physical use reports, and ciphertext
operator of a single encoder and fourteen-use history. -/
noncomputable def originalNodeAdaptiveUseResult {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (r : Qubits (step 0).outW.length)
    (h : NativePacketPauliHistory (nativeUseLayerGroupWidth v) (fun j => step (1+j)) End) :
    Transcript × Raw v × Matrix (Qubits n) (NativeUseLayerRegister v split tr End (P.Load node member)) ℂ :=
  let m := nativeUseLayerGroupWidth v
  let s := step 0
  let use (j : ℕ) := step (1+j)
  let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (use j).outW.length => nativeCCZOriginalLayerSelector v cap j raw
  let C (j : ℕ) := NativeUseLayerRegister v split tr j (P.Load node member)
  let fields (r : Qubits s.outW.length) : NativePacketPathFields n := ⟨fun _ => s,fun _ => next initial,fun _ => r⟩
  let G₀ (r : Qubits s.outW.length) := P.originalNodeEncoderOuter node member split tr (fields r) G
  let start (r : Qubits s.outW.length) := initial ++ [(next initial,List.ofFn r)]
  let K (r : Qubits s.outW.length) := nativePreparedPacketDirectHistoryOperator (C := C) m use select next (start r)
    (fun j _ => nativeUseLayerPrepareAt v split tr j) (G₀ r)
  let useFields (r : Qubits s.outW.length) (h : NativePacketPauliHistory m use End) : NativePacketPathFields n :=
    let path := nativePacketHistoryReadPath m use next (start r) h select (fun _ => ∅)
    ⟨path.step,path.msg,path.raw⟩
  let records (r : Qubits s.outW.length) (h : NativePacketPauliHistory m use End) (i : Fin 14) :=
    (useBankRawRecordEquiv v).symm (nativeCCZOriginalLayerRaw v cap (useFields r h) i)
  let tail (r : Qubits s.outW.length) (h : NativePacketPauliHistory m use End) :=
    nativePacketPauliTranscript m use next (start r) End h
  (tail r h,records r h,K r End h)

/-- Sum the actual original round-zero and 140-use records before the
syndrome clock, using their literal outgoing ciphertext operator and
complete continuing transcript. -/
noncomputable def originalNodeAdaptiveUseReferenceSum {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (read : Transcript → (Fin 14 → UseBankReports v) →
      Matrix (Qubits n) (NativeUseLayerRegister v split tr End (P.Load node member)) ℂ → ℝ) : ℝ :=
  let m := nativeUseLayerGroupWidth v
  let use (j : ℕ) := step (1+j)
  letI := nativePacketPauliHistoryFintype m use End
  ∑ r : Qubits (step 0).outW.length, ∑ h : NativePacketPauliHistory m use End,
    let result := P.originalNodeAdaptiveUseResult node member split tr cap step next initial G r h
    read result.1 result.2.1 result.2.2

theorem originalNodeAdaptiveUseReferenceSum_eq {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (Ω : Matrix (P.Passive node member) (P.Passive node member) ℂ)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let E := P.originalNodeParentReferenceEquiv node member split tr
    let F := P.originalNodeLoadedFreshBasis node member
    let B := P.originalNodeLoadedInputBasis node member split tr
    let W := P.originalNodeEncoderMatrix node
    let Ω₀ := (liveReference (Check v × Fresh v) Ω).submatrix F F
    let X := (liveReference (NativeUseLayerLive v split tr 0) Ω₀).submatrix B B
    P.originalNodeAdaptiveUseReferenceSum node member split tr cap step next initial G
      (fun tail records K =>
        let δ : Matrix (Raw v) (Raw v) ℂ := Matrix.of (fun a b => if a = records ∧ b = records then 1 else 0)
        P.originalNodeAdaptiveTailBudget node member cap step next tail
          (P.originalNodeUseTerminalOuter node member split tr records K)
          (liveReference (RegisterBasis v 3) ((δ ⊗ₖ Ω).submatrix E E))) = refMass (Wᴴ * X * W) G := by
  intro E F B W Ω₀ X
  exact P.originalNodeAdaptiveReference_total node member split tr Ω cap step next initial G

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


