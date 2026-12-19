-- Prove2me | Definitions.hex_c4.hex_7f.Def_CVQC_CCZ_26c3ec5223
-- name    : CVQC_CCZ_26c3ec5223
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:58:24.27966+00:00
-- url     : https://prove2.me/theorems/c47f608b-6fa0-5d30-be59-fe7d5a11c986
-- title:
--   CCZ Native Original Arbitrary Node Density
-- statement:
--   - **CCZ Native Original Arbitrary Node Density.** The exact accepted clear histories of the original 140-use layer, with its terminal ciphertext operator on the original syndrome chart.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalArbitraryNodeDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryNodeDensity.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryNodeDensity.lean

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

import Definitions.hex_8e.hex_65.Def_CVQC_CCZ_9795cc3f39
import Definitions.hex_2b.hex_29.Def_CVQC_CCZ_8d51bee5bc



set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6200
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev AuxKey (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N

private theorem clearUseRows_finiteInstances (m : ℕ → ℕ) (C : ℕ → Type*)
    (I J : ∀ k, Fintype (C k)) (d e : ∀ k, DecidableEq (C k))
    (U : ∀ k, Matrix (NativeMeasuredWord (m k) × C (k+1)) (C k) ℂ)
    (raw : ∀ k, NativeMeasuredWord (m k))
    (test : ∀ k, NativeMeasuredWord (m k) → Finset (NativeMeasuredWord (m k)))
    (k h : ℕ) (q : FutureUseMasks m k h) (y : FutureUseOutcomes m raw test k h) (ψ : C k → ℂ) :
    @loadedSuffixPlain m C I d U raw test k h q y ψ = @loadedSuffixPlain m C J e U raw test k h q y ψ := by
  cases Subsingleton.elim I J
  cases Subsingleton.elim d e
  rfl

/-- The exact accepted clear histories of the original 140-use layer,
with its terminal ciphertext operator on the original syndrome chart. -/
noncomputable def originalNodeAfterEncoderHistories {n : ℕ} {A : Type*} [AddCommMonoid A]
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    [Fintype (P.Passive node member)] [DecidableEq (P.Passive node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (records : Fin 14 → UseBankReports v)
    (cap : ℕ) (F : NativePacketPathFields n)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.Load node member)) ℂ)
    (ξ : NativeUseLayerBareRegister v 0 (P.Passive node member) → ℂ)
    (tail : Mask v →
      (RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ) →
      Matrix (Qubits n) (Qubits ambient) ℂ → A) : A :=
  let use := nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tr b
  let rawUse := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
  let C := fun k => NativeUseLayerRegister v split tr k (P.Load node member)
  let WUse := nativeUseLayerPrepareAt (Ref := P.Load node member) v split tr
  let O (qUse : Mask v) := use.fixedDirectPauliOperator (C := C) WUse 0 N qUse G
  let B := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
  let Y := FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π rawUse b)
    (nativeUseLayerOriginalAcceptAt v split tr π rawUse b) 0 N
  let row (qUse : Mask v) (y : Y) w t := nativeUseLayerPhysicalClearRead v split tr π rawUse b qUse y ξ (B.symm (w,t))
  let D (qUse : Mask v) (y : Y) := P.originalNodeArbitraryDecoderData node member split tr (row qUse y)
  ∑ qUse : Mask v, ∑ y : Y,
    tail qUse (D qUse y) (P.originalNodeUseTerminalOuter node member split tr records (O qUse))

/-- Keep the actual original lower pad and native syndrome reply in
the factored ciphertext history of each of the 140-use rows. -/
noncomputable def originalNodeAfterEncoderUseSum {n : ℕ} {A : Type*} [AddCommMonoid A]
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    [Fintype (P.Passive node member)] [DecidableEq (P.Passive node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (records : Fin 14 → UseBankReports v) (lower : Lower v)
    (cap : ℕ) (F : NativePacketPathFields n)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.Load node member)) ℂ)
    (ξ : NativeUseLayerBareRegister v 0 (P.Passive node member) → ℂ)
    (tail : Mask v →
      (RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ) →
      (Word v × Word v → Matrix (Qubits n) (RegisterBasis v 42 × P.Ref node member) ℂ) → A) : A :=
  let place := P.syndromePlace node member
  let L := P.originalNodeCompressedAmbientLowerPad node member split tr π lower
  let K (A : Matrix (Qubits n) (Qubits ambient) ℂ) :=
    nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      ((A * L) * (nativeOriginalSyndromePrepare place)ᴴ) (F.raw 141)
  P.originalNodeAfterEncoderHistories node member split tr π b records cap F G ξ (fun u D A => tail u D (K A))

/-- The factored accepted clear histories of all 153 rounds after
the original encoder, with the original retired pad banks retained. -/
noncomputable def originalNodeAfterEncoderClearDensity {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    [Fintype (P.Passive node member)] [DecidableEq (P.Passive node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (records : Fin 14 → UseBankReports v) (lower : Lower v)
    (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.Load node member)) ℂ)
    (o : OriginalDecoderOutsidePads v)
    (ξ : NativeUseLayerBareRegister v 0 (P.Passive node member) → ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  P.originalNodeAfterEncoderUseSum node member split tr π b records lower cap F G ξ
    (fun _ => P.originalNodeArbitraryTailClearDensity node member π cap F decoded o)

/-- The original post-encoder node averages all three consumed key
fibers at once. It gives the full original arbitrary clear use,
syndrome and decoder histories on the same fixed complete ciphertext
responses, with both original discarded pad banks still available. -/
theorem originalNodeArbitraryAfterEncoder_density {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    [Fintype (P.Spectator node member)] [DecidableEq (P.Spectator node member)]
    [Fintype (P.Passive node member)] [DecidableEq (P.Passive node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (records : Fin 14 → UseBankReports v) (lower : Lower v)
    (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (hWidth : ∀ k : Fin N,
      nativeUseLayerGroupWidth v k ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.Load node member)) ℂ)
    (o : OriginalDecoderOutsidePads v) (ξ : NativeUseLayerBareRegister v 0 (P.Passive node member) → ℂ) :
    let S := nativeOriginalSyndromePadTape v
    let e := nodeSyndromeInputKeyEquiv v
    let m := nativeOriginalSyndromeMaskEquiv v
    let key (d : OriginalDecoderPauliTape v) :=
      (originalDecoderSplitInputPads v).symm ((originalDecoderPadTape v).symm d,o)
    let p (d : OriginalDecoderPauliTape v) (q : AuxKey v) := S.symm (m q,(key d).1)
    let s (d : OriginalDecoderPauliTape v) (q : AuxKey v) := e.symm (p d q)
    let U := nativeCCZOriginalLayerTapeEquiv π split tr b
    let use := nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tr b
    let A := clearSyndromeAncillas v
    let aux (d : OriginalDecoderPauliTape v) (q : AuxKey v) := originalSyndromePaddedAux π (s d q).2 A
    let g := P.originalNodeLoadedSpectators node member
    let passive (t : P.Spectator node member) : P.Passive node member := (t.1,t.2.2)
    let h (d : OriginalDecoderPauliTape v) := P.originalNodeLoadedDecoderAuxiliary node member π (key d).2
    let bare (d : OriginalDecoderPauliTape v) (q : AuxKey v) (a : NativeUseLayerBareRegister v 0 (P.Load node member)) :=
      let t := nativeUseLayerBareMapRef v 0 g a
      P.originalLoadedAncillaryAmplitude node member (aux d q) a.2 *
        (h d t.2 * ξ (nativeUseLayerBareMapRef v 0 passive t))
    let initial (d : OriginalDecoderPauliTape v) (q : AuxKey v) := nativeUseLayerFutureTensor v split tr b 0 (bare d q)
    let pad (d : OriginalDecoderPauliTape v) (q : AuxKey v) (qUse : Mask v) :=
      nativeUseLayerOriginalPadMatrix v split tr π (U.symm (qUse,(s d q).1,lower)) b 0
    (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • ∑ d : OriginalDecoderPauliTape v,
      (Fintype.card (AuxKey v) : ℂ)⁻¹ • ∑ q : AuxKey v,
        (Fintype.card (Mask v) : ℂ)⁻¹ • ∑ qUse : Mask v,
          originalNodePhysicalAfterUse π cap F (p d q) decoded d
            (nativePacketPhysicalSuffix (nativeUseLayerGroupWidth v) use.step use.msg use.raw use.select use.accept 0 N qUse
              (amplitudeDensity (G *ᵥ (pad d q qUse *ᵥ initial d q)))) =
    P.originalNodeAfterEncoderClearDensity node member split tr π b records lower cap F decoded G o ξ := by
  intro S e m key p s U use A aux g passive h bare initial pad
  unfold originalNodeAfterEncoderClearDensity originalNodeAfterEncoderUseSum originalNodeAfterEncoderHistories
  let rawUse := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
  let C := fun k => NativeUseLayerRegister v split tr k (P.Load node member)
  let WUse := nativeUseLayerPrepareAt (Ref := P.Load node member) v split tr
  let O (qUse : Mask v) := use.fixedDirectPauliOperator (C := C) WUse 0 N qUse G
  let Y := FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π rawUse b)
    (nativeUseLayerOriginalAcceptAt v split tr π rawUse b) 0 N
  let T (d : OriginalDecoderPauliTape v) (q : AuxKey v) :=
    nativeUseLayerTerminalPadMatrix (Ref := P.Load node member) v split tr π (s d q).1 lower
  let X (d : OriginalDecoderPauliTape v) (q : AuxKey v) (qUse : Mask v) (y : Y) :=
    nativeUseLayerPhysicalClearRead v split tr π rawUse b qUse y (bare d q)
  let branch (d : OriginalDecoderPauliTape v) (q : AuxKey v) (qUse : Mask v) (y : Y) :=
    originalNodePhysicalAfterUse π cap F (p d q) decoded d
      (amplitudeDensity (O qUse *ᵥ (T d q *ᵥ X d q qUse y)))
  have hUse (d : OriginalDecoderPauliTape v) (q : AuxKey v) :
      (Fintype.card (Mask v) : ℂ)⁻¹ • ∑ qUse : Mask v,
        originalNodePhysicalAfterUse π cap F (p d q) decoded d
          (nativePacketPhysicalSuffix (nativeUseLayerGroupWidth v) use.step use.msg use.raw use.select use.accept 0 N qUse
            (amplitudeDensity (G *ᵥ (pad d q qUse *ᵥ initial d q)))) =
        ∑ qUse : Mask v, ∑ y : Y, branch d q qUse y := by
    have H := originalNodePhysicalAfterUse_useAverage π split tr b cap F hWidth G (initial d q)
      ((s d q).1,lower) (p d q) decoded d
    dsimp only at H
    refine Eq.trans ?_ (Eq.trans H ?_)
    · congr 1
    · apply Finset.sum_congr rfl
      intro qUse _
      apply Finset.sum_congr rfl
      intro y _
      have t : nativeUseLayerTerminalPadAt (Ref := P.Load node member) v split tr π (s d q).1 lower
          (physicalReadPathEnd 0 N) = T d q := by
        change nativeUseLayerTerminalPadAt v split tr π (s d q).1 lower (14*10) = T d q
        unfold nativeUseLayerTerminalPadAt
        rw [dif_pos rfl]
      have hX : nativeCCZOriginalLiteralClearRow π split tr rawUse b qUse y (initial d q) = X d q qUse y := by
        unfold nativeCCZOriginalLiteralClearRow X nativeUseLayerPhysicalClearRead initial
        apply clearUseRows_finiteInstances
      change originalNodePhysicalAfterUse π cap F (p d q) decoded d (amplitudeDensity
        ((O qUse * nativeUseLayerTerminalPadAt v split tr π (s d q).1 lower (physicalReadPathEnd 0 N)) *ᵥ
          nativeCCZOriginalLiteralClearRow π split tr rawUse b qUse y (initial d q))) = _
      rw [← Matrix.mulVec_mulVec,t,hX]
      rfl
  simp only [hUse]
  have hSwap : (∑ d : OriginalDecoderPauliTape v, ∑ q : AuxKey v, ∑ u : Mask v, ∑ y : Y, branch d q u y) =
      ∑ u : Mask v, ∑ y : Y, ∑ d : OriginalDecoderPauliTape v, ∑ q : AuxKey v, branch d q u y := by
    rw [← Fintype.sum_prod_type (fun a : OriginalDecoderPauliTape v × AuxKey v => ∑ u : Mask v, ∑ y : Y, branch a.1 a.2 u y)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Fintype.sum_prod_type]
  let c := (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹
  let d := (Fintype.card (AuxKey v) : ℂ)⁻¹
  have hAverage : c • (∑ a : OriginalDecoderPauliTape v, d • ∑ q : AuxKey v, ∑ u : Mask v, ∑ y : Y, branch a q u y) =
      ∑ u : Mask v, ∑ y : Y, c • (∑ a : OriginalDecoderPauliTape v, d • ∑ q : AuxKey v, branch a q u y) := by
    calc
      _ = c • (d • ∑ a : OriginalDecoderPauliTape v, ∑ q : AuxKey v, ∑ u : Mask v, ∑ y : Y, branch a q u y) := by
        simp only [Finset.smul_sum]
      _ = c • (d • ∑ u : Mask v, ∑ y : Y, ∑ a : OriginalDecoderPauliTape v, ∑ q : AuxKey v, branch a q u y) :=
        congrArg (fun A => c • (d • A)) hSwap
      _ = _ := by simp only [Finset.smul_sum]
  rw [hAverage]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro y _
  have H := P.originalNodeArbitraryTail_density node member split tr π rawUse b u y records lower cap F decoded (O u) o ξ
  dsimp only at H
  refine Eq.trans ?_ (Eq.trans H ?_)
  · dsimp only [c,d,branch,T,X,p,s,key,S,m,e,bare,aux,A,h,g,passive]
    rfl
  · rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


