-- Prove2me | Definitions.hex_8e.hex_65.Def_CVQC_CCZ_9795cc3f39
-- name    : CVQC_CCZ_9795cc3f39
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:57:47.910011+00:00
-- url     : https://prove2.me/theorems/8e6556fb-ae56-507f-b9eb-b032568d8ec5
-- title:
--   CCZ Native Original Arbitrary Node Tail Density
-- statement:
--   - **CCZ Native Original Arbitrary Node Tail Density.** The original grouped clear density after the syndrome and decoder averages, at fixed original retained decoder keys.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalArbitraryNodeTailDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryNodeTailDensity.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryNodeTailDensity.lean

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

import Definitions.hex_4f.hex_53.Def_CVQC_CCZ_e4ec05b4e2
import Definitions.hex_10.hex_d1.Def_CVQC_CCZ_d7e8704494
import Definitions.hex_d5.hex_1d.Def_CVQC_CCZ_b99507a70f



set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4500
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

/-- The original grouped clear density after the syndrome and decoder
averages, at fixed original retained decoder keys. -/
noncomputable def originalNodeArbitraryTailClearDensity {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (o : OriginalDecoderOutsidePads v)
    (D : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (K : Word v × Word v → Matrix (Qubits n) (RegisterBasis v 42 × P.Ref node member) ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let W := P.originalDecoderFullSyndromePrepare node member
  let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
  let T := originalDecoderRetainedPad π o (1 : Matrix (P.OriginalDecoderExternalReference node member) _ ℂ)
  let BF := originalNodeFieldSuffix F 143
  if 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length then
    ∑ s : Word v × Word v, ∑ z ∈ nativeOriginalSyndromeAccept v π,
      let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (z+s.1) D)
      let B := J * K s * Wᴴ
      ∑ d : OriginalDecoderPauliTape v,
        originalDecoderLiteralClearDensity π cap BF decoded (originalDecoderAbsolutePauliTape d) φ
          (originalDecoderDirectOuter cap BF π decoded d B * T)
  else 0

/-- For every actual arbitrary-use clear row, average both remaining
consumed pad fibers of the original node. Every response is the full
original native response, and the original remaining decoder pads
and arbitrary joint reference stay in the output. -/
theorem originalNodeArbitraryTail_density {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    [Fintype (P.Spectator node member)] [DecidableEq (P.Spectator node member)]
    [Fintype (P.Passive node member)] [DecidableEq (P.Passive node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (rawUse : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (qUse : FutureUseMasks (nativeUseLayerGroupWidth v) 0 N)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π rawUse b)
      (nativeUseLayerOriginalAcceptAt v split tr π rawUse b) 0 N)
    (records : Fin 14 → UseBankReports v) (lower : Lower v)
    (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ)
    (o : OriginalDecoderOutsidePads v) (ξ : NativeUseLayerBareRegister v 0 (P.Passive node member) → ℂ) :
    let place := P.syndromePlace node member
    let S := nativeOriginalSyndromePadTape v
    let e := nodeSyndromeInputKeyEquiv v
    let m := nativeOriginalSyndromeMaskEquiv v
    let key (d : OriginalDecoderPauliTape v) :=
      (originalDecoderSplitInputPads v).symm ((originalDecoderPadTape v).symm d,o)
    let p (d : OriginalDecoderPauliTape v) (q : AuxKey v) := S.symm (m q,(key d).1)
    let s (d : OriginalDecoderPauliTape v) (q : AuxKey v) := e.symm (p d q)
    let T (d : OriginalDecoderPauliTape v) (q : AuxKey v) :=
      nativeUseLayerTerminalPadMatrix (Ref := P.Load node member) v split tr π (s d q).1 lower
    let A := clearSyndromeAncillas v
    let aux (d : OriginalDecoderPauliTape v) (q : AuxKey v) := originalSyndromePaddedAux π (s d q).2 A
    let g := P.originalNodeLoadedSpectators node member
    let passive (t : P.Spectator node member) : P.Passive node member := (t.1,t.2.2)
    let h (d : OriginalDecoderPauliTape v) := P.originalNodeLoadedDecoderAuxiliary node member π (key d).2
    let bare (d : OriginalDecoderPauliTape v) (q : AuxKey v) (a : NativeUseLayerBareRegister v 0 (P.Load node member)) :=
      let t := nativeUseLayerBareMapRef v 0 g a
      P.originalLoadedAncillaryAmplitude node member (aux d q) a.2 *
        (h d t.2 * ξ (nativeUseLayerBareMapRef v 0 passive t))
    let X (d : OriginalDecoderPauliTape v) (q : AuxKey v) := nativeUseLayerPhysicalClearRead v split tr π rawUse b qUse y (bare d q)
    let L := P.originalNodeCompressedAmbientLowerPad node member split tr π lower
    let Syn := (P.originalNodeUseTerminalOuter node member split tr records G * L) * (nativeOriginalSyndromePrepare place)ᴴ
    let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141) Syn (F.raw 141)
    let C := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let row w t := nativeUseLayerPhysicalClearRead v split tr π rawUse b qUse y ξ (C.symm (w,t))
    let D := P.originalNodeArbitraryDecoderData node member split tr row
    (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • ∑ d : OriginalDecoderPauliTape v,
      (Fintype.card (AuxKey v) : ℂ)⁻¹ • ∑ q : AuxKey v,
        originalNodePhysicalAfterUse π cap F (p d q) decoded d
          (amplitudeDensity (G *ᵥ (T d q *ᵥ X d q))) =
      P.originalNodeArbitraryTailClearDensity node member π cap F decoded o D K := by
  intro place S e m key p s T A aux g passive h bare X L Syn K C row D
  unfold originalNodeArbitraryTailClearDensity
  let W := P.originalDecoderFullSyndromePrepare node member
  let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
  let P₀ := originalDecoderRetainedPad π o (1 : Matrix (P.OriginalDecoderExternalReference node member) _ ℂ)
  let BF := originalNodeFieldSuffix F 143
  let Tail (d : OriginalDecoderPauliTape v) := originalNodePhysicalAfterSyndrome π cap F decoded d
  let Z (r : P.Ref node member) := P.originalDecoderFullInputBasis node member (0,r)
  let dec (d : OriginalDecoderPauliTape v) (a : RegisterBasis v 42) (r : P.Ref node member) :=
    D a (Z r).2.2.2 * ∏ j : Fin 11, encryptedHadamardResource v π ((key d).2 j).1 ((key d).2 j).2
      ((Z r).1 ⟨j,Nat.zero_le _⟩).2 ((Z r).2.2.1 j)
  let η (d : OriginalDecoderPauliTape v) :=
    nativeOriginalSyndromeRetainedInput place π (key d).1 (syndromeReadProduct (dec d) A)
  let V (d : OriginalDecoderPauliTape v) (s : Word v × Word v) (z : Word v) :=
    amplitudeDensity (retainedDecodedPauliBranch K z s *ᵥ η d)
  let wide := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
  let inState (d : OriginalDecoderPauliTape v) (q : AuxKey v) := G *ᵥ (T d q *ᵥ X d q)
  let O (d : OriginalDecoderPauliTape v) (q : AuxKey v) :=
    if originalNodeSyndromePasses π cap F (p d q) then
      amplitudeDensity (answerOperator (F.step 141) (F.msg 141) (F.raw 141) *ᵥ inState d q)
    else 0
  have hTail (d : OriginalDecoderPauliTape v) (q : AuxKey v) :
      originalNodePhysicalAfterUse π cap F (p d q) decoded d (amplitudeDensity (inState d q)) = Tail d (O d q) := by
    unfold originalNodePhysicalAfterUse O
    split <;> simp_all only [LinearMap.comp_apply,LinearMap.zero_apply,map_zero,amplitudeDensity,physicalConjugation_dyad,Tail]
  have hSyn (d : OriginalDecoderPauliTape v) :
      (Fintype.card (AuxKey v) : ℂ)⁻¹ • (∑ q : AuxKey v, O d q) =
        if wide then ∑ s : Word v × Word v, ∑ z ∈ nativeOriginalSyndromeAccept v π, V d s z else 0 := by
    have H := P.originalNodeArbitraryUseSyndrome_conditioned node member split tr π rawUse b qUse y records lower
      (key d).1 cap (F.step 141) (F.msg 141) (F.raw 141) G A (key d).2 ξ
    dsimp only [A] at H
    dsimp only [O,originalNodeSyndromePasses,inState,V,η,dec,X,bare,h,aux,T,s,p,K,Syn,L,Z,D,C,row,A,g,passive,place,S,e,m,wide]
    refine Eq.trans ?_ (Eq.trans H ?_)
    · congr 1
      apply Finset.sum_congr rfl
      intro q _
      split <;> simp_all only [true_and,if_true,if_false]
    · rfl
  have hMapped (d : OriginalDecoderPauliTape v) :
      (Fintype.card (AuxKey v) : ℂ)⁻¹ • ∑ q : AuxKey v,
        originalNodePhysicalAfterUse π cap F (p d q) decoded d (amplitudeDensity (inState d q)) =
      if wide then ∑ s : Word v × Word v, ∑ z ∈ nativeOriginalSyndromeAccept v π, Tail d (V d s z) else 0 := by
    simp only [hTail]
    rw [← map_sum,← map_smul,hSyn]
    by_cases hw : wide <;> simp only [hw,if_true,if_false,map_zero,map_sum]
  change (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • ∑ d : OriginalDecoderPauliTape v,
    (Fintype.card (AuxKey v) : ℂ)⁻¹ • ∑ q : AuxKey v,
      originalNodePhysicalAfterUse π cap F (p d q) decoded d (amplitudeDensity (inState d q)) = _
  simp only [hMapped]
  by_cases hw : wide
  · have hw' : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length := hw
    simp only [hw,hw',if_true]
    let B (s : Word v × Word v) (z : Word v) (d : OriginalDecoderPauliTape v) := Tail d (V d s z)
    have hSwap : (∑ d : OriginalDecoderPauliTape v, ∑ s : Word v × Word v, ∑ z ∈ nativeOriginalSyndromeAccept v π, B s z d) =
        ∑ s : Word v × Word v, ∑ z ∈ nativeOriginalSyndromeAccept v π, ∑ d : OriginalDecoderPauliTape v, B s z d := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.sum_comm
    change (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • (∑ d : OriginalDecoderPauliTape v, ∑ s : Word v × Word v,
      ∑ z ∈ nativeOriginalSyndromeAccept v π, B s z d) = _
    rw [hSwap,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    have H := P.originalNodeArbitrarySyndromeDecoder_conditioned node member π cap BF decoded o D
      (F.step 142) (F.msg 142) (F.raw 142) K z s
    dsimp only at H
    dsimp only [B,Tail,originalNodePhysicalAfterSyndrome,V,η,dec,J,W,BF,P₀]
    simp only [LinearMap.comp_apply,physicalConjugation_dyad,amplitudeDensity] at H ⊢
    refine Eq.trans ?_ (Eq.trans H ?_)
    · congr 1
    · rfl
  · have hw' : ¬36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length := hw
    simp only [hw,hw',if_false,Finset.sum_const_zero,smul_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


