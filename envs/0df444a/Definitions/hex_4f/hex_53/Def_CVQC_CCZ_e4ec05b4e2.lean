-- Prove2me | Definitions.hex_4f.hex_53.Def_CVQC_CCZ_e4ec05b4e2
-- name    : CVQC_CCZ_e4ec05b4e2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:53:13.991135+00:00
-- url     : https://prove2.me/theorems/4f53bb78-048d-55a9-923d-a561c4dbddf0
-- title:
--   CCZ Native Original Arbitrary Use Syndrome Density
-- statement:
--   - **CCZ Native Original Arbitrary Use Syndrome Density.** Average the original syndrome-use mask on each arbitrary complete use row. The native syndrome reply and all ciphertext reference coordinates remain fixed.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalArbitraryUseSyndromeDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryUseSyndromeDensity.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryUseSyndromeDensity.lean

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

import Definitions.hex_26.hex_32.Def_CVQC_CCZ_a888d84381
import Definitions.hex_43.hex_24.Def_CVQC_CCZ_9f02187161



set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2300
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
private abbrev Aux (v : ℕ) := SyndromeRegisters (Report v → Unit → ℂ)
private abbrev AuxKey (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- Average the original syndrome-use mask on each arbitrary complete
use row. The native syndrome reply and all ciphertext reference
coordinates remain fixed. The original decoder H supply is still
present at its own two endpoints in the clear data row. -/
theorem originalNodeArbitraryUseSyndrome_conditioned {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    [Fintype (P.Spectator node member)] [DecidableEq (P.Spectator node member)]
    [Fintype (P.Passive node member)] [DecidableEq (P.Passive node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (rawUse : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (qUse : FutureUseMasks (nativeUseLayerGroupWidth v) 0 N)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π rawUse b)
      (nativeUseLayerOriginalAcceptAt v split tr π rawUse b) 0 N)
    (records : Fin 14 → UseBankReports v) (lower : Lower v) (retained : RegisterKeys v 42)
    (cap : ℕ) (step : RoundStep n) (msg : QAlgorithms.Complexity.Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ)
    (A : Aux v) (keys : DecoderPairKeys v) (ξ : NativeUseLayerBareRegister v 0 (P.Passive node member) → ℂ) :
    let place := P.syndromePlace node member
    let S := nativeOriginalSyndromePadTape v
    let e := nodeSyndromeInputKeyEquiv v
    let m := nativeOriginalSyndromeMaskEquiv v
    let p (q : AuxKey v) := S.symm (m q,retained)
    let s (q : AuxKey v) := e.symm (p q)
    let T (q : AuxKey v) := nativeUseLayerTerminalPadMatrix (Ref := P.Load node member) v split tr π (s q).1 lower
    let aux (q : AuxKey v) := originalSyndromePaddedAux π (s q).2 A
    let g := P.originalNodeLoadedSpectators node member
    let passive (t : P.Spectator node member) : P.Passive node member := (t.1,t.2.2)
    let h := P.originalNodeLoadedDecoderAuxiliary node member π keys
    let bare (q : AuxKey v) (a : NativeUseLayerBareRegister v 0 (P.Load node member)) :=
      let t := nativeUseLayerBareMapRef v 0 g a
      P.originalLoadedAncillaryAmplitude node member (aux q) a.2 *
        (h t.2 * ξ (nativeUseLayerBareMapRef v 0 passive t))
    let X (q : AuxKey v) := nativeUseLayerPhysicalClearRead v split tr π rawUse b qUse y (bare q)
    let select := nativeOriginalSyndromeSelector v cap
    let L := P.originalNodeCompressedAmbientLowerPad node member split tr π lower
    let K := (P.originalNodeUseTerminalOuter node member split tr records G * L) * (nativeOriginalSyndromePrepare place)ᴴ
    let C := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let row w t := nativeUseLayerPhysicalClearRead v split tr π rawUse b qUse y ξ (C.symm (w,t))
    let D := P.originalNodeArbitraryDecoderData node member split tr row
    let Z (r : P.Ref node member) := P.originalDecoderFullInputBasis node member (0,r)
    let dec (a : RegisterBasis v 42) (r : P.Ref node member) := D a (Z r).2.2.2 *
      ∏ j : Fin 11, encryptedHadamardResource v π (keys j).1 (keys j).2
        ((Z r).1 ⟨j,Nat.zero_le _⟩).2 ((Z r).2.2.1 j)
    let F := nativeOriginalSyndromeRetainedInput place π retained (syndromeReadProduct dec A)
    (Fintype.card (AuxKey v) : ℂ)⁻¹ • (∑ q : AuxKey v,
      if 36*(3*7^v) ≤ ((List.ofFn raw).take cap).length ∧
        zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (p q))) (nativeOriginalSyndromeWord v (select raw)) then
        amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ (T q *ᵥ X q)))
      else 0) =
    if 36*(3*7^v) ≤ ((List.ofFn raw).take cap).length then
      ∑ q : Word v × Word v, ∑ z ∈ nativeOriginalSyndromeAccept v π,
        amplitudeDensity (retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) z q *ᵥ F)
    else 0 := by
  intro place S e m p s T aux g passive h bare X select L K C row D Z dec F
  let E := P.originalNodeUseTerminalBasis node member split tr
  have hX (q : AuxKey v) : X q = fun x => ambientPacketState place
      (syndromeReadProduct dec (aux q)) (E.symm (x,records)) := by
    funext x
    have H := P.originalNodeArbitraryUseRow_syndromeInput node member split tr π rawUse b qUse y (aux q) keys ξ
    dsimp only at H
    have hx := congrFun H (E.symm (x,records))
    change X q (E (E.symm (x,records))).1 = _ at hx
    rw [Equiv.apply_symm_apply] at hx
    exact hx
  simp only [hX]
  have H := P.originalNodeCompressedSyndrome_conditioned node member split tr records π lower retained
    cap step msg raw G dec A
  dsimp only at H
  dsimp only [place,S,e,m,p,s,T,aux,select,L,K,F,E]
  refine Eq.trans ?_ (Eq.trans H ?_)
  · congr 1
  · rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


