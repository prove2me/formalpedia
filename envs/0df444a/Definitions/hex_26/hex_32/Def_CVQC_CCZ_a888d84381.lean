-- Prove2me | Definitions.hex_26.hex_32.Def_CVQC_CCZ_a888d84381
-- name    : CVQC_CCZ_a888d84381
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:48:40.679048+00:00
-- url     : https://prove2.me/theorems/26324751-b14f-55d1-a740-aaa7c4423628
-- title:
--   CCZ Native Original Arbitrary Use Syndrome
-- statement:
--   - **CCZ Native Original Arbitrary Use Syndrome.** At the original syndrome cut, a clear amplitude on both output banks and the actual exterior registers carries the same original working data, lower reports and untouched coherent reference.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalArbitraryUseSyndrome](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryUseSyndrome.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryUseSyndrome.lean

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
import Definitions.hex_5d.hex_07.Def_CVQC_CCZ_753bf59572
import Definitions.hex_04.hex_30.Def_CVQC_CCZ_c03914bed3



set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Aux (v : ℕ) := SyndromeRegisters (Report v → Unit → ℂ)
private abbrev TerminalWords (v : ℕ) := (Fin 14 → RegisterBasis v 3) × (Fin 14 → RegisterBasis v 6)
private abbrev N := 14*10

/-- At the original syndrome cut, a clear amplitude on both output
banks and the actual exterior registers carries the same original
working data, lower reports and untouched coherent reference. -/
noncomputable def originalNodeArbitrarySyndromeData
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (ψ : TerminalWords v → P.Spectator node member → ℂ)
    (a : RegisterBasis v 42) (r : P.Ref node member) : ℂ :=
  let E := P.originalNodeUseTerminalBasis node member split tr
  let y := P.syndromeFiberBase node member r
  let live (i : Fin 14) (j : Fin 3) := a (transversalAddress i j)
  ψ (live,P.originalUseSyndromeLowerBank node member r)
    (P.originalNodeLoadedSpectators node member ((E y).1).2)

/-- An arbitrary original ciphertext-under-pad use output, tensored
with the unopened original syndrome packets, is the literal syndrome
input on the original 78-packet subregister. This keeps every retired
lower and passive packet available in the joint reference. -/
theorem originalNodeCompressedArbitrary_syndromeInput
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (ψ : TerminalWords v → P.Spectator node member → ℂ) (A : Aux v) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let C := nativeUseLayerTerminalEquiv v split tr (P.Load node member)
    let row (u : NativeUseLayerRegister v split tr (14*10) (P.Load node member)) :=
      P.originalLoadedAncillaryAmplitude node member A u.2 *
        ψ (C u).1 (P.originalNodeLoadedSpectators node member u.2)
    let D := P.originalNodeArbitrarySyndromeData node member split tr ψ
    (fun x => row (E x).1) = ambientPacketState (P.syndromePlace node member) (syndromeReadProduct D A) := by
  intro E C row D
  funext x
  let S := ambientPacketBasis (P.syndromePlace node member) x
  let w := syndromeRegisterBasis (Report v) S.1
  let y := P.syndromeFiberBase node member S.2
  let r := (E x).1.2
  let g := P.originalNodeLoadedSpectators node member
  have hWork : (C (E x).1).1.1 = fun i j => w.1 (transversalAddress i j) := by
    funext i j
    have h₁ := congrFun (nativeUseLayerSyndromeData_coordinate v split tr (E x).1 i) j
    have h₂ := congrFun (P.originalNodeUseTerminalBasis_syndromeData node member split tr x) (transversalAddress i j)
    exact h₁.symm.trans h₂
  have hLower : (C (E x).1).1.2 = P.originalUseSyndromeLowerBank node member S.2 :=
    P.originalNodeUseTerminalBasis_lowerBank node member split tr x
  have hReport : (C (E x).1).1 = ((fun i j => w.1 (transversalAddress i j)),P.originalUseSyndromeLowerBank node member S.2) :=
    Prod.ext hWork hLower
  have hRef : g r = g (E y).1.2 := P.originalNodeLoadedSpectators_syndromeFiber node member split tr x
  have hAux : P.originalLoadedAncillaryAmplitude node member A r =
      (∏ j : Fin 3, ∏ c : Fin 9, A.1 j c (w.2.2 j c) ()) * ∏ j : Fin 3, ∏ c : Fin 3, A.2 j c (w.2.1 j c) () :=
    P.originalNodeUseTerminalBasis_ancillary node member split tr x A
  change P.originalLoadedAncillaryAmplitude node member A r * ψ (C (E x).1).1 (g r) =
    ((∏ j : Fin 3, ∏ c : Fin 9, A.1 j c (w.2.2 j c) ()) * ∏ j : Fin 3, ∏ c : Fin 3, A.2 j c (w.2.1 j c) ()) *
      D w.1 S.2
  rw [hAux,hReport,hRef]
  rfl

/-- The working reports, retained lower bank and all other external
amplitudes, after separating both original decoder-H endpoints. -/
noncomputable def originalNodeArbitraryDecoderData
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (ψ : TerminalWords v → P.OriginalNodePassiveSpectators node member → ℂ)
    (a : RegisterBasis v 42) (r : P.OriginalDecoderExternalReference node member) : ℂ :=
  let live (i : Fin 14) (j : Fin 3) := a (transversalAddress i j)
  ψ (live,P.originalUseDecoderLowerBank node member r)
    (P.originalNodeDecoderPassiveSpectators node member split tr r)

/-- In the arbitrary original syndrome input, the preserved H supply
is exactly the factor at the decoder's actual two fresh endpoints.
The other clear amplitude uses only the original decoder's external
reference and the same forty-two live data packets. -/
theorem originalNodeArbitrarySyndromeData_decoder
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (ψ : TerminalWords v → P.OriginalNodePassiveSpectators node member → ℂ)
    (a : RegisterBasis v 42) (r : P.Ref node member) :
    let η (g : TerminalWords v) (t : P.Spectator node member) :=
      ψ g (t.1,t.2.2) * P.originalNodeLoadedDecoderAuxiliary node member π keys t
    let x := P.originalDecoderFullInputBasis node member (0,r)
    P.originalNodeArbitrarySyndromeData node member split tr η a r =
      P.originalNodeArbitraryDecoderData node member split tr ψ a x.2.2.2 *
        ∏ j : Fin 11, encryptedHadamardResource v π (keys j).1 (keys j).2
          (x.1 ⟨j,Nat.zero_le _⟩).2 (x.2.2.1 j) := by
  intro η x
  let E := P.originalNodeUseTerminalBasis node member split tr
  let y := P.syndromeFiberBase node member r
  let t := (E y).1.2
  have hPassive : (t.1,t.2.2) = P.originalNodeDecoderPassiveSpectators node member split tr x.2.2.2 :=
    P.originalNodeDecoderPassiveSpectators_syndrome node member split tr r
  have hLower : P.originalUseDecoderLowerBank node member x.2.2.2 = P.originalUseSyndromeLowerBank node member r :=
    P.originalUseDecoderLowerBank_syndrome node member 0 r
  have hFresh := P.originalNodeLoadedDecoderAuxiliary_syndrome node member split tr π keys r
  dsimp only at hFresh
  unfold originalNodeArbitrarySyndromeData originalNodeArbitraryDecoderData η
  change ψ ((fun i j => a (transversalAddress i j)),P.originalUseSyndromeLowerBank node member r) (t.1,t.2.2) *
      P.originalNodeLoadedDecoderAuxiliary node member π keys (P.originalNodeLoadedSpectators node member t) = _
  rw [hPassive,← hLower]
  exact congrArg (ψ _ (P.originalNodeDecoderPassiveSpectators node member split tr x.2.2.2) * ·) hFresh

/-- The complete original 140-use clear row carries both unopened
auxiliary preparations into the actual syndrome and decoder charts.
This equality holds at every weight for arbitrary coherent inputs. -/
theorem originalNodeArbitraryUseRow_syndromeInput
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    [Fintype (P.Spectator node member)] [DecidableEq (P.Spectator node member)]
    [Fintype (P.Passive node member)] [DecidableEq (P.Passive node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 N)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N)
    (A : Aux v) (keys : DecoderPairKeys v)
    (ξ : NativeUseLayerBareRegister v 0 (P.Passive node member) → ℂ) :
    let S := P.syndromePlace node member
    let E := P.originalNodeUseTerminalBasis node member split tr
    let g := P.originalNodeLoadedSpectators node member
    let p (t : P.Spectator node member) : P.Passive node member := (t.1,t.2.2)
    let f := P.originalLoadedAncillaryAmplitude node member A
    let h := P.originalNodeLoadedDecoderAuxiliary node member π keys
    let pBare (u : NativeUseLayerBareRegister v 0 (P.Spectator node member)) :=
      h u.2 * ξ (nativeUseLayerBareMapRef v 0 p u)
    let aBare (u : NativeUseLayerBareRegister v 0 (P.Load node member)) :=
      f u.2 * pBare (nativeUseLayerBareMapRef v 0 g u)
    let reads {X : Type} [Fintype X] [DecidableEq X] (φ : NativeUseLayerBareRegister v 0 X → ℂ) :=
      nativeUseLayerPhysicalClearRead v split tr π raw b q y φ
    let C := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let row (w : TerminalWords v) (t : P.Passive node member) := reads ξ (C.symm (w,t))
    let D := P.originalNodeArbitraryDecoderData node member split tr row
    let Z (r : P.Ref node member) := P.originalDecoderFullInputBasis node member (0,r)
    (fun x => reads aBare (E x).1) = ambientPacketState S (syndromeReadProduct
      (fun a r => D a (Z r).2.2.2 * ∏ j : Fin 11, encryptedHadamardResource v π (keys j).1 (keys j).2
        ((Z r).1 ⟨j,Nat.zero_le _⟩).2 ((Z r).2.2.1 j)) A) := by
  intro S E g p f h pBare aBare reads C row D Z
  have hA := nativeUseLayerPhysical_futureTensor_mulRef v split tr π raw b q g f pBare y
  have hH := nativeUseLayerPhysical_futureTensor_mulRef v split tr π raw b q p h ξ y
  let C₀ := nativeUseLayerTerminalEquiv v split tr (P.Load node member)
  let ψ (w : TerminalWords v) (t : P.Spectator node member) := row w (p t) * h t
  have hPair (u : NativeUseLayerRegister v split tr N (P.Load node member)) :
      C (nativeUseLayerMapRef v split tr N p (nativeUseLayerMapRef v split tr N g u)) = ((C₀ u).1,p (g u.2)) := rfl
  have hRow (u : NativeUseLayerRegister v split tr N (P.Load node member)) :
      reads aBare u = f u.2 * ψ (C₀ u).1 (g u.2) := by
    have h₁ : reads aBare u = f u.2 * reads pBare (nativeUseLayerMapRef v split tr N g u) := by
      dsimp only [reads,aBare]
      exact congrFun hA u
    have h₂ : reads pBare (nativeUseLayerMapRef v split tr N g u) = h (g u.2) *
        reads ξ (nativeUseLayerMapRef v split tr N p (nativeUseLayerMapRef v split tr N g u)) := by
      dsimp only [reads,pBare]
      exact congrFun hH (nativeUseLayerMapRef v split tr N g u)
    have hc : C.symm ((C₀ u).1,p (g u.2)) =
        nativeUseLayerMapRef v split tr N p (nativeUseLayerMapRef v split tr N g u) :=
      (congrArg C.symm (hPair u).symm).trans (C.symm_apply_apply _)
    rw [h₁,h₂]
    simp only [ψ,row,hc,mul_comm (h (g u.2))]
  rw [show (fun x => reads aBare (E x).1) = fun x => f (E x).1.2 * ψ (C₀ (E x).1).1 (g (E x).1.2)
    from funext fun x => hRow (E x).1]
  have hPhysical := P.originalNodeCompressedArbitrary_syndromeInput node member split tr ψ A
  dsimp only at hPhysical
  rw [hPhysical]
  have hData : P.originalNodeArbitrarySyndromeData node member split tr ψ =
      fun a r => D a (Z r).2.2.2 * ∏ j : Fin 11, encryptedHadamardResource v π (keys j).1 (keys j).2
        ((Z r).1 ⟨j,Nat.zero_le _⟩).2 ((Z r).2.2.1 j) := by
    funext a r
    exact P.originalNodeArbitrarySyndromeData_decoder node member split tr π keys row a r
  rw [hData]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


