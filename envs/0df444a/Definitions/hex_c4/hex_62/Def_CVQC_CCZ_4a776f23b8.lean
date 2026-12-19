-- Prove2me | Definitions.hex_c4.hex_62.Def_CVQC_CCZ_4a776f23b8
-- name    : CVQC_CCZ_4a776f23b8
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:31:50.033422+00:00
-- url     : https://prove2.me/theorems/c462c7a7-6c47-5b4b-aadb-e2ab815f9ee1
-- title:
--   CCZ Native Original Literal Decoders
-- statement:
--   - **CCZ Native Original Literal Decoders.** Grouping the actual clipped layer by invocation gives exactly the original bank records read by the typed CCZ verifier.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalLiteralDecoders](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLiteralDecoders.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLiteralDecoders.lean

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

import Definitions.hex_18.hex_c2.Def_CVQC_CCZ_e051fc5bf1
import Definitions.hex_fd.hex_9e.Def_CVQC_TargetCircuit_4f37e8d6ba



set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation NativeFixedTranscript TriorthogonalCCZ
open scoped Classical

private abbrev Cuts := 14*10

private theorem originalLayerRaw_group {ambient : ℕ} (v cap : ℕ) (F : NativePacketPathFields ambient)
    (k : Fin Cuts) :
    let g := nativeUseLayerGroup (nativeUseLayerAddress k).2
    nativeUseRawGroupEquiv v (nativeCCZOriginalLayerRaw v cap F (nativeUseLayerAddress k).1) g =
      targetCCZGroupNativeSelector v g cap (F.raw k) := by
  intro g
  let E := nativeUseLayerWordEquiv v k
  let table := nativeUseLayerRawTableEquiv v
  let select (j : Fin Cuts) := nativeCCZOriginalLayerSelector v cap j (F.raw j)
  have h := nativeUseLayerRawTableEquiv_local v (table.symm select) k
  change E (table (table.symm select) k) = _ at h
  rw [table.apply_symm_apply] at h
  have hs : select k = E.symm (targetCCZGroupNativeSelector v g cap (F.raw k)) := dif_pos k.isLt
  exact h.symm.trans ((congrArg E hs).trans (E.apply_symm_apply _))

/-- Grouping the actual clipped layer by invocation gives exactly the
original bank records read by the typed CCZ verifier. -/
theorem nativeCCZOriginalLayerRaw_eq_bank {ambient : ℕ} (v cap : ℕ) (F : NativePacketPathFields ambient)
    (i : Fin 14) :
    let atCut (s : Fin 10) := (finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin Cuts) (i,s)
    nativeCCZOriginalLayerRaw v cap F i =
      useBankRawRecord (targetCCZClippedBankReports v (fun s => (List.ofFn (F.raw (atCut s))).take cap)) := by
  intro atCut
  rw [targetCCZClippedBankReports_decode v cap (fun s => (F.step (atCut s)).outW.length) (fun s => F.raw (atCut s))]
  apply (nativeUseRawGroupEquiv v).injective
  funext g
  have hGroup (s : Fin 10) : nativeUseLayerGroup s = nativeUseGroupEquiv s :=
    congrArg nativeUseGroupEquiv (Fin.ext (Nat.mod_eq_of_lt s.isLt))
  let s := nativeUseGroupEquiv.symm g
  have hg : nativeUseLayerGroup s = g := (hGroup s).trans (nativeUseGroupEquiv.apply_symm_apply g)
  rw [← hg,targetCCZNativeRawTape_group]
  have h := originalLayerRaw_group v cap F (atCut s)
  have hAddr : nativeUseLayerAddress (atCut s) = (i,s) := Equiv.symm_apply_apply _ _
  dsimp only at h
  rw [hAddr] at h
  exact h

private theorem verifierAccepts_groupWord (v : ℕ)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : UseRawRecord v) (b : UseDecodedRecord) (g : NativeUseGroup) (pad : g.measuredPads v) :
    g.verifierAccepts v π raw b pad ↔
      nativeUseRawGroupEquiv v raw g+(g.physicalWordPad v pad).1 ∈ nativeUseGroupAcceptSet v π b g := by
  let cut := loadedNativeUseRound (Ref := Unit) (Out := Unit) v split tracks π g raw b 0
  have hRaw : cut.raw = nativeUseRawGroupEquiv v raw g := by cases g <;> rfl
  have hAccept : cut.accept cut.raw = nativeUseGroupAcceptSet v π b g :=
    loadedNativeUseRound_acceptSet v split tracks π b raw g 0 cut.raw
  rw [← hRaw,← hAccept]
  exact (loadedNativeUseRound_accept (Ref := Unit) (Out := Unit) v split tracks π g raw b 0 pad).symm

/-- The chronological pad tests are the unique strict native decoders
of the fourteen original clipped replies, together with their literal
width guards. -/
theorem nativeCCZOriginalLayerReadPath_passes_decoders {v ambient : ℕ}
    (cap : ℕ) (F : NativePacketPathFields ambient)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v) :
    let path := nativeCCZOriginalLayerReadPath cap F π split tracks b
    let raw := nativeCCZOriginalLayerRaw v cap F
    path.passes 0 Cuts (nativeCCZOriginalLayerTapeEquiv π split tracks b p).1 ↔
      (∀ k : Fin Cuts, nativeUseLayerGroupWidth v k ≤ ((List.ofFn (F.raw k)).take cap).length) ∧
      ∀ i, decodeNativeUse split tracks π (originalNativeUseAux (p i)) (originalNativeUseKeys (p i)) (raw i) = some (b i) := by
  intro path raw
  refine (nativeCCZOriginalLayerReadPath_passes cap F π split tracks b p).trans ?_
  let check (i : Fin 14) (g : NativeUseGroup) :=
    g.verifierAccepts v π (raw i) (b i)
      (nativeUseGroupMeasuredPads split tracks π (b i) (originalNativeUseKeys (p i)) (originalNativeUseAux (p i)) g)
  have hAt (k : Fin Cuts) :
      let i := (nativeUseLayerAddress k).1
      let g := nativeUseLayerGroup (nativeUseLayerAddress k).2
      let reply := (List.ofFn (F.raw k)).take cap
      (g.width v ≤ reply.length ∧
        g.verifierAccepts v π (targetCCZGroupRawRecord v g reply) (b i)
          (nativeUseGroupMeasuredPads split tracks π (b i) (originalNativeUseKeys (p i)) (originalNativeUseAux (p i)) g)) ↔
        nativeUseLayerGroupWidth v k ≤ reply.length ∧ check i g := by
    intro i g reply
    have hWidth : g.width v = nativeUseLayerGroupWidth v k :=
      (congrArg (NativeUseGroup.width v) (nativeUseLayerGroup_eq_local k)).symm
    rw [hWidth]
    refine and_congr_right fun _ => ?_
    unfold check
    rw [verifierAccepts_groupWord v π split tracks,verifierAccepts_groupWord v π split tracks]
    exact Iff.of_eq (congrArg (fun w => w+_ ∈ nativeUseGroupAcceptSet v π (b i) g) (originalLayerRaw_group v cap F k).symm)
  refine (forall_congr' hAt).trans ?_
  constructor
  · intro ok
    refine ⟨fun k => (ok k).1,?_⟩
    intro i
    apply (decodeNativeUse_eq_some_iff_groups split tracks π (originalNativeUseAux (p i))
      (originalNativeUseKeys (p i)) (raw i) (b i)).2
    intro g
    let s := nativeUseGroupEquiv.symm g
    let k := (finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin Cuts) (i,s)
    have hAddr : nativeUseLayerAddress k = (i,s) := Equiv.symm_apply_apply _ _
    have hGroup : nativeUseLayerGroup s = g :=
      (congrArg nativeUseGroupEquiv (Fin.ext (Nat.mod_eq_of_lt s.isLt))).trans (nativeUseGroupEquiv.apply_symm_apply g)
    simpa only [hAddr,hGroup] using (ok k).2
  · rintro ⟨hWidth,hDecode⟩ k
    exact ⟨hWidth k,(decodeNativeUse_eq_some_iff_groups split tracks π _ _ _ _).1
      (hDecode (nativeUseLayerAddress k).1) (nativeUseLayerGroup (nativeUseLayerAddress k).2)⟩

end QSampVerif.CCZInjection


