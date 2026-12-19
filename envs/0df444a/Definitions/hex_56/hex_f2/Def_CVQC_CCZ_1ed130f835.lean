-- Prove2me | Definitions.hex_56.hex_f2.Def_CVQC_CCZ_1ed130f835
-- name    : CVQC_CCZ_1ed130f835
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:18:37.993596+00:00
-- url     : https://prove2.me/theorems/56f2b40f-f3ec-5ada-87f1-651ddb7dfea8
-- title:
--   CCZ Native Original Strict Physical Node
-- statement:
--   - **CCZ Native Original Strict Physical Node.** The clipped node record used by the actual verifier is exactly the same as the physical read paths in the chronological pad expansion.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalStrictPhysicalNode](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalStrictPhysicalNode.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalStrictPhysicalNode.lean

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

import Definitions.hex_d5.hex_1d.Def_CVQC_CCZ_b99507a70f
import Definitions.hex_7d.hex_20.Def_CVQC_CCZ_d5a2bc74b8
import Definitions.hex_c0.hex_75.Def_CVQC_CCZ_14aa5aeb80
import Definitions.hex_b6.hex_2a.Def_CVQC_CCZ_a73372f5e9
import Definitions.hex_c4.hex_62.Def_CVQC_CCZ_4a776f23b8



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode PauliBinary CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] originalNodeRetainedTapeEquiv originalNodePauliTapeEquiv
  nativeCCZOriginalLayerTapeEquiv originalDecoderInputPadTape

private abbrev Cuts := 14*10
private abbrev Rounds := cczDistillationNodeRounds

/-- The clipped node record used by the actual verifier is exactly the
same as the physical read paths in the chronological pad expansion. -/
theorem originalNodePhysicalClippedRecords {v n : ℕ} (cap : ℕ) (F : NativePacketPathFields n) :
    let raw := originalNodeClippedRecord v (fun k => (List.ofFn (F.raw k.val)).take cap)
    (∀ i, nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1) i = useBankRawRecord (raw.1 i)) ∧
    nativeOriginalSyndromeWord v (nativeOriginalSyndromeSelector v cap (F.raw 141)) = raw.2.1 ∧
    (∀ g : Fin 11, originalDecoderClippedBell v cap (F.raw (143+g.val)) = raw.2.2 g) := by
  intro raw
  refine ⟨?_,?_,fun g => rfl⟩
  · intro i
    have h := nativeCCZOriginalLayerRaw_eq_bank v cap (originalNodeFieldSuffix F 1) i
    dsimp only at h
    rw [h]
    apply congrArg useBankRawRecord
    apply congrArg (targetCCZClippedBankReports v)
    funext s
    rfl
  · change nativeSyndromeRawEquiv v
      (bitsEquiv (36*(3*7^v)) ((bitsEquiv (36*(3*7^v))).symm
        (fun j => ((List.ofFn (F.raw 141)).take cap).getD j.val false))) =
          nativeSyndromeRawEquiv v (fun j => ((List.ofFn (F.raw 141)).take cap).getD j.val false)
    rw [Equiv.apply_symm_apply]

/-- A strict accepted physical node satisfies the three guarded
chronological read paths at the exact original use and Bell masks.
The same tape retains the final original parent key. -/
theorem originalNodeRetainedTape_passes {v n depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (order : Fin 14 → Fin 3 → Bool) (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3)
    (cap : ℕ) (F : NativePacketPathFields n) (b : Fin 14 → UseDecodedRecord)
    (final : RegisterKeys v 42) (scalar : ℂ)
    (hUseWidth : ∀ k : Fin Cuts, nativeUseLayerGroupWidth v k ≤ ((List.ofFn (F.raw (1+k.val))).take cap).length)
    (hSynWidth : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length)
    (hBellWidth : ∀ g : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw (143+g.val))).take cap).length)
    (hChecked : OriginalNodeLiteralInputs node member split tracks π order K child
      (originalNodeClippedRecord v (fun k => (List.ofFn (F.raw k.val)).take cap)) final scalar b) :
    let S := originalNodeSyndromeKeys node member split tracks π K child b
    let F₁ := originalNodeFieldSuffix F 1
    let F₃ := originalNodeFieldSuffix F 143
    let p := originalNodeUsePads node member tracks K child
    ∃ bell : Fin 11 → BellLabel,
      let tape := originalNodeRetainedTapeEquiv π split tracks b bell (p,originalNodeCheckKeys K,originalNodeDecoderKeys K)
      (nativeCCZOriginalLayerReadPath cap F₁ π split tracks b).passes 0 Cuts tape.1 ∧
        originalNodeSyndromePasses π cap F S ∧
        (originalDecoderLiteralReadPath cap F₃ π bell).passes 0 11 tape.2.2.1 ∧
        tape.2.2.2.2.2 = final ∘ firstCandidateAddress := by
  intro S F₁ F₃ p
  let raw := originalNodeClippedRecord v (fun k => (List.ofFn (F.raw k.val)).take cap)
  obtain ⟨hu,hs,hb⟩ := originalNodePhysicalClippedRecords (v := v) cap F
  let k := runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys S))
  let d := originalNodeDecoderKeys K
  have hFrame : decoderFramePrefix π d raw.2.2 k 11 = some (final,scalar) := hChecked.decoder
  obtain ⟨bell,hBell⟩ := decoderFramePrefix_decodeAll π d raw.2.2 k (final,scalar) hFrame
  let E := originalNodeRetainedTapeEquiv π split tracks b bell
  let t := E (p,originalNodeCheckKeys K,d)
  let u := nativeCCZOriginalLayerTapeEquiv π split tracks b p
  let B₀ := originalDecoderInputPadTape v (syndromeDataKeys (runSyndromeKeys S),d)
  have hKey := originalNodePauliTape_syndromeKeys node member π split tracks b K child
  have hTape := originalNodePauliTapeEquiv_apply π split tracks b p (originalNodeCheckKeys K) d
  dsimp only at hTape hKey
  change interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v u.2.1) (originalNodeCheckKeys K) = S at hKey
  rw [hKey] at hTape
  obtain ⟨hU,_,hD⟩ := originalNodeRetainedTape_readMasks π split tracks b bell (p,originalNodeCheckKeys K,d)
  have hUse : t.1 = u.1 := hU.trans (congrArg Prod.fst hTape)
  have hDec : t.2.2.1 = B₀.1 := hD.trans (congrArg (fun x => x.2.2.1) hTape)
  have hConcreteDec : B₀.1 = originalDecoderPadTape v (fun g => (k (decoderHData g),(d g).1)) :=
    congrArg Prod.fst (originalDecoderInputPadTape_apply (syndromeDataKeys (runSyndromeKeys S)) d)
  have hUseCheck : (nativeCCZOriginalLayerReadPath cap F₁ π split tracks b).passes 0 Cuts t.1 := by
    rw [hUse]
    apply (nativeCCZOriginalLayerReadPath_passes_decoders cap F₁ π split tracks b p).2
    refine ⟨hUseWidth,fun i => ?_⟩
    have hlit := hChecked.use i
    unfold OriginalUseDecoded at hlit
    change decodeNativeUse split tracks π (originalNativeUseAux (p i)) (originalNativeUseKeys (p i))
      (nativeCCZOriginalLayerRaw v cap F₁ i) = some (b i)
    rw [hu i]
    unfold p originalNodeUsePads
    rw [hChecked.members i]
    exact hlit
  have hSynCheck : originalNodeSyndromePasses π cap F S := by
    refine ⟨hSynWidth,?_⟩
    rw [hs]
    exact hChecked.syndrome
  have hDecCheck : (originalDecoderLiteralReadPath cap F₃ π bell).passes 0 11 t.2.2.1 := by
    rw [hDec,hConcreteDec]
    exact (originalDecoderLiteralReadPath_passes cap F₃ π bell _).2 fun g =>
      ⟨hBellWidth g,(congrArg (fun w => decodeBell v π (k (decoderHData g)) (d g).1 w) (hb g)).trans (hBell g)⟩
  have hDecode : decodeBellPairs v 11 π (fun j => k (decoderHData j)) (fun j => (d j).1) raw.2.2 = some bell :=
    (decodeBellPairs_eq_some v 11 π _ _ _ _).mpr hBell
  obtain ⟨z,c,hReplay,hActive⟩ := originalNodeRetainedTape_decrypt node member π split tracks b K child raw.2.2 bell hDecode
  have hz : z = final := congrArg Prod.fst (Option.some.inj (hReplay.symm.trans hFrame))
  exact ⟨bell,hUseCheck,hSynCheck,hDecCheck,hActive.trans (congrArg (· ∘ firstCandidateAddress) hz)⟩

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


