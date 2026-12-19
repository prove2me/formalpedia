-- Prove2me | Definitions.hex_08.hex_48.Def_CVQC_CCZ_d62fa093f2
-- name    : CVQC_CCZ_d62fa093f2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:44:38.321989+00:00
-- url     : https://prove2.me/theorems/08482091-b52e-5c4e-98f7-22e5216426da
-- title:
--   CCZ Native Original Literal First High
-- statement:
--   - **CCZ Native Original Literal First High.** At a fixed original first-high event, averaging the untouched frontier pads gives the same reference charge as the literal low continuation. Its dependence on the code is through the unchecked support event only.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalLiteralFirstHigh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLiteralFirstHigh.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLiteralFirstHigh.lean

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

import Definitions.hex_05.hex_c6.Def_CVQC_CCZ_58516039e4
import Definitions.hex_09.hex_28.Def_CVQC_CCZ_e9bb6e57df



set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Use := 14*10
private abbrev Load := L.OriginalNodeLoadedReference node member
private abbrev Passive := L.OriginalNodePassiveSpectators node member
private abbrev Label (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient
private abbrev Retired (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)

/-- At a fixed original first-high event, averaging the untouched
frontier pads gives the same reference charge as the literal low
continuation. Its dependence on the code is through the unchecked
support event only. -/
theorem originalNodeLiteralFirstHighMass_pointwise {n roles outside later : ℕ}
    [Fintype (L.Load node member)] [DecidableEq (L.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n)
    (bad : Fin 14) (q : Label v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (aux : Equiv.Perm (Positions v) → UseAuxiliaryPads (Pad (Positions v)))
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (opened : Equiv.Perm (Positions v) → OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (all : Placed v roles ambient) (future : Placed v outside ambient) (advance : Placed v later ambient)
    (hApart : Disjoint (Set.range (L.fullBankPlace node member)) (Set.range future))
    (hAll : Set.range all = Set.range (L.fullBankPlace node member) ∪ Set.range future)
    (hNext : Set.range advance = Set.range (L.originalNodeDecoderActivePlace node member) ∪ Set.range future)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, L.place (z,u) ∉ Set.range advance)
    (ψ : Equiv.Perm (Positions v) → RegisterBasis v outside → ℂ) (hNorm : ∀ π, nativePlainMass (ψ π) = 1)
    (ξ : AmbientPacketReference all → ℂ) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (π : Equiv.Perm (Positions v)) (hMagic : nativePlainMass (magic π) ≤ 1)
    (j : Read split bad)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some j) :
    let p := L.fullBankPlace node member
    let D := originalCCZOutsideReferenceEquiv p future all hApart hAll
    let E := originalNodeKeyTapeEquiv node member tr
    let χ (k : RegisterKeys v outside) (r : AmbientPacketReference p) :=
      (packetBankPadMatrix π k *ᵥ ψ π) (D r).1 * ξ (D r).2
    let η (k : RegisterKeys v outside) (u : OriginalNodeUnopenedKeys v) (r : L.Passive node member) :=
      L.originalNodePreparedInactiveColumn node member π (E.symm (opened π,u)).1 order r * χ k r.2
    let IF := originalNodeFieldSuffix F 1
    let BF := originalNodeFieldSuffix F 143
    let raw := nativeCCZOriginalLayerRaw v cap IF
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let Q := L.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
      (L.originalNodeEncoderOuter node member split tr F G)
    let t := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j
    (Fintype.card (RegisterKeys v outside) : ℝ)⁻¹ * ∑ k : RegisterKeys v outside,
      (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u : OriginalNodeUnopenedKeys v,
        L.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
          (L.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad (magic π) (η k u))) Q ≤
      if t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) j).unchecked then
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
          L.originalNodeLiteralPlacedCharge node member split tr cap F q s d all advance ξ G i l
      else 0 := by
  intro p D E χ η IF BF raw syn Q t
  let C (k : ℕ) := NativeUseLayerRegister v split tr k (L.Load node member)
  let R := IF.readPath (fun k => nativeCCZOriginalLayerSelector v cap k) (fun _ => ∅)
  let K := R.fixedDirectPauliOperator (C := C) (nativeUseLayerPrepareAt (Ref := L.Load node member) v split tr)
    0 Use q (L.originalNodeEncoderOuter node member split tr F G)
  let report (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
  let tail := originalPlacedTailReports v cap F
  let nextQ (i : Inactive v) (l : SyndromeRetiredBank v) :=
    L.originalNodeFrontierBellOuter node member split tr report Q i l
  let X := (liveReference (RegisterBasis v outside) (amplitudeDensity ξ)).submatrix D D
  let Z := liveReference (RegisterBasis v 3) (liveReference (Retired v) X)
  have hQ : Q = L.originalNodeCiphertextTail node member cap F s d
      (L.originalNodeUseTerminalOuter node member split tr report K) := rfl
  have haccept := L.originalNodeRetiredFirstHigh_futurePad_pointwise node member split tr cap F bad q s d
    aux magic opened order future all hApart hAll ψ hNorm ξ K hWidth π hMagic j hFirst raw
  change _ ≤ if t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) j).unchecked then
    ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, refMass Z (nextQ i l) else 0 at haccept
  have hCharge :
      (∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, refMass Z (nextQ i l)) =
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
          L.originalNodeLiteralPlacedCharge node member split tr cap F q s d all advance ξ G i l := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    exact (L.originalCCZPlacedNextReference_charge node member split tr all future advance hApart hAll hNext hRetired
      (report,tail,i,l) ξ (nextQ i l)).symm
  rw [hCharge] at haccept
  exact haccept

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


