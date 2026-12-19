-- Prove2me | Definitions.hex_8b.hex_55.Def_CVQC_CCZ_00db376c3f
-- name    : CVQC_CCZ_00db376c3f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:17:48.096865+00:00
-- url     : https://prove2.me/theorems/8b55df81-780e-5948-a090-182528e60506
-- title:
--   CCZ Native Original Paired Node Input
-- statement:
--   - **CCZ Native Original Paired Node Input.** Use any shared physical chart for the incoming node while keeping the full original current node and outside pad records.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalPairedNodeInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPairedNodeInput.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPairedNodeInput.lean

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

import Definitions.hex_5f.hex_b2.Def_CVQC_CCZ_ca21be55b9
import Definitions.hex_98.hex_d1.Def_CVQC_CCZ_8a0178ec54



set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

variable {v depth ambient : ℕ} {before after before' after' : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (Q : CCZGlobalPreparationLayout v depth ambient before' after')
variable (member : CCZPublicMembers depth)

/-- Use any shared physical chart for the incoming node while keeping
the full original current node and outside pad records. -/
theorem originalArbitraryFrontier_cipher_onPairedPlace
    (hPlace : P.place = Q.place)
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys,d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (child : Fin 14 → RegisterKeys v 3)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ ext : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member ext)
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2)
      (P.auxNodeOriginalOrder gates reports hDigits hSlots node i)) :
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) hDigits
    let π := PreparationTreeKind.reportPerm v P.π
    let order := P.auxNodeOriginalOrder gates reports hDigits hSlots node
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ ext
    let η := Q.originalNodeChildrenClearInput node member clear out
    let ξ u t := Q.originalNodePreparedInactiveColumn node member π K order t * η u t
    (∀ i a, column (node.childSource i) a = originalPaddedChildColumn π (child i) (clear i) a) →
    P.originalArbitraryFrontier member gates reports hDigits hSlots column done (node :: future) ρ ext =
      Q.originalNodeArbitraryCipherColumn node member split tr π K child b ξ := by
  intro K π order out η ξ hChild
  obtain ⟨hOut,hCut⟩ := P.originalArbitraryFrontier_cut member gates reports hDigits hSlots column hOrder ρ ext hρ hExt
  have hBank : P.fullBankPlace node member = Q.fullBankPlace node member := by
    unfold fullBankPlace
    rw [hPlace]
  have hAway : SupportedAwayFrom (Set.range (Q.fullBankPlace node member)) out := hBank ▸ hOut
  funext x
  have hCipher := Q.originalNodeChildrenCipherColumn_ofPad node member π K order split tr b child clear out
    hAway hMember x
  have hAux : (∏ a : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node a x) =
      Q.originalNodePostFourProduct node π K order x := by
    have h : (∏ a : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node a x) =
        P.originalNodePostFourProduct node π K order x := P.auxRootProduct_eq_postFour gates reports hDigits hSlots node x
    exact h.trans (P.originalNodePostFourProduct_eq_of_place node Q hPlace π K order x)
  have hRead (p : CCZTreePacket depth) : P.decoderPacketReport x p = Q.decoderPacketReport x p := by
    unfold decoderPacketReport
    rw [hPlace]
  rw [hCut x,hAux,hCipher]
  simp only [hChild,hRead,out]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


