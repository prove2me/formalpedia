-- Prove2me | Definitions.hex_0e.hex_d7.Def_CVQC_CCZ_2b5a426542
-- name    : CVQC_CCZ_2b5a426542
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:09:06.607133+00:00
-- url     : https://prove2.me/theorems/0ed7ede2-27e4-55fb-920b-435708d1e8a8
-- title:
--   CCZ Native Original Node One Bad Clear Data
-- statement:
--   - **CCZ Native Original Node One Bad Clear Data.** On the literal clear data part of the original node expansion, the thirteen good invocations prepare the phased outer-code input. The one arbitrary child contributes its local operator on the exact original lower and live packet coordinates.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodeOneBadClearData](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeOneBadClearData.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeOneBadClearData.lean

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

import Definitions.hex_d9.hex_66.Def_CVQC_CCZ_69e569e8a3
import Definitions.hex_26.hex_32.Def_CVQC_CCZ_a888d84381
import Definitions.hex_17.hex_3f.Def_CVQC_CCZ_da06bf9690
import Definitions.hex_aa.hex_69.Def_CVQC_CCZ_d3839094d0



set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Count := 14*10
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Count
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Count

/-- On the literal clear data part of the original node expansion,
the thirteen good invocations prepare the phased outer-code input.
The one arbitrary child contributes its local operator on the exact
original lower and live packet coordinates. -/
theorem originalNodeArbitraryDecoderData_oneBad
    [Fintype (P.Passive node member)] [DecidableEq (P.Passive node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : Mask v) (y : Outcomes v split tr π raw b)
    (hLow : ∀ i : NativeUseOtherInvocations bad, nativeUseLayerLocallyLow v i 0 Count q)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (magic : CoordinateTriple v → ℂ) (η : P.Passive node member → ℂ) :
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let ξ := P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic η)
    let lower := P.originalUseDecoderLowerBank node member
    let ref := P.originalNodeDecoderPassiveSpectators node member split tr
    let f (r : P.Ext node member) :=
      nativeUseOtherBranchGain v split tr π raw b bad q y * oneBadGoodLower v tr bad (lower r)
    let K (r : P.Ext node member) := nativeUseBadWorkingKraus v split tr π magic
      (nativeUseOneBadLocalMask v bad q) (b bad) (nativeUseOneBadLocalWords v split tr π raw b bad y)
      (lower r bad) * nativeUseBadIdealCCZ v
    let D := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase (fun r => f r * η (ref r)))
    P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,r))) =
      fun a r => syndromeLiveOperator bad (K r) D a r := by
  intro T ξ lower ref f K D
  funext a r
  let w (i : Fin 14) (j : Fin 3) := a (transversalAddress i j)
  let x := T.symm ((w,lower r),ref r)
  let seed (_ : Blocks Logical) (t : P.Passive node member) := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η t
  have hT : T x = ((w,lower r),ref r) := T.apply_symm_apply _
  have hR : x.2 = ref r := congrArg Prod.snd hT
  have hLower : (T x).1.2 = lower r := congrArg (fun z => z.1.2) hT
  have hData : nativeUseLayerSyndromeData v split tr x = a := by
    funext j
    let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
    let p := E.symm j
    change (T x).1.1 p.2 p.1 = a j
    rw [hT]
    exact congrArg a (E.apply_symm_apply j)
  have hInput : ξ = nativeUseOneBadBareInput v bad magic
      (fun a d r => encodeTrapCoordinate v (fun l t => oneBadOuterLogicalInput bad seed l d t) a r) :=
    originalNodeBareWorkingColumn_oneBad v bad magic η
  have hUse := nativeUseOneBadOuter_postUse_syndrome v split tr π raw b bad q hLow y aux magic seed x
  dsimp only at hUse
  let O := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η)
  have hψ : (fun l r => sign (parity l.1 l.2.1 l.2.2) * seed l r) =
      originalDecoderSyndromeLogicalPhase η := by
    funext l r
    exact (mul_assoc _ _ _).symm
  have hD : D = sourceClearSyndromeData v (fun l t => f t * originalDecoderSyndromeLogicalPhase η l (ref t)) := by
    apply congrArg (sourceClearSyndromeData v)
    funext l t
    unfold originalDecoderSyndromeLogicalPhase
    dsimp only
    ac_rfl
  change nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y ξ x = _
  rw [hInput,hUse,hψ,hData]
  change (nativeUseOtherBranchGain v split tr π raw b bad q y * oneBadGoodLower v tr bad (T x).1.2) *
    syndromeLiveOperator bad
      (nativeUseBadWorkingKraus v split tr π magic (nativeUseOneBadLocalMask v bad q) (b bad)
        (nativeUseOneBadLocalWords v split tr π raw b bad y) ((T x).1.2 bad) * nativeUseBadIdealCCZ v)
      O a x.2 = _
  rw [hLower,hR,hD,syndromeLiveOperator_mulRef]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


