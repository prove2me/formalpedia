-- Prove2me | Definitions.hex_ce.hex_d7.Def_CVQC_CCZ_c51c84f76f
-- name    : CVQC_CCZ_c51c84f76f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:13:53.989112+00:00
-- url     : https://prove2.me/theorems/ced7c3af-d7fa-5d33-8427-3accef9777fb
-- title:
--   CCZ Native Original One Bad Passive Factor
-- statement:
--   - **CCZ Native Original One Bad Passive Factor.** The original scalar after a one-bad use and accepted syndrome refinement, indexed by the exact private lower reports.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOneBadPassiveFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadPassiveFactor.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadPassiveFactor.lean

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

import Definitions.hex_d0.hex_1b.Def_CVQC_CCZ_c436a63082
import Definitions.hex_c1.hex_39.Def_CVQC_CCZ_a094ac2bc2



set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Count := 14*10
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Count
private abbrev SynMask (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Count

/-- The original scalar after a one-bad use and accepted syndrome
refinement, indexed by the exact private lower reports. -/
noncomputable def originalNodeOneBadBellScalar
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : Mask v) (y : Outcomes v split tr π raw b)
    (magic : CoordinateTriple v → ℂ) (s : SynWord v) (d : SynMask v)
    (l : Fin 14 → RegisterBasis v 6) : ℂ :=
  let f := nativeUseOtherBranchGain v split tr π raw b bad q y * oneBadGoodLower v tr bad l
  let K := nativeUseBadWorkingKraus v split tr π magic
    (nativeUseOneBadLocalMask v bad q) (b bad) (nativeUseOneBadLocalWords v split tr π raw b bad y)
    (l bad) * nativeUseBadIdealCCZ v
  let c := originalClearSyndromePauliScalar π s d * oneBadCoefficient v bad K (unpermuteSyndromeFlips π d)
  c * f

/-- Tracing out the original lower words leaves the clear lower
coefficient on its exact passive reference. Apply this with the complete
coefficient `originalNodeOneBadBellScalar` of the accepted syndrome row. -/
theorem originalNodeLowerCoefficient_passive
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (c : (Fin 14 → RegisterBasis v 6) → ℂ) (η : P.Passive node member → ℂ)
    (l : SyndromeRetiredBank v) (r : P.Rest node member) :
    let K := P.originalDecoderLowerBasis node member
    let E := P.originalNodeParentReferenceEquiv node member split tr
    let x := K.symm (l,r)
    c (P.originalUseDecoderLowerBank node member x) *
      η (P.originalNodeDecoderPassiveSpectators node member split tr x) =
        c (fun i j => l (i,j)) * η (E r).2 := by
  dsimp only
  have hL : P.originalUseDecoderLowerBank node member
      ((P.originalDecoderLowerBasis node member).symm (l,r)) = fun i j => l (i,j) := by
    funext i j
    exact P.originalNodeParentReference_lower node member l r i j
  have hR := P.originalNodeParentReference_passive node member split tr l r
  dsimp only at hR
  exact congrArg₂ (fun a b => c a * η b) hL hR

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


