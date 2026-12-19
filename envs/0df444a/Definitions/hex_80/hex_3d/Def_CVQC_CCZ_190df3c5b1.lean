-- Prove2me | Definitions.hex_80.hex_3d.Def_CVQC_CCZ_190df3c5b1
-- name    : CVQC_CCZ_190df3c5b1
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:18:30.038533+00:00
-- url     : https://prove2.me/theorems/803df3ea-0d86-5c66-8277-8a30883bc94a
-- title:
--   CCZ Native Original One Bad Low Budget
-- statement:
--   - **CCZ Native Original One Bad Low Budget.** Every low one-bad accepted cell supplies the original ideal parent with a nonnegative scalar, and the complete original strict refinement sum of those scalars is at most the incoming normalized local mass.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOneBadLowBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadLowBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadLowBudget.lean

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

import Definitions.hex_24.hex_e0.Def_CVQC_CCZ_82667fa513
import Definitions.hex_d2.hex_51.Def_CVQC_CCZ_0b526b9bcf



set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev N := 14*10
private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

/-- Every low one-bad accepted cell supplies the original ideal parent
with a nonnegative scalar, and the complete original strict refinement
sum of those scalars is at most the incoming normalized local mass. -/
theorem originalNodeOneBadLow_cleanWeight_le {v n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : Mask v)
    (syn : SyndromeRegisters (Pad (Positions v))) (d : OriginalDecoderPauliTape v)
    (magic : CoordinateTriple v → ℂ) (hMagic : nativePlainMass magic ≤ 1)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none) :
    let old : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    let report (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let w (b : Fin 11 → BellLabel) := (Fintype.card (Fin 11 → Word v) : ℝ)⁻¹ * originalDecoderCleanWeight π old b report
    let c (s : SynWord v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b)
        (l : Fin 14 → RegisterBasis v 6) := originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn l
    (∑ s ∈ nativeOriginalSyndromeAccept v π,
      ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b, ∑ l : Fin 14 → RegisterBasis v 6,
        ∑ b' : Fin 11 → BellLabel, ‖c s b y l‖ ^ 2 * w b') ≤ 1 := by
  intro old report w c
  have hUse (i : NativeUseOtherInvocations bad) : nativeUseLayerLocallyLow v i 0 N q :=
    firstOneBadHighRead_none_locallyLow v split bad i i.2 q syn _ hLow
  have hW : (∑ b, w b) ≤ 1 := by
    unfold w
    rw [← Finset.mul_sum]
    exact originalDecoderCleanWeight_normalized_sum_le π cap F old hWidth
  refine le_trans ?_ (originalNodeOneBadBellScalar_total_le v split tr π raw bad q magic syn hUse hMagic)
  apply Finset.sum_le_sum
  intro s _
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro y _
  apply Finset.sum_le_sum
  intro l _
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hW (sq_nonneg ‖c s b y l‖)).trans_eq (mul_one _)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


