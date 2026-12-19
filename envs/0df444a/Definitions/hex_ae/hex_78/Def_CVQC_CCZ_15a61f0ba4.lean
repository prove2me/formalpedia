-- Prove2me | Definitions.hex_ae.hex_78.Def_CVQC_CCZ_15a61f0ba4
-- name    : CVQC_CCZ_15a61f0ba4
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:22:32.031138+00:00
-- url     : https://prove2.me/theorems/ae78c1b5-a1a6-5d39-8b1a-52c93d75cc55
-- title:
--   CCZ Native Original Opened Node Retired Density
-- statement:
--   - **CCZ Native Original Opened Node Retired Density.** The arbitrary prepared physical input averaged over every consumed or retired original key of a node. The surviving original parent key and the unopened original gadget keys are retained.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOpenedNodeRetiredDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOpenedNodeRetiredDensity.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOpenedNodeRetiredDensity.lean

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

import Definitions.hex_8b.hex_72.Def_CVQC_CCZ_a243952500
import Definitions.hex_87.hex_97.Def_CVQC_CCZ_56db55f7e0



set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- The arbitrary prepared physical input averaged over every consumed
or retired original key of a node. The surviving original parent key
and the unopened original gadget keys are retained. -/
theorem originalNodeOpenedPhysicalDensity_retiredAverage {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    [Fintype (P.Spectator node member)] [DecidableEq (P.Spectator node member)]
    [Fintype (P.Passive node member)] [DecidableEq (P.Passive node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (decoded : Fin 11 → BellLabel)
    (unused : OriginalNodeUnopenedKeys v) (η : (Fin 14 → RegisterBasis v 3) → P.Passive node member → ℂ)
    (records : Fin 14 → UseBankReports v) (cap : ℕ) (F : NativePacketPathFields n)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3) :
    let G' := P.originalNodeEncoderOuter node member split tr F G
    let ξ := P.originalNodeClearWorkingInput node member η
    (Fintype.card (Lower v) : ℂ)⁻¹ • ∑ l : Lower v,
      (Fintype.card (Inactive v) : ℂ)⁻¹ • ∑ i : Inactive v,
        P.originalNodeOpenedConsumedDensity node member split tr π b decoded unused η l cap F G i live =
    if ∀ k : Fin N, nativeUseLayerGroupWidth v k ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length then
      P.originalNodeAfterEncoderHistories node member split tr π b records cap F G' ξ
        (fun _ => P.originalNodeArbitraryTailRetiredDensity node member π cap F decoded live)
    else 0 := by
  intro G' ξ
  let Width := ∀ k : Fin N, nativeUseLayerGroupWidth v k ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length
  change _ = if Width then _ else 0
  have h (l : Lower v) := P.originalNodeOpenedPhysicalDensity_activeAverage node member split tr π b decoded
    unused η records l cap F G live
  dsimp only at h
  change ∀ l : Lower v, _ = (if Width then _ else 0) at h
  by_cases hw : Width
  · simp only [if_pos hw,h,originalNodeAfterEncoderUseSum,originalNodeAfterEncoderHistories]
    rw [Finset.sum_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro y _
    apply P.originalNodeArbitraryTailActiveDensity_lowerAverage
  · simp only [if_neg hw,h,Finset.sum_const_zero,smul_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


