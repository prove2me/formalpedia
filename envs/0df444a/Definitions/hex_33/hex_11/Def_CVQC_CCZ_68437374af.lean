-- Prove2me | Definitions.hex_33.hex_11.Def_CVQC_CCZ_68437374af
-- name    : CVQC_CCZ_68437374af
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:52:36.433721+00:00
-- url     : https://prove2.me/theorems/33117e02-3e56-56f8-876c-25f3a3d8bb9b
-- title:
--   CCZ Native Local Address Replay
-- statement:
--   - **CCZ Native Local Address Replay.** The specified local row table agrees with the actual selected invocation's shifted words in the chronological physical branch.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeLocalAddressReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLocalAddressReplay.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLocalAddressReplay.lean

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

import Definitions.hex_f8.hex_40.Def_CVQC_CCZ_0e375c6865



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1050000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit

/-- The specified local row table agrees with the actual selected
invocation's shifted words in the chronological physical branch. -/
def NativeUseLocalRowMatches (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (loc : ∀ s : Fin 10, W v s) :
    (k h : ℕ) → FutureUseMasks (nativeUseLayerGroupWidth v) k h →
      FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
        (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h → Prop
  | _, 0, _, _ => True
  | k, h+1, q, y =>
    (∀ (j : Fin (14*10)) (e : j.val = k), (nativeUseLayerAddress j).1 = i →
      nativeUseLayerWordEquiv v j (cast (congrArg (W v) e.symm) (y.1.val+q.1.1)) =
        loc (nativeUseLayerAddress j).2) ∧
    NativeUseLocalRowMatches v split tr π raw b i loc (k+1) h q.2 y.2

private theorem pullback_trajectory {v : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tr : Fin 4 ≃ Bool × Fin 2}
    (ψ : ∀ s : Fin 11, P v split tr s → ℂ) {s t : Fin 11} (e : s = t) :
    ψ t ∘ cast (congrArg (P v split tr) e) = ψ s := by cases e; rfl

/-- Migrating through other invocations' cuts only reindexes the selected
local amplitude. At its own cuts it follows its actual selected row. -/
theorem nativeUseLayerProductSuffix_ownRows (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (loc : ∀ s : Fin 10, W v s) (ψ : ∀ s : Fin 11, P v split tr s → ℂ)
    (hStep : ∀ s : Fin 10, measuredWordSlice (loc s) *ᵥ
      (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b i) *ᵥ ψ s.castSucc) = ψ s.succ)
    (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : NativeUseLayerLocalAmplitudes v split tr k) (hInit : z i = ψ (nativeUseLayerStage k i))
    (hRows : NativeUseLocalRowMatches v split tr π raw b i loc k h q y) :
    nativeUseLayerProductSuffix v split tr π raw b k h hK q y z i =
      ψ (nativeUseLayerStage (physicalReadPathEnd k h) i) := by
  induction h generalizing k with
  | zero => exact hInit
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : W v k := (y.1 : W v k)+q.1.1
    let next := nativeUseLayerProductAdvance v split tr π b j z w
    change nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next i = _
    apply ih (k+1) (by omega) q.2 y.2 next _ hRows.2
    by_cases hi : (nativeUseLayerAddress j).1 = i
    · subst i
      have hw : nativeUseLayerWordEquiv v j w = loc (nativeUseLayerAddress j).2 := hRows.1 j rfl rfl
      have hIn : z (nativeUseLayerAddress j).1 ∘
          cast (congrArg (P v split tr) (nativeUseLayerStage_before j).symm) = ψ (nativeUseLayerAddress j).2.castSucc := by
        rw [hInit]
        exact pullback_trajectory ψ (nativeUseLayerStage_before j).symm
      unfold next
      rw [nativeUseLayerProductAdvance_active,hIn,hw,hStep]
      exact pullback_trajectory ψ (nativeUseLayerStage_after j)
    · have hEq : next i = z i ∘ cast (congrArg (P v split tr) (nativeUseLayerStage_other j i (Ne.symm hi))) := by
        funext x
        unfold next nativeUseLayerProductAdvance
        rw [dif_neg (Ne.symm hi)]
        rfl
      rw [hEq,hInit]
      exact pullback_trajectory ψ (nativeUseLayerStage_other j i (Ne.symm hi))

end QSampVerif.CCZInjection


