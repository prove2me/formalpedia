-- Prove2me | Definitions.hex_57.hex_53.Def_CVQC_CCZ_08567f61c4
-- name    : CVQC_CCZ_08567f61c4
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:13:05.322527+00:00
-- url     : https://prove2.me/theorems/5753b066-1faa-5ff5-a6e4-93cacdbcc851
-- title:
--   CCZ Native Original Invocation Gain
-- statement:
--   - **CCZ Native Original Invocation Gain.** One clock in the actual complete original transcript contributes the local scalar at that clock to its own invocation.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalInvocationGain](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalInvocationGain.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalInvocationGain.lean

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

import Definitions.hex_f7.hex_20.Def_CVQC_CCZ_5a1ac1f293
import Definitions.hex_f8.hex_40.Def_CVQC_CCZ_0e375c6865



set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private abbrev Count := 14*10
private abbrev Mask (v k h : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) k h
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (k h : ℕ) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h

/-- One clock in the actual complete original transcript contributes
the local scalar at that clock to its own invocation. -/
noncomputable def nativeUseInvocationGainAt (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (q : Mask v k h) (y : Outcomes v split tr π raw b k h)
    (j : Fin Count) (h₀ : k ≤ j.val) (h₁ : j.val < k+h) : ℂ :=
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  if (nativeUseLayerAddress j).1 = i then
    nativeUseLayerGainAt v split tr π b j (futureUseMaskAt v k h q j h₀ h₁)
      (futureUseOutcomeAt v R A k h y j h₀ h₁).val
  else 1

private theorem nativeUseInvocationGainAt_head (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (hk : k+h+1 ≤ Count) (q : Mask v k (h+1)) (y : Outcomes v split tr π raw b k (h+1)) :
    let j : Fin Count := ⟨k,by omega⟩
    nativeUseInvocationGainAt v split tr π raw b i k (h+1) q y j le_rfl (by
      have : j.val = k := rfl
      omega) =
      if (nativeUseLayerAddress j).1 = i then nativeUseLayerGainAt v split tr π b k q.1 y.1 else 1 := by
  intro j
  have hj : k = j.val := rfl
  simp only [nativeUseInvocationGainAt,futureUseMaskAt,futureUseOutcomeAt,dif_pos hj,cast_eq]
  rfl

private theorem nativeUseInvocationGainAt_tail (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (q : Mask v k (h+1)) (y : Outcomes v split tr π raw b k (h+1))
    (j : Fin Count) (h₀ : k < j.val) (h₁ : j.val < k+h+1) :
    nativeUseInvocationGainAt v split tr π raw b i k (h+1) q y j h₀.le (by omega) =
      nativeUseInvocationGainAt v split tr π raw b i (k+1) h q.2 y.2 j (by omega) (by omega) := by
  have hne : k ≠ j.val := h₀.ne
  simp only [nativeUseInvocationGainAt,futureUseMaskAt,futureUseOutcomeAt,dif_neg hne]

/-- The exact scalar accumulated by an invocation in the full original
history is the product over the actual raw words at its clocks. -/
theorem nativeUseLayerInvocationGain_eq_product (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (hk : k+h ≤ Count) (q : Mask v k h) (y : Outcomes v split tr π raw b k h) :
    nativeUseLayerInvocationGain v split tr π raw b i k h hk q y =
      ∏ s : Fin h, nativeUseInvocationGainAt v split tr π raw b i k h q y ⟨k+s.val,by omega⟩
        (Nat.le_add_right _ _) (Nat.add_lt_add_left s.isLt k) := by
  induction h generalizing k with
  | zero => simp [nativeUseLayerInvocationGain]
  | succ h ih =>
    rw [Fin.prod_univ_succ,nativeUseLayerInvocationGain]
    let j : Fin Count := ⟨k,by omega⟩
    have hHead := nativeUseInvocationGainAt_head v split tr π raw b i k h (by omega : k+h+1 ≤ Count) q y
    have hRest := ih (k+1) (by omega) q.2 y.2
    rw [← hHead,hRest]
    congr 1
    apply Finset.prod_congr rfl
    intro s _
    let j₀ : Fin Count := ⟨k+s.succ.val,by omega⟩
    let j₁ : Fin Count := ⟨k+1+s.val,by omega⟩
    have hAddress : j₀ = j₁ := Fin.ext (by simp only [j₀,j₁,Fin.val_succ]; omega)
    refine Eq.trans ?_ (nativeUseInvocationGainAt_tail v split tr π raw b i k h q y j₀
      (by dsimp [j₀]; omega) (by dsimp [j₀]; omega)).symm
    change nativeUseInvocationGainAt v split tr π raw b i (k+1) h q.2 y.2 j₁ _ _ =
      nativeUseInvocationGainAt v split tr π raw b i (k+1) h q.2 y.2 j₀ _ _
    congr 1
    exact hAddress.symm

end QSampVerif.CCZInjection


