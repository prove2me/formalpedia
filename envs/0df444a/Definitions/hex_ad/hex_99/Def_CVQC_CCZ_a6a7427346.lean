-- Prove2me | Definitions.hex_ad.hex_99.Def_CVQC_CCZ_a6a7427346
-- name    : CVQC_CCZ_a6a7427346
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:45:22.208473+00:00
-- url     : https://prove2.me/theorems/ad992332-ed1b-5316-b7fe-a1cfa46819b2
-- title:
--   CCZ Native Original Frontier Arbitrary Slice
-- statement:
--   - **CCZ Native Original Frontier Arbitrary Slice.** Each arbitrary strict original Bell refinement supplies a unit parent column and its own exact nonnegative Born coefficient on the original retained packet and the same ambient ciphertext operation.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFrontierArbitrarySlice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierArbitrarySlice.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierArbitrarySlice.lean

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

import Definitions.hex_6b.hex_30.Def_CVQC_CCZ_bd406c8fd1
import Definitions.hex_7b.hex_b4.Def_CVQC_CCZ_e89a5eb7bf
import Definitions.hex_9e.hex_a8.Def_CVQC_CCZ_a7913c44cd



set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Cuts := 14*10
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Cuts

/-- Each arbitrary strict original Bell refinement supplies a unit
parent column and its own exact nonnegative Born coefficient on the
original retained packet and the same ambient ciphertext operation. -/
theorem originalNodeFrontierBellSlice_normalized {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : Syn v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (k : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) {done future : List (CCZTreeNode depth)}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) :
    let parent z j t := originalNodeArbitraryLocalParent split tr π cap F raw b q y s decoded d z ψ j t
    let unit z j t := originalUnitParent (parent z j t) fallback
    (∀ z j t, nativePlainMass (unit z j t) = 1) ∧
    P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap F raw b q y s decoded d
      records tail Q k ψ column done future ρ external =
    ∑ z : OriginalDecoderLabelOutcomes π cap F decoded, ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
      ∑ j : Inactive v, ∑ t : SyndromeRetiredBank v,
        (↑(nativePlainMass (parent z j t)) : ℂ) •
          P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records tail Q i l
            (packetBankPadMatrix π k *ᵥ unit z j t) column done future ρ external := by
  intro parent unit
  refine ⟨fun z j t => (originalUnitParent_factor (parent z j t) fallback hFallback).2.2,?_⟩
  unfold originalNodeFrontierBellSlice
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  exact (P.originalNodeFrontierParentRow_normalize node member gates reports hDigits hSlots split tr records tail Q i l
    (parent z j t) fallback column hOrder ρ external hρ π k hFallback).2

/-- Each original strict Bell refinement on the shared chart retains its own normalized parent. -/
theorem originalNodeOutsideBellSlice_normalized {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : Syn v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (k : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (out : QState ambient) :
    let parent z j t := originalNodeArbitraryLocalParent split tr π cap F raw b q y s decoded d z ψ j t
    let unit z j t := originalUnitParent (parent z j t) fallback
    (∀ z j t, nativePlainMass (unit z j t) = 1) ∧
    P.originalNodeOutsideBellSlice node member split tr π cap F raw b q y s decoded d
      records tail Q k ψ out =
    ∑ z : OriginalDecoderLabelOutcomes π cap F decoded, ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
      ∑ j : Inactive v, ∑ t : SyndromeRetiredBank v,
        (↑(nativePlainMass (parent z j t)) : ℂ) •
          P.originalNodeOutsideParentRow node member split tr records tail Q i l
            (packetBankPadMatrix π k *ᵥ unit z j t) out := by
  intro parent unit
  refine ⟨fun z j t => (originalUnitParent_factor (parent z j t) fallback hFallback).2.2,?_⟩
  unfold originalNodeOutsideBellSlice
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  exact (P.originalNodeOutsideParentRow_normalize node member split tr records tail Q i l
    (parent z j t) fallback out π k hFallback).2

/-- A product of the fourteen normalized original children has unit
clear mass on the exact original node input carrier. -/
theorem originalNodeChildrenProduct_weight (clear : Fin 14 → RegisterBasis v 3 → ℂ)
    (hClear : ∀ i, nativePlainMass (clear i) = 1) :
    nativePlainMass (fun a : Fin 14 → RegisterBasis v 3 => ∏ i, clear i (a i)) = 1 := by
  unfold nativePlainMass
  simp only [norm_prod,← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i a => ‖clear i a‖ ^ 2)]
  exact Finset.prod_eq_one fun i _ => hClear i

/-- An original node with at most one flagged child has the exact
one-bad clear input used by the authenticated low-branch decoder. -/
theorem originalNodeChildrenProduct_oneBad (clear : Fin 14 → RegisterBasis v 3 → ℂ) (bad : Fin 14)
    (hClean : ∀ i, i ≠ bad → clear i = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) :
    (fun a : Fin 14 → RegisterBasis v 3 => ∏ i, clear i (a i)) =
      (fun a => originalNodeOneBadChildColumn v bad (clear bad) (fun _ : Unit => 1) a ()) := by
  funext a
  rw [Fintype.prod_eq_mul_prod_compl bad]
  rw [Finset.prod_subtype ({bad}ᶜ) (fun i => by simp : ∀ i, i ∈ ({bad}ᶜ : Finset (Fin 14)) ↔ i ≠ bad)]
  simp only [originalNodeOneBadChildColumn,mul_one]
  apply congrArg (clear bad (a bad) * ·)
  exact Finset.prod_congr rfl fun i _ => congrFun (hClean i i.2) (a i)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


