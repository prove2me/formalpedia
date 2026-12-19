-- Prove2me | Definitions.hex_9e.hex_a8.Def_CVQC_CCZ_a7913c44cd
-- name    : CVQC_CCZ_a7913c44cd
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:14:36.253331+00:00
-- url     : https://prove2.me/theorems/9ea8adf0-06f1-50f3-85de-898cf32a9358
-- title:
--   CCZ Native Original Arbitrary Parent Budget
-- statement:
--   - **CCZ Native Original Arbitrary Parent Budget.** One arbitrary original node, including all clear refinement and both actual retired labels, spends at most the incoming bare weight for each fixed complete adaptive ciphertext Fourier history.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalArbitraryParentBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryParentBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryParentBudget.lean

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

import Definitions.hex_99.hex_c7.Def_CVQC_CCZ_5ad98ef53b
import Definitions.hex_5d.hex_07.Def_CVQC_CCZ_753bf59572



set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev N := 14*10
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Children (v : ℕ) := Fin 14 → RegisterBasis v 3
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

private theorem originalNodeLocalDecoderData_weight {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (ψ : Children v → ℂ) :
    (∑ l : SyndromeRetiredBank v, ∑ a : RegisterBasis v 42,
      ‖originalNodeLocalDecoderData split tr π raw b q y ψ a l‖ ^ 2) =
      nativePlainMass (nativeUseLayerPhysicalClearRead v split tr π raw b q y
        (originalNodeBareWorkingColumn v (fun u (_ : Unit) => ψ u))) := by
  let E : Fin 42 ≃ Fin 14 × Fin 3 := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm.trans (Equiv.prodComm _ _)
  let A : RegisterBasis v 42 ≃ Children v :=
    (Equiv.arrowCongr E (Equiv.refl (Report v))).trans (Equiv.curry _ _ _)
  let L : SyndromeRetiredBank v ≃ (Fin 14 → RegisterBasis v 6) := Equiv.curry _ _ _
  let T := nativeUseLayerTerminalEquiv v split tr Unit
  let Z := (Equiv.prodComm (SyndromeRetiredBank v) (RegisterBasis v 42)).trans
    ((A.prodCongr L).trans ((Equiv.prodUnique _ Unit).symm.trans T.symm))
  let φ := nativeUseLayerPhysicalClearRead v split tr π raw b q y (originalNodeBareWorkingColumn v (fun u (_ : Unit) => ψ u))
  calc
    _ = ∑ x : SyndromeRetiredBank v × RegisterBasis v 42, ‖φ (Z x)‖ ^ 2 :=
      (Fintype.sum_prod_type (fun x => ‖φ (Z x)‖ ^ 2)).symm
    _ = _ := Equiv.sum_comp Z (fun x => ‖φ x‖ ^ 2)

private theorem localParent_weight_le {v n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : SynWord v)
    (d : OriginalDecoderPauliTape v) (ψ : Children v → ℂ) :
    (∑ b' : Fin 11 → BellLabel, ∑ z : OriginalDecoderLabelOutcomes π cap F b',
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
        nativePlainMass (originalNodeArbitraryLocalParent split tr π cap F raw b q y s b' d z ψ i l)) ≤
      ∑ x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v (SyndromeRetiredBank v),
        ‖originalNodeLocalBellInput split tr π raw b q y s ψ x.1 x.2‖ ^ 2 := by
  let φ := originalNodeLocalBellInput split tr π raw b q y s ψ
  let row (b' : Fin 11 → BellLabel) (z : OriginalDecoderLabelOutcomes π cap F b') :=
    originalDecoderLiteralClearRow π cap F b' (originalDecoderAbsolutePauliTape d) φ z
  refine le_trans ?_ (originalDecoderLiteralClearRows_totalMass_le π cap F (originalDecoderAbsolutePauliTape d) φ)
  apply Finset.sum_le_sum
  intro b' _
  apply Finset.sum_le_sum
  intro z _
  apply le_of_eq
  change (∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ a : RegisterBasis v 3,
    ‖originalDecoderRetiredClearColumn b' (row b' z) i (a,l)‖ ^ 2) = _
  have h (i : Inactive v) : (∑ l : SyndromeRetiredBank v, ∑ a : RegisterBasis v 3,
      ‖originalDecoderRetiredClearColumn b' (row b' z) i (a,l)‖ ^ 2) =
      ∑ x : RegisterBasis v 3 × SyndromeRetiredBank v, ‖originalDecoderRetiredClearColumn b' (row b' z) i x‖ ^ 2 := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [h]
  exact originalDecoderRetiredClearColumn_norm b' (row b' z)

/-- One arbitrary original node, including all clear refinement and
both actual retired labels, spends at most the incoming bare weight
for each fixed complete adaptive ciphertext Fourier history. -/
theorem originalNodeArbitraryLocalParent_totalMass_le {v n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (q : Mask v) (shift : SynWord v)
    (d : OriginalDecoderPauliTape v) (ψ : Children v → ℂ) :
    (∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
      ∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b' : Fin 11 → BellLabel, ∑ z : OriginalDecoderLabelOutcomes π cap F b',
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
          nativePlainMass (originalNodeArbitraryLocalParent split tr π cap F raw b q y (s+shift) b' d z ψ i l)) ≤
      nativePlainMass (originalNodeBareWorkingColumn v (fun u (_ : Unit) => ψ u)) := by
  let ω := originalNodeBareWorkingColumn v (fun u (_ : Unit) => ψ u)
  refine le_trans ?_ (nativeUseLayerPhysical_loadedMass_le v split tr π raw q ω)
  dsimp only
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro y _
  calc
    _ ≤ ∑ s ∈ nativeOriginalSyndromeAccept v π,
        ∑ x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v (SyndromeRetiredBank v),
          ‖originalNodeLocalBellInput split tr π raw b q y (s+shift) ψ x.1 x.2‖ ^ 2 :=
      Finset.sum_le_sum fun s _ => localParent_weight_le split tr π cap F raw b q y (s+shift) d ψ
    _ ≤ _ := (originalNodeLocalBellInput_totalMass_le split tr π raw b q y shift ψ).trans_eq
      (originalNodeLocalDecoderData_weight split tr π raw b q y ψ)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


