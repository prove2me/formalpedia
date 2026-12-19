-- Prove2me | Definitions.hex_cc.hex_44.Def_CVQC_CCZ_0b14d3790b
-- name    : CVQC_CCZ_0b14d3790b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:50:40.96316+00:00
-- url     : https://prove2.me/theorems/cc440617-93a3-53a3-bbb6-8253b99f83a0
-- title:
--   CCZ Native Original Forest Refinements
-- statement:
--   - **CCZ Native Original Forest Refinements.** Private clear refinements of one original arbitrary retained parent.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalForestRefinements](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalForestRefinements.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalForestRefinements.lean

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

import Definitions.hex_ad.hex_99.Def_CVQC_CCZ_a6a7427346
import Definitions.hex_c4.hex_64.Def_CVQC_CCZ_3cf5d33981



set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Cuts := 14*10
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Bell := Fin 11 → BellLabel
private abbrev Use := Fin 14 → UseDecodedRecord
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Use) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Cuts
private abbrev AcceptSyn (v : ℕ) (π : Equiv.Perm (Positions v)) := ↥(nativeOriginalSyndromeAccept v π)

/-- Private clear refinements of one original authenticated survivor. -/
abbrev OriginalCCZCleanRefinement {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) :=
  AcceptSyn v π × (Σ b : Use, Outcomes v split tr π raw b × SyndromeRetiredBank v × Bell)

/-- Private clear refinements of one original arbitrary retained parent. -/
abbrev OriginalCCZArbitraryRefinement {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (raw : Fin 14 → UseRawRecord v) :=
  Σ b : Use, Outcomes v split tr π raw b × AcceptSyn v π × (Σ bell : Bell,
    OriginalDecoderLabelOutcomes π cap F bell × Inactive v × SyndromeRetiredBank v)

noncomputable instance {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) :
    Fintype (OriginalCCZCleanRefinement split tr π raw) := by
  unfold OriginalCCZCleanRefinement
  infer_instance

noncomputable instance {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (raw : Fin 14 → UseRawRecord v) :
    Fintype (OriginalCCZArbitraryRefinement split tr π cap F raw) := by
  unfold OriginalCCZArbitraryRefinement
  infer_instance

/-- At fixed original ciphertext data, the clean scalar is retained
only if its strict Bell refinement has an admissible native witness. -/
noncomputable def originalCCZCleanRefinementWeight {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : Mask v) (syn : SyndromeRegisters (Pad (Positions v)))
    (d : OriginalDecoderPauliTape v) (magic : CoordinateTriple v → ℂ) (h : OriginalCCZCleanRefinement split tr π raw) : ℝ :=
  let ⟨s,b,y,t,decoded⟩ := h
  if Nonempty (OriginalDecoderLabelOutcomes π cap (originalNodeFieldSuffix F 143) decoded) then
    originalNodeOneBadFrontierWeight split tr π cap F raw bad q syn d magic s b y t decoded
  else 0

/-- All surviving refinements under the same public original history
have nonnegative weights with total at most one. -/
theorem originalCCZCleanRefinementWeight_subprobability {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : Mask v) (syn : SyndromeRegisters (Pad (Positions v)))
    (d : OriginalDecoderPauliTape v) (magic : CoordinateTriple v → ℂ) (hMagic : nativePlainMass magic ≤ 1) :
    let W := originalCCZCleanRefinementWeight split tr π cap F raw bad q syn d magic
    (∀ h, 0 ≤ W h) ∧ ∑ h, W h ≤ 1 := by
  intro W
  have hPositive (s : AcceptSyn v π) (b : Use) (y : Outcomes v split tr π raw b) (t : SyndromeRetiredBank v) (d' : Bell) :
      0 ≤ originalNodeOneBadFrontierWeight split tr π cap F raw bad q syn d magic s b y t d' :=
    originalNodeOneBadFrontierWeight_nonneg split tr π cap F raw bad q syn d magic s b y t d'
  constructor
  · rintro ⟨s,b,y,t,d'⟩
    change 0 ≤ if Nonempty (OriginalDecoderLabelOutcomes π cap (originalNodeFieldSuffix F 143) d') then
      originalNodeOneBadFrontierWeight split tr π cap F raw bad q syn d magic s b y t d' else 0
    split
    · exact hPositive s b y t d'
    · exact le_rfl
  · have hc (s : AcceptSyn v π) (b : Use) (y : Outcomes v split tr π raw b) (t : SyndromeRetiredBank v) (d' : Bell) :
        W ⟨s,b,y,t,d'⟩ ≤ originalNodeOneBadFrontierWeight split tr π cap F raw bad q syn d magic s b y t d' := by
      change (if _ then _ else _) ≤ _
      split
      · exact le_rfl
      · exact hPositive s b y t d'
    change (∑ h : OriginalCCZCleanRefinement split tr π raw, W h) ≤ 1
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
    refine (Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun y _ =>
      Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun d' _ => hc s b y t d')))))).trans ?_
    have hBound := originalNodeOneBadFrontierWeight_total_le split tr π cap F raw bad q syn d magic hMagic
    rw [Finset.sum_subtype (nativeOriginalSyndromeAccept v π) (fun _ => Iff.rfl)] at hBound
    exact hBound

/-- The original arbitrary hidden row's exact previous Born mass. -/
noncomputable def originalCCZArbitraryRefinementWeight {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (q : Mask v) (shift : Syn v) (d : OriginalDecoderPauliTape v)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (h : OriginalCCZArbitraryRefinement split tr π cap F raw) : ℝ :=
  let ⟨b,y,s,decoded,z,i,l⟩ := h
  nativePlainMass (originalNodeArbitraryLocalParent split tr π cap F raw b q y (s+shift) decoded d z ψ i l)

/-- Every arbitrary original parent weight is nonnegative and all
strict refinements at a fixed physical history have total at most one. -/
theorem originalCCZArbitraryRefinementWeight_subprobability {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (q : Mask v) (shift : Syn v) (d : OriginalDecoderPauliTape v)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (hψ : nativePlainMass ψ ≤ 1) :
    let W := originalCCZArbitraryRefinementWeight split tr π cap F raw q shift d ψ
    (∀ h, 0 ≤ W h) ∧ ∑ h, W h ≤ 1 := by
  intro W
  constructor
  · rintro ⟨b,y,s,decoded,z,i,l⟩
    change 0 ≤ nativePlainMass _
    unfold nativePlainMass
    positivity
  · change (∑ h : OriginalCCZArbitraryRefinement split tr π cap F raw, W h) ≤ 1
    simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
    refine le_trans ?_ hψ
    rw [← originalNodeBareWorkingColumn_weight (v := v) ψ]
    simp only [W,originalCCZArbitraryRefinementWeight]
    simpa only [Finset.sum_subtype (nativeOriginalSyndromeAccept v π) (fun _ => Iff.rfl)] using
      originalNodeArbitraryLocalParent_totalMass_le split tr π cap F raw q shift d ψ

end QSampVerif.TriorthogonalCCZ


