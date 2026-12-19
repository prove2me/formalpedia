-- Prove2me | Definitions.hex_29.hex_be.Def_CVQC_CCZ_327d912a8b
-- name    : CVQC_CCZ_327d912a8b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T14:58:18.784671+00:00
-- url     : https://prove2.me/theorems/29be74c9-aec0-5285-9f6f-428772825a24
-- title:
--   CCZ Native Readout Weights
-- statement:
--   - **CCZ Native Readout Weights.** Conditional on an undetected low-weight packet, the shifted native X/Z raw coefficients have exactly unit total weight at the fixed decoded bit.
--   - **CCZ Native Decoded Controlled Keys.** The physical data-coordinate mask of an unpadded logical frame.
--   - **CCZ Native Direct Placement.** The first direct read's literal addressed matrix transports the original working prefix, unconsumed fresh resources, retired pads and workspace.
--   - **CCZ Native Hadamard Placement.** The addressed Hadamard on working wire 1 loads its original Bell pair. The outgoing right endpoint pad replaces the consumed data pad.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeReadoutWeights](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeReadoutWeights.lean), [Lem_QSampVerif_CCZNativeDecodedControlledKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeDecodedControlledKeys.lean), [Lem_QSampVerif_CCZNativeDirectPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeDirectPlacement.lean), [Lem_QSampVerif_CCZNativeHadamardPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHadamardPlacement.lean), [Lem_QSampVerif_CCZNativeLowWeightHadamardSlice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLowWeightHadamardSlice.lean), [Lem_QSampVerif_CCZNativeOriginalGroupKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalGroupKeys.lean), [Lem_QSampVerif_CCZNativePlacedFirstDirect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedFirstDirect.lean), [Lem_QSampVerif_CCZNativeRetiredControlledFrame](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeRetiredControlledFrame.lean), [Lem_QSampVerif_CCZNativeClearState](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeClearState.lean), [Lem_QSampVerif_CCZNativeGroupGain](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeGroupGain.lean), [Lem_QSampVerif_CCZNativeGroupedLogical](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeGroupedLogical.lean), [Lem_QSampVerif_CCZNativePlacedDecodedControlled](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedDecodedControlled.lean), [Lem_QSampVerif_CCZNativePlacedFinalDirects](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedFinalDirects.lean), [Lem_QSampVerif_CCZNativePlacedFirstHadamard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedFirstHadamard.lean), [Lem_QSampVerif_CCZNativePlacedLaterHadamards](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedLaterHadamards.lean), [Lem_QSampVerif_CCZNativePlacedTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedTransport.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeReadoutWeights.lean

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

import Definitions.hex_e0.hex_b3.Def_CVQC_CCZ_7711395015
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeReadoutWeights


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode Distillation GardenHose
open scoped Classical Matrix

private theorem cvqcPrivate1_sum_shiftedFilter {m : ℕ} (s : Finset (Fin m → ZMod 2)) (q : Fin m → ZMod 2)
    (h : ∀ w ∈ s, w + q ∈ s) (weight : (Fin m → ZMod 2) → ℝ) :
    (∑ w ∈ s, weight (w + q)) = ∑ w ∈ s, weight w := by
  have hq : q + q = 0 := by
    funext i
    exact (by decide : ∀ b : ZMod 2, b+b=0) (q i)
  have hinv (w : Fin m → ZMod 2) : w + q + q = w := by rw [add_assoc,hq,add_zero]
  refine Finset.sum_bij' (fun w _ => w+q) (fun w _ => w+q) ?_ ?_ ?_ ?_ ?_
  · exact h
  · exact h
  · intros; apply hinv
  · intros; apply hinv
  · intros; rfl

/-- Conditional on an undetected low-weight packet, the shifted native X/Z
raw coefficients have exactly unit total weight at the fixed decoded bit. -/
theorem nativeDirectRead_shifted_weight (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (e : Pad (Positions v)) (b : Bool)
    (hLow : (basis.flipSupport e).card < 3 ^ v) (hGood : basis.undetectedFlip v π e) :
    (∑ w ∈ strictUseMeasurementWords basis v π b,
      ‖directUnpaddedScale basis v ((useReportWord v).symm (w + (directWordPad v basis e).1))‖ ^ 2) = 1 := by
  have hShift (w) (hw : w ∈ strictUseMeasurementWords basis v π b) :
      w + (directWordPad v basis e).1 ∈ strictUseMeasurementWords basis v π b := by
    simpa only [strictUseMeasurementWords, Finset.mem_filter, Finset.mem_univ, true_and, hGood, if_true] using
      (strictUseMeasurementWords_shifted_lowWeight v basis π e w b hLow hw)
  rw [cvqcPrivate1_sum_shiftedFilter _ _ hShift (fun w => ‖directUnpaddedScale basis v ((useReportWord v).symm w)‖ ^ 2)]
  simp only [strictUseMeasurementWords, Finset.sum_filter]
  rw [← Equiv.sum_comp (useReportWord v)]
  simp only [Equiv.symm_apply_apply, ← reportWeight_eq_sum_ite]
  cases basis with
  | x => exact xBranchScale_weight v π ⟨0,0⟩ b
  | z => exact zBranchScale_weight v π ⟨0,0⟩ b

private theorem cvqcPrivate1_strictBellWords_iff_zero (v n : ℕ) (π : Equiv.Perm (Positions v))
    (w : Fin (n * (3 * 7^v + 3 * 7^v)) → ZMod 2) (b : Fin n → BellLabel) :
    w ∈ strictBellWords v n π b ↔
      decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ((packBellWords v n).symm w) = some b := by
  have hh := physicalBellWordPad_accept v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    ((packBellWords v n).symm w) b
  have hPad : (physicalBellWordPad v n (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)).1 = 0 := by
    funext j
    simp only [physicalBellWordPad, packBellWords, Equiv.coe_fn_mk, Pi.zero_apply]
    split <;> rfl
  simpa only [Equiv.apply_symm_apply, hPad, add_zero] using hh

/-- Conditional on surviving low-weight packet checks, every shifted
compatible Bell table contributes the same total raw weight to the ideal
logical Bell branch as the physical zero-fault read. -/
theorem nativeBellRead_shifted_weight (v n : ℕ) (π : Equiv.Perm (Positions v))
    (e f : Fin n → Pad (Positions v)) (b : Fin n → BellLabel)
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v)
    (hGood : bellPairHistoryPasses v n π e f) :
    (∑ w ∈ strictBellWords v n π b, ‖∏ j, bellScale v ⟨0,0⟩ ⟨0,0⟩
      ((packBellWords v n).symm (w + bellPacketFaultWord v n e f) j)‖ ^ 2) = 1 := by
  have hShift (w) (hw : w ∈ strictBellWords v n π b) :
      w + bellPacketFaultWord v n e f ∈ strictBellWords v n π b := by
    apply (cvqcPrivate1_strictBellWords_iff_zero v n π _ b).2
    exact (strictBellWords_shifted_lowWeight v n π e f w b he hf hw).trans (if_pos hGood)
  rw [cvqcPrivate1_sum_shiftedFilter _ _ hShift (fun w => ‖∏ j, bellScale v ⟨0,0⟩ ⟨0,0⟩ ((packBellWords v n).symm w j)‖ ^ 2)]
  have hFilter : strictBellWords v n π b = Finset.univ.filter (fun w =>
      decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ((packBellWords v n).symm w) = some b) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cvqcPrivate1_strictBellWords_iff_zero]
  rw [hFilter, Finset.sum_filter]
  rw [← Equiv.sum_comp (packBellWords v n)]
  simp only [Equiv.symm_apply_apply, ← reportWeight_eq_sum_ite]
  exact reportWeight_parallelBellScale v n π _ _ b

private theorem cvqcPrivate1_clearBellScale_raw_indep (v : ℕ) (r s : BellRecord v) :
    bellScale v ⟨0,0⟩ ⟨0,0⟩ r = bellScale v ⟨0,0⟩ ⟨0,0⟩ s := by
  simp only [bellScale, cnotPadUpdate, add_zero, xBranchScale, zBranchScale, dotProduct_zero,
    zero_dotProduct, PauliBinary.sign_zero]

private theorem cvqcPrivate1_clearHadamardCoeff_weight (v : ℕ) (r : BellRecord v) (b : BellLabel) :
    ‖authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ r b‖ ^ 2 =
      (1/4 : ℝ) * ‖bellScale v ⟨0,0⟩ ⟨0,0⟩ r‖ ^ 2 := by
  change ‖bellScale v ⟨0,0⟩ ⟨0,0⟩ r * (((2 : ℂ)⁻¹ * (if b.1 && b.2 then -1 else 1)) *
    PauliBinary.sign ((0 : Report v) ⬝ᵥ logicalPhysicalMask (Equiv.refl _) b.1))‖ ^ 2 = _
  by_cases h : b.1 && b.2 <;>
    simp only [h, if_true, Bool.false_eq_true, if_false, zero_dotProduct, PauliBinary.sign_zero, mul_one, norm_mul,
      norm_inv, Complex.norm_ofNat, norm_neg, norm_one, mul_pow] <;> ring

/-- The exact loaded H coefficient has total hidden raw weight one quarter
for each of the four recorded Bell labels on a surviving low-weight history. -/
theorem nativeHadamardRead_shifted_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (e f : Pad (Positions v)) (b : BellLabel)
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v)
    (hGood : (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f) :
    (∑ w ∈ strictBellWords v 1 π (fun _ => b),
      let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
      let raw := (packBellWords v 1).symm y 0
      ‖authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) b‖ ^ 2) =
      1/4 := by
  simp only [cvqcPrivate1_clearHadamardCoeff_weight]
  rw [← Finset.mul_sum]
  have h := nativeBellRead_shifted_weight v 1 π (fun _ => e) (fun _ => f) (fun _ => b)
    (fun _ => he) (fun _ => hf) (fun _ => hGood)
  simp only [Fin.prod_univ_one] at h
  have hRaw (r : BellRecord v) : bellScale v ⟨0,0⟩ ⟨0,0⟩ (r.1 ∘ π, r.2 ∘ π) =
      bellScale v ⟨0,0⟩ ⟨0,0⟩ r := cvqcPrivate1_clearBellScale_raw_indep v _ _
  simp only [hRaw, h, mul_one]

/-- The loaded controlled gadget has the same exact hidden-report weight
on surviving low-weight histories, even when the physical lower track is
retained until the terminal square-norm sum. -/
theorem nativeControlledRead_shifted_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (c : Bool)
    (e f : Fin 8 → Pad (Positions v)) (b : Fin 8 → BellLabel)
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v)
    (hGood : bellPairHistoryPasses v 8 π e f) :
    (∑ w ∈ strictBellWords v 8 π b,
      let raw := (packBellWords v 8).symm (w + bellPacketFaultWord v 8 e f)
      let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
      ∑ down : Fin 2 → Report v,
        ‖controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c rd b down‖ ^ 2) = ‖plusTrapScale (Fin 2) ^ 8‖ ^ 2 := by
  let zero {J : Type} : J → Pad (Positions v) := fun _ => ⟨0,0⟩
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames cnotFrameUpdate c i j
  let β := gadgetFramePhase cnotFrameUpdate (fun _ => 1) c i j
  let η := outputKeyPhase tr (Equiv.refl _) zero α.2
  let σ := plusTrapScale (Fin 2) ^ 8
  let L := encodedCNOTLowerTrack v tr (Equiv.refl _) (updateOutputKeys tr (Equiv.refl _) zero α)
  have unitNorm (a : ℂ) (ha : a * star a = 1) : ‖a‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_one, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj] using ha
  have hβ : ‖β‖ ^ 2 = 1 := unitNorm β
    (gadgetFramePhase_unit cnotFrameUpdate (fun _ => 1) (fun _ => by simp) c i j)
  have hη : ‖η‖ ^ 2 = 1 := unitNorm η (outputKeyPhase_unit tr (Equiv.refl _) zero α.2)
  have hL : (∑ down, ‖L down‖ ^ 2) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, mul_comm (L _) (star _)]
    exact encodedCNOTLowerTrack_weight v tr (Equiv.refl _) (updateOutputKeys tr (Equiv.refl _) zero α)
  have hInner (raw : Fin 8 → BellRecord v) :
      (∑ down, ‖controlledCNOTRawScalar split tr (Equiv.refl _) zero zero zero c
        (fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)) b down‖ ^ 2) =
        ‖σ‖ ^ 2 * ‖∏ j, bellScale v ⟨0,0⟩ ⟨0,0⟩ (raw j)‖ ^ 2 := by
    change (∑ down, ‖(∏ j, bellScale v ⟨0,0⟩ ⟨0,0⟩ ((raw j).1 ∘ π,(raw j).2 ∘ π)) *
        (σ * β) * η * L down‖ ^ 2) = _
    have hScale (j : Fin 8) : bellScale v ⟨0,0⟩ ⟨0,0⟩ ((raw j).1 ∘ π,(raw j).2 ∘ π) =
        bellScale v ⟨0,0⟩ ⟨0,0⟩ (raw j) := cvqcPrivate1_clearBellScale_raw_indep v _ _
    simp only [hScale, norm_mul, mul_pow, hβ, hη, mul_one]
    rw [← Finset.mul_sum, hL, mul_one, mul_comm]
  calc
    _ = ∑ w ∈ strictBellWords v 8 π b,
        ‖σ‖ ^ 2 * ‖∏ j, bellScale v ⟨0,0⟩ ⟨0,0⟩
          ((packBellWords v 8).symm (w + bellPacketFaultWord v 8 e f) j)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro w _
      exact hInner ((packBellWords v 8).symm (w + bellPacketFaultWord v 8 e f))
    _ = _ := by rw [← Finset.mul_sum, nativeBellRead_shifted_weight v 8 π e f b he hf hGood, mul_one]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeDecodedControlledKeys


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open TrapCode GardenHose Distillation

/-- The physical data-coordinate mask of an unpadded logical frame. -/
def clearFramePad (v : ℕ) (f : Bool × Bool) : Pad (Positions v) :=
  ⟨dataMask f.1,dataMask f.2⟩

theorem clearFramePad_zero (v : ℕ) : clearFramePad v (false,false) = ⟨0,0⟩ := by
  have h : dataMask (ι := Fin (7^v)) false = 0 := by funext i; simp [dataMask]
  simp [clearFramePad,h]

private theorem cvqcPrivate2_clearFramePad_absorb (v : ℕ) (f : Bool × Bool) :
    clearFramePad v f = absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ f.1 f.2 := by
  simp [clearFramePad, absorbLogicalFrame, logicalPhysicalMask]

/-- Endpoint keys for an initially clear controlled resource after its actual
two Bell layers. -/
def controlledFrameDecodedKeys (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (c : Fin 3) : Fin 4 → Pad (Positions v) :=
  let i := layerReports tr (splitLayerLabels split (b.2.1 c)).1
  let j := layerReports tr (splitLayerLabels split (b.2.1 c)).2
  updateOutputKeys tr (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (gadgetOutputFrames cnotFrameUpdate (useDecodedBit b.2.2 c) i j)

/-- Physical lower keys of a clear controlled resource after decoding. -/
def controlledFrameLowerKeys (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (c : Fin 3) : Fin 2 → Pad (Positions v) :=
  trackKeys tr (controlledFrameDecodedKeys v split tr b c) true

private theorem cvqcPrivate2_controlledFrameLower_at (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (c : Fin 3) (j : Fin 2) :
    controlledFrameLowerKeys v split tr b c j = clearFramePad v (nativeUseControlledFrame split tr b c true j) := by
  rw [cvqcPrivate2_clearFramePad_absorb]
  exact absorb_nativeUseControlledFrame split tr (Equiv.refl _) b c true (fun _ => ⟨0,0⟩) j

private theorem cvqcPrivate2_controlledFrameUpper_used (v : ℕ) {n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (select : Fin 2 ↪ Fin n) (c : Fin 3) (j : Fin 2) :
    controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (useDecodedBit b.2.2 c) (b.2.1 c) (select j) = clearFramePad v (nativeUseControlledFrame split tr b c false j) := by
  rw [controlledRegisterKeys, selectedRegister_symm_used, cvqcPrivate2_clearFramePad_absorb]
  exact absorb_nativeUseControlledFrame split tr (Equiv.refl _) b c false (fun _ => ⟨0,0⟩) j

theorem controlledFrameUpper_unused (v : ℕ) {n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (select : Fin 2 ↪ Fin n) (c : Fin 3)
    (j : Fin n) (hj : j ∉ Set.range select) :
    controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (useDecodedBit b.2.2 c) (b.2.1 c) j = (⟨0,0⟩ : Pad (Positions v)) := by
  exact selectedRegister_symm_unused select _ _ ⟨j,hj⟩

/-- The first clear controlled correction matches the decoded upper frame exactly. -/
theorem nativeUseFirstControlled_workFrameKeys (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    let select := useAddressPair (0 : Fin 5) 1 (by decide)
    let k := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (useDecodedBit b.2.2 0) (b.2.1 0)
    (fun j : Fin 5 => clearFramePad v (nativeUseWorkingFrame split tr b 3 j)) =
      k := by
  dsimp only
  let select := useAddressPair (0 : Fin 5) 1 (by decide)
  let k := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (useDecodedBit b.2.2 0) (b.2.1 0)
  funext j
  fin_cases j
  · exact (cvqcPrivate2_controlledFrameUpper_used v split tr b select 0 0).symm
  · exact (cvqcPrivate2_controlledFrameUpper_used v split tr b select 0 1).symm
  · have h : clearFramePad v (false,false) = k 2 :=
      (clearFramePad_zero v).trans ((controlledFrameUpper_unused v split tr b select 0 2
        (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)).symm)
    exact h
  · have h : clearFramePad v (false,false) = k 3 :=
      (clearFramePad_zero v).trans ((controlledFrameUpper_unused v split tr b select 0 3
        (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)).symm)
    exact h
  · have h : clearFramePad v (false,false) = k 4 :=
      (clearFramePad_zero v).trans ((controlledFrameUpper_unused v split tr b select 0 4
        (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)).symm)
    exact h

/-- The second clear controlled correction matches the decoded upper frame and the following logical X exactly. -/
theorem nativeUseSecondControlled_workFrameKeys (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    let select := useAddressPair (0 : Fin 4) 2 (by decide)
    let k := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (useDecodedBit b.2.2 1) (b.2.1 1)
    (fun j : Fin 4 => clearFramePad v (nativeUseWorkingFrame split tr b 6 j)) =
      Function.update k 1 (clearFramePad v (useDecodedBit b.2.2 1,false)) := by
  dsimp only
  let select := useAddressPair (0 : Fin 4) 2 (by decide)
  let k := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (useDecodedBit b.2.2 1) (b.2.1 1)
  let p := clearFramePad v (useDecodedBit b.2.2 1,false)
  funext j
  fin_cases j
  · exact (cvqcPrivate2_controlledFrameUpper_used v split tr b select 1 0).symm.trans
      ((Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide) p k).symm)
  · exact (Function.update_self (1 : Fin 4) p k).symm
  · exact (cvqcPrivate2_controlledFrameUpper_used v split tr b select 1 1).symm.trans
      ((Function.update_of_ne (show (2 : Fin 4) ≠ 1 by decide) p k).symm)
  · have h : clearFramePad v (false,false) = k 3 :=
      (clearFramePad_zero v).trans ((controlledFrameUpper_unused v split tr b select 1 3
        (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)).symm)
    exact h.trans ((Function.update_of_ne (show (3 : Fin 4) ≠ 1 by decide) p k).symm)

/-- The third clear controlled correction matches the decoded upper frame and the following logical X exactly. -/
theorem nativeUseThirdControlled_workFrameKeys (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    let select := useAddressPair (1 : Fin 3) 2 (by decide)
    let k := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (useDecodedBit b.2.2 2) (b.2.1 2)
    (fun j : Fin 3 => clearFramePad v (nativeUseWorkingFrame split tr b 8 j)) =
      Function.update k 0 (clearFramePad v (useDecodedBit b.2.2 2,false)) := by
  dsimp only
  let select := useAddressPair (1 : Fin 3) 2 (by decide)
  let k := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (useDecodedBit b.2.2 2) (b.2.1 2)
  let p := clearFramePad v (useDecodedBit b.2.2 2,false)
  funext j
  fin_cases j
  · exact (Function.update_self (0 : Fin 3) p k).symm
  · exact (cvqcPrivate2_controlledFrameUpper_used v split tr b select 2 0).symm.trans
      ((Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide) p k).symm)
  · exact (cvqcPrivate2_controlledFrameUpper_used v split tr b select 2 1).symm.trans
      ((Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide) p k).symm)

/-- The first lower frame acts on the two newly retired packets in their
literal order and leaves every earlier lower packet untouched. -/
theorem nativeUseFirstControlled_lowerFrameKeys (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    (fun j : Fin (0+2) => clearFramePad v (nativeUseLowerFrame split tr b 3 j)) =
      Fin.append (fun _ : Fin 0 => ⟨0,0⟩)
        (controlledFrameLowerKeys v split tr b 0) := by
  funext j
  fin_cases j
  · change clearFramePad v (nativeUseControlledFrame split tr b 0 true 0) =
      Fin.append (fun _ : Fin 0 => ⟨0,0⟩) (controlledFrameLowerKeys v split tr b 0) (Fin.natAdd 0 (0 : Fin 2))
    rw [Fin.append_right]
    exact (cvqcPrivate2_controlledFrameLower_at v split tr b 0 0).symm
  · change clearFramePad v (nativeUseControlledFrame split tr b 0 true 1) =
      Fin.append (fun _ : Fin 0 => ⟨0,0⟩) (controlledFrameLowerKeys v split tr b 0) (Fin.natAdd 0 (1 : Fin 2))
    rw [Fin.append_right]
    exact (cvqcPrivate2_controlledFrameLower_at v split tr b 0 1).symm


/-- The second lower frame acts on the two newly retired packets in their
literal order and leaves every earlier lower packet untouched. -/
theorem nativeUseSecondControlled_lowerFrameKeys (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    (fun j : Fin (2+2) => clearFramePad v (nativeUseLowerFrame split tr b 6 j)) =
      Fin.append (fun _ : Fin 2 => ⟨0,0⟩)
        (controlledFrameLowerKeys v split tr b 1) := by
  funext j
  fin_cases j
  · change clearFramePad v (false,false) = Fin.append (fun _ : Fin 2 => ⟨0,0⟩)
       (controlledFrameLowerKeys v split tr b 1) (Fin.castAdd 2 (0 : Fin 2))
    rw [Fin.append_left, clearFramePad_zero]
  · change clearFramePad v (false,false) = Fin.append (fun _ : Fin 2 => ⟨0,0⟩)
       (controlledFrameLowerKeys v split tr b 1) (Fin.castAdd 2 (1 : Fin 2))
    rw [Fin.append_left, clearFramePad_zero]
  · change clearFramePad v (nativeUseControlledFrame split tr b 1 true 0) =
      Fin.append (fun _ : Fin 2 => ⟨0,0⟩) (controlledFrameLowerKeys v split tr b 1) (Fin.natAdd 2 (0 : Fin 2))
    rw [Fin.append_right]
    exact (cvqcPrivate2_controlledFrameLower_at v split tr b 1 0).symm
  · change clearFramePad v (nativeUseControlledFrame split tr b 1 true 1) =
      Fin.append (fun _ : Fin 2 => ⟨0,0⟩) (controlledFrameLowerKeys v split tr b 1) (Fin.natAdd 2 (1 : Fin 2))
    rw [Fin.append_right]
    exact (cvqcPrivate2_controlledFrameLower_at v split tr b 1 1).symm


/-- The third lower frame acts on the two newly retired packets in their
literal order and leaves every earlier lower packet untouched. -/
theorem nativeUseThirdControlled_lowerFrameKeys (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    (fun j : Fin (4+2) => clearFramePad v (nativeUseLowerFrame split tr b 8 j)) =
      Fin.append (fun _ : Fin 4 => ⟨0,0⟩)
        (controlledFrameLowerKeys v split tr b 2) := by
  funext j
  fin_cases j
  · change clearFramePad v (false,false) = Fin.append (fun _ : Fin 4 => ⟨0,0⟩)
       (controlledFrameLowerKeys v split tr b 2) (Fin.castAdd 2 (0 : Fin 4))
    rw [Fin.append_left, clearFramePad_zero]
  · change clearFramePad v (false,false) = Fin.append (fun _ : Fin 4 => ⟨0,0⟩)
       (controlledFrameLowerKeys v split tr b 2) (Fin.castAdd 2 (1 : Fin 4))
    rw [Fin.append_left, clearFramePad_zero]
  · change clearFramePad v (false,false) = Fin.append (fun _ : Fin 4 => ⟨0,0⟩)
       (controlledFrameLowerKeys v split tr b 2) (Fin.castAdd 2 (2 : Fin 4))
    rw [Fin.append_left, clearFramePad_zero]
  · change clearFramePad v (false,false) = Fin.append (fun _ : Fin 4 => ⟨0,0⟩)
       (controlledFrameLowerKeys v split tr b 2) (Fin.castAdd 2 (3 : Fin 4))
    rw [Fin.append_left, clearFramePad_zero]
  · change clearFramePad v (nativeUseControlledFrame split tr b 2 true 0) =
      Fin.append (fun _ : Fin 4 => ⟨0,0⟩) (controlledFrameLowerKeys v split tr b 2) (Fin.natAdd 4 (0 : Fin 2))
    rw [Fin.append_right]
    exact (cvqcPrivate2_controlledFrameLower_at v split tr b 2 0).symm
  · change clearFramePad v (nativeUseControlledFrame split tr b 2 true 1) =
      Fin.append (fun _ : Fin 4 => ⟨0,0⟩) (controlledFrameLowerKeys v split tr b 2) (Fin.natAdd 4 (1 : Fin 2))
    rw [Fin.append_right]
    exact (cvqcPrivate2_controlledFrameLower_at v split tr b 2 1).symm


end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeDirectPlacement


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate3_CutWord (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first direct read's literal addressed matrix transports the original
working prefix, unconsumed fresh resources, retired pads and workspace. -/
theorem nativeUseRoutedDirectX_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 1
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.direct 0)
    let key : cvqcPrivate3_CutWord v s × cvqcPrivate3_CutWord v s := directWordPad v .x (K (useWire 5))
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let R := (nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)
    let U := W.submatrix R id
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 1
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.direct 0)
  let keys : RegisterKeys v 6 := fun j => K (useWire (Fin.ofNat 6 j.val))
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 2 8 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 1) ⊗ₖ T)
  let F := lastPacketPreparation v 5 A
  let W := preparePhysicalDirectRead v .x (Equiv.refl _) F
  let U := preparePhysicalDirectRead v .x π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (cvqcPrivate3_CutWord v s)).prodCongr S
  let P₀ := packetBankPadMatrix π keys ⊗ₖ R
  let P₁ := packetBankPadMatrix π (keys ∘ Fin.castSucc) ⊗ₖ R
  let att := directWordPad v .x (K (useWire 5))
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : (nativeUseRoutedPrepare (Ref := Ref) v split tr s).submatrix
      ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)) id =
      U.submatrix row E := by
    rw [hW]
    have hRotate : U = W.submatrix ((directClearWordEquiv v π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalDirectRead_clear_rows v .x π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 1 9 =
        (1 : Matrix Unit Unit ℂ) ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 2 8 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.direct 0) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 2 8 = _
      rw [nativeUseResourcePadMatrix.eq_3]
      ext ⟨a,x⟩ ⟨d,y⟩
      have h : a = d := Subsingleton.elim (α := Unit) _ _
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, h, if_true, one_mul]
    have hUnit : a.2.1.1 = c.2.1.1 := Subsingleton.elim (α := Unit) _ _
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 1 9 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 1) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    have hTailEntry := congrFun (congrFun hTail a.2.1) c.2.1
    rw [hTailEntry]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, hUnit, if_true, one_mul]
    rfl
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = keys ∘ Fin.castSucc := by
      funext i
      rfl
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 1 := by
      funext i
      exact Fin.elim0 i
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  let phase := (K (useWire 5)).x ⬝ᵥ (K (useWire 5)).z
  have h := nativeLoadedDirect_clearPadMatrix_transport v 5 π .x keys R
  change W * P₀ = PauliBinary.sign (if MeasurementBasis.x = .x then phase else 0) •
    ((wordPadMatrix att ⊗ₖ P₁) * U) at h
  rw [if_pos rfl] at h
  have hp := nativePadTransport_place W U P₀ P₁ att phase E S h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed Z read retains the original pad on every surviving packet. -/
theorem nativeUseRoutedDirectFirstZ_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 5
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.direct 1)
    let key : cvqcPrivate3_CutWord v s × cvqcPrivate3_CutWord v s := directWordPad v .z (K (useWire 4))
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let R := (nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)
    let U := W.submatrix R id
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 5
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.direct 1)
  let keys : RegisterKeys v 5 := fun j => K (useWire (Fin.ofNat 6 j.val))
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 6 4 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 5) ⊗ₖ T)
  let F := lastPacketPreparation v 4 A
  let W := preparePhysicalDirectRead v .z (Equiv.refl _) F
  let U := preparePhysicalDirectRead v .z π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (cvqcPrivate3_CutWord v s)).prodCongr S
  let P₀ := packetBankPadMatrix π keys ⊗ₖ R
  let P₁ := packetBankPadMatrix π (keys ∘ Fin.castSucc) ⊗ₖ R
  let att := directWordPad v .z (K (useWire 4))
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : (nativeUseRoutedPrepare (Ref := Ref) v split tr s).submatrix
      ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)) id =
      U.submatrix row E := by
    rw [hW]
    have hRotate : U = W.submatrix ((directClearWordEquiv v π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalDirectRead_clear_rows v .z π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 5 5 =
        (1 : Matrix Unit Unit ℂ) ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 6 4 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.direct 1) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 6 4 = _
      rw [nativeUseResourcePadMatrix.eq_3]
      ext ⟨a,x⟩ ⟨d,y⟩
      have h : a = d := Subsingleton.elim (α := Unit) _ _
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, h, if_true, one_mul]
    have hUnit : a.2.1.1 = c.2.1.1 := Subsingleton.elim (α := Unit) _ _
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 5 5 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 5) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    have hTailEntry := congrFun (congrFun hTail a.2.1) c.2.1
    rw [hTailEntry]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, hUnit, if_true, one_mul]
    rfl
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = keys ∘ Fin.castSucc := by
      funext i
      rfl
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 5 := by
      funext i
      have he := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
      change K = nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc at he
      exact congrFun he (nativeUseLowerSlot tr i)
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  have h := nativeLoadedDirect_clearPadMatrix_transport v 4 π .z keys R
  change W * P₀ = PauliBinary.sign (if MeasurementBasis.z = .x then
      (K (useWire 4)).x ⬝ᵥ (K (useWire 4)).z else 0) •
    ((wordPadMatrix att ⊗ₖ P₁) * U) at h
  rw [if_neg (show MeasurementBasis.z ≠ .x from fun h => MeasurementBasis.noConfusion h)] at h
  have hp := nativePadTransport_place W U P₀ P₁ att 0 E S h
  refine ⟨0,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed Z read retains the original pad on every surviving packet. -/
theorem nativeUseRoutedDirectSecondZ_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 7
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.direct 2)
    let key : cvqcPrivate3_CutWord v s × cvqcPrivate3_CutWord v s := directWordPad v .z (K (useWire 3))
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let R := (nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)
    let U := W.submatrix R id
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 7
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.direct 2)
  let keys : RegisterKeys v 4 := fun j => K (useWire (Fin.ofNat 6 j.val))
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 8 2 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 7) ⊗ₖ T)
  let F := lastPacketPreparation v 3 A
  let W := preparePhysicalDirectRead v .z (Equiv.refl _) F
  let U := preparePhysicalDirectRead v .z π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (cvqcPrivate3_CutWord v s)).prodCongr S
  let P₀ := packetBankPadMatrix π keys ⊗ₖ R
  let P₁ := packetBankPadMatrix π (keys ∘ Fin.castSucc) ⊗ₖ R
  let att := directWordPad v .z (K (useWire 3))
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : (nativeUseRoutedPrepare (Ref := Ref) v split tr s).submatrix
      ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)) id =
      U.submatrix row E := by
    rw [hW]
    have hRotate : U = W.submatrix ((directClearWordEquiv v π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalDirectRead_clear_rows v .z π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 7 3 =
        (1 : Matrix Unit Unit ℂ) ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 8 2 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.direct 2) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 8 2 = _
      rw [nativeUseResourcePadMatrix.eq_3]
      ext ⟨a,x⟩ ⟨d,y⟩
      have h : a = d := Subsingleton.elim (α := Unit) _ _
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, h, if_true, one_mul]
    have hUnit : a.2.1.1 = c.2.1.1 := Subsingleton.elim (α := Unit) _ _
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 7 3 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 7) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    have hTailEntry := congrFun (congrFun hTail a.2.1) c.2.1
    rw [hTailEntry]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, hUnit, if_true, one_mul]
    rfl
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = keys ∘ Fin.castSucc := by
      funext i
      rfl
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 7 := by
      funext i
      have he := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
      change K = nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc at he
      exact congrFun he (nativeUseLowerSlot tr i)
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  have h := nativeLoadedDirect_clearPadMatrix_transport v 3 π .z keys R
  change W * P₀ = PauliBinary.sign (if MeasurementBasis.z = .x then
      (K (useWire 3)).x ⬝ᵥ (K (useWire 3)).z else 0) •
    ((wordPadMatrix att ⊗ₖ P₁) * U) at h
  rw [if_neg (show MeasurementBasis.z ≠ .x from fun h => MeasurementBasis.noConfusion h)] at h
  have hp := nativePadTransport_place W U P₀ P₁ att 0 E S h
  refine ⟨0,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The three literal direct X/Z/Z cuts transport the exact original pads
used by the verifier and the native packet layout. -/
theorem nativeUsePlacedDirect_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) (d : Fin 3) :
    let s : Fin 10 := ![1,5,7] d
    let G := nativeUseLayerGroup s
    let K := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key := G.physicalWordPad v K
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tr s
    let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
    let P₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
    let P₁ := nativeUseBoundaryPadMatrix v split tr π p b s.succ T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  fin_cases d
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 1 T _
      (nativeUseRoutedDirectX_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 5 T _
      (nativeUseRoutedDirectFirstZ_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 7 T _
      (nativeUseRoutedDirectSecondZ_pad_transport v split tr π p b T)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHadamardPlacement


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate4_CutWord (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed Hadamard on working wire 1 loads its original Bell pair.
The outgoing right endpoint pad replaces the consumed data pad. -/
theorem nativeUseRoutedHadamardOne_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 2
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 1)
    let left := (originalNativeUseAux p).1 1
    let key : cvqcPrivate4_CutWord v s × cvqcPrivate4_CutWord v s :=
      physicalBellWordPad v 1 (fun _ => K (useWire 1)) (fun _ => left)
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 2
  let n : ℕ := 5
  let i : Fin n := 1
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 1)
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let left := (originalNativeUseAux p).1 1
  let right := originalNativeUseKeys p (useHadamardEndpoint 1)
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 3 7 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 2) ⊗ₖ T)
  let F := loadedHadamardPreparation v n i A
  let W := preparePhysicalBellRead v 1 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 1 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (cvqcPrivate4_CutWord v s)).prodCongr S
  let P₀ := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π (Function.update keys i right) ⊗ₖ R
  let key := physicalBellWordPad v 1 (fun _ => keys i) (fun _ => left)
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 1 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 1 π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 2 8 =
        packetPairPadMatrix v π left right ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 3 7 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.hadamard 1) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 3 7 = _
      rw [nativeUseResourcePadMatrix.eq_1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 2 8 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 2) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      ((packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        nativeUseResourceTailPadMatrix v split tr π p 3 7 a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 2) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) =
      packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        (packetBankPadMatrix π keys a.1 c.1 *
          (nativeUseResourceTailPadMatrix v split tr π p 3 7 a.2.1.2 c.2.1.2 *
            (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 2) a.2.2.1 c.2.2.1 *
              T a.2.2.2 c.2.2.2)))
    ring
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = Function.update keys i right := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        change K (useHadamardEndpoint 1) = right
        exact nativeUsePreGroupKeys_freshHadamard split tr π b (originalNativeUseKeys p) 1
      · rw [Function.update_of_ne hj]
        have hval : j.val ≠ 1 := fun e => hj (Fin.ext e)
        change K (if j.val = 1 then useHadamardEndpoint 1 else useWire (Fin.ofNat 6 j.val)) =
          K (useWire (Fin.ofNat 6 j.val))
        rw [if_neg hval]
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 2 := by
      funext j
      exact Fin.elim0 j
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  let phase := ∑ j : Fin 1, let k := (cnotPadUpdate (keys i) left).1; k.x ⬝ᵥ k.z
  have h := nativeLoadedHadamard_clearPadMatrix_transport v n π i left right keys R
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E S h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed Hadamard transports the originally loaded Bell pair and its working pad. -/
theorem nativeUseRoutedHadamardZero_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 0
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 0)
    let left := (originalNativeUseAux p).1 0
    let key : cvqcPrivate4_CutWord v s × cvqcPrivate4_CutWord v s :=
      physicalBellWordPad v 1 (fun _ => K (useWire 5)) (fun _ => left)
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 0
  let n : ℕ := 6
  let i : Fin n := 5
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 0)
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let left := (originalNativeUseAux p).1 0
  let right := originalNativeUseKeys p (useHadamardEndpoint 0)
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 1 9 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 0) ⊗ₖ T)
  let F := loadedHadamardPreparation v n i A
  let W := preparePhysicalBellRead v 1 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 1 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (cvqcPrivate4_CutWord v s)).prodCongr S
  let P₀ := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π (Function.update keys i right) ⊗ₖ R
  let key := physicalBellWordPad v 1 (fun _ => keys i) (fun _ => left)
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 1 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 1 π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 0 10 =
        packetPairPadMatrix v π left right ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 1 9 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.hadamard 0) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 1 9 = _
      rw [nativeUseResourcePadMatrix.eq_1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 0 10 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 0) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      ((packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        nativeUseResourceTailPadMatrix v split tr π p 1 9 a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 0) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) =
      packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        (packetBankPadMatrix π keys a.1 c.1 *
          (nativeUseResourceTailPadMatrix v split tr π p 1 9 a.2.1.2 c.2.1.2 *
            (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 0) a.2.2.1 c.2.2.1 *
              T a.2.2.2 c.2.2.2)))
    ring
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = Function.update keys i right := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        change K (useHadamardEndpoint 0) = right
        exact nativeUsePreGroupKeys_freshHadamard split tr π b (originalNativeUseKeys p) 0
      · rw [Function.update_of_ne hj]
        have hval : j.val ≠ 5 := fun e => hj (Fin.ext e)
        change K (if j.val = 5 then useHadamardEndpoint 0 else useWire (Fin.ofNat 6 j.val)) =
          K (useWire (Fin.ofNat 6 j.val))
        rw [if_neg hval]
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 0 := by
      funext j
      exact Fin.elim0 j
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  let phase := ∑ j : Fin 1, let k := (cnotPadUpdate (keys i) left).1; k.x ⬝ᵥ k.z
  have h := nativeLoadedHadamard_clearPadMatrix_transport v n π i left right keys R
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E S h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed Hadamard transports the originally loaded Bell pair and its working pad. -/
theorem nativeUseRoutedHadamardTwo_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 4
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 2)
    let left := (originalNativeUseAux p).1 2
    let key : cvqcPrivate4_CutWord v s × cvqcPrivate4_CutWord v s :=
      physicalBellWordPad v 1 (fun _ => K (useWire 1)) (fun _ => left)
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 4
  let n : ℕ := 5
  let i : Fin n := 1
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 2)
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let left := (originalNativeUseAux p).1 2
  let right := originalNativeUseKeys p (useHadamardEndpoint 2)
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 5 5 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 4) ⊗ₖ T)
  let F := loadedHadamardPreparation v n i A
  let W := preparePhysicalBellRead v 1 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 1 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (cvqcPrivate4_CutWord v s)).prodCongr S
  let P₀ := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π (Function.update keys i right) ⊗ₖ R
  let key := physicalBellWordPad v 1 (fun _ => keys i) (fun _ => left)
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 1 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 1 π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 4 6 =
        packetPairPadMatrix v π left right ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 5 5 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.hadamard 2) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 5 5 = _
      rw [nativeUseResourcePadMatrix.eq_1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 4 6 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 4) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      ((packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        nativeUseResourceTailPadMatrix v split tr π p 5 5 a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 4) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) =
      packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        (packetBankPadMatrix π keys a.1 c.1 *
          (nativeUseResourceTailPadMatrix v split tr π p 5 5 a.2.1.2 c.2.1.2 *
            (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 4) a.2.2.1 c.2.2.1 *
              T a.2.2.2 c.2.2.2)))
    ring
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = Function.update keys i right := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        change K (useHadamardEndpoint 2) = right
        exact nativeUsePreGroupKeys_freshHadamard split tr π b (originalNativeUseKeys p) 2
      · rw [Function.update_of_ne hj]
        have hval : j.val ≠ 1 := fun e => hj (Fin.ext e)
        change K (if j.val = 1 then useHadamardEndpoint 2 else useWire (Fin.ofNat 6 j.val)) =
          K (useWire (Fin.ofNat 6 j.val))
        rw [if_neg hval]
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 4 := by
      funext j
      have he := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
      change K = nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc at he
      exact congrFun he (nativeUseLowerSlot tr j)
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  let phase := ∑ j : Fin 1, let k := (cnotPadUpdate (keys i) left).1; k.x ⬝ᵥ k.z
  have h := nativeLoadedHadamard_clearPadMatrix_transport v n π i left right keys R
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E S h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed Hadamard transports the originally loaded Bell pair and its working pad. -/
theorem nativeUseRoutedHadamardThree_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 9
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 3)
    let left := (originalNativeUseAux p).1 3
    let key : cvqcPrivate4_CutWord v s × cvqcPrivate4_CutWord v s :=
      physicalBellWordPad v 1 (fun _ => K (useWire 2)) (fun _ => left)
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 9
  let n : ℕ := 3
  let i : Fin n := 2
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 3)
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let left := (originalNativeUseAux p).1 3
  let right := originalNativeUseKeys p (useHadamardEndpoint 3)
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 10 0 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 9) ⊗ₖ T)
  let F := loadedHadamardPreparation v n i A
  let W := preparePhysicalBellRead v 1 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 1 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (cvqcPrivate4_CutWord v s)).prodCongr S
  let P₀ := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π (Function.update keys i right) ⊗ₖ R
  let key := physicalBellWordPad v 1 (fun _ => keys i) (fun _ => left)
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 1 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 1 π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 9 1 =
        packetPairPadMatrix v π left right ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 10 0 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.hadamard 3) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 10 0 = _
      rw [nativeUseResourcePadMatrix.eq_1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 9 1 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 9) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      ((packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        nativeUseResourceTailPadMatrix v split tr π p 10 0 a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 9) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) =
      packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        (packetBankPadMatrix π keys a.1 c.1 *
          (nativeUseResourceTailPadMatrix v split tr π p 10 0 a.2.1.2 c.2.1.2 *
            (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 9) a.2.2.1 c.2.2.1 *
              T a.2.2.2 c.2.2.2)))
    ring
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = Function.update keys i right := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        change K (useHadamardEndpoint 3) = right
        exact nativeUsePreGroupKeys_freshHadamard split tr π b (originalNativeUseKeys p) 3
      · rw [Function.update_of_ne hj]
        have hval : j.val ≠ 2 := fun e => hj (Fin.ext e)
        change K (if j.val = 2 then useHadamardEndpoint 3 else useWire (Fin.ofNat 6 j.val)) =
          K (useWire (Fin.ofNat 6 j.val))
        rw [if_neg hval]
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 9 := by
      funext j
      have he := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
      change K = nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc at he
      exact congrFun he (nativeUseLowerSlot tr j)
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  let phase := ∑ j : Fin 1, let k := (cnotPadUpdate (keys i) left).1; k.x ⬝ᵥ k.z
  have h := nativeLoadedHadamard_clearPadMatrix_transport v n π i left right keys R
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E S h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every native Hadamard cut transports its original before and after
boundary pads along the same measured word used by the verifier. -/
theorem nativeUsePlacedHadamard_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) (h : Fin 4) :
    let s : Fin 10 := ![0,2,4,9] h
    let G := nativeUseLayerGroup s
    let k := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key := G.physicalWordPad v k
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tr s
    let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
    let P₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
    let P₁ := nativeUseBoundaryPadMatrix v split tr π p b s.succ T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  fin_cases h
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 0 T _
      (nativeUseRoutedHadamardZero_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 2 T _
      (nativeUseRoutedHadamardOne_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 4 T _
      (nativeUseRoutedHadamardTwo_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 9 T _
      (nativeUseRoutedHadamardThree_pad_transport v split tr π p b T)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLowWeightHadamardSlice


set_option autoImplicit false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate5_OneBellWord (v : ℕ) := Fin (1 * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

private theorem cvqcPrivate5_decodeBell_reindex_unpadded (v : ℕ) (π : Equiv.Perm (Positions v)) (raw : BellRecord v) :
    decodeBell v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) =
      decodeBell v π ⟨0,0⟩ ⟨0,0⟩ raw := by
  simp only [decodeBell, cnotPadUpdate, add_zero, decodeRawX, decodeRawZ, rawXIndex, rawZIndex,
    Equiv.coe_refl, Function.comp_id]

private theorem cvqcPrivate5_preparePhysicalBellRead_loadedHadamard_apply {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (φ : RegisterBasis v n → Ref → ℂ) (w : cvqcPrivate5_OneBellWord v) (a : RegisterBasis v n) (r : Ref) :
    let P := loadedHadamardPreparation v n i Ref
    let ψ (s : LoadedHadamardBasis v n Ref) :=
      φ s.2.1 s.2.2 * encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ s.1.1 s.1.2
    let raw := (packBellWords v 1).symm w 0
    (preparePhysicalBellRead v 1 π P *ᵥ ψ) (w,(a,r)) =
      physicalHadamardAt v n (Equiv.refl _) i ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π, raw.2 ∘ π) φ a r := by
  dsimp only
  rw [preparePhysicalBellRead_clear_rows]
  let y := bellClearWordEquiv v 1 π w
  let a₀ := (packBellWords v 1).symm y
  have h : y = packBellWords v 1 a₀ := ((packBellWords v 1).apply_symm_apply y).symm
  have hRaw := bellClearWordEquiv_unpack v 1 π w 0
  change (preparePhysicalBellRead v 1 (Equiv.refl _) (loadedHadamardPreparation v n i Ref) *ᵥ _) (y,(a,r)) = _
  rw [h]
  rw [preparePhysicalBellRead_apply_physicalReport]
  have hA : a₀ 0 = (((packBellWords v 1).symm w 0).1 ∘ π, ((packBellWords v 1).symm w 0).2 ∘ π) := hRaw
  simp only [sequentialBellReads, Fin.cons_zero, loadedHadamardPreparation_initialized, hA,
    physicalHadamardAt, measureRawPair]
  rfl

/-- An actual initialized clear H resource, placed at the selected data wire,
gives exactly the intended logical H under its decoded output frame. The
coefficient depends on the shifted raw report and the fixed Bell label alone. -/
theorem loadedHadamard_nativeSlice_lowWeight {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (φ : Qubits n → Ref → ℂ) (w : cvqcPrivate5_OneBellWord v) (b : BellLabel) (e f : Pad (Positions v))
    (hW : w ∈ strictBellWords v 1 π (fun _ => b))
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v) (a : RegisterBasis v n) (r : Ref) :
    let P := loadedHadamardPreparation v n i Ref
    let zero := (⟨0,0⟩ : Pad (Positions v))
    let ψ (s : LoadedHadamardBasis v n Ref) :=
      encodeRegister v n (Equiv.refl _) (fun _ => zero) φ s.2.1 s.2.2 *
        encryptedHadamardResource v (Equiv.refl _) zero zero s.1.1 s.1.2
    let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
    let raw := (packBellWords v 1).symm y 0
    let rd : BellRecord v := (raw.1 ∘ π, raw.2 ∘ π)
    (preparePhysicalBellRead v 1 π P *ᵥ ψ) (y,(a,r)) =
      if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
        authenticatedHadamardCoeff v (Equiv.refl _) zero zero zero rd b *
          encodeRegister v n (Equiv.refl _)
            (Function.update (fun _ => zero) i (absorbLogicalFrame (Equiv.refl _) zero b.1 b.2))
            (logicalHadamardAt i φ) a r
      else 0 := by
  dsimp only
  rw [cvqcPrivate5_preparePhysicalBellRead_loadedHadamard_apply, physicalHadamardAt_factor, cvqcPrivate5_decodeBell_reindex_unpadded]
  let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  let raw := (packBellWords v 1).symm y 0
  let h := strictBellWords_shifted_lowWeight v 1 π (fun _ => e) (fun _ => f) w (fun _ => b)
    (fun _ => he) (fun _ => hf) hW
  have heq : bellPairHistoryPasses v 1 π (fun _ => e) (fun _ => f) ↔
      (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f :=
    ⟨fun h => h 0, fun h _ => h⟩
  by_cases hp : (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f
  · rw [if_pos hp]
    have hd := h.trans (if_pos (heq.2 hp))
    have hOne : decodeBell v π ⟨0,0⟩ ⟨0,0⟩ raw = some b := (decodeBellPairs_eq_some v 1 π _ _ _ _).1 hd 0
    rw [hOne]
  · rw [if_neg hp]
    have hd := h.trans (if_neg (mt heq.1 hp))
    have hOne : decodeBell v π ⟨0,0⟩ ⟨0,0⟩ raw = none := by
      cases hD : decodeBell v π ⟨0,0⟩ ⟨0,0⟩ raw with
      | none => rfl
      | some b' =>
        have hb : decodeBellPairs v 1 π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
            ((packBellWords v 1).symm y) = some (fun _ => b') := by
          apply (decodeBellPairs_eq_some v 1 π _ _ _ _).2
          intro j
          rw [Subsingleton.elim j (0 : Fin 1)]
          exact hD
        rw [hd] at hb
        cases hb
    rw [hOne]

alias loadedHadamardPhysicalRead_apply := cvqcPrivate5_preparePhysicalBellRead_loadedHadamard_apply

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalGroupKeys


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation

private abbrev cvqcPrivate6_GroupWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

private theorem cvqcPrivate6_groupPhysicalPad_cast {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (p : OriginalUsePads v) {g h : NativeUseGroup} (e : g = h) :
    let Q := Equiv.cast (congrArg (cvqcPrivate6_GroupWord v) e)
    let M (x : NativeUseGroup) : cvqcPrivate6_GroupWord v x × cvqcPrivate6_GroupWord v x := x.physicalWordPad v
      (nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) x)
    (Q (M g).1,Q (M g).2) = M h := by
  cases e
  rfl

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- At an addressed local cut, the original chronological tape carries its
literal physical Pauli word, including both flip and phase coordinates. -/
theorem nativeUseOriginalWordPadAt_eq_physical {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (k : Fin (14*10)) :
    let i := (nativeUseLayerAddress k).1
    let g := nativeUseLayerGroup (nativeUseLayerAddress k).2
    let Q := nativeUseLayerWordEquiv v k
    let q := nativeUseOriginalWordPadAt split tr π b p k
    (Q q.1,Q q.2) = g.physicalWordPad v
      (nativeUseGroupMeasuredPads split tr π (b i) (originalNativeUseKeys (p i)) (originalNativeUseAux (p i)) g) := by
  dsimp only
  let g := nativeUseLayerGroup k
  let i := (nativeUseLayerAddress k).1
  let M := g.physicalWordPad v
    (nativeUseGroupMeasuredPads split tr π (b i) (originalNativeUseKeys (p i)) (originalNativeUseAux (p i)) g)
  have h : nativeUseOriginalWordPadAt split tr π b p k = M := by
    unfold nativeUseOriginalWordPadAt
    exact (dif_pos k.isLt).trans (originalUseGroupedPadEquiv_physicalPad split tr π b p k).symm
  rw [h]
  exact cvqcPrivate6_groupPhysicalPad_cast split tr π (b i) (p i) (nativeUseLayerGroup_eq_local k)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedFirstDirect


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate7_S (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (Ref : Type*) := NativeUseCutSpectators v split tr 1 Ref

private abbrev cvqcPrivate7_DirectWord (v : ℕ) := Fin (3 * 7^v) → ZMod 2

private theorem cvqcPrivate7_zeroFramePacketBank {I : Type*} [Fintype I] [DecidableEq I] (v : ℕ) :
    packetBankPadMatrix (v := v) (Equiv.refl _) (fun _ : I => ⟨dataMask false,dataMask false⟩) = 1 := by
  have hz : dataMask (ι := Fin (7^v)) false = 0 := by funext i; simp [dataMask]
  ext a b
  simp only [hz, packetBankPadMatrix, Matrix.of_apply, Matrix.one_apply, rawZIndex, add_zero,
    Equiv.coe_refl, Function.comp_id, zero_dotProduct, PauliBinary.sign_zero, Finset.prod_const_one]
  by_cases h : a = b
  · simp only [h, if_true]
  · simp only [h, Ne.symm h, if_false]

/-- None of the three direct readouts updates the working or retired
packet frames. Their physical survivor correction is the identity. -/
theorem nativeUseDirectCut_frame {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) (hs : s = 1 ∨ s = 5 ∨ s = 7) (b : UseDecodedRecord) :
    nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s = 1 := by
  have hWork : nativeUseWorkingFrame split tr b s = fun _ => (false,false) := by
    rcases hs with h | h | h <;> subst s <;> rfl
  have hLower : nativeUseLowerFrame split tr b s = fun _ => (false,false) := by
    rcases hs with h | h | h <;> subst s <;> rfl
  unfold nativeUseOutputFrameMatrix
  rw [hWork, hLower]
  change packetBankPadMatrix (Equiv.refl _) (fun _ : Fin (nativeUseWorkingCount s.succ) =>
      ⟨dataMask false,dataMask false⟩) ⊗ₖ
    ((1 : Matrix (NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ)))
        (NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ))) ℂ) ⊗ₖ
      (packetBankPadMatrix (Equiv.refl _) (fun _ : Fin (nativeUseLowerCount s.succ) =>
        ⟨dataMask false,dataMask false⟩) ⊗ₖ (1 : Matrix Ref Ref ℂ))) = _
  rw [cvqcPrivate7_zeroFramePacketBank, cvqcPrivate7_zeroFramePacketBank, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
    Matrix.one_kronecker_one]

/-- For a direct X/Z/Z gate, the exact decoded preparation is its clear
prepared read, with only the measured-word row being removed. -/
theorem nativeUseDirectCut_prepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (hs : s = 1 ∨ s = 5 ∨ s = 7) (b : UseDecodedRecord) :
    nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b =
      nativeUsePlacedClearPrepare v split tr π s := by
  unfold nativeUsePlacedDecodedPrepare
  rw [nativeUseDirectCut_frame v split tr s hs b, Matrix.conjTranspose_one,
    Matrix.one_kronecker_one]
  exact Matrix.one_mul _

set_option backward.isDefEq.respectTransparency false in
/-- The actual first direct X cut performs the encoded trailing-wire
projection after its prescribed CNOT, in the native addresses and with all
future resource coordinates and the quantum reference retained. -/
theorem nativeUseFirstDirect_clearSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 6 → cvqcPrivate7_S v split tr Ref → ℂ)
    (w : cvqcPrivate7_DirectWord v) (b : Bool) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords .x v π b)
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (a : RegisterBasis v 5) (r : cvqcPrivate7_S v split tr Ref) :
    let ψ (x : NativeUseRegister v split tr (1 : Fin 10).castSucc Ref) :=
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2)
    let y := w + (directWordPad v .x e).1
    (nativeUsePlacedClearPrepare v split tr π 1 *ᵥ ψ) (y,(a,r)) =
      if (MeasurementBasis.x).undetectedFlip v π e then
        directUnpaddedScale .x v ((useReportWord v).symm y) *
          encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩)
            (logicalReadLast .x b (nativeUseClearLogicalPrelude 1 φ)) a r
      else 0 := by
  dsimp only
  let R := cvqcPrivate7_S v split tr Ref
  let A := NativeUseResourceTail v split tr (1 : Fin 10) (10-(1 : Fin 10).val) ×
    (RegisterBasis v (nativeUseLowerCount (1 : Fin 10).castSucc) × Ref)
  let proj (x : A) : R := (x.1.2,x.2)
  let φ₀ (d : Qubits 6) (t : A) := φ d (proj t)
  let φ₁ : Qubits 6 → R → ℂ := nativeUseClearLogicalPrelude 1 φ
  let ψ (x : NativeUseRegister v split tr (1 : Fin 10).castSucc Ref) :=
    encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (proj x.2)
  let E := nativeUseCutLoadEquiv v split tr 1 Ref
  let W₀ := nativeUseCutPreludeMatrix (Ref := Ref) v split tr 1
  have hSrc : ψ = (fun x => encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₀ x.1 x.2) := rfl
  have hPrep : (W₀ *ᵥ ψ) ∘ E.symm = fun x : RegisterBasis v 6 × R =>
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.1 x.2 := by
    rw [hSrc]
    have hRun := nativeUseCutPreludeMatrix_encoded v split tr 1 φ₀
    change W₀ *ᵥ (fun x => encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₀ x.1 x.2) = _ at hRun
    rw [hRun]
    rfl
  change (nativeUsePlacedClearPrepare v split tr π 1 *ᵥ ψ) (_,_) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := lastPacketPreparation v 5 R
  let χ (x : RegisterBasis v 6 × R) :=
    encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.1 x.2
  let y := w + (directWordPad v .x e).1
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,(a,r))) (preparePhysicalDirectRead_clear_rows v .x π P)
  exact hRead.symm.trans (nativeLastRead_loadedSlice_lowWeight v 5 .x π φ₁ w b e hW he a r)

/-- Applying the measured-word slice is evaluation at the chosen raw row. -/
theorem nativeMeasuredWordSlice_mulVec {m : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (y : Fin m → ZMod 2) (φ : ((Fin m → ZMod 2) × A) → ℂ) (a : A) :
    (measuredWordSlice y *ᵥ φ) a = φ (y,a) := by
  change (∑ x : (Fin m → ZMod 2) × A, (if x.1 = y ∧ x.2 = a then (1 : ℂ) else 0) * φ x) = _
  rw [Finset.sum_eq_single (y,a)]
  · simp
  · intro x _ hx
    have he : ¬ (x.1 = y ∧ x.2 = a) := fun h => hx (Prod.ext h.1 h.2)
    simp [he]
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- The actual decoded native replay at its first direct gate has exactly
the selected logical X projection after the CNOT, with a scalar determined
by the shifted report and its trap outcome. -/
theorem nativeUseFirstDirect_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 6 → cvqcPrivate7_S v split tr Ref → ℂ)
    (w : cvqcPrivate7_DirectWord v) (b : UseDecodedRecord) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords .x v π b.2.2.1)
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (1 : Fin 10).castSucc Ref) :=
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2)
    let y := w + (directWordPad v .x e).1
    let gain := if (MeasurementBasis.x).undetectedFlip v π e then
      directUnpaddedScale .x v ((useReportWord v).symm y) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 1 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (1 : Fin 10).succ Ref =>
        encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (logicalReadLast .x b.2.2.1 (nativeUseClearLogicalPrelude 1 φ)) x.1 x.2) := by
  dsimp only
  rw [nativeUseDirectCut_prepare v split tr π 1 (Or.inl rfl) b]
  funext x
  rw [nativeMeasuredWordSlice_mulVec, Pi.smul_apply, smul_eq_mul]
  have h := nativeUseFirstDirect_clearSlice v split tr π φ w b.2.2.1 e hW he x.1 x.2
  exact h.trans (by split <;> simp)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeRetiredControlledFrame


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation PauliBinary
open scoped Matrix Classical Kronecker

/-- The scalar of the logical controlled gate before evaluating either
retained output track. -/
noncomputable def controlledBellRawGain {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (k : Fin 4 → Pad (Positions v)) (c : Bool) (raw : Fin 8 → BellRecord v)
    (b : Fin 8 → BellLabel) : ℂ :=
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames cnotFrameUpdate c i j
  (∏ z, bellScale v (p z) (q z) (raw z)) *
    (plusTrapScale (Fin 2) ^ 8 * gadgetFramePhase cnotFrameUpdate (fun _ => 1) c i j) *
    outputKeyPhase tr π k α.2

/-- A controlled read leaves an entire encoded zero lower bank. Its basis
amplitude factors separately from the Bell record coefficient. -/
theorem controlledCNOTRawScalar_splitLower {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (k : Fin 4 → Pad (Positions v)) (c : Bool) (raw : Fin 8 → BellRecord v)
    (b : Fin 8 → BellLabel) (down : Fin 2 → Report v) :
    controlledCNOTRawScalar split tr π p q k c raw b down =
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let α := gadgetOutputFrames cnotFrameUpdate c i j
      controlledBellRawGain split tr π p q k c raw b *
        encodedCNOTLowerTrack v tr π (updateOutputKeys tr π k α) down := rfl

/-- After factoring out the entire normalized lower output state, the raw
Bell weights have the same exact value for every surviving low-weight table. -/
theorem nativeControlledBellRawGain_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (c : Bool)
    (e f : Fin 8 → Pad (Positions v)) (b : Fin 8 → BellLabel)
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v)
    (hGood : bellPairHistoryPasses v 8 π e f) :
    (∑ w ∈ strictBellWords v 8 π b,
      let raw := (packBellWords v 8).symm (w + bellPacketFaultWord v 8 e f)
      let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
      ‖controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd b‖ ^ 2) = ‖plusTrapScale (Fin 2) ^ 8‖ ^ 2 := by
  let P := Equiv.refl (Positions v)
  let zero {A : Type} : A → Pad (Positions v) := fun _ => ⟨0,0⟩
  let g := controlledBellRawGain split tr P zero zero zero c
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames cnotFrameUpdate c i j
  let k := updateOutputKeys tr P zero α
  let L := encodedCNOTLowerTrack v tr P k
  have hL : (∑ down, ‖L down‖ ^ 2) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, mul_comm (L _) (star _)]
    exact encodedCNOTLowerTrack_weight v tr P k
  have hSum (raw : Fin 8 → BellRecord v) :
      ‖g raw b‖ ^ 2 = ∑ down, ‖controlledCNOTRawScalar split tr P zero zero zero c raw b down‖ ^ 2 := by
    simp only [controlledCNOTRawScalar_splitLower, norm_mul, mul_pow]
    change ‖g raw b‖ ^ 2 = ∑ down, ‖g raw b‖ ^ 2 * ‖L down‖ ^ 2
    rw [← Finset.mul_sum, hL, mul_one]
  refine Eq.trans ?_ (nativeControlledRead_shifted_weight v π split tr c e f b he hf hGood)
  apply Finset.sum_congr rfl
  intro w _
  exact hSum _

/-- The exact physical output key acts on the clear lower bank by the same
packet-pad matrix used in the chronological decoded replay. -/
theorem encodedCNOTLowerTrack_padMatrix (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : Fin 4 → Pad (Positions v)) :
    packetBankPadMatrix π (trackKeys tr p true) *ᵥ
        encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) =
      encodedCNOTLowerTrack v tr π p := by
  let φ (x : Qubits 2) (_ : Unit) := cnotLowerTrack ((bitsEquiv 2).symm x)
  have hφ (w : Fin 2 → ZMod 2) (u : Unit) : φ (bitsEquiv 2 w) u = cnotLowerTrack w := by
    simp only [φ, Equiv.symm_apply_apply]
  have hEnc (ρ : Equiv.Perm (Positions v)) (k : Fin 4 → Pad (Positions v)) :
      encodedCNOTLowerTrack v tr ρ k = fun a => encodeRegister v 2 ρ (trackKeys tr k true) φ a () := by
    funext a
    unfold encodedCNOTLowerTrack
    exact (by simpa only [hφ] using (encodeSingleTrack_eq_register ρ (trackKeys tr k true) φ a ()))
  rw [hEnc (Equiv.refl _) (fun _ => ⟨0,0⟩), hEnc π p]
  funext a
  rw [packetBankPadMatrix_mulVec]
  exact applyRegisterPads_encodeRegister π (trackKeys tr p true) φ a ()

/-- Undo the lower-frame Pauli in the actual physical basis without
measuring, removing, or normalizing any lower-track component. -/
theorem encodedCNOTLowerTrack_removePad (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : Fin 4 → Pad (Positions v)) :
    (packetBankPadMatrix π (trackKeys tr p true))ᴴ *ᵥ encodedCNOTLowerTrack v tr π p =
      encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) := by
  rw [← encodedCNOTLowerTrack_padMatrix v tr π p, Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp (packetBankPadMatrix_mul_conjTranspose π (trackKeys tr p true)), Matrix.one_mulVec]

/-- Applying two independently tracked physical bank matrices to a tensor
state is the tensor of their actions, with arbitrary coherence inside each
bank, including the original private system in the working factor. -/
theorem packetTensor_mulVec_separate {A B : Type*} [Fintype A] [Fintype B]
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (φ : A → ℂ) (ψ : B → ℂ) (a : A) (b : B) :
    ((P ⊗ₖ Q) *ᵥ (fun x => φ x.1 * ψ x.2)) (a,b) = (P *ᵥ φ) a * (Q *ᵥ ψ) b := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem cvqcPrivate8_zeroPadBank {I : Type*} [Fintype I] [DecidableEq I] (v : ℕ) :
    packetBankPadMatrix (v := v) (Equiv.refl _) (fun _ : I => ⟨0,0⟩) = 1 := by
  ext a b
  simp only [packetBankPadMatrix, Matrix.of_apply, Matrix.one_apply, rawZIndex, add_zero,
    Equiv.coe_refl, Function.comp_id, zero_dotProduct, PauliBinary.sign_zero, Finset.prod_const_one]
  by_cases h : a = b
  · simp only [h, if_true]
  · simp only [h, Ne.symm h, if_false]

private def cvqcPrivate8_retiredOutputEquiv (v n m : ℕ) (R Ref : Type*) :
    (RegisterBasis v n × (R × (RegisterBasis v (m+2) × Ref))) ≃
      RegisterBasis v 2 × (RegisterBasis v n × (R × (RegisterBasis v m × Ref))) where
  toFun x := (((splitRetiredPackets v m).symm x.2.2.1).2,
    x.1,x.2.1,((splitRetiredPackets v m).symm x.2.2.1).1,x.2.2.2)
  invFun x := (x.2.1,x.2.2.1,splitRetiredPackets v m (x.2.2.2.1,x.1),x.2.2.2.2)
  left_inv x := by simp
  right_inv x := by simp

set_option backward.isDefEq.respectTransparency false in
/-- Apply the clear-cut working and lower output frames jointly after the
literal lower-track append. Earlier retired packets and the auxiliary
state stay arbitrary and in their existing coherent positions. -/
theorem retiredControlled_applyFrames {R Ref : Type*} [Fintype R] [Fintype Ref]
    [DecidableEq R] [DecidableEq Ref]
    (v n m : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (work : RegisterKeys v n) (new : Fin 4 → Pad (Positions v))
    (φ : Qubits n → (R × (RegisterBasis v m × Ref)) → ℂ)
    (x : RegisterBasis v n × (R × (RegisterBasis v (m+2) × Ref))) :
    let ψ (y : RegisterBasis v n × (R × (RegisterBasis v (m+2) × Ref))) :=
      let xy := (splitRetiredPackets v m).symm y.2.2.1
      encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
        encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ y.1 (y.2.1,xy.1,y.2.2.2)
    let F := packetBankPadMatrix (Equiv.refl _) work ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ
        (packetBankPadMatrix (Equiv.refl _) (Fin.append (fun _ : Fin m => ⟨0,0⟩) (trackKeys tr new true)) ⊗ₖ
          (1 : Matrix Ref Ref ℂ)))
    let xy := (splitRetiredPackets v m).symm x.2.2.1
    (F *ᵥ ψ) x = encodedCNOTLowerTrack v tr (Equiv.refl _) new xy.2 *
      encodeRegister v n (Equiv.refl _) work φ x.1 (x.2.1,xy.1,x.2.2.2) := by
  dsimp only
  let I := R × (RegisterBasis v m × Ref)
  let newP := packetBankPadMatrix (Equiv.refl _) (trackKeys tr new true)
  let workP := packetBankPadMatrix (Equiv.refl _) work
  let oldP := packetBankPadMatrix (Equiv.refl _) (fun _ : Fin m => (⟨0,0⟩ : Pad (Positions v)))
  let E := cvqcPrivate8_retiredOutputEquiv v n m R Ref
  let L := encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩)
  let C (z : RegisterBasis v n × I) := encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ z.1 z.2
  let prod (z : RegisterBasis v 2 × (RegisterBasis v n × I)) := L z.1 * C z.2
  have hF := (retirePadPackets (Equiv.refl _) (fun _ : Fin m => ⟨0,0⟩) (trackKeys tr new true)
    workP (1 : Matrix R R ℂ) (1 : Matrix Ref Ref ℂ))
  change (newP ⊗ₖ (workP ⊗ₖ ((1 : Matrix R R ℂ) ⊗ₖ (oldP ⊗ₖ (1 : Matrix Ref Ref ℂ))))).submatrix E E = _ at hF
  have hOld : oldP = 1 := cvqcPrivate8_zeroPadBank v
  rw [hOld, Matrix.one_kronecker_one, Matrix.one_kronecker_one] at hF
  change (_ *ᵥ (prod ∘ E)) x = _
  rw [← hF, Matrix.submatrix_mulVec_equiv]
  have hComp : (prod ∘ E) ∘ E.symm = prod := by funext y; simp
  rw [hComp]
  change ((newP ⊗ₖ (workP ⊗ₖ (1 : Matrix I I ℂ))) *ᵥ prod) (E x) = _
  change ((newP ⊗ₖ (workP ⊗ₖ (1 : Matrix I I ℂ))) *ᵥ (fun z => L z.1 * C z.2)) ((E x).1,(E x).2) = _
  rw [packetTensor_mulVec_separate, encodedCNOTLowerTrack_padMatrix]
  congr 1
  exact packetBankPadMatrix_tensor_encodeRegister v n (Equiv.refl _) work φ _ _

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeClearState


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Classical

/-- The clear initial resource at the actual selected native group. A
direct measurement contributes a single trivial resource coordinate. -/
noncomputable def nativeUseClearResource (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    (g : NativeUseGroup) → g.resources v split tr → ℂ
  | .hadamard _, x => encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1 x.2
  | .controlled c, x => controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (useDecodedBit b.2.2 c) x.1 x.2
  | .direct _, _ => 1

/-- Exactly the unused clear native resource tensor at a chronological
boundary. The source supplies these physical packets in this order. -/
noncomputable def nativeUseClearResourceTail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    (s h : ℕ) → NativeUseResourceTail v split tr s h → ℂ
  | _, 0, _ => 1
  | s, h+1, x => nativeUseClearResource v split tr b (nativeUseLayerGroup s) x.1 *
      nativeUseClearResourceTail v split tr b (s+1) h x.2

private def cvqcPrivate9_splitClearLower (v m : ℕ) : RegisterBasis v ((m+1)*2) ≃ RegisterBasis v (m*2) × RegisterBasis v 2 :=
  (Equiv.arrowCongr (finCongr (Nat.succ_mul m 2)) (Equiv.refl (Report v))).trans
    (splitRetiredPackets v (m*2)).symm

/-- Append a pair of retired packets using the physical lower-bank order. -/
def appendClearLower (v m : ℕ) : RegisterBasis v (m*2) × RegisterBasis v 2 ≃ RegisterBasis v ((m+1)*2) :=
  (cvqcPrivate9_splitClearLower v m).symm

/-- The product state of logically zero, physically encoded lower tracks
retired so far. The last pair occupies the final two packet addresses. -/
noncomputable def nativeUseClearLower (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2) :
    (m : ℕ) → RegisterBasis v (m * 2) → ℂ
  | 0, _ => 1
  | m+1, x =>
    let z := cvqcPrivate9_splitClearLower v m x
    nativeUseClearLower v tr m z.1 *
      encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) z.2

/-- Retiring a clear zero lower pair is exactly the next chronological
tensor product, with no averaging or projection on old lower packets. -/
theorem nativeUseClearLower_append (v m : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (a : RegisterBasis v (m*2)) (b : RegisterBasis v 2) :
    nativeUseClearLower v tr (m+1) (appendClearLower v m (a,b)) =
      nativeUseClearLower v tr m a *
        encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) b := by
  rw [nativeUseClearLower, appendClearLower, Equiv.apply_symm_apply]

/-- A bank of retired clear lower tracks has unit weight at every stage. -/
theorem nativeUseClearLower_weight (v m : ℕ) (tr : Fin 4 ≃ Bool × Fin 2) :
    (∑ x : RegisterBasis v (m*2), star (nativeUseClearLower v tr m x) * nativeUseClearLower v tr m x) = 1 := by
  induction m with
  | zero => simp [nativeUseClearLower]
  | succ m ih =>
    let L := encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩)
    let E := appendClearLower v m
    have hLo : (∑ x, star (L x) * L x) = 1 := encodedCNOTLowerTrack_weight v tr (Equiv.refl _) _
    rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
    have hProduct (a : RegisterBasis v (m*2)) (b : RegisterBasis v 2) :
        star (nativeUseClearLower v tr (m+1) (E (a,b))) *
          nativeUseClearLower v tr (m+1) (E (a,b)) =
        (star (nativeUseClearLower v tr m a) * nativeUseClearLower v tr m a) * (star (L b) * L b) := by
      rw [nativeUseClearLower_append, star_mul]
      ring
    simp only [hProduct, ← Finset.mul_sum, hLo, mul_one, ih]

private theorem cvqcPrivate9_lowerCount_eq_pairs (s : Fin 11) :
    (nativeUseLowerCount s / 2) * 2 = nativeUseLowerCount s := by
  fin_cases s <;> decide

/-- Clear working state, unopened resource tail, and the already retired
lower zero tracks at the actual chronological stage. -/
noncomputable def nativeUseClearBoundary {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 11) (φ : Qubits (nativeUseWorkingCount s) → Ref → ℂ) :
    NativeUseRegister v split tr s Ref → ℂ := fun x =>
  let lower := x.2.2.1 ∘ (finCongr (cvqcPrivate9_lowerCount_eq_pairs s))
  nativeUseClearResourceTail v split tr b s (10-s) x.2.1 *
    nativeUseClearLower v tr (nativeUseLowerCount s / 2) lower *
      encodeRegister v (nativeUseWorkingCount s) (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2.2.2

/-- The end of the exact native clear chronology exposes only the encoded
logical working result, three retired normalized lower tracks, and reference. -/
theorem nativeUseClearBoundary_finished {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (φ : Qubits 3 → Ref → ℂ)
    (a : RegisterBasis v 3) (lower : RegisterBasis v 6) (r : Ref) :
    nativeUseClearBoundary v split tr b 10 φ (a,(),lower,r) =
      nativeUseClearLower v tr 3 lower * encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a r := by
  change (1 : ℂ) * nativeUseClearLower v tr 3 lower *
    encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a r = _
  rw [one_mul]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeGroupGain


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate10_Word (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

/-- Exact strict compatible-word set for each member of the original
grouped read stream, indexed by the recorded verifier refinement. -/
noncomputable def nativeUseGroupAcceptSet (v : ℕ) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) :
    (g : NativeUseGroup) → Finset (cvqcPrivate10_Word v g)
  | .hadamard h => strictBellWords v 1 π (fun _ => b.1 h)
  | .controlled c => strictBellWords v 8 π (b.2.1 c)
  | .direct d => strictUseMeasurementWords (if d = 0 then .x else .z) v π (useDecodedBit b.2.2 d)

/-- The physical packet trap decision for a native Fourier group. This
depends on the secret permutation and the Fourier masks, with no inner
compatible outcome or logical amplitude as an input. -/
def nativeUseGroupPasses (v : ℕ) (π : Equiv.Perm (Positions v)) (g : NativeUseGroup)
    (q : cvqcPrivate10_Word v g × cvqcPrivate10_Word v g) : Prop :=
  ∀ i : g.FaultPacket, (nativeUseFaultBasis g i).undetectedFlip v π (nativeUseFaultPacket v g q i)

theorem nativeHadamard_groupPasses (v : ℕ) (π : Equiv.Perm (Positions v)) (h : Fin 4)
    (q : cvqcPrivate10_Word v (.hadamard h) × cvqcPrivate10_Word v (.hadamard h)) :
    nativeUseGroupPasses v π (.hadamard h) q ↔
      (MeasurementBasis.x).undetectedFlip v π (nativeUseFaultPacket v (.hadamard h) q false) ∧
      (MeasurementBasis.z).undetectedFlip v π (nativeUseFaultPacket v (.hadamard h) q true) := by
  constructor
  · intro h
    exact ⟨h false,h true⟩
  · rintro ⟨hx,hz⟩ i
    cases i <;> assumption

theorem nativeControlled_groupPasses (v : ℕ) (π : Equiv.Perm (Positions v)) (c : Fin 3)
    (q : cvqcPrivate10_Word v (.controlled c) × cvqcPrivate10_Word v (.controlled c)) :
    nativeUseGroupPasses v π (.controlled c) q ↔ bellPairHistoryPasses v 8 π
      (fun j => nativeUseFaultPacket v (.controlled c) q (j,false))
      (fun j => nativeUseFaultPacket v (.controlled c) q (j,true)) := by
  constructor
  · intro h j
    exact ⟨h (j,false),h (j,true)⟩
  · rintro h ⟨j,i⟩
    cases i
    · exact (h j).1
    · exact (h j).2

theorem nativeDirect_groupPasses (v : ℕ) (π : Equiv.Perm (Positions v)) (d : Fin 3)
    (q : cvqcPrivate10_Word v (.direct d) × cvqcPrivate10_Word v (.direct d)) :
    nativeUseGroupPasses v π (.direct d) q ↔
      (nativeUseFaultBasis (.direct d) ()).undetectedFlip v π (nativeUseFaultPacket v (.direct d) q ()) :=
  ⟨fun h => h (), fun h i => by cases i; exact h⟩

/-- The scalar multiplying the ideal encoded gate at a compatible inner
word. The group, the outer Fourier record, and the classical decoded report
specify the scalar without any dependence on the incoming work register. -/
noncomputable def nativeUseGroupGain (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) :
    (g : NativeUseGroup) → cvqcPrivate10_Word v g × cvqcPrivate10_Word v g → cvqcPrivate10_Word v g → ℂ
  | .hadamard h, q, w =>
    if nativeUseGroupPasses v π (.hadamard h) q then
      let raw := (packBellWords v 1).symm (w+q.1) 0
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 h)
    else 0
  | .controlled c, q, w =>
    if nativeUseGroupPasses v π (.controlled c) q then
      let raw := (packBellWords v 8).symm (w+q.1)
      let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (useDecodedBit b.2.2 c) rd (b.2.1 c)
    else 0
  | .direct d, q, w =>
    if nativeUseGroupPasses v π (.direct d) q then
      directUnpaddedScale (nativeUseFaultBasis (.direct d) ()) v ((useReportWord v).symm (w+q.1))
    else 0

/-- The verifier uses the compatible-word fiber at the original loaded cut. -/
theorem loadedNativeUseRound_acceptSet {Ref Out : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (raw : UseRawRecord v)
    (g : NativeUseGroup) (M : Matrix (cvqcPrivate10_Word v g × Out) (cvqcPrivate10_Word v g × g.survivingBasis v Ref) ℂ)
    (r : cvqcPrivate10_Word v g) :
    (loadedNativeUseRound v split tr π g raw b M).accept r = nativeUseGroupAcceptSet v π b g := by
  cases g <;> rfl

/-- Intrinsic ideal branch weight at one grouped measurement, leaving the
logical direct projector itself in the normalized working evolution. -/
noncomputable def nativeUseGroupIdealWeight : NativeUseGroup → ℝ
  | .hadamard _ => 1/4
  | .controlled _ => ‖plusTrapScale (Fin 2) ^ 8‖ ^ 2
  | .direct _ => 1

set_option backward.isDefEq.respectTransparency false in
/-- Sum the complete compatible hidden-reading fiber in each original
group. On a surviving low-weight history, the exact ideal factor is
unchanged. Any history caught by a trap has zero total weight. -/
theorem nativeUseGroupGain_weight (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (g : NativeUseGroup) (q : cvqcPrivate10_Word v g × cvqcPrivate10_Word v g) (hLow : nativeUseGroupLowWeight v g q) :
    (∑ w ∈ nativeUseGroupAcceptSet v π b g, ‖nativeUseGroupGain v split tr π b g q w‖ ^ 2) =
      if nativeUseGroupPasses v π g q then nativeUseGroupIdealWeight g else 0 := by
  cases g with
  | hadamard h =>
    by_cases hPass : nativeUseGroupPasses v π (.hadamard h) q
    · simp only [nativeUseGroupAcceptSet, nativeUseGroupGain, hPass, if_true, nativeUseGroupIdealWeight]
      rw [← nativeUseHadamardFaultWord_eq v h q]
      exact nativeHadamardRead_shifted_weight v π _ _ (b.1 h) (hLow false) (hLow true)
        ((nativeHadamard_groupPasses v π h q).1 hPass)
    · simp [nativeUseGroupGain, hPass]
  | controlled c =>
    by_cases hPass : nativeUseGroupPasses v π (.controlled c) q
    · simp only [nativeUseGroupAcceptSet, nativeUseGroupGain, hPass, if_true, nativeUseGroupIdealWeight]
      rw [← nativeUseControlledFaultWord_eq v c q]
      exact nativeControlledBellRawGain_weight v π split tr (useDecodedBit b.2.2 c) _ _ (b.2.1 c)
        (fun j => hLow (j,false)) (fun j => hLow (j,true)) ((nativeControlled_groupPasses v π c q).1 hPass)
    · simp [nativeUseGroupGain, hPass]
  | direct d =>
    by_cases hPass : nativeUseGroupPasses v π (.direct d) q
    · simp only [nativeUseGroupAcceptSet, nativeUseGroupGain, hPass, if_true, nativeUseGroupIdealWeight]
      rw [← nativeUseDirectFaultWord_eq v d q]
      exact nativeDirectRead_shifted_weight v (nativeUseFaultBasis (.direct d) ()) π _ _ (hLow ())
        ((nativeDirect_groupPasses v π d q).1 hPass)
    · simp [nativeUseGroupGain, hPass]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeGroupedLogical


set_option autoImplicit false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode

private def cvqcPrivate11_tenCases {P : Fin 10 → Sort*}
    (a₀ : P 0) (a₁ : P 1) (a₂ : P 2) (a₃ : P 3) (a₄ : P 4)
    (a₅ : P 5) (a₆ : P 6) (a₇ : P 7) (a₈ : P 8) (a₉ : P 9) (s : Fin 10) : P s := by
  refine Fin.cases a₀ (fun j => ?_) s
  refine Fin.cases a₁ (fun j => ?_) j
  refine Fin.cases a₂ (fun j => ?_) j
  refine Fin.cases a₃ (fun j => ?_) j
  refine Fin.cases a₄ (fun j => ?_) j
  refine Fin.cases a₅ (fun j => ?_) j
  refine Fin.cases a₆ (fun j => ?_) j
  refine Fin.cases a₇ (fun j => ?_) j
  refine Fin.cases a₈ (fun j => ?_) j
  exact Fin.cases a₉ (fun j => j.elim0) j

private def cvqcPrivate11_controlPair₀ : Fin 2 ↪ Fin 5 := useAddressPair 0 1 (by decide)
private def cvqcPrivate11_controlPair₁ : Fin 2 ↪ Fin 4 := useAddressPair 0 2 (by decide)
private def cvqcPrivate11_controlPair₂ : Fin 2 ↪ Fin 3 := useAddressPair 1 2 (by decide)

/-- The ideal action between consecutive physical cut boundaries. Prelude
gates and decoded Pauli updates remain in their literal chronological order. -/
noncomputable def nativeUseGroupedLogicalStep {Ref : Type*} (b : UseDecodedRecord) (s : Fin 10) :
    (Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) →
      (Qubits (nativeUseWorkingCount s.succ) → Ref → ℂ) :=
  cvqcPrivate11_tenCases (P := fun s => (Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) →
      (Qubits (nativeUseWorkingCount s.succ) → Ref → ℂ))
    (fun φ => logicalHadamardAt (5 : Fin 6) (nativeUseClearLogicalPrelude 0 φ))
    (fun φ => logicalReadLast .x b.2.2.1 (nativeUseClearLogicalPrelude 1 φ))
    (logicalHadamardAt (1 : Fin 5))
    (fun φ => if useDecodedBit b.2.2 0 then logicalCNOTAt cvqcPrivate11_controlPair₀ φ else φ)
    (fun φ => logicalFrameAt (2 : Fin 5) false (useDecodedBit b.2.2 0) (logicalHadamardAt (1 : Fin 5) φ))
    (logicalReadLast .z b.2.2.2.1)
    (fun φ => logicalFrameAt (1 : Fin 4) (useDecodedBit b.2.2 1) false
      (if useDecodedBit b.2.2 1 then logicalCNOTAt cvqcPrivate11_controlPair₁ φ else φ))
    (logicalReadLast .z b.2.2.2.2)
    (fun φ => logicalFrameAt (0 : Fin 3) (useDecodedBit b.2.2 2) false
      (if useDecodedBit b.2.2 2 then logicalCNOTAt cvqcPrivate11_controlPair₂ φ else φ))
    (logicalHadamardAt (2 : Fin 3)) s

/-- Clear logical amplitudes at each original grouped read boundary. -/
noncomputable def nativeUseGroupedLogicalTrajectory {Ref : Type*} (b : UseDecodedRecord)
    (φ : Qubits 6 → Ref → ℂ) : (s : Fin 11) → Qubits (nativeUseWorkingCount s) → Ref → ℂ :=
  Fin.induction (motive := fun s => Qubits (nativeUseWorkingCount s) → Ref → ℂ)
    φ (nativeUseGroupedLogicalStep b)

theorem nativeUseGroupedLogicalTrajectory_succ {Ref : Type*} (b : UseDecodedRecord)
    (φ : Qubits 6 → Ref → ℂ) (s : Fin 10) :
    nativeUseGroupedLogicalTrajectory b φ s.succ =
      nativeUseGroupedLogicalStep b s (nativeUseGroupedLogicalTrajectory b φ s.castSucc) :=
  Fin.induction_succ _ _ _

set_option maxHeartbeats 900000 in
/-- The grouped shape used by the adversarial native replay is the very
same coherent program as the original sixteen Figure 10 instructions. -/
theorem nativeUseGroupedLogicalTrajectory_final {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (b : UseDecodedRecord) (φ : Qubits 6 → Ref → ℂ) :
    nativeUseGroupedLogicalTrajectory b φ 10 = (nativeHonestUseProgram split tr π aux b.2.2).logical φ := by
  rfl

private theorem cvqcPrivate11_logicalHadamard_mulRef {A B : Type*} {n : ℕ} (i : Fin n)
    (φ : Qubits n → B → ℂ) (project : A → B) (g : A → ℂ) :
    logicalHadamardAt i (fun a r => g r * φ a (project r)) =
      fun a r => g r * logicalHadamardAt i φ a (project r) := by
  funext a r
  simp only [logicalHadamardAt, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem cvqcPrivate11_logicalMeasure_mulRef {A B : Type*} {n : ℕ} (basis : MeasurementBasis) (b : Bool)
    (φ : Qubits (n+1) → B → ℂ) (project : A → B) (g : A → ℂ) :
    logicalReadLast basis b (fun a r => g r * φ a (project r)) =
      fun a r => g r * logicalReadLast basis b φ a (project r) := by
  cases basis with
  | z => rfl
  | x =>
    funext a r
    simp only [logicalReadLast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring

private theorem cvqcPrivate11_logicalFrame_mulRef {A B : Type*} {n : ℕ} (i : Fin n) (x z : Bool)
    (φ : Qubits n → B → ℂ) (project : A → B) (g : A → ℂ) :
    logicalFrameAt i x z (fun a r => g r * φ a (project r)) =
      fun a r => g r * logicalFrameAt i x z φ a (project r) := by
  funext a r
  simp only [logicalFrameAt]
  ring

private theorem cvqcPrivate11_logicalControlled_mulRef {A B : Type*} {n : ℕ} (select : Fin 2 ↪ Fin n) (c : Bool)
    (φ : Qubits n → B → ℂ) (project : A → B) (g : A → ℂ) :
    (if c then logicalCNOTAt select (fun a r => g r * φ a (project r)) else fun a r => g r * φ a (project r)) =
      fun a r => g r * (if c then logicalCNOTAt select φ else φ) a (project r) := by
  cases c <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- An arbitrary retained resource factor can pass through any ideal
chronological working gate. Its basis may differ from the working private
reference, with `project` keeping the original private coordinate. -/
theorem nativeUseGroupedLogicalStep_mulRef {A B : Type*} (b : UseDecodedRecord) (s : Fin 10)
    (φ : Qubits (nativeUseWorkingCount s.castSucc) → B → ℂ) (project : A → B) (g : A → ℂ) :
    nativeUseGroupedLogicalStep b s (fun a r => g r * φ a (project r)) =
      fun a r => g r * nativeUseGroupedLogicalStep b s φ a (project r) := by
  fin_cases s
  · have h : nativeUseClearLogicalPrelude (0 : Fin 10) (fun a r => g r * φ a (project r)) =
        fun a r => g r * nativeUseClearLogicalPrelude 0 φ a (project r) := rfl
    exact (congrArg (logicalHadamardAt (5 : Fin 6)) h).trans
      (cvqcPrivate11_logicalHadamard_mulRef (5 : Fin 6) (nativeUseClearLogicalPrelude 0 φ) project g)
  · have h : nativeUseClearLogicalPrelude (1 : Fin 10) (fun a r => g r * φ a (project r)) =
        fun a r => g r * nativeUseClearLogicalPrelude 1 φ a (project r) := rfl
    exact (congrArg (logicalReadLast .x b.2.2.1) h).trans
      (cvqcPrivate11_logicalMeasure_mulRef .x b.2.2.1 (nativeUseClearLogicalPrelude 1 φ) project g)
  · exact cvqcPrivate11_logicalHadamard_mulRef (1 : Fin 5) φ project g
  · exact cvqcPrivate11_logicalControlled_mulRef cvqcPrivate11_controlPair₀ (useDecodedBit b.2.2 0) φ project g
  · change logicalFrameAt (2 : Fin 5) false (useDecodedBit b.2.2 0)
      (logicalHadamardAt (1 : Fin 5) (fun a r => g r * φ a (project r))) = _
    rw [cvqcPrivate11_logicalHadamard_mulRef]
    exact cvqcPrivate11_logicalFrame_mulRef (2 : Fin 5) false (useDecodedBit b.2.2 0) _ project g
  · exact cvqcPrivate11_logicalMeasure_mulRef .z b.2.2.2.1 φ project g
  · exact (congrArg (logicalFrameAt (1 : Fin 4) (useDecodedBit b.2.2 1) false)
      (cvqcPrivate11_logicalControlled_mulRef cvqcPrivate11_controlPair₁ (useDecodedBit b.2.2 1) φ project g)).trans
        (cvqcPrivate11_logicalFrame_mulRef (1 : Fin 4) (useDecodedBit b.2.2 1) false _ project g)
  · exact cvqcPrivate11_logicalMeasure_mulRef .z b.2.2.2.2 φ project g
  · exact (congrArg (logicalFrameAt (0 : Fin 3) (useDecodedBit b.2.2 2) false)
      (cvqcPrivate11_logicalControlled_mulRef cvqcPrivate11_controlPair₂ (useDecodedBit b.2.2 2) φ project g)).trans
        (cvqcPrivate11_logicalFrame_mulRef (0 : Fin 3) (useDecodedBit b.2.2 2) false _ project g)
  · exact cvqcPrivate11_logicalHadamard_mulRef (2 : Fin 3) φ project g

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedDecodedControlled


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate12_ControlledWord (v : ℕ) := Fin (8 * (3 * 7^v + 3 * 7^v)) → ZMod 2

private theorem cvqcPrivate12_packetBank_leftInverse {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : I → Pad (Positions v)) :
    (packetBankPadMatrix π keys)ᴴ * packetBankPadMatrix π keys = 1 :=
  mul_eq_one_comm.mp (packetBankPadMatrix_mul_conjTranspose π keys)

private theorem cvqcPrivate12_nativeOutputFrame_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) (b : UseDecodedRecord) :
    let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
    Fᴴ * F = 1 := by
  dsimp only
  unfold nativeUseOutputFrameMatrix
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_kronecker_one, cvqcPrivate12_packetBank_leftInverse]

private theorem cvqcPrivate12_decodedSlice_of_outputFrames {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (b : UseDecodedRecord)
    (y : Fin ((nativeUseLayerGroup s).width v) → ZMod 2)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ)
    (gain : ℂ) (φ : NativeUseRegister v split tr s.succ Ref → ℂ)
    (hClear : ∀ x, (nativeUsePlacedClearPrepare v split tr π s *ᵥ ψ) (y,x) =
      gain * (nativeUseOutputFrameMatrix v split tr b s *ᵥ φ) x) :
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ ψ) = gain • φ := by
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
  let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
  let C := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s
  let T := measuredWordSlice (A := NativeUseRegister v split tr s.succ Ref) y
  have hAmp : T *ᵥ (C *ᵥ ψ) = gain • (F *ᵥ φ) := by
    funext x
    rw [show (T *ᵥ (C *ᵥ ψ)) x = (C *ᵥ ψ) (y,x) from nativeMeasuredWordSlice_mulVec y _ _,
      Pi.smul_apply, smul_eq_mul]
    exact hClear x
  have hSlice : T * U = Fᴴ * (T * C) :=
    nativeUsePlacedDecodedPrepare_slice (Ref := Ref) v split tr π s b y
  change T *ᵥ (U *ᵥ ψ) = _
  calc
    _ = (T * U) *ᵥ ψ := Matrix.mulVec_mulVec _ _ _
    _ = (Fᴴ * (T * C)) *ᵥ ψ := congrArg (· *ᵥ ψ) hSlice
    _ = Fᴴ *ᵥ (T *ᵥ (C *ᵥ ψ)) := by simp only [Matrix.mulVec_mulVec]
    _ = _ := by
      rw [hAmp, Matrix.mulVec_smul, Matrix.mulVec_mulVec, show Fᴴ * F = 1 from
        cvqcPrivate12_nativeOutputFrame_unitary (Ref := Ref) v split tr s b, Matrix.one_mulVec]

private theorem cvqcPrivate12_clearControl_nextX {Ref : Type*} (v n : ℕ)
    (work : RegisterKeys v n) (j : Fin n) (hzero : work j = ⟨0,0⟩) (b : Bool)
    (φ : Qubits n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    encodeRegister v n (Equiv.refl _) work φ a r =
      encodeRegister v n (Equiv.refl _) (Function.update work j (clearFramePad v (b,false)))
        (logicalFrameAt j b false φ) a r := by
  have h := encodeRegister_frameUpdate (Equiv.refl _) work j b false (by cases b <;> rfl) φ a r
  rw [hzero, zero_dotProduct, PauliBinary.sign_zero, one_mul, ← clearFramePad_absorb_local] at h
  exact h
where
  clearFramePad_absorb_local (x z : Bool) : clearFramePad v (x,z) =
      absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ x z := by
    simp [clearFramePad, absorbLogicalFrame, logicalPhysicalMask]

/-- The first decoded controlled group leaves clear encoded working data
and appends its normalized clear lower track to the prior retired packets. -/
theorem nativeUseFirstControlled_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 5 → NativeUseCutSpectators v split tr 3 Ref → ℂ)
    (w : cvqcPrivate12_ControlledWord v) (b : UseDecodedRecord) (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π (b.2.1 0))
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v) :
    let select := useAddressPair (0 : Fin 5) 1 (by decide)
    let c := useDecodedBit b.2.2 0
    let ψ (x : NativeUseRegister v split tr (3 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let gain := if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd (b.2.1 0) else 0
    let plain := if c then logicalCNOTAt select φ else φ
    let ω (x : NativeUseRegister v split tr (3 : Fin 10).succ Ref) :=
      let xy := (splitRetiredPackets v 0).symm x.2.2.1
      encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
        encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) plain x.1 (x.2.1,xy.1,x.2.2.2)
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 3 b *ᵥ ψ) = gain • ω := by
  dsimp only
  let select := useAddressPair (0 : Fin 5) 1 (by decide)
  let c := useDecodedBit b.2.2 0
  let ψ (x : NativeUseRegister v split tr (3 : Fin 10).castSucc Ref) :=
    encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
      controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
  let y := w + bellPacketFaultWord v 8 e f
  let raw := (packBellWords v 8).symm y
  let rd : Fin 8 → BellRecord v := fun i => ((raw i).1 ∘ π,(raw i).2 ∘ π)
  let gain := if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd (b.2.1 0) else 0
  let φ₀ := if c then logicalCNOTAt select φ else φ
  let φ₁ := φ₀
  let work₀ := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c (b.2.1 0)
  let work := work₀
  let lower := controlledFrameDecodedKeys v split tr b 0
  let ω (x : NativeUseRegister v split tr (3 : Fin 10).succ Ref) :=
    let xy := (splitRetiredPackets v 0).symm x.2.2.1
    encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.1 (x.2.1,xy.1,x.2.2.2)
  change measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 3 b *ᵥ ψ) = gain • ω
  refine cvqcPrivate12_decodedSlice_of_outputFrames v split tr π 3 b y ψ gain ω ?_
  intro x
  have hRaw := nativeUseFirstControlled_clearSlice v split tr π φ w b e f hW he hf x
  dsimp only at hRaw
  refine hRaw.trans ?_
  let xy := (splitRetiredPackets v 0).symm x.2.2.1
  let R := NativeUseResourceTail v split tr (3 : Fin 10).succ (10-((3 : Fin 10).succ : ℕ))
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b 3
  have hF : F = packetBankPadMatrix (Equiv.refl _) work ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ (packetBankPadMatrix (Equiv.refl _)
        (Fin.append (fun _ : Fin 0 => ⟨0,0⟩) (trackKeys tr lower true)) ⊗ₖ (1 : Matrix Ref Ref ℂ))) := by
    unfold F nativeUseOutputFrameMatrix
    change packetBankPadMatrix (Equiv.refl _) (fun j : Fin 5 => clearFramePad v (nativeUseWorkingFrame split tr b 3 j)) ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ (packetBankPadMatrix (Equiv.refl _)
        (fun j : Fin (0+2) => clearFramePad v (nativeUseLowerFrame split tr b 3 j)) ⊗ₖ (1 : Matrix Ref Ref ℂ))) = _
    rw [nativeUseFirstControlled_workFrameKeys, nativeUseFirstControlled_lowerFrameKeys]
    rfl
  have hAct : (F *ᵥ ω) x = encodedCNOTLowerTrack v tr (Equiv.refl _) lower xy.2 *
      encodeRegister v 5 (Equiv.refl _) work φ₁ x.1 (x.2.1,xy.1,x.2.2.2) := by
    rw [hF]
    exact retiredControlled_applyFrames v 5 0 tr work lower φ₁ x
  change (if bellPairHistoryPasses v 8 π e f then
    controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (fun _ => ⟨0,0⟩) c rd (b.2.1 0) xy.2 *
        encodeRegister v 5 (Equiv.refl _) work₀ φ₀ x.1 (x.2.1,xy.1,x.2.2.2) else 0) =
      gain * (F *ᵥ ω) x
  rw [hAct]
  unfold gain
  by_cases h : bellPairHistoryPasses v 8 π e f
  · rw [if_pos h, if_pos h, controlledCNOTRawScalar_splitLower]
    dsimp only
    exact mul_assoc _ _ _
  · rw [if_neg h, if_neg h, zero_mul]

/-- The second decoded controlled group leaves clear encoded working data
and appends its normalized clear lower track to the prior retired packets, carrying out the verifier's following logical X. -/
theorem nativeUseSecondControlled_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 4 → NativeUseCutSpectators v split tr 6 Ref → ℂ)
    (w : cvqcPrivate12_ControlledWord v) (b : UseDecodedRecord) (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π (b.2.1 1))
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v) :
    let select := useAddressPair (0 : Fin 4) 2 (by decide)
    let c := useDecodedBit b.2.2 1
    let ψ (x : NativeUseRegister v split tr (6 : Fin 10).castSucc Ref) :=
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let gain := if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd (b.2.1 1) else 0
    let plain := logicalFrameAt 1 c false (if c then logicalCNOTAt select φ else φ)
    let ω (x : NativeUseRegister v split tr (6 : Fin 10).succ Ref) :=
      let xy := (splitRetiredPackets v 2).symm x.2.2.1
      encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
        encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) plain x.1 (x.2.1,xy.1,x.2.2.2)
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 6 b *ᵥ ψ) = gain • ω := by
  dsimp only
  let select := useAddressPair (0 : Fin 4) 2 (by decide)
  let c := useDecodedBit b.2.2 1
  let ψ (x : NativeUseRegister v split tr (6 : Fin 10).castSucc Ref) :=
    encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
      controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
  let y := w + bellPacketFaultWord v 8 e f
  let raw := (packBellWords v 8).symm y
  let rd : Fin 8 → BellRecord v := fun i => ((raw i).1 ∘ π,(raw i).2 ∘ π)
  let gain := if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd (b.2.1 1) else 0
  let φ₀ := if c then logicalCNOTAt select φ else φ
  let φ₁ := logicalFrameAt 1 c false φ₀
  let work₀ := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c (b.2.1 1)
  let work := Function.update work₀ 1 (clearFramePad v (c,false))
  let lower := controlledFrameDecodedKeys v split tr b 1
  let ω (x : NativeUseRegister v split tr (6 : Fin 10).succ Ref) :=
    let xy := (splitRetiredPackets v 2).symm x.2.2.1
    encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.1 (x.2.1,xy.1,x.2.2.2)
  change measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 6 b *ᵥ ψ) = gain • ω
  refine cvqcPrivate12_decodedSlice_of_outputFrames v split tr π 6 b y ψ gain ω ?_
  intro x
  have hRaw := nativeUseSecondControlled_clearSlice v split tr π φ w b e f hW he hf x
  dsimp only at hRaw
  refine hRaw.trans ?_
  let xy := (splitRetiredPackets v 2).symm x.2.2.1
  let R := NativeUseResourceTail v split tr (6 : Fin 10).succ (10-((6 : Fin 10).succ : ℕ))
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b 6
  have hF : F = packetBankPadMatrix (Equiv.refl _) work ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ (packetBankPadMatrix (Equiv.refl _)
        (Fin.append (fun _ : Fin 2 => ⟨0,0⟩) (trackKeys tr lower true)) ⊗ₖ (1 : Matrix Ref Ref ℂ))) := by
    unfold F nativeUseOutputFrameMatrix
    change packetBankPadMatrix (Equiv.refl _) (fun j : Fin 4 => clearFramePad v (nativeUseWorkingFrame split tr b 6 j)) ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ (packetBankPadMatrix (Equiv.refl _)
        (fun j : Fin (2+2) => clearFramePad v (nativeUseLowerFrame split tr b 6 j)) ⊗ₖ (1 : Matrix Ref Ref ℂ))) = _
    rw [nativeUseSecondControlled_workFrameKeys, nativeUseSecondControlled_lowerFrameKeys]
    rfl
  have hAct : (F *ᵥ ω) x = encodedCNOTLowerTrack v tr (Equiv.refl _) lower xy.2 *
      encodeRegister v 4 (Equiv.refl _) work φ₁ x.1 (x.2.1,xy.1,x.2.2.2) := by
    rw [hF]
    exact retiredControlled_applyFrames v 4 2 tr work lower φ₁ x
  change (if bellPairHistoryPasses v 8 π e f then
    controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (fun _ => ⟨0,0⟩) c rd (b.2.1 1) xy.2 *
        encodeRegister v 4 (Equiv.refl _) work₀ φ₀ x.1 (x.2.1,xy.1,x.2.2.2) else 0) =
      gain * (F *ᵥ ω) x
  rw [hAct]
  unfold gain
  by_cases h : bellPairHistoryPasses v 8 π e f
  · rw [if_pos h, if_pos h, controlledCNOTRawScalar_splitLower]
    dsimp only
    have hZero : work₀ 1 = ⟨0,0⟩ :=
      controlledFrameUpper_unused v split tr b select 1 1
        (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)
    rw [cvqcPrivate12_clearControl_nextX v 4 work₀ 1 hZero c φ₀]
    exact mul_assoc _ _ _
  · rw [if_neg h, if_neg h, zero_mul]

/-- The third decoded controlled group leaves clear encoded working data
and appends its normalized clear lower track to the prior retired packets, carrying out the verifier's following logical X. -/
theorem nativeUseThirdControlled_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 3 → NativeUseCutSpectators v split tr 8 Ref → ℂ)
    (w : cvqcPrivate12_ControlledWord v) (b : UseDecodedRecord) (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π (b.2.1 2))
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v) :
    let select := useAddressPair (1 : Fin 3) 2 (by decide)
    let c := useDecodedBit b.2.2 2
    let ψ (x : NativeUseRegister v split tr (8 : Fin 10).castSucc Ref) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let gain := if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd (b.2.1 2) else 0
    let plain := logicalFrameAt 0 c false (if c then logicalCNOTAt select φ else φ)
    let ω (x : NativeUseRegister v split tr (8 : Fin 10).succ Ref) :=
      let xy := (splitRetiredPackets v 4).symm x.2.2.1
      encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
        encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) plain x.1 (x.2.1,xy.1,x.2.2.2)
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 8 b *ᵥ ψ) = gain • ω := by
  dsimp only
  let select := useAddressPair (1 : Fin 3) 2 (by decide)
  let c := useDecodedBit b.2.2 2
  let ψ (x : NativeUseRegister v split tr (8 : Fin 10).castSucc Ref) :=
    encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
      controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
  let y := w + bellPacketFaultWord v 8 e f
  let raw := (packBellWords v 8).symm y
  let rd : Fin 8 → BellRecord v := fun i => ((raw i).1 ∘ π,(raw i).2 ∘ π)
  let gain := if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd (b.2.1 2) else 0
  let φ₀ := if c then logicalCNOTAt select φ else φ
  let φ₁ := logicalFrameAt 0 c false φ₀
  let work₀ := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c (b.2.1 2)
  let work := Function.update work₀ 0 (clearFramePad v (c,false))
  let lower := controlledFrameDecodedKeys v split tr b 2
  let ω (x : NativeUseRegister v split tr (8 : Fin 10).succ Ref) :=
    let xy := (splitRetiredPackets v 4).symm x.2.2.1
    encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.1 (x.2.1,xy.1,x.2.2.2)
  change measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 8 b *ᵥ ψ) = gain • ω
  refine cvqcPrivate12_decodedSlice_of_outputFrames v split tr π 8 b y ψ gain ω ?_
  intro x
  have hRaw := nativeUseThirdControlled_clearSlice v split tr π φ w b e f hW he hf x
  dsimp only at hRaw
  refine hRaw.trans ?_
  let xy := (splitRetiredPackets v 4).symm x.2.2.1
  let R := NativeUseResourceTail v split tr (8 : Fin 10).succ (10-((8 : Fin 10).succ : ℕ))
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b 8
  have hF : F = packetBankPadMatrix (Equiv.refl _) work ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ (packetBankPadMatrix (Equiv.refl _)
        (Fin.append (fun _ : Fin 4 => ⟨0,0⟩) (trackKeys tr lower true)) ⊗ₖ (1 : Matrix Ref Ref ℂ))) := by
    unfold F nativeUseOutputFrameMatrix
    change packetBankPadMatrix (Equiv.refl _) (fun j : Fin 3 => clearFramePad v (nativeUseWorkingFrame split tr b 8 j)) ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ (packetBankPadMatrix (Equiv.refl _)
        (fun j : Fin (4+2) => clearFramePad v (nativeUseLowerFrame split tr b 8 j)) ⊗ₖ (1 : Matrix Ref Ref ℂ))) = _
    rw [nativeUseThirdControlled_workFrameKeys, nativeUseThirdControlled_lowerFrameKeys]
    rfl
  have hAct : (F *ᵥ ω) x = encodedCNOTLowerTrack v tr (Equiv.refl _) lower xy.2 *
      encodeRegister v 3 (Equiv.refl _) work φ₁ x.1 (x.2.1,xy.1,x.2.2.2) := by
    rw [hF]
    exact retiredControlled_applyFrames v 3 4 tr work lower φ₁ x
  change (if bellPairHistoryPasses v 8 π e f then
    controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (fun _ => ⟨0,0⟩) c rd (b.2.1 2) xy.2 *
        encodeRegister v 3 (Equiv.refl _) work₀ φ₀ x.1 (x.2.1,xy.1,x.2.2.2) else 0) =
      gain * (F *ᵥ ω) x
  rw [hAct]
  unfold gain
  by_cases h : bellPairHistoryPasses v 8 π e f
  · rw [if_pos h, if_pos h, controlledCNOTRawScalar_splitLower]
    dsimp only
    have hZero : work₀ 0 = ⟨0,0⟩ :=
      controlledFrameUpper_unused v split tr b select 2 0
        (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)
    rw [cvqcPrivate12_clearControl_nextX v 3 work₀ 0 hZero c φ₀]
    exact mul_assoc _ _ _
  · rw [if_neg h, if_neg h, zero_mul]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedFinalDirects


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate13_DirectWord (v : ℕ) := Fin (3 * 7^v) → ZMod 2

set_option backward.isDefEq.respectTransparency false in
/-- The original first Z read after its literal routing is the matching
logical projection on the addressed trailing ciphertext packet. -/
theorem nativeUseSecondDirect_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v))
    (φ : Qubits 5 → NativeUseCutSpectators v split tr 5 Ref → ℂ)
    (w : cvqcPrivate13_DirectWord v) (b : UseDecodedRecord) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords .z v π b.2.2.2.1)
    (he : ((MeasurementBasis.z).flipSupport e).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (5 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2)
    let y := w + (directWordPad v .z e).1
    let gain := if (MeasurementBasis.z).undetectedFlip v π e then
      directUnpaddedScale .z v ((useReportWord v).symm y) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 5 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (5 : Fin 10).succ Ref =>
        encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalReadLast .z b.2.2.2.1 φ) x.1 x.2) := by
  dsimp only
  rw [nativeUseDirectCut_prepare v split tr π 5 (Or.inr (Or.inl rfl)) b]
  let R := NativeUseCutSpectators v split tr 5 Ref
  let E := nativeUseCutLoadEquiv v split tr 5 Ref
  let ψ (x : NativeUseRegister v split tr (5 : Fin 10).castSucc Ref) :=
    encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2)
  let χ (x : RegisterBasis v 5 × R) :=
    encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2
  let y := w + (directWordPad v .z e).1
  have hPrep : (nativeUseCutPreludeMatrix v split tr 5 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  funext x
  rw [nativeMeasuredWordSlice_mulVec, Pi.smul_apply, smul_eq_mul]
  change (nativeUsePlacedClearPrepare v split tr π 5 *ᵥ ψ) (y,x) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := lastPacketPreparation v 4 R
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,x)) (preparePhysicalDirectRead_clear_rows v .z π P)
  refine hRead.symm.trans ((nativeLastRead_loadedSlice_lowWeight v 4 .z π φ w b.2.2.2.1 e hW he x.1 x.2).trans ?_)
  split <;> simp


set_option backward.isDefEq.respectTransparency false in
/-- The original final Z read after its literal routing is the matching
logical projection on the addressed trailing ciphertext packet. -/
theorem nativeUseThirdDirect_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v))
    (φ : Qubits 4 → NativeUseCutSpectators v split tr 7 Ref → ℂ)
    (w : cvqcPrivate13_DirectWord v) (b : UseDecodedRecord) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords .z v π b.2.2.2.2)
    (he : ((MeasurementBasis.z).flipSupport e).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (7 : Fin 10).castSucc Ref) :=
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2)
    let y := w + (directWordPad v .z e).1
    let gain := if (MeasurementBasis.z).undetectedFlip v π e then
      directUnpaddedScale .z v ((useReportWord v).symm y) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 7 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (7 : Fin 10).succ Ref =>
        encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalReadLast .z b.2.2.2.2 φ) x.1 x.2) := by
  dsimp only
  rw [nativeUseDirectCut_prepare v split tr π 7 (Or.inr (Or.inr rfl)) b]
  let R := NativeUseCutSpectators v split tr 7 Ref
  let E := nativeUseCutLoadEquiv v split tr 7 Ref
  let ψ (x : NativeUseRegister v split tr (7 : Fin 10).castSucc Ref) :=
    encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2)
  let χ (x : RegisterBasis v 4 × R) :=
    encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2
  let y := w + (directWordPad v .z e).1
  have hPrep : (nativeUseCutPreludeMatrix v split tr 7 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  funext x
  rw [nativeMeasuredWordSlice_mulVec, Pi.smul_apply, smul_eq_mul]
  change (nativeUsePlacedClearPrepare v split tr π 7 *ᵥ ψ) (y,x) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := lastPacketPreparation v 3 R
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,x)) (preparePhysicalDirectRead_clear_rows v .z π P)
  refine hRead.symm.trans ((nativeLastRead_loadedSlice_lowWeight v 3 .z π φ w b.2.2.2.2 e hW he x.1 x.2).trans ?_)
  split <;> simp


end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedFirstHadamard


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate14_S (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (Ref : Type*) := NativeUseCutSpectators v split tr 0 Ref

private abbrev cvqcPrivate14_OneBellWord (v : ℕ) := Fin (1 * (3 * 7^v + 3 * 7^v)) → ZMod 2

private theorem cvqcPrivate14_encodeRegister_spectator_mul {Ref : Type*} (v n : ℕ)
    (φ : Qubits n → Ref → ℂ) (f : Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun d t => φ d t * f t) a r =
      encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a r * f r := by
  simp only [encodeRegister, Finset.sum_mul, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- At the first original native cut, the literal address routing and both
physical prelude CNOTs compose with the low-weight loaded H rule. The
remaining unopened resources and private state stay in the reference. -/
theorem nativeUseFirstHadamard_clearSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 6 → cvqcPrivate14_S v split tr Ref → ℂ)
    (w : cvqcPrivate14_OneBellWord v) (b : BellLabel) (e f : Pad (Positions v))
    (hW : w ∈ strictBellWords v 1 π (fun _ => b))
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v)
    (a : RegisterBasis v 6) (r : cvqcPrivate14_S v split tr Ref) :
    let ψ (x : NativeUseRegister v split tr (0 : Fin 10).castSucc Ref) :=
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
    let raw := (packBellWords v 1).symm y 0
    let rd : BellRecord v := (raw.1 ∘ π,raw.2 ∘ π)
    let key : RegisterKeys v 6 := Function.update (fun _ => ⟨0,0⟩) 5
      (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ b.1 b.2)
    (nativeUsePlacedClearPrepare v split tr π 0 *ᵥ ψ) (y,(a,r)) =
      if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
        authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ rd b *
          encodeRegister v 6 (Equiv.refl _) key (logicalHadamardAt 5 (nativeUseClearLogicalPrelude 0 φ)) a r
      else 0 := by
  dsimp only
  let R := cvqcPrivate14_S v split tr Ref
  let A := NativeUseResourceTail v split tr (0 : Fin 10) (10-(0 : Fin 10).val) ×
    (RegisterBasis v (nativeUseLowerCount (0 : Fin 10).castSucc) × Ref)
  let proj (x : A) : R := (x.1.2,x.2)
  let res (x : A) : ℂ := encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1.1.1 x.1.1.2
  let φ₀ (d : Qubits 6) (t : A) := φ d (proj t) * res t
  let φ₁ : Qubits 6 → R → ℂ := nativeUseClearLogicalPrelude 0 φ
  let ψ (x : NativeUseRegister v split tr (0 : Fin 10).castSucc Ref) :=
    encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (proj x.2) * res x.2
  let E := nativeUseCutLoadEquiv v split tr 0 Ref
  let W₀ := nativeUseCutPreludeMatrix (Ref := Ref) v split tr 0
  have hSrc : ψ = (fun x => encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₀ x.1 x.2) := by
    funext x
    exact (cvqcPrivate14_encodeRegister_spectator_mul v 6 (fun d t => φ d (proj t)) res x.1 x.2).symm
  have hPrep : (W₀ *ᵥ ψ) ∘ E.symm = fun x : LoadedHadamardBasis v 6 R =>
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.2.1 x.2.2 *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1.1 x.1.2 := by
    rw [hSrc]
    have hRun := nativeUseCutPreludeMatrix_encoded v split tr 0 φ₀
    change W₀ *ᵥ (fun x => encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₀ x.1 x.2) = _ at hRun
    rw [hRun]
    funext x
    change encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) (nativeUseClearLogicalPrelude 0 φ₀)
      ((E.symm x).1) ((E.symm x).2) = _
    have hφ : nativeUseClearLogicalPrelude (0 : Fin 10) φ₀ = fun d t => φ₁ d (proj t) * res t := rfl
    rw [hφ]
    exact cvqcPrivate14_encodeRegister_spectator_mul v 6 (fun d t => φ₁ d (proj t)) res (E.symm x).1 (E.symm x).2
  change (nativeUsePlacedClearPrepare v split tr π 0 *ᵥ ψ) (_,_) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedHadamardPreparation v 6 5 R
  let χ (x : LoadedHadamardBasis v 6 R) :=
    encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.2.1 x.2.2 *
      encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,(a,r))) (preparePhysicalBellRead_clear_rows v 1 π P)
  exact hRead.symm.trans (loadedHadamard_nativeSlice_lowWeight v 6 π 5 φ₁ w b e f hW he hf a r)

private theorem cvqcPrivate14_packetBankPadMatrix_clear {I : Type*} [Fintype I] [DecidableEq I] (v : ℕ) :
    packetBankPadMatrix (v := v) (Equiv.refl _) (fun _ : I => ⟨0,0⟩) = 1 := by
  ext a b
  simp only [packetBankPadMatrix, Matrix.of_apply, Matrix.one_apply, rawZIndex, add_zero,
    Equiv.coe_refl, Function.comp_id, zero_dotProduct, PauliBinary.sign_zero, Finset.prod_const_one]
  by_cases h : a = b
  · simp only [h, if_true]
  · simp only [h, Ne.symm h, if_false]

private theorem cvqcPrivate14_firstFrame_matrix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    nativeUseOutputFrameMatrix (Ref := Ref) v split tr b 0 =
      packetBankPadMatrix (Equiv.refl _) (Function.update (fun _ : Fin 6 => ⟨0,0⟩) 5
        (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ (b.1 0).1 (b.1 0).2)) ⊗ₖ
          (1 : Matrix (cvqcPrivate14_S v split tr Ref) (cvqcPrivate14_S v split tr Ref) ℂ) := by
  let key : RegisterKeys v 6 := Function.update (fun _ => ⟨0,0⟩) 5
    (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ (b.1 0).1 (b.1 0).2)
  let f : Fin 6 → Bool × Bool := nativeUseWorkingFrame split tr b 0
  have hF (j : Fin 6) : f j = if j = 5 then b.1 0 else (false,false) := by
    change (if j.val = 5 then b.1 0 else (false,false)) = _
    have h : j.val = 5 ↔ j = (5 : Fin 6) :=
      ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
    rw [if_congr h rfl rfl]
  have hz : (dataMask (ι := Fin (7^v)) false) = 0 := by funext x; simp [dataMask]
  have hWork : (fun j : Fin 6 => (⟨dataMask (f j).1,dataMask (f j).2⟩ : Pad (Positions v))) = key := by
    funext j
    rw [hF]
    by_cases hj : j = 5
    · subst j
      simp [key, absorbLogicalFrame, logicalPhysicalMask]
    · simp [hj, key, hz]
  change packetBankPadMatrix (Equiv.refl _) (fun j : Fin 6 => ⟨dataMask (f j).1,dataMask (f j).2⟩) ⊗ₖ
      ((1 : Matrix (NativeUseResourceTail v split tr 1 9) (NativeUseResourceTail v split tr 1 9) ℂ) ⊗ₖ
        (packetBankPadMatrix (I := Fin 0) (Equiv.refl _) (fun _ => ⟨dataMask false,dataMask false⟩) ⊗ₖ
          (1 : Matrix Ref Ref ℂ))) = packetBankPadMatrix (Equiv.refl _) key ⊗ₖ
            (1 : Matrix (cvqcPrivate14_S v split tr Ref) (cvqcPrivate14_S v split tr Ref) ℂ)
  rw [hWork, hz, cvqcPrivate14_packetBankPadMatrix_clear, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  rfl

private theorem cvqcPrivate14_measuredWordSlice_mulVec {m : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (y : Fin m → ZMod 2) (φ : ((Fin m → ZMod 2) × A) → ℂ) (a : A) :
    (measuredWordSlice y *ᵥ φ) a = φ (y,a) := by
  change (∑ x : (Fin m → ZMod 2) × A, (if x.1 = y ∧ x.2 = a then (1 : ℂ) else 0) * φ x) = _
  rw [Finset.sum_eq_single (y,a)]
  · simp
  · intro x _ hx
    have he : ¬ (x.1 = y ∧ x.2 = a) := fun h => hx (Prod.ext h.1 h.2)
    simp [he]
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- The first cut of the actual decoded replay removes the physical output
pad. Its surviving state is clear after the prescribed H and two CNOTs,
with all unconsumed auxiliary resources and private coordinates retained. -/
theorem nativeUseFirstHadamard_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 6 → cvqcPrivate14_S v split tr Ref → ℂ)
    (w : cvqcPrivate14_OneBellWord v) (b : UseDecodedRecord) (e f : Pad (Positions v))
    (hW : w ∈ strictBellWords v 1 π (fun _ => b.1 0))
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (0 : Fin 10).castSucc Ref) :=
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
    let raw := (packBellWords v 1).symm y 0
    let rd : BellRecord v := (raw.1 ∘ π,raw.2 ∘ π)
    let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ rd (b.1 0) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 0 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (0 : Fin 10).succ Ref =>
        encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (logicalHadamardAt 5 (nativeUseClearLogicalPrelude 0 φ)) x.1 x.2) := by
  dsimp only
  let key : RegisterKeys v 6 := Function.update (fun _ => ⟨0,0⟩) 5
    (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ (b.1 0).1 (b.1 0).2)
  let ψ (x : NativeUseRegister v split tr (0 : Fin 10).castSucc Ref) :=
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
  let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  let raw := (packBellWords v 1).symm y 0
  let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 0) else 0
  let τ : Qubits 6 → cvqcPrivate14_S v split tr Ref → ℂ := logicalHadamardAt 5 (nativeUseClearLogicalPrelude 0 φ)
  let frame := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b 0
  let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π 0 b
  let C := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π 0
  let m := (nativeUseLayerGroup (0 : Fin 10)).width v
  let T := measuredWordSlice (m := m) (A := NativeUseRegister v split tr (0 : Fin 10).succ Ref) y
  have hAmp : T *ᵥ (C *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (0 : Fin 10).succ Ref =>
        encodeRegister v 6 (Equiv.refl _) key τ x.1 x.2) := by
    funext x
    rw [show (T *ᵥ (C *ᵥ ψ)) x = (C *ᵥ ψ) (y,x) from cvqcPrivate14_measuredWordSlice_mulVec y _ _,
      Pi.smul_apply, smul_eq_mul]
    have h := nativeUseFirstHadamard_clearSlice v split tr π φ w (b.1 0) e f hW he hf x.1 x.2
    change (C *ᵥ ψ) (y,x) = _ at h
    rw [h]
    unfold gain
    split <;> simp [key, τ, raw, y]
  change T *ᵥ (U *ᵥ ψ) = gain • _
  have hSlice : T * U = frameᴴ * (T * C) :=
    nativeUsePlacedDecodedPrepare_slice (Ref := Ref) v split tr π 0 b y
  calc
    _ = (T * U) *ᵥ ψ := Matrix.mulVec_mulVec _ _ _
    _ = (frameᴴ * (T * C)) *ᵥ ψ := congrArg (· *ᵥ ψ) hSlice
    _ = frameᴴ *ᵥ (T *ᵥ (C *ᵥ ψ)) := by simp only [Matrix.mulVec_mulVec]
    _ = gain • _ := by
      rw [hAmp, Matrix.mulVec_smul]
      apply congrArg (gain • ·)
      unfold frame
      rw [cvqcPrivate14_firstFrame_matrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      exact packetBankPadMatrix_adj_tensor_decodeFrame v 6 (Equiv.refl _) key τ

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedLaterHadamards


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate15_OneBellWord (v : ℕ) := Fin (1 * (3 * 7^v + 3 * 7^v)) → ZMod 2
private abbrev cvqcPrivate15_BitsAt (s : Fin 10) := Qubits (nativeUseWorkingCount s.succ)
private abbrev cvqcPrivate15_AfterRef (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) (Ref : Type*) :=
  NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ)) × (RegisterBasis v (nativeUseLowerCount s.succ) × Ref)

private theorem cvqcPrivate15_zeroFramePacketBank {I : Type*} [Fintype I] [DecidableEq I] (v : ℕ) :
    packetBankPadMatrix (v := v) (Equiv.refl _) (fun _ : I => ⟨dataMask false,dataMask false⟩) = 1 := by
  have hz : dataMask (ι := Fin (7^v)) false = 0 := by funext i; simp [dataMask]
  ext a b
  simp only [hz, packetBankPadMatrix, Matrix.of_apply, Matrix.one_apply, rawZIndex, add_zero,
    Equiv.coe_refl, Function.comp_id, zero_dotProduct, PauliBinary.sign_zero, Finset.prod_const_one]
  by_cases h : a = b
  · simp only [h, if_true]
  · simp only [h, Ne.symm h, if_false]

private theorem cvqcPrivate15_workingFrame_correctedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (b : UseDecodedRecord)
    (y : Fin ((nativeUseLayerGroup s).width v) → ZMod 2)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ)
    (gain : ℂ) (τ : cvqcPrivate15_BitsAt s → cvqcPrivate15_AfterRef v split tr s Ref → ℂ)
    (hLower : nativeUseLowerFrame split tr b s = fun _ => (false,false))
    (hClear : ∀ x : NativeUseRegister v split tr s.succ Ref,
      (nativeUsePlacedClearPrepare v split tr π s *ᵥ ψ) (y,x) =
        gain * encodeRegister v (nativeUseWorkingCount s.succ) (Equiv.refl _)
          (fun j => ⟨dataMask (nativeUseWorkingFrame split tr b s j).1,dataMask (nativeUseWorkingFrame split tr b s j).2⟩)
          τ x.1 x.2) :
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr s.succ Ref =>
        encodeRegister v (nativeUseWorkingCount s.succ) (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 x.2) := by
  let n := nativeUseWorkingCount s.succ
  let R := cvqcPrivate15_AfterRef v split tr s Ref
  let k : RegisterKeys v n := fun j =>
    ⟨dataMask (nativeUseWorkingFrame split tr b s j).1,dataMask (nativeUseWorkingFrame split tr b s j).2⟩
  let frame := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
  let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
  let C := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s
  let T := measuredWordSlice (A := NativeUseRegister v split tr s.succ Ref) y
  have hFrame : frame = packetBankPadMatrix (Equiv.refl _) k ⊗ₖ (1 : Matrix R R ℂ) := by
    unfold frame nativeUseOutputFrameMatrix
    rw [hLower]
    change packetBankPadMatrix (Equiv.refl _) k ⊗ₖ
      ((1 : Matrix (NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ)))
        (NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ))) ℂ) ⊗ₖ
        (packetBankPadMatrix (Equiv.refl _) (fun _ : Fin (nativeUseLowerCount s.succ) =>
          ⟨dataMask false,dataMask false⟩) ⊗ₖ (1 : Matrix Ref Ref ℂ))) = _
    rw [cvqcPrivate15_zeroFramePacketBank, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hAmp : T *ᵥ (C *ᵥ ψ) = gain • (fun x : NativeUseRegister v split tr s.succ Ref =>
      encodeRegister v n (Equiv.refl _) k τ x.1 x.2) := by
    funext x
    rw [show (T *ᵥ (C *ᵥ ψ)) x = (C *ᵥ ψ) (y,x) from nativeMeasuredWordSlice_mulVec y _ _,
      Pi.smul_apply, smul_eq_mul]
    exact hClear x
  have hSlice : T * U = frameᴴ * (T * C) :=
    nativeUsePlacedDecodedPrepare_slice (Ref := Ref) v split tr π s b y
  change T *ᵥ (U *ᵥ ψ) = _
  calc
    _ = (T * U) *ᵥ ψ := Matrix.mulVec_mulVec _ _ _
    _ = (frameᴴ * (T * C)) *ᵥ ψ := congrArg (· *ᵥ ψ) hSlice
    _ = frameᴴ *ᵥ (T *ᵥ (C *ᵥ ψ)) := by simp only [Matrix.mulVec_mulVec]
    _ = _ := by
      rw [hAmp, Matrix.mulVec_smul]
      apply congrArg (gain • ·)
      rw [hFrame, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      exact packetBankPadMatrix_adj_tensor_decodeFrame v n (Equiv.refl _) k τ

private theorem cvqcPrivate15_oneHadamardFrame_keys (v n : ℕ) (i : Fin n) (label : BellLabel)
    (f : Fin n → Bool × Bool) (hF : ∀ j, f j = if j = i then label else (false,false)) :
    (fun j : Fin n => (⟨dataMask (f j).1,dataMask (f j).2⟩ : Pad (Positions v))) =
      Function.update (fun _ => ⟨0,0⟩) i (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ label.1 label.2) := by
  have hz : dataMask (ι := Fin (7^v)) false = 0 := by funext x; simp [dataMask]
  funext j
  rw [hF]
  by_cases hj : j = i
  · subst j
    simp [absorbLogicalFrame, logicalPhysicalMask]
  · simp [hj, hz]

private theorem cvqcPrivate15_hadamardFrameKeys_middlePauli {Ref : Type*} (v : ℕ) (label : BellLabel) (c : Bool)
    (φ : Qubits 5 → Ref → ℂ) (a : RegisterBasis v 5) (r : Ref) :
    let k : RegisterKeys v 5 := Function.update (fun _ => ⟨0,0⟩) 1
      (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ label.1 label.2)
    let k' := Function.update k 2 (⟨dataMask false,dataMask c⟩ : Pad (Positions v))
    encodeRegister v 5 (Equiv.refl _) k φ a r =
      encodeRegister v 5 (Equiv.refl _) k' (logicalFrameAt 2 false c φ) a r := by
  dsimp only
  let k : RegisterKeys v 5 := Function.update (fun _ => ⟨0,0⟩) 1
      (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ label.1 label.2)
  have hk : k 2 = ⟨0,0⟩ := Function.update_of_ne (by decide) _ _
  have h := encodeRegister_frameUpdate (Equiv.refl _) k 2 false c rfl φ a r
  simp only [hk, zero_dotProduct, PauliBinary.sign_zero, one_mul, absorbLogicalFrame, zero_add,
    logicalPhysicalMask] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The second loaded H cut returns the clear encoded working register with
the prescribed logical gate. The raw scalar is independent of the
working state and of every retained reference coordinate. -/
theorem nativeUseSecondHadamard_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 5 → NativeUseCutSpectators v split tr 2 Ref → ℂ)
    (w : cvqcPrivate15_OneBellWord v) (b : UseDecodedRecord) (e f : Pad (Positions v))
    (hW : w ∈ strictBellWords v 1 π (fun _ => b.1 1))
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (2 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
    let raw := (packBellWords v 1).symm y 0
    let rd : BellRecord v := (raw.1 ∘ π,raw.2 ∘ π)
    let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ rd (b.1 1) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 2 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (2 : Fin 10).succ Ref =>
        encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalHadamardAt 1 φ) x.1 x.2) := by
  dsimp only
  let R := NativeUseCutSpectators v split tr 2 Ref
  let E := nativeUseCutLoadEquiv v split tr 2 Ref
  let ψ (x : NativeUseRegister v split tr (2 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
  let χ (x : LoadedHadamardBasis v 5 R) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.2.1 x.2.2 *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  let raw := (packBellWords v 1).symm y 0
  let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 1) else 0
  have hPrep : (nativeUseCutPreludeMatrix v split tr 2 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  change measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 2 b *ᵥ ψ) = gain • _
  refine cvqcPrivate15_workingFrame_correctedSlice v split tr π 2 b y ψ gain _ rfl ?_
  intro x
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedHadamardPreparation v 5 1 R
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,x)) (preparePhysicalBellRead_clear_rows v 1 π P)
  have hAmp := hRead.symm.trans (loadedHadamard_nativeSlice_lowWeight v 5 π 1 φ w (b.1 1) e f hW he hf x.1 x.2)
  change (preparePhysicalBellRead v 1 (Equiv.refl _) P *ᵥ χ) (bellClearWordEquiv v 1 π y,x) =
      gain * encodeRegister v 5 (Equiv.refl _) (fun j : Fin 5 =>
        ⟨dataMask (nativeUseWorkingFrame split tr b 2 j).1,
          dataMask (nativeUseWorkingFrame split tr b 2 j).2⟩) (logicalHadamardAt 1 φ) x.1 x.2
  let F : Fin 5 → Bool × Bool := nativeUseWorkingFrame split tr b 2
  have hF (j : Fin 5) : F j = if j = 1 then b.1 1 else (false,false) := by
    change (if j.val = 1 then b.1 1 else (false,false)) = _
    have h : j.val = 1 ↔ j = (1 : Fin 5) := ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
    rw [if_congr h rfl rfl]
  unfold gain
  rw [cvqcPrivate15_oneHadamardFrame_keys v 5 1 (b.1 1) F hF]
  exact hAmp.trans (by split <;> simp [raw,y])

set_option backward.isDefEq.respectTransparency false in
/-- The third loaded H cut returns the clear encoded working register with
the prescribed logical gate and its following verifier Z correction. The raw scalar is independent of the
working state and of every retained reference coordinate. -/
theorem nativeUseThirdHadamard_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 5 → NativeUseCutSpectators v split tr 4 Ref → ℂ)
    (w : cvqcPrivate15_OneBellWord v) (b : UseDecodedRecord) (e f : Pad (Positions v))
    (hW : w ∈ strictBellWords v 1 π (fun _ => b.1 2))
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (4 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
    let raw := (packBellWords v 1).symm y 0
    let rd : BellRecord v := (raw.1 ∘ π,raw.2 ∘ π)
    let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ rd (b.1 2) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 4 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (4 : Fin 10).succ Ref =>
        encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalFrameAt 2 false (useDecodedBit b.2.2 0) (logicalHadamardAt 1 φ)) x.1 x.2) := by
  dsimp only
  let R := NativeUseCutSpectators v split tr 4 Ref
  let E := nativeUseCutLoadEquiv v split tr 4 Ref
  let ψ (x : NativeUseRegister v split tr (4 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
  let χ (x : LoadedHadamardBasis v 5 R) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.2.1 x.2.2 *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  let raw := (packBellWords v 1).symm y 0
  let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 2) else 0
  have hPrep : (nativeUseCutPreludeMatrix v split tr 4 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  change measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 4 b *ᵥ ψ) = gain • _
  refine cvqcPrivate15_workingFrame_correctedSlice v split tr π 4 b y ψ gain _ rfl ?_
  intro x
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedHadamardPreparation v 5 1 R
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,x)) (preparePhysicalBellRead_clear_rows v 1 π P)
  have hAmp := hRead.symm.trans (loadedHadamard_nativeSlice_lowWeight v 5 π 1 φ w (b.1 2) e f hW he hf x.1 x.2)
  change (preparePhysicalBellRead v 1 (Equiv.refl _) P *ᵥ χ) (bellClearWordEquiv v 1 π y,x) =
      gain * encodeRegister v 5 (Equiv.refl _) (fun j : Fin 5 =>
        ⟨dataMask (nativeUseWorkingFrame split tr b 4 j).1,
          dataMask (nativeUseWorkingFrame split tr b 4 j).2⟩) (logicalFrameAt 2 false (useDecodedBit b.2.2 0) (logicalHadamardAt 1 φ)) x.1 x.2
  let k : RegisterKeys v 5 := Function.update (fun _ => ⟨0,0⟩) 1
    (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ (b.1 2).1 (b.1 2).2)
  let c := useDecodedBit b.2.2 0
  have hz : dataMask (ι := Fin (7^v)) false = 0 := by funext i; simp [dataMask]
  have hKeys : (fun j : Fin 5 => (⟨dataMask (nativeUseWorkingFrame split tr b 4 j).1,
      dataMask (nativeUseWorkingFrame split tr b 4 j).2⟩ : Pad (Positions v))) =
      Function.update k 2 (⟨dataMask false,dataMask c⟩ : Pad (Positions v)) := by
    funext j
    fin_cases j <;> simp [nativeUseWorkingFrame,k, c, absorbLogicalFrame, logicalPhysicalMask, hz]
  have hShift := cvqcPrivate15_hadamardFrameKeys_middlePauli v (b.1 2) c (logicalHadamardAt 1 φ) x.1 x.2
  unfold gain
  rw [hKeys, ← hShift]
  exact hAmp.trans (by split <;> simp [raw,y])

set_option backward.isDefEq.respectTransparency false in
/-- The fourth loaded H cut returns the clear encoded working register with
the prescribed logical gate. The raw scalar is independent of the
working state and of every retained reference coordinate. -/
theorem nativeUseFourthHadamard_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 3 → NativeUseCutSpectators v split tr 9 Ref → ℂ)
    (w : cvqcPrivate15_OneBellWord v) (b : UseDecodedRecord) (e f : Pad (Positions v))
    (hW : w ∈ strictBellWords v 1 π (fun _ => b.1 3))
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (9 : Fin 10).castSucc Ref) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
    let raw := (packBellWords v 1).symm y 0
    let rd : BellRecord v := (raw.1 ∘ π,raw.2 ∘ π)
    let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ rd (b.1 3) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 9 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (9 : Fin 10).succ Ref =>
        encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalHadamardAt 2 φ) x.1 x.2) := by
  dsimp only
  let R := NativeUseCutSpectators v split tr 9 Ref
  let E := nativeUseCutLoadEquiv v split tr 9 Ref
  let ψ (x : NativeUseRegister v split tr (9 : Fin 10).castSucc Ref) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
  let χ (x : LoadedHadamardBasis v 3 R) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.2.1 x.2.2 *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  let raw := (packBellWords v 1).symm y 0
  let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 3) else 0
  have hPrep : (nativeUseCutPreludeMatrix v split tr 9 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  change measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 9 b *ᵥ ψ) = gain • _
  refine cvqcPrivate15_workingFrame_correctedSlice v split tr π 9 b y ψ gain _ rfl ?_
  intro x
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedHadamardPreparation v 3 2 R
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,x)) (preparePhysicalBellRead_clear_rows v 1 π P)
  have hAmp := hRead.symm.trans (loadedHadamard_nativeSlice_lowWeight v 3 π 2 φ w (b.1 3) e f hW he hf x.1 x.2)
  change (preparePhysicalBellRead v 1 (Equiv.refl _) P *ᵥ χ) (bellClearWordEquiv v 1 π y,x) =
      gain * encodeRegister v 3 (Equiv.refl _) (fun j : Fin 3 =>
        ⟨dataMask (nativeUseWorkingFrame split tr b 9 j).1,
          dataMask (nativeUseWorkingFrame split tr b 9 j).2⟩) (logicalHadamardAt 2 φ) x.1 x.2
  let F : Fin 3 → Bool × Bool := nativeUseWorkingFrame split tr b 9
  have hF (j : Fin 3) : F j = if j = 2 then b.1 3 else (false,false) := by
    change (if j.val = 2 then b.1 3 else (false,false)) = _
    have h : j.val = 2 ↔ j = (2 : Fin 3) := ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
    rw [if_congr h rfl rfl]
  unfold gain
  rw [cvqcPrivate15_oneHadamardFrame_keys v 3 2 (b.1 3) F hF]
  exact hAmp.trans (by split <;> simp [raw,y])

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedTransport


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each literal native read transports the original boundary pad to the
actual independently measured Pauli word and the next verifier boundary. -/
theorem nativeUsePlaced_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) (s : Fin 10) :
    let G := nativeUseLayerGroup s
    let k := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key := G.physicalWordPad v k
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tr s
    let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
    let P₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
    let P₁ := nativeUseBoundaryPadMatrix v split tr π p b s.succ T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  fin_cases s
  · exact nativeUsePlacedHadamard_pad_transport v split tr π p b T 0
  · exact nativeUsePlacedDirect_pad_transport v split tr π p b T 0
  · exact nativeUsePlacedHadamard_pad_transport v split tr π p b T 1
  · exact nativeUsePlacedControlled_pad_transport v split tr π p b T 0
  · exact nativeUsePlacedHadamard_pad_transport v split tr π p b T 2
  · exact nativeUsePlacedDirect_pad_transport v split tr π p b T 1
  · exact nativeUsePlacedControlled_pad_transport v split tr π p b T 1
  · exact nativeUsePlacedDirect_pad_transport v split tr π p b T 2
  · exact nativeUsePlacedControlled_pad_transport v split tr π p b T 2
  · exact nativeUsePlacedHadamard_pad_transport v split tr π p b T 3

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact chronological transport of the original independent private
keys through all 140 native cuts, with their retained reference. -/
theorem nativeUseLayer_originalPadTransport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v) :
    let q := originalUseSuffixPadEquiv split tr π b p
    loadedPadTransportAlong (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerPrepareAt v split tr) (nativeUseLayerDecodedPrepareAt v split tr π b)
      (nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b)
      (nativeUseLayerTerminalPadAt v split tr π q.1 q.2.2) 0 (14*10) q.2.1 := by
  apply nativeUseLayer_padTransport_of_groups v split tr π b p
  intro k
  dsimp only
  have hWord := nativeUseOriginalWordPadAt_eq_physical split tr π b p k
  dsimp only at hWord
  rw [hWord]
  exact nativeUsePlaced_pad_transport v split tr π (p (nativeUseLayerAddress k).1)
    (b (nativeUseLayerAddress k).1) (nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k)
    (nativeUseLayerAddress k).2

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Identification of the actual original encrypted state with the backwards
pad reconstruction through all 140 native cuts, for arbitrary entanglement
with the prover's private workspace. -/
theorem nativeUseLayer_initialPad_exact {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ) :
    let q := originalUseSuffixPadEquiv split tr π b p
    let P := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b
    ∃ phase : ZMod 2, P 0 *ᵥ ψ = PauliBinary.sign phase •
      (backwardLoadedPads (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
        (nativeUseLayerPrepareAt v split tr) (nativeUseLayerDecodedPrepareAt v split tr π b)
        (nativeUseLayerTerminalPadAt v split tr π q.1 q.2.2) 0 (14*10) q.2.1 *ᵥ ψ) :=
  nativeUseLayer_initialPad_identify v split tr π b p _ ψ (nativeUseLayer_originalPadTransport v split tr π b p)

end QSampVerif.CCZInjection

end


