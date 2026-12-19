-- Prove2me | Definitions.hex_e0.hex_b3.Def_CVQC_CCZ_7711395015
-- name    : CVQC_CCZ_7711395015
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T14:12:52.52063+00:00
-- url     : https://prove2.me/theorems/e0b3a9b4-7528-5e9d-8cf7-2403c12f3103
-- title:
--   CCZ Native Layer Replay
-- statement:
--   - **CCZ Native Layer Replay.** The complete physical preparation indexed by the global read boundary. Only the 140 actual indices appear in a use-layer replay.
--   - **CCZ Native Low Weight Direct Slice.** For an accepted strict unpadded word, the shifted native read either keeps exactly the recorded logical bit or fails the trap/inner check.
--   - **CCZ Native Output Frame Transport.** Apply decoded frames to the working and retired packet banks and absorb them into the original physical pads up to one scalar sign. All unopened resources and arbitrary workspace retain their operators.
--   - **CCZ Native Placed Pad Transport.** Moving a physical cut to its actual global input and output positions transports the two packet pad operators by the same position changes.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeLayerReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerReplay.lean), [Lem_QSampVerif_CCZNativeLowWeightDirectSlice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLowWeightDirectSlice.lean), [Lem_QSampVerif_CCZNativeOutputFrameTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOutputFrameTransport.lean), [Lem_QSampVerif_CCZNativePlacedPadTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedPadTransport.lean), [Lem_QSampVerif_CCZNativePlacedPrelude](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedPrelude.lean), [Lem_QSampVerif_CCZNativeLayerPadFocus](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerPadFocus.lean), [Lem_QSampVerif_CCZNativeLowWeightBellSlice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLowWeightBellSlice.lean), [Lem_QSampVerif_CCZNativePlacedReadFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedReadFactor.lean), [Lem_QSampVerif_CCZNativeRawOutputPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeRawOutputPads.lean), [Lem_QSampVerif_CCZNativeTerminalPad](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTerminalPad.lean), [Lem_QSampVerif_CCZPacketBankLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPacketBankLayout.lean), [Lem_QSampVerif_CCZLoadedPadTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZLoadedPadTape.lean), [Lem_QSampVerif_CCZNativeControlledOutputPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeControlledOutputPads.lean), [Lem_QSampVerif_CCZNativeControlledPadMatrix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeControlledPadMatrix.lean), [Lem_QSampVerif_CCZNativeFreshKeyStability](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeFreshKeyStability.lean), [Lem_QSampVerif_CCZNativeGlobalPadTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeGlobalPadTransport.lean), [Lem_QSampVerif_CCZNativeLocalPadAssembly](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLocalPadAssembly.lean), [Lem_QSampVerif_CCZNativeLogicalFrames](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLogicalFrames.lean), [Lem_QSampVerif_CCZNativeLowWeightControlledSlice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLowWeightControlledSlice.lean), [Lem_QSampVerif_CCZNativeTerminalBoundary](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTerminalBoundary.lean), [Lem_QSampVerif_CCZNativeControlledPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeControlledPlacement.lean), [Lem_QSampVerif_CCZNativeOriginalTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalTape.lean), [Lem_QSampVerif_CCZNativePlacedControlledSlices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedControlledSlices.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerReplay.lean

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

import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
import Definitions.hex_c7.hex_c4.Def_CVQC_CCZ_20ffa344ec
import Definitions.hex_35.hex_43.Def_CVQC_CCZ_825584ca9f
import Definitions.hex_89.hex_72.Def_CVQC_Authentication_e05bbf2760
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerReplay


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate1_WordAt (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev cvqcPrivate1_LiveUsePads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev cvqcPrivate1_DiscardUsePads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- The complete physical preparation indexed by the global read boundary.
Only the 140 actual indices appear in a use-layer replay. -/
noncomputable def nativeUseLayerPrepareAt {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ) :
    Matrix (cvqcPrivate1_WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (NativeUseLayerRegister v split tr k Ref) ℂ :=
  if h : k < 14*10 then nativeUseLayerPrepare v split tr ⟨k,h⟩ else 0

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem nativeUseLayerPrepareAt_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ) (h : k < 14*10) :
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr k
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  dsimp only
  have he : nativeUseLayerPrepareAt (Ref := Ref) v split tr k = nativeUseLayerPrepare v split tr ⟨k,h⟩ := by
    unfold nativeUseLayerPrepareAt
    exact dif_pos h
  rw [he]
  exact nativeUseLayerPrepare_unitary v split tr ⟨k,h⟩

/-- The physical raw word at an actual chronological cut. -/
noncomputable def nativeUseLayerOriginalRawAt
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : ℕ) : cvqcPrivate1_WordAt v k :=
  if h : k < 14*10 then (nativeUseLayerRound (Ref := Unit) v split tr ⟨k,h⟩ π raw b 0).raw else 0

/-- The physical verifier filter on compatible words at a fixed raw cut. -/
noncomputable def nativeUseLayerOriginalAcceptAt
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : ℕ) (r : cvqcPrivate1_WordAt v k) : Finset (cvqcPrivate1_WordAt v k) :=
  if h : k < 14*10 then (nativeUseLayerRound (Ref := Unit) v split tr ⟨k,h⟩ π raw b 0).accept r else ∅

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact replay of the placed physical fourteen-injection layer. To
instantiate it, identify the initially loaded ciphertext with the backwards
pad operator of the chosen clear circuit, up to a global sign. -/
theorem nativeUseLayer_originalPads_backward {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (U : ∀ k, Matrix (cvqcPrivate1_WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (NativeUseLayerRegister v split tr k Ref) ℂ)
    (M : ∀ k, Matrix (cvqcPrivate1_WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (cvqcPrivate1_WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (terminal : cvqcPrivate1_LiveUsePads v → cvqcPrivate1_DiscardUsePads v → ∀ k,
      Matrix (NativeUseLayerRegister v split tr k Ref) (NativeUseLayerRegister v split tr k Ref) ℂ)
    (G : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ)
    (seed : (Fin 14 → OriginalUsePads v) → NativeUseLayerRegister v split tr 0 Ref → ℂ)
    (phase : (Fin 14 → OriginalUsePads v) → ZMod 2)
    (hInit : ∀ o, let q := originalUseSuffixPadEquiv split tr π b o
      seed o = PauliBinary.sign (phase o) •
        (backwardLoadedPads (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
          (nativeUseLayerPrepareAt v split tr) U (terminal q.1 q.2.2) 0 (14*10) q.2.1 *ᵥ ψ)) :
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ •
      (∑ o : Fin 14 → OriginalUsePads v, let q := originalUseSuffixPadEquiv split tr π b o
        physicalLoadedSuffix (nativeUseLayerGroupWidth v) V W M R A 0 (14*10) q.2.1
          (amplitudeDensity (G *ᵥ seed o))) =
      ((Fintype.card (cvqcPrivate1_LiveUsePads v) : ℂ)⁻¹ * (Fintype.card (cvqcPrivate1_DiscardUsePads v) : ℂ)⁻¹) •
        (∑ l : cvqcPrivate1_LiveUsePads v, ∑ d : cvqcPrivate1_DiscardUsePads v,
          twirledLoadedSuffix (nativeUseLayerGroupWidth v) V W U M R A (terminal l d) 0 (14*10) G ψ) := by
  dsimp only
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let P := fun l d => backwardLoadedPads (nativeUseLayerGroupWidth v) V W U (terminal l d)
  have hW (k : ℕ) (hk : k < 14*10) : (W k)ᴴ * W k = 1 ∧ W k * (W k)ᴴ = 1 :=
    nativeUseLayerPrepareAt_unitary v split tr k hk
  have h := originalUseSuffixPads_eq_twirled split tr π b W U (fun i hi => (hW i hi).1)
    M R A P (fun _ _ _ _ _ _ => 0) (by
      intro l d k h hk p tail φ
      have hlt : k < 14*10 := by
        rw [← hk, physicalReadPathEnd_eq_add]
        omega
      simp only [PauliBinary.sign_zero, one_smul]
      exact backwardLoadedPads_transport (nativeUseLayerGroupWidth v) W U (terminal l d)
        k h (hW k hlt).2 p tail φ) G ψ
  refine Eq.trans ?_ h
  apply congrArg ((Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro o _
  let q := originalUseSuffixPadEquiv split tr π b o
  change physicalLoadedSuffix (nativeUseLayerGroupWidth v) V W M R A 0 (14*10) q.2.1
      (amplitudeDensity (G *ᵥ seed o)) =
    physicalLoadedSuffix (nativeUseLayerGroupWidth v) V W M R A 0 (14*10) q.2.1
      (amplitudeDensity (G *ᵥ (P q.1 q.2.2 0 (14*10) q.2.1 *ᵥ ψ)))
  have he : seed o = PauliBinary.sign (phase o) • (P q.1 q.2.2 0 (14*10) q.2.1 *ᵥ ψ) := hInit o
  rw [he, Matrix.mulVec_smul, amplitudeDensity_sign]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLowWeightDirectSlice


set_option autoImplicit false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation PauliBinary
open scoped Matrix Classical

private theorem cvqcPrivate2_word_add_self {I : Type*} (x : I → ZMod 2) : x + x = 0 := by
  funext i
  exact (by decide : ∀ z : ZMod 2, z + z = 0) (x i)

/-- For an accepted strict unpadded word, the shifted native read either
keeps exactly the recorded logical bit or fails the trap/inner check. -/
theorem decodeUnpaddedWord_lowWeight (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (e : Pad (Positions v)) (raw : Report v) (b : Bool)
    (hLow : (basis.flipSupport e).card < 3 ^ v)
    (hAccept : basis.decode v π ⟨0,0⟩ raw = some b) :
    basis.decode v π ⟨0,0⟩ (raw + basis.flipMask e) =
      if basis.undetectedFlip v π e then some b else none := by
  let p : Pad (Positions v) := ⟨0,0⟩
  have hp : basis.flipMask p = 0 := by cases basis <;> rfl
  have he : basis.flipMask (basis.translateKey e p) = basis.flipMask e := by
    cases basis <;> simp [p, MeasurementBasis.flipMask, MeasurementBasis.translateKey]
  have hRaw : useReportWord v raw ∈ strictUseMeasurementWords basis v π b := by
    have h := (strictUseMeasurementWords_iff basis v π p raw b).2 hAccept
    rwa [hp, show useReportWord v 0 = 0 from rfl, add_zero] at h
  have ht : useReportWord v (raw + basis.flipMask e) +
      useReportWord v (basis.flipMask (basis.translateKey e p)) = useReportWord v raw := by
    rw [he]
    change useReportWord v (raw + basis.flipMask e + basis.flipMask e) = _
    rw [add_assoc, cvqcPrivate2_word_add_self, add_zero]
  have hTr := (strictUseMeasurementWords_iff basis v π (basis.translateKey e p) (raw + basis.flipMask e) b).1
    (ht.symm ▸ hRaw)
  exact basis.decode_lowWeight π e p (raw + basis.flipMask e) b hLow hTr

/-- The loaded direct-read circuit's actual accepted word is shifted by the
native Fourier Pauli, with decoded bit and trap decision exactly tracked. -/
theorem strictUseMeasurementWords_shifted_lowWeight (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (e : Pad (Positions v)) (w : Fin (3 * 7 ^ v) → ZMod 2) (b : Bool)
    (hLow : (basis.flipSupport e).card < 3 ^ v)
    (hAccept : w ∈ strictUseMeasurementWords basis v π b) :
    basis.decode v π ⟨0,0⟩ ((useReportWord v).symm (w + (directWordPad v basis e).1)) =
      if basis.undetectedFlip v π e then some b else none := by
  let raw := (useReportWord v).symm w
  have hAccept' : basis.decode v π ⟨0,0⟩ raw = some b := by
    simpa only [strictUseMeasurementWords, Finset.mem_filter, Finset.mem_univ, true_and, raw] using hAccept
  have hPad : (directWordPad v basis e).1 = useReportWord v (basis.flipMask e) := by cases basis <;> rfl
  have hWord : ((useReportWord v).symm (w + (directWordPad v basis e).1)) = raw + basis.flipMask e := by
    rw [hPad]
    have h : w + useReportWord v (basis.flipMask e) = useReportWord v (raw + basis.flipMask e) := by
      change w + useReportWord v (basis.flipMask e) =
        useReportWord v raw + useReportWord v (basis.flipMask e)
      rw [show useReportWord v raw = w from (useReportWord v).apply_symm_apply w]
    rw [h, Equiv.symm_apply_apply]
  rw [hWord]
  exact decodeUnpaddedWord_lowWeight v basis π e raw b hLow hAccept'

/-- The remaining scalar from an original zero-pad physical measurement.
It may depend on its raw word and basis but not on the logical input. -/
noncomputable def directUnpaddedScale (basis : MeasurementBasis) (v : ℕ) (raw : Report v) : ℂ :=
  match basis with
  | .x => xBranchScale v ⟨0,0⟩ raw
  | .z => zBranchScale v ⟨0,0⟩ raw

/-- The clear physical read from an encoded packet is a scalar times the
decoded logical projection, with zero amplitude on invalid codewords. -/
theorem unpaddedAmplitude_eq {A : Type*} (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (φ : Bool → A → ℂ) (raw : Report v) (a : A) :
    basis.amplitude (encodeWithTraps v φ) (raw ∘ π) a =
      (basis.decode v π ⟨0,0⟩ raw).elim 0 (fun b => directUnpaddedScale basis v raw * basis.logicalRead φ b a) := by
  have h := useBasisPad_amplitude v basis π (0,0) (encodeWithTraps v φ) raw a
  have hZero : padComponents (Positions v) (0,0) = (⟨0, 0⟩ : Pad (Positions v)) := rfl
  have hOrient : useBasisPad v basis (0,0) = (0,0) := by cases basis <;> rfl
  rw [hOrient, hZero] at h
  have hPhase : PauliBinary.sign (if basis = .x then (0 : Report v) ⬝ᵥ 0 else 0) = 1 := by
    split <;> simp
  rw [hPhase, one_mul] at h
  have hAux (ψ : Report v → A → ℂ) : encrypt π ⟨0,0⟩ ψ raw a = ψ (raw ∘ π) a := by
    simp [encrypt, rawZIndex]
  rw [hAux] at h
  rw [← h]
  cases basis with
  | x =>
    change fourier (encrypt π ⟨0,0⟩ (encodeWithTraps v φ)) raw a = _
    rw [decodeRawX_branch]
    simp only [MeasurementBasis.decode, directUnpaddedScale, MeasurementBasis.logicalRead]
    cases decodeRawX (strictDecX (Steane.checks v)) π ⟨0,0⟩ raw <;> rfl
  | z =>
    change encrypt π ⟨0,0⟩ (encodeWithTraps v φ) raw a = _
    rw [decodeRawZ_branch]
    simp only [MeasurementBasis.decode, directUnpaddedScale, MeasurementBasis.logicalRead, zBranchScale]
    cases decodeRawZ (strictDecZ (Steane.checks v)) π ⟨0,0⟩ raw <;> rfl

private theorem cvqcPrivate2_decodeUnpadded_clearTrap (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (r : Report v) (h : basis.decode v π ⟨0,0⟩ r ≠ none) :
    ∀ i, r (π (basis.trapSlot,i)) = 0 := by
  cases basis with
  | z =>
    have hz : zeroTraps (rawZIndex π ⟨0,0⟩ r) := by
      by_contra hn
      exact h (by simp [MeasurementBasis.decode, decodeRawZ, hn])
    intro i
    simpa only [zeroTraps, rawZIndex, add_zero, Function.comp_apply, MeasurementBasis.trapSlot] using hz i
  | x =>
    have hx : plusPart (rawXIndex π ⟨0,0⟩ r) = 0 := by
      by_contra hn
      exact h (by simp [MeasurementBasis.decode, decodeRawX, hn])
    intro i
    simpa only [rawXIndex, add_zero, Function.comp_apply, plusPart, Pi.zero_apply, MeasurementBasis.trapSlot] using
      congrFun hx i

/-- Any two nonzero strict decoded words related by a fixed Pauli flip
expose a support contained in the unchecked slots. The weight is arbitrary. -/
theorem shiftedUnpaddedWord_support_of_decode (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (e : Pad (Positions v)) (r : Report v)
    (h : basis.decode v π ⟨0,0⟩ r ≠ none)
    (hs : basis.decode v π ⟨0,0⟩ (r + basis.flipMask e) ≠ none) :
    (basis.flipSupport e).map π.symm.toEmbedding ⊆ basis.unchecked := by
  have h₁ := cvqcPrivate2_decodeUnpadded_clearTrap v basis π r h
  have h₂ := cvqcPrivate2_decodeUnpadded_clearTrap v basis π (r + basis.flipMask e) hs
  intro j hj
  obtain ⟨k,hk,hjk⟩ := Finset.mem_map.mp hj
  have hNonzero := (Finset.mem_filter.mp hk).2
  have hP : π j = k := by rw [← hjk]; exact π.apply_symm_apply k
  have hAvoid : j.1 ≠ basis.trapSlot := by
    intro ht
    have he : j = (basis.trapSlot,j.2) := Prod.ext ht rfl
    have hFlip := h₂ j.2
    rw [Pi.add_apply, h₁, zero_add, ← he, hP] at hFlip
    exact hNonzero hFlip
  simp [MeasurementBasis.unchecked, hAvoid]

/-- For the literal direct read of an encoded packet, a fault touching a
checked trap has zero amplitude on every compatible original raw word. -/
theorem physicalDirectRead_acceptedSlice_trap_zero {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (ψ : C → ℂ) (φ : Bool → A → ℂ)
    (hEncode : ∀ raw a, (P *ᵥ ψ) (raw,a) = encodeWithTraps v φ raw a)
    (w : Fin (3 * 7 ^ v) → ZMod 2) (b : Bool) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords basis v π b)
    (hTrap : ¬ (basis.flipSupport e).map π.symm.toEmbedding ⊆ basis.unchecked) (a : A) :
    (preparePhysicalDirectRead v basis π P *ᵥ ψ) (w + (directWordPad v basis e).1,a) = 0 := by
  let raw := (useReportWord v).symm w
  have hAccept : basis.decode v π ⟨0,0⟩ raw = some b := by
    simpa only [strictUseMeasurementWords, Finset.mem_filter, Finset.mem_univ, true_and, raw] using hW
  have hWord : (useReportWord v).symm (w + (directWordPad v basis e).1) = raw + basis.flipMask e := by
    apply (useReportWord v).injective
    rw [Equiv.apply_symm_apply]
    change w + (directWordPad v basis e).1 = useReportWord v raw + useReportWord v (basis.flipMask e)
    rw [(useReportWord v).apply_symm_apply w]
    cases basis <;> rfl
  have hReject : basis.decode v π ⟨0,0⟩ (raw + basis.flipMask e) = none := by
    by_contra h
    exact hTrap (shiftedUnpaddedWord_support_of_decode v basis π e raw
      (hAccept ▸ Option.some_ne_none b) h)
  rw [preparePhysicalDirectRead_apply]
  have hInput : (fun raw a => (P *ᵥ ψ) (raw,a)) = encodeWithTraps v φ :=
    funext fun raw => funext (hEncode raw)
  rw [hInput, hWord, unpaddedAmplitude_eq, hReject]
  rfl

/-- For the actual loaded X/Z matrix and its actual strict compatible word,
this native low-weight slice is exactly a scalar times the intended logical
projection or zero, with arbitrary residual quantum registers retained. -/
theorem physicalDirectRead_acceptedSlice_lowWeight {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (ψ : C → ℂ) (φ : Bool → A → ℂ)
    (hEncode : ∀ raw a, (P *ᵥ ψ) (raw,a) = encodeWithTraps v φ raw a)
    (w : Fin (3 * 7 ^ v) → ZMod 2) (b : Bool) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords basis v π b) (hLow : (basis.flipSupport e).card < 3 ^ v) (a : A) :
    let y := w + (directWordPad v basis e).1
    (preparePhysicalDirectRead v basis π P *ᵥ ψ) (y,a) =
      if basis.undetectedFlip v π e then
        directUnpaddedScale basis v ((useReportWord v).symm y) * basis.logicalRead φ b a
      else 0 := by
  dsimp only
  rw [preparePhysicalDirectRead_apply]
  have hInput : (fun raw a => (P *ᵥ ψ) (raw,a)) = encodeWithTraps v φ := funext fun raw => funext (hEncode raw)
  rw [hInput, unpaddedAmplitude_eq, strictUseMeasurementWords_shifted_lowWeight v basis π e w b hLow hW]
  split <;> rfl

private abbrev cvqcPrivate2_DirectWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2

/-- The X/Z orientation of the recovered packet is exactly the original
native Fourier label selected by the loaded suffix. -/
theorem nativeUseDirectFaultWord_eq (v : ℕ) (d : Fin 3)
    (q : (Fin ((NativeUseGroup.direct d).width v) → ZMod 2) ×
      (Fin ((NativeUseGroup.direct d).width v) → ZMod 2)) :
    (directWordPad v (nativeUseFaultBasis (.direct d) ()) (nativeUseFaultPacket v (.direct d) q ())).1 = q.1 := by
  let B := nativeUseFaultBasis (.direct d) ()
  let e := nativeUseFaultPacket v (.direct d) q ()
  have h : (directWordPad v B e).1 = useReportWord v (B.flipMask e) := by cases B <;> rfl
  rw [h]
  exact (congrArg (useReportWord v) (nativeUseDirectFault_flipMask v d q)).trans
    ((useReportWord v).apply_symm_apply q.1)

/-- The literal loaded trailing read preserves a clear encoded register
and implements the logical projector on its last wire, keeping every
remaining packet and reference coordinate. -/
theorem nativeLastRead_loadedSlice_lowWeight {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (φ : Qubits (n+1) → Ref → ℂ) (w : cvqcPrivate2_DirectWord v) (b : Bool) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords basis v π b) (hLow : (basis.flipSupport e).card < 3 ^ v)
    (a : RegisterBasis v n) (r : Ref) :
    let P := lastPacketPreparation v n Ref
    let y := w + (directWordPad v basis e).1
    let zero {k : ℕ} : RegisterKeys v k := fun _ => ⟨0,0⟩
    let ψ := fun x : RegisterBasis v (n+1) × Ref => encodeRegister v (n+1) (Equiv.refl _) zero φ x.1 x.2
    (preparePhysicalDirectRead v basis π P *ᵥ ψ) (y,(a,r)) =
      if basis.undetectedFlip v π e then
        directUnpaddedScale basis v ((useReportWord v).symm y) *
          encodeRegister v n (Equiv.refl _) zero (logicalReadLast basis b φ) a r
      else 0 := by
  dsimp only
  let P := lastPacketPreparation v n Ref
  let zero := fun _ : Fin (n+1) => (⟨0,0⟩ : Pad (Positions v))
  let ψ := fun x : RegisterBasis v (n+1) × Ref => encodeRegister v (n+1) (Equiv.refl _) zero φ x.1 x.2
  let τ (d : Bool) (s : RegisterBasis v n × Ref) :=
    encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun x t => φ (Fin.snoc x d) t) s.1 s.2
  have hInput (raw : Report v) (s : RegisterBasis v n × Ref) :
      (P *ᵥ ψ) (raw,s) = encodeWithTraps v τ raw s := by
    rw [show (P *ᵥ ψ) (raw,s) = encodeRegister v (n+1) (Equiv.refl _) zero φ (Fin.snoc s.1 raw) s.2 from
      lastPacketPreparation_apply v n _ raw s, encodeRegister_last_as_packet]
    simp only [encrypt, zero, zero_dotProduct, PauliBinary.sign_zero, one_mul, rawZIndex, add_zero,
      Equiv.coe_refl, Function.comp_id, τ]
  have hOutput : basis.logicalRead τ b (a,r) =
      encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalReadLast basis b φ) a r := by
    cases basis with
    | z => rfl
    | x =>
      unfold MeasurementBasis.logicalRead τ encodeRegister logicalReadLast
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro b _
      ring
  exact (physicalDirectRead_acceptedSlice_lowWeight v basis π P ψ τ hInput w b e hW hLow (a,r)).trans
    (by rw [hOutput])

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOutputFrameTransport


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Matrix Kronecker Classical

private theorem cvqcPrivate3_local_tensor_frame {A B : Type*} [Fintype A] [Fintype B]
    (P Q F : Matrix A A ℂ) (R S G : Matrix B B ℂ) (s t : ZMod 2)
    (hP : P = PauliBinary.sign s • (Q * Fᴴ)) (hR : R = PauliBinary.sign t • (S * Gᴴ)) :
    P ⊗ₖ R = PauliBinary.sign (s+t) • ((Q ⊗ₖ S) * (F ⊗ₖ G)ᴴ) := by
  rw [hP, hR, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    PauliBinary.sign_add, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

private theorem cvqcPrivate3_local_identity_frame {A : Type*} [Fintype A] [DecidableEq A] (M : Matrix A A ℂ) :
    M = PauliBinary.sign 0 • (M * (1 : Matrix A A ℂ)ᴴ) := by
  simp only [PauliBinary.sign_zero, one_smul, Matrix.conjTranspose_one, Matrix.mul_one]

/-- Apply decoded frames to the working and retired packet banks and
absorb them into the original physical pads up to one scalar sign.
All unopened resources and arbitrary workspace retain their operators. -/
theorem packetBanks_absorbLogicalFrames {A B I J : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq J]
    {v : ℕ} (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) (q : J → Pad (Positions v))
    (f : I → Bool × Bool) (g : J → Bool × Bool) (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    let P := packetBankPadMatrix π p
    let Q := packetBankPadMatrix π q
    let F := packetBankPadMatrix (v := v) (Equiv.refl _) (fun i => ⟨dataMask (f i).1,dataMask (f i).2⟩)
    let G := packetBankPadMatrix (v := v) (Equiv.refl _) (fun j => ⟨dataMask (g j).1,dataMask (g j).2⟩)
    let P' := packetBankPadMatrix π (fun i => absorbLogicalFrame π (p i) (f i).1 (f i).2)
    let Q' := packetBankPadMatrix π (fun j => absorbLogicalFrame π (q j) (g j).1 (g j).2)
    let sp := ∑ i, (p i).z ⬝ᵥ logicalPhysicalMask π (f i).1
    let sq := ∑ j, (q j).z ⬝ᵥ logicalPhysicalMask π (g j).1
    P ⊗ₖ (X ⊗ₖ (Q ⊗ₖ Y)) =
      PauliBinary.sign (sp+sq) •
        ((P' ⊗ₖ (X ⊗ₖ (Q' ⊗ₖ Y))) * (F ⊗ₖ ((1 : Matrix A A ℂ) ⊗ₖ (G ⊗ₖ (1 : Matrix B B ℂ))))ᴴ) := by
  dsimp only
  have hp := packetBankPadMatrix_absorbLogicalFrame π p f
  have hq := packetBankPadMatrix_absorbLogicalFrame π q g
  have hY := cvqcPrivate3_local_identity_frame Y
  have hX := cvqcPrivate3_local_identity_frame X
  have H₁ := cvqcPrivate3_local_tensor_frame _ _ _ _ _ _ _ _ hq hY
  have H₂ := cvqcPrivate3_local_tensor_frame _ _ _ _ _ _ _ _ hX H₁
  have H₃ := cvqcPrivate3_local_tensor_frame _ _ _ _ _ _ _ _ hp H₂
  simpa only [zero_add, add_zero] using H₃

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedPadTransport


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate4_Word (m : ℕ) := Fin m → ZMod 2

/-- Moving a physical cut to its actual global input and output positions
transports the two packet pad operators by the same position changes. -/
theorem nativePadTransport_place {m : ℕ} {A C D B : Type*}
    [Fintype A] [Fintype C] [Fintype D] [Fintype B]
    (W U : Matrix (cvqcPrivate4_Word m × A) C ℂ) (P₀ : Matrix C C ℂ) (P₁ : Matrix A A ℂ)
    (p : cvqcPrivate4_Word m × cvqcPrivate4_Word m) (s : ZMod 2) (src : D ≃ C) (dst : B ≃ A)
    (h : W * P₀ = PauliBinary.sign s • ((wordPadMatrix p ⊗ₖ P₁) * U)) :
    let row := (Equiv.refl (cvqcPrivate4_Word m)).prodCongr dst
    W.submatrix row src * P₀.submatrix src src =
      PauliBinary.sign s • ((wordPadMatrix p ⊗ₖ P₁.submatrix dst dst) * U.submatrix row src) := by
  dsimp only
  let row := (Equiv.refl (cvqcPrivate4_Word m)).prodCongr dst
  change W.submatrix row src * P₀.submatrix src src =
    PauliBinary.sign s • ((wordPadMatrix p ⊗ₖ P₁.submatrix dst dst) * U.submatrix row src)
  have hEntry : (wordPadMatrix p ⊗ₖ P₁).submatrix row row =
      wordPadMatrix p ⊗ₖ P₁.submatrix dst dst := rfl
  calc
    _ = (W * P₀).submatrix row src := Matrix.submatrix_mul_equiv W P₀ row src src
    _ = PauliBinary.sign s • (((wordPadMatrix p ⊗ₖ P₁) * U).submatrix row src) := by
      rw [h]
      rfl
    _ = _ := by rw [← Matrix.submatrix_mul_equiv (wordPadMatrix p ⊗ₖ P₁) U row row src, hEntry]

/-- Fold a group's fixed decoded correction into the physical output pad.
The measured word and its strict acceptance predicate retain their original
coordinates, and the only additional factor is a global Pauli sign. -/
theorem nativePadTransport_absorbOutput {m : ℕ} {A C : Type*}
    [Fintype A] [Fintype C]
    (W U : Matrix (cvqcPrivate4_Word m × A) C ℂ) (P₀ : Matrix C C ℂ)
    (Praw P₁ F : Matrix A A ℂ) (p : cvqcPrivate4_Word m × cvqcPrivate4_Word m) (s t : ZMod 2)
    (hW : W * P₀ = PauliBinary.sign s • ((wordPadMatrix p ⊗ₖ Praw) * U))
    (hF : Praw = PauliBinary.sign t • (P₁ * Fᴴ)) :
    W * P₀ = PauliBinary.sign (s+t) • ((wordPadMatrix p ⊗ₖ P₁) *
      (((1 : Matrix (cvqcPrivate4_Word m) (cvqcPrivate4_Word m) ℂ) ⊗ₖ Fᴴ) * U)) := by
  rw [hW, hF, Matrix.kronecker_smul, Matrix.smul_mul, smul_smul, PauliBinary.sign_add,
    ← Matrix.mul_assoc (wordPadMatrix p ⊗ₖ P₁), ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- An independent prelude key update can be inserted immediately before the
clear and physical read preparation, carrying arbitrary reference states. -/
theorem nativePadTransport_prepend {m : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (W U : Matrix (cvqcPrivate4_Word m × A) C ℂ) (V Pbefore P₀ : Matrix C C ℂ) (P₁ : Matrix A A ℂ)
    (p : cvqcPrivate4_Word m × cvqcPrivate4_Word m) (s : ZMod 2)
    (hPrelude : V * Pbefore = P₀ * V)
    (hLoaded : W * P₀ = PauliBinary.sign s • ((wordPadMatrix p ⊗ₖ P₁) * U)) :
    (W * V) * Pbefore = PauliBinary.sign s • ((wordPadMatrix p ⊗ₖ P₁) * (U * V)) := by
  rw [Matrix.mul_assoc, hPrelude, ← Matrix.mul_assoc, hLoaded, Matrix.smul_mul, Matrix.mul_assoc]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedPrelude


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Matrix Kronecker Classical

private theorem cvqcPrivate5_rowPermutation_eq {A : Type*} [Fintype A] [DecidableEq A]
    (e : Equiv.Perm A) :
    (1 : Matrix A A ℂ).submatrix e id = e.permMatrix ℂ := by
  apply Matrix.mulVec_injective
  funext φ
  change ((1 : Matrix A A ℂ).submatrix e (Equiv.refl A)) *ᵥ φ = _
  rw [Matrix.submatrix_mulVec_equiv, Matrix.one_mulVec, Matrix.permMatrix_mulVec]
  rfl

private theorem cvqcPrivate5_permMatrix_tensor_identity {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : Equiv.Perm A) :
    Equiv.Perm.permMatrix ℂ (e.prodCongr (Equiv.refl B)) =
      e.permMatrix ℂ ⊗ₖ (1 : Matrix B B ℂ) := by
  rw [← cvqcPrivate5_rowPermutation_eq, ← cvqcPrivate5_rowPermutation_eq]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, id_eq, Prod.mk.injEq]
  by_cases ha : e a = c <;> by_cases hb : b = d <;> simp [ha,hb]

private theorem cvqcPrivate5_nativeCNOTAtEquiv_permMatrix {v n : ℕ} (sel : Fin 2 ↪ Fin n) :
    (nativeCNOTAtEquiv (v := v) sel).permMatrix ℂ = nativeCNOTAtMatrix sel :=
  (cvqcPrivate5_rowPermutation_eq (nativeCNOTAtEquiv sel)).symm

private theorem cvqcPrivate5_physicalProdPrelude_pad_transport {A : Type*} [Fintype A] [DecidableEq A] {v n : ℕ}
    (left right : Fin 2 ↪ Fin n) (π : Equiv.Perm (Positions v)) (p : RegisterKeys v n) (T : Matrix A A ℂ) :
    let S := (nativeCNOTAtMatrix (v := v) right * nativeCNOTAtMatrix (v := v) left) ⊗ₖ (1 : Matrix A A ℂ)
    S * (packetBankPadMatrix π p ⊗ₖ T) =
      (packetBankPadMatrix π (registerCNOTKeys right (registerCNOTKeys left p)) ⊗ₖ T) * S := by
  dsimp only
  have hS : (nativeCNOTAtMatrix (v := v) right * nativeCNOTAtMatrix (v := v) left) ⊗ₖ (1 : Matrix A A ℂ) =
      (nativeCNOTAtMatrix (v := v) right ⊗ₖ (1 : Matrix A A ℂ)) *
        (nativeCNOTAtMatrix (v := v) left ⊗ₖ (1 : Matrix A A ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hS, Matrix.mul_assoc, nativeCNOTAt_padMatrix_transport_tensor, ← Matrix.mul_assoc,
    nativeCNOTAt_padMatrix_transport_tensor, Matrix.mul_assoc]

/-- The literal placed prelude, in the same source basis as the impending
native read, acts on the ciphertext before its fresh resource is loaded. -/
noncomputable def nativeUseCutPreludeMatrix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) :
    Matrix (NativeUseRegister v split tr s.castSucc Ref) (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  (nativeUseCutPrelude v split tr s Ref).permMatrix ℂ

/-- Physical matrix pad immediately after the prescribed prelude gates,
with the original unopened resources and retired packet pad banks intact. -/
noncomputable def nativeUsePostPreludePadMatrix {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10)
    (T : Matrix Ref Ref ℂ) :
    Matrix (NativeUseRegister v split tr s.castSucc Ref) (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  let k := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (nativeUseLayerGroup s)
  let work := fun j : Fin (nativeUseWorkingCount s.castSucc) => k (useWire (Fin.ofNat 6 j.val))
  packetBankPadMatrix π work ⊗ₖ
    (nativeUseResourceTailPadMatrix v split tr π p s (10-(s : ℕ)) ⊗ₖ
      (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b s.castSucc) ⊗ₖ T))

private theorem cvqcPrivate5_sixWireKeys_eq_active {v : ℕ} (k : NativeUseKeys v) :
    (fun j : Fin 6 => k (useWire (Fin.ofNat 6 j.val))) = activeUseKeys (le_refl 6) k := by
  funext j
  have he : Fin.ofNat 6 j.val = Fin.castLE (le_refl 6) j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  exact congrArg (k ∘ useWire) he

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original boundary pad passes through each of the actual prelude
gates and yields exactly the verifier keys at the raw read. -/
theorem nativeUseCutPreludeMatrix_pad_transport {Ref : Type*}
    [Fintype Ref] [DecidableEq Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10)
    (T : Matrix Ref Ref ℂ) :
    let S := nativeUseCutPreludeMatrix (Ref := Ref) v split tr s
    let Q₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
    let Q₁ := nativeUsePostPreludePadMatrix v split tr π p b s T
    S * Q₀ = Q₁ * S := by
  let K := nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p)
  have hKey := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
  dsimp only [nativeUseBoundaryPadMatrix, nativeUsePostPreludePadMatrix]
  rw [hKey]
  fin_cases s <;> dsimp only
  · let L := useAddressPair (0 : Fin 6) 3 (by decide)
    let R := useAddressPair (1 : Fin 6) 4 (by decide)
    let A := activeUseKeys (n := 6) (le_refl 6) (K 0)
    let Y := nativeUseResourceTailPadMatrix v split tr π p 0 10 ⊗ₖ
      (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 0) ⊗ₖ T)
    let V := nativeUseCutPreludeMatrix (Ref := Ref) v split tr 0
    have hOrd : nativeUseCutPrelude v split tr 0 Ref =
        ((nativeCNOTAtEquiv (v := v) R).trans (nativeCNOTAtEquiv (v := v) L)).prodCongr (Equiv.refl _) := rfl
    have hM (e f : Equiv.Perm (RegisterBasis v 6)) :
        Equiv.Perm.permMatrix ℂ (e.trans f) = e.permMatrix ℂ * f.permMatrix ℂ :=
      Matrix.permMatrix_mul f e
    have hV : V = (nativeCNOTAtMatrix (v := v) R * nativeCNOTAtMatrix (v := v) L) ⊗ₖ
        (1 : Matrix _ _ ℂ) := by
      dsimp only [V, nativeUseCutPreludeMatrix]
      rw [hOrd, cvqcPrivate5_permMatrix_tensor_identity, hM, cvqcPrivate5_nativeCNOTAtEquiv_permMatrix, cvqcPrivate5_nativeCNOTAtEquiv_permMatrix]
    have he₁ : (fun j : Fin 6 => K 0 (useWire (Fin.ofNat 6 j.val))) = A := cvqcPrivate5_sixWireKeys_eq_active _
    have he₂ : (fun j : Fin 6 => nativeUsePreludeKeys 0 (K 0) (useWire (Fin.ofNat 6 j.val))) =
        registerCNOTKeys R (registerCNOTKeys L A) := by
      rw [cvqcPrivate5_sixWireKeys_eq_active]
      change activeUseKeys (le_refl 6) (useCNOTKeys 1 4 (by decide) (useCNOTKeys 0 3 (by decide) (K 0))) = _
      have hR := activeUseKeys_cnot (le_refl 6) (1 : Fin 6) 4 (by decide) (useCNOTKeys 0 3 (by decide) (K 0))
      have hL := activeUseKeys_cnot (le_refl 6) (0 : Fin 6) 3 (by decide) (K 0)
      refine hR.trans ?_
      exact congrArg (registerCNOTKeys R) hL
    let U := RegisterBasis v 6 × (NativeUseResourceTail v split tr 0 10 ×
      (RegisterBasis v (nativeUseLowerCount 0) × Ref))
    let Vflat : Matrix U U ℂ := V
    have hvflat : Vflat = (nativeCNOTAtMatrix (v := v) R * nativeCNOTAtMatrix (v := v) L) ⊗ₖ
        (1 : Matrix _ _ ℂ) := hV
    change Vflat * (packetBankPadMatrix π (fun j : Fin 6 => K 0 (useWire (Fin.ofNat 6 j.val))) ⊗ₖ Y) =
      (packetBankPadMatrix π (fun j : Fin 6 => nativeUsePreludeKeys 0 (K 0) (useWire (Fin.ofNat 6 j.val))) ⊗ₖ Y) * Vflat
    rw [he₁, he₂, hvflat]
    exact cvqcPrivate5_physicalProdPrelude_pad_transport L R π A Y
  · let C := useAddressPair (5 : Fin 6) 2 (by decide)
    let A := activeUseKeys (n := 6) (le_refl 6) (K 1)
    let Y := nativeUseResourceTailPadMatrix v split tr π p 1 9 ⊗ₖ
      (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 1) ⊗ₖ T)
    let V := nativeUseCutPreludeMatrix (Ref := Ref) v split tr 1
    have hOrd : nativeUseCutPrelude v split tr 1 Ref =
        (nativeCNOTAtEquiv (v := v) C).prodCongr (Equiv.refl _) := rfl
    have hV : V = nativeCNOTAtMatrix (v := v) C ⊗ₖ (1 : Matrix _ _ ℂ) := by
      dsimp only [V, nativeUseCutPreludeMatrix]
      rw [hOrd, cvqcPrivate5_permMatrix_tensor_identity, cvqcPrivate5_nativeCNOTAtEquiv_permMatrix]
    have he₁ : (fun j : Fin 6 => K 1 (useWire (Fin.ofNat 6 j.val))) = A := cvqcPrivate5_sixWireKeys_eq_active _
    have he₂ : (fun j : Fin 6 => nativeUsePreludeKeys 1 (K 1) (useWire (Fin.ofNat 6 j.val))) =
        registerCNOTKeys C A := by
      rw [cvqcPrivate5_sixWireKeys_eq_active]
      exact activeUseKeys_cnot (le_refl 6) (5 : Fin 6) 2 (by decide) (K 1)
    let U := RegisterBasis v 6 × (NativeUseResourceTail v split tr 1 9 ×
      (RegisterBasis v (nativeUseLowerCount 1) × Ref))
    let Vflat : Matrix U U ℂ := V
    have hvflat : Vflat = nativeCNOTAtMatrix (v := v) C ⊗ₖ
        (1 : Matrix _ _ ℂ) := hV
    change Vflat * (packetBankPadMatrix π (fun j : Fin 6 => K 1 (useWire (Fin.ofNat 6 j.val))) ⊗ₖ Y) =
      (packetBankPadMatrix π (fun j : Fin 6 => nativeUsePreludeKeys 1 (K 1) (useWire (Fin.ofNat 6 j.val))) ⊗ₖ Y) * Vflat
    rw [he₁, he₂, hvflat]
    exact nativeCNOTAt_padMatrix_transport_tensor C π A Y
  all_goals
    change Equiv.Perm.permMatrix ℂ (Equiv.refl _) * _ = _ * Equiv.Perm.permMatrix ℂ (Equiv.refl _)
    rw [Matrix.permMatrix_refl, Matrix.one_mul, Matrix.mul_one]
    rfl

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerPadFocus


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate6_Others (k : Fin (14*10)) := {j : Fin 14 // j ≠ (nativeUseLayerAddress k).1}

/-- Every spectator invocation carries its existing boundary pad,
independently of the currently addressed invocation and private workspace. -/
noncomputable def nativeUseLayerSpectatorPadMatrix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) :
    Matrix (NativeUseLayerSpectators v split tr k Ref) (NativeUseLayerSpectators v split tr k Ref) ℂ :=
  let Q := fun i => nativeUseBoundaryPadMatrix v split tr π (p i) (b i) (nativeUseLayerStage k i)
    (1 : Matrix Unit Unit ℂ)
  (Matrix.of fun x y => ∏ j : cvqcPrivate6_Others k, Q j.1 (x j) (y j)) ⊗ₖ (1 : Matrix Ref Ref ℂ)

private theorem cvqcPrivate6_nativeUseBoundaryPadMatrix_cast {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : OriginalUsePads v) (b : UseDecodedRecord) {s t : Fin 11} (h : s = t)
    (a c : NativeUseRegister v split tr s Unit) :
    let E := Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) h)
    nativeUseBoundaryPadMatrix v split tr π p b s (1 : Matrix Unit Unit ℂ) a c =
      nativeUseBoundaryPadMatrix v split tr π p b t (1 : Matrix Unit Unit ℂ) (E a) (E c) := by
  subst t
  rfl

private theorem cvqcPrivate6_nativeUseLayerOriginalPadMatrix_focus {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (n : ℕ) (s : Fin 11)
    (hs : nativeUseLayerStage n (nativeUseLayerAddress k).1 = s)
    (ho : ∀ j : cvqcPrivate6_Others k, nativeUseLayerStage n j.1 = nativeUseLayerStage k j.1)
    (E : NativeUseLayerRegister v split tr n Ref ≃
      NativeUseRegister v split tr s (NativeUseLayerSpectators v split tr k Ref))
    (he : ∀ a, let i := (nativeUseLayerAddress k).1
      let focus := (Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) hs)) (a.1 i)
      let spectators := fun j : cvqcPrivate6_Others k =>
        (Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) (ho j))) (a.1 j.1)
      E a = (focus.1,focus.2.1,focus.2.2.1,spectators,a.2)) :
    let i := (nativeUseLayerAddress k).1
    let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
    nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b n =
      (nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s T).submatrix E E := by
  dsimp only
  let i := (nativeUseLayerAddress k).1
  let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
  ext a c
  let qa (j : Fin 14) := nativeUseBoundaryPadMatrix v split tr π (p j) (b j) (nativeUseLayerStage n j)
    (1 : Matrix Unit Unit ℂ) (a.1 j) (c.1 j)
  let sa := (Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) hs)) (a.1 i)
  let sc := (Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) hs)) (c.1 i)
  let ra := fun j : cvqcPrivate6_Others k => (Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) (ho j))) (a.1 j.1)
  let rc := fun j : cvqcPrivate6_Others k => (Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) (ho j))) (c.1 j.1)
  change (∏ j, qa j) * (1 : Matrix Ref Ref ℂ) a.2 c.2 =
    nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s T (E a) (E c)
  have ha : E a = (sa.1,sa.2.1,sa.2.2.1,ra,a.2) := he a
  have hc : E c = (sc.1,sc.2.1,sc.2.2.1,rc,c.2) := he c
  rw [ha,hc]
  have hProd : (∏ j, qa j) = qa i * ∏ j : cvqcPrivate6_Others k, qa j.1 := by
    rw [← Finset.mul_prod_erase Finset.univ qa (Finset.mem_univ i)]
    rw [Finset.prod_subtype (p := fun j => j ≠ i) (Finset.univ.erase i) (fun _ => by simp [i]) qa]
  rw [hProd]
  have hA : qa i = nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s (1 : Matrix Unit Unit ℂ) sa sc :=
    cvqcPrivate6_nativeUseBoundaryPadMatrix_cast split tr π (p i) (b i) hs (a.1 i) (c.1 i)
  have hR (j : cvqcPrivate6_Others k) : qa j.1 = nativeUseBoundaryPadMatrix v split tr π (p j.1) (b j.1)
      (nativeUseLayerStage k j.1) (1 : Matrix Unit Unit ℂ) (ra j) (rc j) :=
    cvqcPrivate6_nativeUseBoundaryPadMatrix_cast split tr π (p j.1) (b j.1) (ho j) (a.1 j.1) (c.1 j.1)
  rw [hA]
  simp only [T, nativeUseLayerSpectatorPadMatrix, nativeUseBoundaryPadMatrix, Matrix.kroneckerMap_apply,
    Matrix.of_apply]
  simp_rw [hR]
  have hUnit : sa.2.2.2 = sc.2.2.2 := Subsingleton.elim _ _
  simp only [nativeUseBoundaryPadMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply, hUnit, if_true, mul_one]
  ring

/-- At the input of a global cut, all original pads factor through the actual
addressed invocation and the thirteen unchanged spectator registers. -/
theorem nativeUseLayerOriginalPadMatrix_focus_before {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2.castSucc
    let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
    let E := nativeUseLayerInputEquiv v split tr Ref k
    nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b k =
      (nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s T).submatrix E E :=
  cvqcPrivate6_nativeUseLayerOriginalPadMatrix_focus v split tr π p b k k _ (nativeUseLayerStage_before k)
    (fun _ => rfl) (nativeUseLayerInputEquiv v split tr Ref k) (fun _ => rfl)

/-- At the output of a global cut, only the addressed pad table advances.
The same thirteen spectator pad factors remain in the same placed basis. -/
theorem nativeUseLayerOriginalPadMatrix_focus_after {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2.succ
    let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
    let E := nativeUseLayerOutputEquiv v split tr Ref k
    nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b (k.val+1) =
      (nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s T).submatrix E E :=
  cvqcPrivate6_nativeUseLayerOriginalPadMatrix_focus v split tr π p b k (k.val+1) _ (nativeUseLayerStage_after k)
    (fun j => nativeUseLayerStage_other k j.1 j.2) (nativeUseLayerOutputEquiv v split tr Ref k) (fun _ => rfl)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLowWeightBellSlice


set_option autoImplicit false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate7_BellWord (v n : ℕ) := Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

/-- The bit-flip words for independent post-CNOT X/Z packet faults. -/
def bellPacketFaultWord (v n : ℕ) (e f : Fin n → Pad (Positions v)) : cvqcPrivate7_BellWord v n :=
  packBellWords v n (fun i => ((MeasurementBasis.x).flipMask (e i), (MeasurementBasis.z).flipMask (f i)))

private theorem cvqcPrivate7_bellPacketFaultWord_unpack (v n : ℕ) (e f : Fin n → Pad (Positions v))
    (w : cvqcPrivate7_BellWord v n) :
    (packBellWords v n).symm (w + bellPacketFaultWord v n e f) =
      (packBellWords v n).symm w +
        fun i => ((MeasurementBasis.x).flipMask (e i), (MeasurementBasis.z).flipMask (f i)) := by
  apply (packBellWords v n).injective
  rw [Equiv.apply_symm_apply, packBellWords_add, Equiv.apply_symm_apply]
  rfl

/-- The native H Fourier flip coordinate is exactly the two recovered
measured packet flips in their original positions. -/
theorem nativeUseHadamardFaultWord_eq (v : ℕ) (h : Fin 4)
    (q : cvqcPrivate7_BellWord v 1 × cvqcPrivate7_BellWord v 1) :
    bellPacketFaultWord v 1 (fun _ => nativeUseFaultPacket v (.hadamard h) q false)
      (fun _ => nativeUseFaultPacket v (.hadamard h) q true) = q.1 := by
  apply (packBellWords v 1).symm.injective
  unfold bellPacketFaultWord
  rw [Equiv.symm_apply_apply]
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact Prod.ext (nativeUseHadamardFault_flipMask v h q false) (nativeUseHadamardFault_flipMask v h q true)

/-- The native controlled Fourier flip coordinate is precisely the table of
the sixteen packet flips across both Bell layers. -/
theorem nativeUseControlledFaultWord_eq (v : ℕ) (c : Fin 3)
    (q : cvqcPrivate7_BellWord v 8 × cvqcPrivate7_BellWord v 8) :
    bellPacketFaultWord v 8 (fun i => nativeUseFaultPacket v (.controlled c) q (i,false))
      (fun i => nativeUseFaultPacket v (.controlled c) q (i,true)) = q.1 := by
  apply (packBellWords v 8).symm.injective
  unfold bellPacketFaultWord
  rw [Equiv.symm_apply_apply]
  funext i
  exact Prod.ext (nativeUseControlledFault_flipMask v c q i false)
    (nativeUseControlledFault_flipMask v c q i true)

private theorem cvqcPrivate7_decodeUnpaddedBell_eq (v : ℕ) (π : Equiv.Perm (Positions v))
    (r : BellRecord v) (b : BellLabel) :
    decodeBell v π ⟨0,0⟩ ⟨0,0⟩ r = some b ↔
      (MeasurementBasis.x).decode v π ⟨0,0⟩ r.1 = some b.1 ∧
        (MeasurementBasis.z).decode v π ⟨0,0⟩ r.2 = some b.2 := by
  rcases b with ⟨x,z⟩
  have hz : cnotPadUpdate (⟨0,0⟩ : Pad (Positions v)) ⟨0,0⟩ =
      (⟨0,0⟩,⟨0,0⟩) := by simp [cnotPadUpdate]
  unfold decodeBell MeasurementBasis.decode
  rw [hz]
  cases decodeRawX (strictDecX (Steane.checks v)) π ⟨0,0⟩ r.1 <;>
    cases decodeRawZ (strictDecZ (Steane.checks v)) π ⟨0,0⟩ r.2 <;> simp

/-- A strict unpadded Bell table under packetwise low-weight faults keeps its
entire original decoded table exactly when all local trap checks pass. -/
theorem strictBellWords_shifted_lowWeight (v n : ℕ) (π : Equiv.Perm (Positions v))
    (e f : Fin n → Pad (Positions v)) (w : cvqcPrivate7_BellWord v n) (b : Fin n → BellLabel)
    (he : ∀ i, ((MeasurementBasis.x).flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, ((MeasurementBasis.z).flipSupport (f i)).card < 3 ^ v)
    (hW : w ∈ strictBellWords v n π b) :
    decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        ((packBellWords v n).symm (w + bellPacketFaultWord v n e f)) =
      if bellPairHistoryPasses v n π e f then some b else none := by
  let r := (packBellWords v n).symm w
  let a : Fin n → BellRecord v := fun i => ((MeasurementBasis.x).flipMask (e i), (MeasurementBasis.z).flipMask (f i))
  have hW' (i : Fin n) :
      (MeasurementBasis.x).decode v π ⟨0,0⟩ (r i).1 = some (b i).1 ∧
        (MeasurementBasis.z).decode v π ⟨0,0⟩ (r i).2 = some (b i).2 := by
    have h := hW
    simp only [strictBellWords, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h i
  rw [cvqcPrivate7_bellPacketFaultWord_unpack]
  have hX (i : Fin n) :
      (MeasurementBasis.x).decode v π ⟨0,0⟩ ((r + a) i).1 =
        if (MeasurementBasis.x).undetectedFlip v π (e i) then some (b i).1 else none :=
    decodeUnpaddedWord_lowWeight v .x π (e i) (r i).1 (b i).1 (he i) (hW' i).1
  have hZ (i : Fin n) :
      (MeasurementBasis.z).decode v π ⟨0,0⟩ ((r + a) i).2 =
        if (MeasurementBasis.z).undetectedFlip v π (f i) then some (b i).2 else none :=
    decodeUnpaddedWord_lowWeight v .z π (f i) (r i).2 (b i).2 (hf i) (hW' i).2
  let D := decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (r + a)
  change D = _
  by_cases h : bellPairHistoryPasses v n π e f
  · rw [if_pos h]
    apply (decodeBellPairs_eq_some v n π _ _ _ _).2
    intro i
    exact (cvqcPrivate7_decodeUnpaddedBell_eq v π _ _).2 ⟨(hX i).trans (if_pos (h i).1), (hZ i).trans (if_pos (h i).2)⟩
  · rw [if_neg h]
    cases hd : D with
    | none => rfl
    | some c =>
      exfalso
      apply h
      intro i
      have hi := (decodeBellPairs_eq_some v n π _ _ _ c).1 hd i
      have hc := (cvqcPrivate7_decodeUnpaddedBell_eq v π _ _).1 hi
      rw [hX, hZ] at hc
      rcases hc with ⟨hx,hz⟩
      constructor
      · by_contra hn
        rw [if_neg hn] at hx
        cases hx
      · by_contra hn
        rw [if_neg hn] at hz
        cases hz

private theorem cvqcPrivate7_measureRawPairs_unpadded {A : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (φ : (Fin n → BellLabel) → A → ℂ) (raw : Fin n → BellRecord v) (a : A) :
    measureRawPairs v n (encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ)
      (fun i => ((raw i).1 ∘ π, (raw i).2 ∘ π)) a =
    measureRawPairs v n (encodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ) raw a := by
  let p : Fin n → Pad (Positions v) := fun _ => ⟨0,0⟩
  let ψ := encodeBellPairs v n (Equiv.refl _) p p φ
  have h := measureRawPairs_orientedPads v n π p p ψ raw a
  rw [encryptBellPackets_encode] at h
  have hC (i : Fin n) : cnotPadUpdate (p i) (p i) = (⟨0,0⟩,⟨0,0⟩) := by
    simp [p, cnotPadUpdate]
  have hReports : orientBellReports π p p raw = fun i => ((raw i).1 ∘ π, (raw i).2 ∘ π) := by
    funext i
    simp only [orientBellReports, hC, rawXIndex, rawZIndex, add_zero]
  simp only [hC, dotProduct_zero, zero_dotProduct, PauliBinary.sign_zero, mul_one, Finset.prod_const_one,
    one_mul, hReports] at h
  exact h.symm

/-- On the initialized encoded slice the literal loaded Bell read gives the
ideal logical Bell projection times a raw-record scalar independent of data
and reference, or the zero amplitude when a low-weight packet check fails. -/
theorem physicalBellRead_acceptedSlice_lowWeight {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ) (ψ : C → ℂ)
    (φ : (Fin n → BellLabel) → A → ℂ)
    (hEncode : ∀ raw a, (P *ᵥ ψ) (raw,a) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ raw a)
    (w : cvqcPrivate7_BellWord v n) (b : Fin n → BellLabel) (e f : Fin n → Pad (Positions v))
    (hW : w ∈ strictBellWords v n π b)
    (he : ∀ i, ((MeasurementBasis.x).flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, ((MeasurementBasis.z).flipSupport (f i)).card < 3 ^ v) (a : A) :
    let y := w + bellPacketFaultWord v n e f
    let raw := (packBellWords v n).symm y
    (preparePhysicalBellRead v n π P *ᵥ ψ) (y,a) =
      if bellPairHistoryPasses v n π e f then
        (∏ i, bellScale v ⟨0,0⟩ ⟨0,0⟩ (raw i)) * logicalBellPairs n φ b a
      else 0 := by
  dsimp only
  rw [preparePhysicalBellRead_apply]
  have hInput : (fun raw a => (P *ᵥ ψ) (raw,a)) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ :=
    funext fun raw => funext (hEncode raw)
  rw [hInput, cvqcPrivate7_measureRawPairs_unpadded]
  have hd := strictBellWords_shifted_lowWeight v n π e f w b he hf hW
  by_cases h : bellPairHistoryPasses v n π e f
  · rw [if_pos h] at hd ⊢
    exact parallelEncryptedBell_branch v n π _ _ φ _ b hd a
  · rw [if_neg h] at hd ⊢
    exact measureRawPairs_reject_zero v n π _ _ φ _ a hd

/-- A surviving shifted Bell table enforces the checked trap-support
restriction at every constituent packet, at arbitrary fault weight. -/
theorem strictBellWords_shifted_support (v n : ℕ) (π : Equiv.Perm (Positions v))
    (e f : Fin n → Pad (Positions v)) (w : cvqcPrivate7_BellWord v n) (b : Fin n → BellLabel)
    (hW : w ∈ strictBellWords v n π b)
    (hAccept : decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      ((packBellWords v n).symm (w + bellPacketFaultWord v n e f)) ≠ none) :
    ∀ i, ((MeasurementBasis.x).flipSupport (e i)).map π.symm.toEmbedding ⊆ (MeasurementBasis.x).unchecked ∧
      ((MeasurementBasis.z).flipSupport (f i)).map π.symm.toEmbedding ⊆ (MeasurementBasis.z).unchecked := by
  let r := (packBellWords v n).symm w
  let a : Fin n → BellRecord v := fun i => ((MeasurementBasis.x).flipMask (e i), (MeasurementBasis.z).flipMask (f i))
  rw [cvqcPrivate7_bellPacketFaultWord_unpack] at hAccept
  change decodeBellPairs v n π _ _ (r+a) ≠ none at hAccept
  cases hDec : decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (r+a) with
  | none => exact False.elim (hAccept hDec)
  | some label =>
    intro i
    simp only [strictBellWords, Finset.mem_filter, Finset.mem_univ, true_and] at hW
    have h := (cvqcPrivate7_decodeUnpaddedBell_eq v π _ _).1 ((decodeBellPairs_eq_some v n π _ _ _ _).1 hDec i)
    constructor
    · apply shiftedUnpaddedWord_support_of_decode v .x π (e i) (r i).1
      · rw [(hW i).1]; exact Option.some_ne_none _
      · change (MeasurementBasis.x).decode v π ⟨0,0⟩ ((r+a) i).1 ≠ none
        rw [h.1]; exact Option.some_ne_none _
    · apply shiftedUnpaddedWord_support_of_decode v .z π (f i) (r i).2
      · rw [(hW i).2]; exact Option.some_ne_none _
      · change (MeasurementBasis.z).decode v π ⟨0,0⟩ ((r+a) i).2 ≠ none
        rw [h.2]; exact Option.some_ne_none _

/-- Touching a checked trap at any original Bell packet makes the whole
compatible law's encoded slice vanish, even with joint input entanglement. -/
theorem physicalBellRead_acceptedSlice_trap_zero {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ) (ψ : C → ℂ)
    (φ : (Fin n → BellLabel) → A → ℂ)
    (hEncode : ∀ raw a, (P *ᵥ ψ) (raw,a) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ raw a)
    (w : cvqcPrivate7_BellWord v n) (b : Fin n → BellLabel) (e f : Fin n → Pad (Positions v))
    (hW : w ∈ strictBellWords v n π b)
    (hTrap : ¬ ∀ i, ((MeasurementBasis.x).flipSupport (e i)).map π.symm.toEmbedding ⊆ (MeasurementBasis.x).unchecked ∧
      ((MeasurementBasis.z).flipSupport (f i)).map π.symm.toEmbedding ⊆ (MeasurementBasis.z).unchecked) (a : A) :
    (preparePhysicalBellRead v n π P *ᵥ ψ) (w + bellPacketFaultWord v n e f,a) = 0 := by
  rw [preparePhysicalBellRead_apply]
  have hInput : (fun raw a => (P *ᵥ ψ) (raw,a)) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ :=
    funext fun raw => funext (hEncode raw)
  rw [hInput, cvqcPrivate7_measureRawPairs_unpadded]
  apply measureRawPairs_reject_zero
  by_contra h
  exact hTrap (strictBellWords_shifted_support v n π e f w b hW h)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedReadFactor


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private theorem cvqcPrivate8_permMatrix_submatrix_columns {A : Type*} [DecidableEq A]
    (e : Equiv.Perm A) :
    e.permMatrix ℂ = (1 : Matrix A A ℂ).submatrix id e.symm := by
  ext a b
  unfold Equiv.Perm.permMatrix
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.eq_symm_apply, Matrix.submatrix_apply,
    Matrix.one_apply, id_eq]
  simp only [Option.mem_some, eq_comm]

private theorem cvqcPrivate8_prepare_submatrix_mul_prelude {A B C D : Type*}
    [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    (P : Matrix B C ℂ) (row : D ≃ B) (load : A ≃ C) (openingPermutation : Equiv.Perm A) :
    P.submatrix row (openingPermutation.symm.trans load) = P.submatrix row load * openingPermutation.permMatrix ℂ := by
  have hp : openingPermutation.permMatrix ℂ =
      (1 : Matrix C C ℂ).submatrix load (openingPermutation.symm.trans load) := by
    rw [cvqcPrivate8_permMatrix_submatrix_columns, ← Matrix.submatrix_one_equiv load]
    rfl
  rw [hp]
  exact ((Matrix.submatrix_mul_equiv P (1 : Matrix C C ℂ) row load (openingPermutation.symm.trans load)).trans
    (congrArg (fun x : Matrix B C ℂ => x.submatrix row (openingPermutation.symm.trans load)) (Matrix.mul_one P))).symm

private abbrev cvqcPrivate8_CutWord (v : ℕ) (s : Fin 10) := Fin (nativeUseLayerGroupWidth v s) → ZMod 2

private noncomputable instance cvqcPrivate8_instFintypeLoadedBasis {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v split tr Ref) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

private noncomputable instance cvqcPrivate8_instFintypeSurvivingBasis {Ref : Type*} [Fintype Ref] (v : ℕ) (g : NativeUseGroup) :
    Fintype (g.survivingBasis v Ref) := by
  cases g <;> dsimp [NativeUseGroup.survivingBasis] <;> infer_instance

/-- The addressed physical read with its resources routed and output
coordinates restored. The separate prelude precedes this matrix. -/
noncomputable def nativeUseRoutedPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) :
    Matrix (cvqcPrivate8_CutWord v s × NativeUseRegister v split tr s.succ Ref)
      (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  let g := nativeUseLayerGroup s
  let a := loadedNativeUseRound (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
    v split tr (Equiv.refl _) g default default 0
  let row := (Equiv.refl (cvqcPrivate8_CutWord v s)).prodCongr (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  a.prepare.submatrix row (nativeUseCutLoadEquiv v split tr s Ref)

set_option backward.isDefEq.respectTransparency false in
/-- The concrete placed read factors into its literal prelude CNOTs and the
read with its original input and output addresses. -/
theorem nativeUsePlacedPrepare_eq_routed_mul_prelude {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) :
    nativeUsePlacedPrepare (Ref := Ref) v split tr s =
      nativeUseRoutedPrepare v split tr s * nativeUseCutPreludeMatrix v split tr s := by
  unfold nativeUsePlacedPrepare nativeUseRoutedPrepare nativeUseCutPreludeMatrix
  dsimp only
  apply cvqcPrivate8_prepare_submatrix_mul_prelude

/-- Raw word relabeling for the clear read commutes with the independent
prelude matrix on the input. -/
theorem nativeUsePlacedClearPrepare_eq_routed_mul_prelude {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) :
    let E := (nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr
      (Equiv.refl (NativeUseRegister v split tr s.succ Ref))
    nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s =
      (nativeUseRoutedPrepare v split tr s).submatrix E id * nativeUseCutPreludeMatrix v split tr s := by
  dsimp only
  unfold nativeUsePlacedClearPrepare
  rw [nativeUsePlacedPrepare_eq_routed_mul_prelude]
  exact (Matrix.submatrix_mul_equiv _ _
    ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _))
    (Equiv.refl _) (Equiv.refl _)).symm

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeRawOutputPads


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Matrix Kronecker Classical

/-- The surviving raw working pad immediately after the measured packets
were removed and before the branch's decoded frames are absorbed. -/
noncomputable def nativeUseRoutedWorkingKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10) :
    RegisterKeys v (nativeUseWorkingCount s.succ) :=
  fun i => nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p)
    (nativeUseLayerGroup s) (nativeUseWorkingRoutedSlot tr s i)

/-- The just retired lower pads and all earlier ones are carried through
the raw matrix before applying the newly decoded corrections. -/
noncomputable def nativeUseRoutedLowerKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10) :
    RegisterKeys v (nativeUseLowerCount s.succ) :=
  fun i => nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p)
    (nativeUseLayerGroup s) (nativeUseLowerSlot tr i)

/-- The native cut's full surviving pad prior to its decoded clear
correction, retaining unopened resources and all private memory. -/
noncomputable def nativeUseRawOutputPadMatrix {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10)
    (Y : Matrix Ref Ref ℂ) :
    Matrix (NativeUseRegister v split tr s.succ Ref) (NativeUseRegister v split tr s.succ Ref) ℂ :=
  packetBankPadMatrix π (nativeUseRoutedWorkingKeys split tr π p b s) ⊗ₖ
    (nativeUseResourceTailPadMatrix v split tr π p s.succ (10-(s.succ : ℕ)) ⊗ₖ
      (packetBankPadMatrix π (nativeUseRoutedLowerKeys split tr π p b s) ⊗ₖ Y))

set_option maxHeartbeats 300000 in
/-- The actual original key table after each native group absorbs the fixed
clear correction on both banks, up to one global sign. -/
theorem nativeUseRawOutputPadMatrix_absorb {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10)
    (Y : Matrix Ref Ref ℂ) :
    let P₀ := nativeUseRawOutputPadMatrix (Ref := Ref) v split tr π p b s Y
    let P₁ := nativeUseBoundaryPadMatrix (Ref := Ref) v split tr π p b s.succ Y
    let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
    ∃ phase : ZMod 2, P₀ = PauliBinary.sign phase • (P₁ * Fᴴ) := by
  let work := nativeUseRoutedWorkingKeys split tr π p b s
  let lower := nativeUseRoutedLowerKeys split tr π p b s
  let f := nativeUseWorkingFrame split tr b s
  let g := nativeUseLowerFrame split tr b s
  let X := nativeUseResourceTailPadMatrix v split tr π p s.succ (10-(s.succ : ℕ))
  let sp := ∑ i, (work i).z ⬝ᵥ logicalPhysicalMask π (f i).1
  let sq := ∑ j, (lower j).z ⬝ᵥ logicalPhysicalMask π (g j).1
  have hw : (fun i => absorbLogicalFrame π (work i) (f i).1 (f i).2) =
      nativeUseBoundaryWorkingKeys split tr π p b s.succ := by
    funext i
    unfold nativeUseBoundaryWorkingKeys
    rw [nativeUseBoundaryKeys_after_report]
    exact (nativeUseWorkingFrame_at_key split tr π b s _ i).symm
  have hl : (fun j => absorbLogicalFrame π (lower j) (g j).1 (g j).2) =
      nativeUseBoundaryLowerKeys split tr π p b s.succ := by
    funext j
    unfold nativeUseBoundaryLowerKeys
    rw [nativeUseBoundaryKeys_after_report]
    exact (nativeUseLowerFrame_at_key split tr π b s _ j).symm
  refine ⟨sp+sq,?_⟩
  have h := packetBanks_absorbLogicalFrames
    (A := NativeUseResourceTail v split tr s.succ (10-(s.succ : ℕ))) (B := Ref)
    (I := Fin (nativeUseWorkingCount s.succ)) (J := Fin (nativeUseLowerCount s.succ)) (v := v)
    π work lower f g X Y
  dsimp only at h
  rw [hw, hl] at h
  exact h

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeTerminalPad


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate10_RetainedPads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev cvqcPrivate10_RetiredPads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev cvqcPrivate10_RetainedBank (v : ℕ) := Fin 14 × Fin 3 → Report v
private abbrev cvqcPrivate10_RetiredBank (v : ℕ) := Fin 14 × Fin 6 → Report v

/-- The final fourteen invocation registers, flattened into separate
retained and retired ciphertext packet banks. -/
def nativeUseLayerTerminalBankEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :
    NativeUseLayerRegister v split tr (14*10) Ref ≃ cvqcPrivate10_RetainedBank v × (cvqcPrivate10_RetiredBank v × Ref) :=
  (nativeUseLayerTerminalEquiv v split tr Ref).trans
    ((((Equiv.curry (Fin 14) (Fin 3) (Report v)).symm.prodCongr
      (Equiv.curry (Fin 14) (Fin 6) (Report v)).symm).prodCongr (Equiv.refl Ref)).trans
      (Equiv.prodAssoc _ _ _))

/-- Use the literal retired packet order, with the two lower endpoints of
one controlled CNOT occupying adjacent indices. -/
def nativeUseRetiredPacketPad (v : ℕ) (d : cvqcPrivate10_RetiredPads v) (i : Fin 14 × Fin 6) :
    Pad (Positions v) :=
  let track : Fin 3 × Fin 2 := finProdFinEquiv.symm i.2
  padComponents (Positions v) (d i.1 track.1 track.2)

/-- The terminal physical pad acts independently on the retained and retired
packet banks. Each may remain entangled with every other packet and workspace. -/
noncomputable def nativeUseLayerTerminalPadMatrix {Ref : Type*} [DecidableEq Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (l : cvqcPrivate10_RetainedPads v) (d : cvqcPrivate10_RetiredPads v) :
    Matrix (NativeUseLayerRegister v split tr (14*10) Ref)
      (NativeUseLayerRegister v split tr (14*10) Ref) ℂ :=
  let A := packetBankPadMatrix π (fun i : Fin 14 × Fin 3 => padComponents (Positions v) (l i.1 i.2))
  let B := packetBankPadMatrix π (nativeUseRetiredPacketPad v d)
  let E := nativeUseLayerTerminalBankEquiv v split tr Ref
  (A ⊗ₖ (B ⊗ₖ (1 : Matrix Ref Ref ℂ))).submatrix E E

/-- The independently sampled terminal retained pads are exactly the
physical pads on the three final data packets at each invocation. -/
theorem originalUseSuffixPadEquiv_retained_key {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v) (i : Fin 14) (j : Fin 3) :
    padComponents (Positions v) ((originalUseSuffixPadEquiv split tr π b p).1 i j) =
      useKeyTrajectory split tr π (b i).1 (b i).2.1 (b i).2.2 (originalNativeUseKeys (p i))
        (useWire (j.castAdd 3)) :=
  useKeyTables_live split tr π (b i).1 (b i).2.1 (b i).2.2 (p i).1 j

/-- The independently sampled terminal discarded pads are exactly the
physical pads attached to the two lower outputs of each controlled group. -/
theorem originalUseSuffixPadEquiv_retired_key {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v) (i : Fin 14) (g : Fin 3) (j : Fin 2) :
    padComponents (Positions v) ((originalUseSuffixPadEquiv split tr π b p).2.2 i g j) =
      useKeyTrajectory split tr π (b i).1 (b i).2.1 (b i).2.2 (originalNativeUseKeys (p i))
        (useControlledEndpoint g (tr.symm (true,j))) := by
  let K := padComponents (Positions v)
  let Q := useKeyTrajectory split tr π (b i).1 (b i).2.1 (b i).2.2 (originalNativeUseKeys (p i))
  change K (K.symm (Q (useControlledEndpoint g (tr.symm (true,j))))) = _
  exact K.apply_symm_apply _

private abbrev cvqcPrivate10_WordAt (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- Natural-indexed form of the actual decoded clear circuit. Only its
first 140 entries occur in the complete native replay. -/
noncomputable def nativeUseLayerDecodedPrepareAt {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : ℕ) :
    Matrix (cvqcPrivate10_WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (NativeUseLayerRegister v split tr k Ref) ℂ :=
  if hk : k < 14*10 then nativeUseLayerDecodedPrepare v split tr π ⟨k,hk⟩ b else 0

/-- Extend the terminal operator to the underlying path type. Only the
terminal boundary is used in the physically executed path. -/
noncomputable def nativeUseLayerTerminalPadAt {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (l : cvqcPrivate10_RetainedPads v) (d : cvqcPrivate10_RetiredPads v) (k : ℕ) :
    Matrix (NativeUseLayerRegister v split tr k Ref) (NativeUseLayerRegister v split tr k Ref) ℂ :=
  if hk : k = 14*10 then hk.symm ▸ nativeUseLayerTerminalPadMatrix v split tr π l d else 0

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Identify the original loaded ciphertext after the actual local pad
transports are supplied, using the original jointly reindexed mask tape and
the exact final retained and retired packet keys. -/
theorem nativeUseLayer_initialPad_identify {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (P : ∀ k, Matrix (NativeUseLayerRegister v split tr k Ref) (NativeUseLayerRegister v split tr k Ref) ℂ)
    (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ)
    (h : let q := originalUseSuffixPadEquiv split tr π b p
      loadedPadTransportAlong (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
        (nativeUseLayerPrepareAt v split tr) (nativeUseLayerDecodedPrepareAt v split tr π b)
        P (nativeUseLayerTerminalPadAt v split tr π q.1 q.2.2) 0 (14*10) q.2.1) :
    let q := originalUseSuffixPadEquiv split tr π b p
    ∃ phase : ZMod 2, P 0 *ᵥ ψ = PauliBinary.sign phase •
      (backwardLoadedPads (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
        (nativeUseLayerPrepareAt v split tr) (nativeUseLayerDecodedPrepareAt v split tr π b)
        (nativeUseLayerTerminalPadAt v split tr π q.1 q.2.2) 0 (14*10) q.2.1 *ᵥ ψ) := by
  let q := originalUseSuffixPadEquiv split tr π b p
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π q.1 q.2.2
  obtain ⟨phase, he⟩ := backwardLoadedPads_identify (V := V) (nativeUseLayerGroupWidth v)
    W U P terminal 0 (14*10) q.2.1
    (fun i _ hi => (nativeUseLayerPrepareAt_unitary (Ref := Ref) v split tr i (by omega)).1) h
  exact ⟨phase, by rw [he, Matrix.smul_mulVec]⟩

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPacketBankLayout


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open scoped Matrix Kronecker Classical

/-- A packet-position permutation transports the corresponding pad table,
including phases on entangled state amplitudes. -/
theorem packetBankPadMatrix_relabel {I J : Type*} [Fintype I] [Fintype J]
    {v : ℕ} (e : I ≃ J) (π : Equiv.Perm (Positions v)) (p : J → Pad (Positions v)) :
    (packetBankPadMatrix π p).submatrix (fun (a : I → Report v) => a ∘ e.symm)
      (fun (a : I → Report v) => a ∘ e.symm) = packetBankPadMatrix π (p ∘ e) := by
  ext a b
  simp only [packetBankPadMatrix, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply]
  have he : b ∘ e.symm = (fun j => rawZIndex π (p j) (a (e.symm j))) ↔
      b = (fun i => rawZIndex π (p (e i)) (a i)) := by
    constructor
    · intro h
      funext i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun h (e i)
    · intro h
      funext j
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (e.symm j)
  simp only [he]
  rw [← Equiv.prod_comp e (fun j => PauliBinary.sign ((p j).z ⬝ᵥ (a (e.symm j) + (p j).x)))]
  simp only [Equiv.symm_apply_apply]

/-- Factoring the packet index into two disjoint banks gives their exact
tensor product. Both factors act jointly with all other registers. -/
theorem packetBankPadMatrix_tensor {I J : Type*} [Fintype I] [Fintype J]
    {v : ℕ} (π : Equiv.Perm (Positions v)) (p : I ⊕ J → Pad (Positions v)) :
    let E := (Equiv.sumArrowEquivProdArrow I J (Report v)).symm
    (packetBankPadMatrix π p).submatrix E E =
      packetBankPadMatrix π (p ∘ Sum.inl) ⊗ₖ packetBankPadMatrix π (p ∘ Sum.inr) := by
  dsimp only
  ext a b
  let E := Equiv.sumArrowEquivProdArrow I J (Report v)
  simp only [Matrix.submatrix_apply, packetBankPadMatrix, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Function.comp_apply]
  let f (i : I) := rawZIndex π (p (.inl i)) (a.1 i)
  let g (j : J) := rawZIndex π (p (.inr j)) (a.2 j)
  have he : E.symm b = (fun j => rawZIndex π (p j) (E.symm a j)) ↔ b.1 = f ∧ b.2 = g := by
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (.inl i),funext fun j => congrFun h (.inr j)⟩
    · rintro ⟨hi,hj⟩
      funext j
      cases j with
      | inl i => exact congrFun hi i
      | inr j => exact congrFun hj j
  rw [Fintype.prod_sum_type]
  change (if E.symm b = (fun j => rawZIndex π (p j) (E.symm a j)) then _ else 0) =
    (if b.1 = f then _ else 0) * (if b.2 = g then _ else 0)
  by_cases hi : b.1 = f <;> by_cases hj : b.2 = g
  · simp only [if_pos (he.mpr ⟨hi,hj⟩), if_pos hi, if_pos hj]
    rfl
  · simp only [if_neg (fun ht => hj (he.mp ht).2), if_pos hi, if_neg hj, mul_zero]
  · simp only [if_neg (fun ht => hi (he.mp ht).1), if_neg hi, if_pos hj, zero_mul]
  · simp only [if_neg (fun ht => hi (he.mp ht).1), if_neg hi, if_neg hj, zero_mul]

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZLoadedPadTape


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Kronecker Classical

universe u

private abbrev cvqcPrivate12_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate12_Key (m : ℕ) := cvqcPrivate12_Word m × cvqcPrivate12_Word m

private theorem cvqcPrivate12_cast_indexed_key {m : ℕ → ℕ} (key : ∀ i, cvqcPrivate12_Key (m i))
    {i j : ℕ} (h : i = j) : (Equiv.cast (congrArg (fun k => cvqcPrivate12_Key (m k)) h)) (key i) = key j := by
  cases h
  rfl

/-- The path of mask transports is determined by its ordinary indexed
local identities and the one terminal pad identity. -/
theorem loadedPadTransportAlong_of_table {V : ℕ → Type u}
    [∀ k, Fintype (V k)] (m : ℕ → ℕ)
    (W U : ∀ k, Matrix (cvqcPrivate12_Word (m k) × V (k+1)) (V k) ℂ)
    (P terminal : ∀ k, Matrix (V k) (V k) ℂ) (key : ∀ i, cvqcPrivate12_Key (m i))
    (k h : ℕ) (hEnd : P (k+h) = terminal (k+h))
    (hLocal : ∀ i, k ≤ i → i < k+h → ∃ phase : ZMod 2,
      W i * P i = PauliBinary.sign phase • ((wordPadMatrix (key i) ⊗ₖ P (i+1)) * U i)) :
    loadedPadTransportAlong m V W U P terminal k h
      (futureUseMasksEquiv m k h (fun i => key (k+i))) := by
  induction h generalizing k with
  | zero =>
    simpa only [loadedPadTransportAlong, Nat.add_zero] using hEnd
  | succ h ih =>
    have hTail : (futureUseMasksEquiv m k (h+1) (fun i => key (k+i))).2 =
        futureUseMasksEquiv m (k+1) h (fun i => key (k+1+i)) := by
      dsimp only [futureUseMasksEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Fin.consEquiv_symm_apply, Fin.tail, Equiv.piCongrRight_apply, Pi.map_apply]
      apply congrArg (futureUseMasksEquiv m (k+1) h)
      funext i
      exact cvqcPrivate12_cast_indexed_key key (by simp only [Fin.val_succ]; omega)
    have hHead : (futureUseMasksEquiv m k (h+1) (fun i => key (k+i))).1 = key k := rfl
    change (∃ phase, W k * P k = PauliBinary.sign phase •
        ((wordPadMatrix (futureUseMasksEquiv m k (h+1) (fun i => key (k+i))).1 ⊗ₖ P (k+1)) * U k)) ∧ _
    rw [hHead]
    refine ⟨hLocal k le_rfl (by omega),?_⟩
    rw [hTail]
    apply ih
    · rw [show k+1+h = k+(h+1) by omega]
      exact hEnd
    · intro i h₁ h₂
      exact hLocal i (by omega) (by omega)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeControlledOutputPads


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open scoped Matrix Kronecker Classical

/-- A rerouting between two partitioned packet banks keeps the exact
independent pad on each original packet in its new address. -/
theorem packetBankPadMatrix_route {I J K L : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] {v : ℕ} (π : Equiv.Perm (Positions v))
    (e : I ⊕ J ≃ K ⊕ L)
    (p : I → Pad (Positions v)) (q : J → Pad (Positions v)) :
    let old := Sum.elim p q
    let new := old ∘ e.symm
    let move := fun a : (K → Report v) × (L → Report v) =>
      ((Sum.elim a.1 a.2 ∘ e) ∘ Sum.inl,(Sum.elim a.1 a.2 ∘ e) ∘ Sum.inr)
    (packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q).submatrix move move =
      packetBankPadMatrix π (new ∘ Sum.inl) ⊗ₖ packetBankPadMatrix π (new ∘ Sum.inr) := by
  dsimp only
  let old := Sum.elim p q
  let new := old ∘ e.symm
  let E₁ := Equiv.sumArrowEquivProdArrow I J (Report v)
  let E₂ := Equiv.sumArrowEquivProdArrow K L (Report v)
  let move := fun a : (K → Report v) × (L → Report v) =>
    ((Sum.elim a.1 a.2 ∘ e) ∘ Sum.inl,(Sum.elim a.1 a.2 ∘ e) ∘ Sum.inr)
  have hm (a : (K → Report v) × (L → Report v)) : E₁.symm (move a) = (E₂.symm a) ∘ e := by
    funext k
    cases k <;> rfl
  have h₁ : (packetBankPadMatrix π old).submatrix E₁.symm E₁.symm =
      packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q :=
    packetBankPadMatrix_tensor π old
  have h₂ : (packetBankPadMatrix π new).submatrix E₂.symm E₂.symm =
      packetBankPadMatrix π (new ∘ Sum.inl) ⊗ₖ packetBankPadMatrix π (new ∘ Sum.inr) :=
    packetBankPadMatrix_tensor π new
  rw [← h₁, ← h₂]
  rw [← packetBankPadMatrix_relabel e.symm π old]
  ext a b
  change packetBankPadMatrix π old (E₁.symm (move a)) (E₁.symm (move b)) =
    packetBankPadMatrix π old ((E₂.symm a) ∘ e) ((E₂.symm b) ∘ e)
  rw [hm,hm]

end QSampVerif.TrapCode

namespace QSampVerif.CCZInjection

open TrapCode GardenHose
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate13_Remaining {n : ℕ} (select : Fin 2 ↪ Fin n) := {i : Fin n // i ∉ Set.range select}

/-- The two lower outputs keep their track order. The upper outputs occupy the
same two working addresses formerly held by the consumed inputs. -/
noncomputable def nativeControlledOutputSites {n : ℕ} (select : Fin 2 ↪ Fin n)
    (tr : Fin 4 ≃ Bool × Fin 2) : Fin 4 ⊕ cvqcPrivate13_Remaining select ≃ Fin 2 ⊕ Fin n :=
  (((tr.trans ((Equiv.boolProdEquivSum (Fin 2)).trans (Equiv.sumComm (Fin 2) (Fin 2)))).sumCongr
    (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)).trans
    ((Equiv.refl _).sumCongr (selectedBankSplit select))

theorem nativeControlledOutputSites_lower {n : ℕ} (select : Fin 2 ↪ Fin n)
    (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 2) :
    nativeControlledOutputSites select tr (.inl (tr.symm (true,i))) = .inl i := by
  unfold nativeControlledOutputSites
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply]
  rfl

theorem nativeControlledOutputSites_upper {n : ℕ} (select : Fin 2 ↪ Fin n)
    (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 2) :
    nativeControlledOutputSites select tr (.inl (tr.symm (false,i))) = .inr (select i) := by
  unfold nativeControlledOutputSites
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply]
  rfl

theorem nativeControlledOutputSites_remaining {n : ℕ} (select : Fin 2 ↪ Fin n)
    (tr : Fin 4 ≃ Bool × Fin 2) (j : cvqcPrivate13_Remaining select) :
    nativeControlledOutputSites select tr (.inr j) = .inr j.1 := rfl

/-- The physical controlled output placement routes exactly the uncorrected
pad on its lower and selected upper endpoint packets. -/
theorem nativeControlledOutputPadMatrix_relabel {n : ℕ} {Ref : Type*}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : Fin 4 → Pad (Positions v))
    (q : cvqcPrivate13_Remaining select → Pad (Positions v)) (T : Matrix Ref Ref ℂ) :
    let E := (loadedControlledOutputEquiv v select tr Ref).symm
    let a := trackKeys tr p true
    let b := (selectedRegister select (Pad (Positions v))).symm (trackKeys tr p false,q)
    (packetBankPadMatrix π p ⊗ₖ (packetBankPadMatrix π q ⊗ₖ T)).submatrix E E =
      packetBankPadMatrix π a ⊗ₖ (packetBankPadMatrix π b ⊗ₖ T) := by
  dsimp only
  let site := nativeControlledOutputSites select tr
  let new := Sum.elim p q ∘ site.symm
  let move := fun a : RegisterBasis v 2 × RegisterBasis v n =>
    ((Sum.elim a.1 a.2 ∘ site) ∘ Sum.inl,(Sum.elim a.1 a.2 ∘ site) ∘ Sum.inr)
  have hl : new ∘ Sum.inl = trackKeys tr p true := by
    funext j
    have h := nativeControlledOutputSites_lower select tr j
    change site (.inl (tr.symm (true,j))) = .inl j at h
    simp only [new, Function.comp_apply]
    rw [← h, Equiv.symm_apply_apply]
    rfl
  have hw : new ∘ Sum.inr =
      (selectedRegister select (Pad (Positions v))).symm (trackKeys tr p false,q) := by
    apply (selectedRegister select (Pad (Positions v))).injective
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · funext j
      simp only [selectedRegister_apply_used, Function.comp_apply, new]
      have h := nativeControlledOutputSites_upper select tr j
      change site (.inl (tr.symm (false,j))) = .inr (select j) at h
      rw [← h, Equiv.symm_apply_apply]
      rfl
    · funext j
      simp only [selectedRegister_apply_unused, Function.comp_apply, new]
      have h := nativeControlledOutputSites_remaining select tr j
      change site (.inr j) = .inr j.1 at h
      rw [← h, Equiv.symm_apply_apply]
      rfl
  have hp := packetBankPadMatrix_route π site p q
  dsimp only at hp
  change (packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q).submatrix move move =
    packetBankPadMatrix π (new ∘ Sum.inl) ⊗ₖ packetBankPadMatrix π (new ∘ Sum.inr) at hp
  rw [hl,hw] at hp
  ext a b
  have h (z : RegisterBasis v 2 × RegisterBasis v n × Ref) :
      let r := (loadedControlledOutputEquiv v select tr Ref).symm z
      (r.1,r.2.1) = move (z.1,z.2.1) := by
    change (fun j => if (tr j).1 then z.1 (tr j).2 else z.2.1 (select (tr j).2),
      fun j : cvqcPrivate13_Remaining select => z.2.1 j.1) = move (z.1,z.2.1)
    refine Prod.ext ?_ ?_
    · funext j
      rcases hj : tr j with ⟨bit,i⟩
      have htr : tr.symm (bit,i) = j := tr.symm_apply_eq.mpr hj.symm
      cases bit
      · change _ = Sum.elim z.1 z.2.1 (site (.inl j))
        rw [← htr, nativeControlledOutputSites_upper]
        simp [hj, htr]
      · change _ = Sum.elim z.1 z.2.1 (site (.inl j))
        rw [← htr, nativeControlledOutputSites_lower]
        simp [hj, htr]
    · rfl
  have ha := h a
  have hb := h b
  let E := (loadedControlledOutputEquiv v select tr Ref).symm
  change (packetBankPadMatrix π p (E a).1 (E b).1 *
    (packetBankPadMatrix π q (E a).2.1 (E b).2.1 * T a.2.2 b.2.2)) = _
  rw [← mul_assoc]
  have hh := congrFun (congrFun hp (a.1,a.2.1)) (b.1,b.2.1)
  change let a' := move (a.1,a.2.1); let b' := move (b.1,b.2.1);
    packetBankPadMatrix π p a'.1 b'.1 * packetBankPadMatrix π q a'.2 b'.2 =
      (packetBankPadMatrix π (trackKeys tr p true) ⊗ₖ
        packetBankPadMatrix π ((selectedRegister select (Pad (Positions v))).symm (trackKeys tr p false,q)))
          (a.1,a.2.1) (b.1,b.2.1) at hh
  dsimp only at ha hb hh
  rw [← ha, ← hb] at hh
  rw [hh]
  simp only [Matrix.kroneckerMap_apply, mul_assoc]

/-- Appending the newly retired bank preserves all previous lower packet
addresses and places the new pair in the final two addresses. -/
theorem packetBankPadMatrix_append {m n v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : RegisterKeys v m) (q : RegisterKeys v n) :
    let E := ((Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (Report v)).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Report v)))).symm
    (packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q).submatrix E E =
      packetBankPadMatrix π (Fin.append p q) := by
  dsimp only
  let f : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  let old := Sum.elim p q
  have h : old ∘ f.symm = Fin.append p q := by
    apply (Equiv.arrowCongr f.symm (Equiv.refl _)).injective
    funext j
    cases j with
    | inl j =>
      change old (f.symm (f (.inl j))) = Fin.append p q (f (.inl j))
      simp only [old, f, finSumFinEquiv_apply_left, finSumFinEquiv_symm_apply_castAdd, Fin.append_left, Sum.elim_inl]
    | inr j =>
      change old (f.symm (f (.inr j))) = Fin.append p q (f (.inr j))
      simp only [old, f, finSumFinEquiv_apply_right, finSumFinEquiv_symm_apply_natAdd, Fin.append_right, Sum.elim_inr]
  have ht : (packetBankPadMatrix π old).submatrix
      (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (Report v)).symm
      (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (Report v)).symm =
        packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q :=
    packetBankPadMatrix_tensor π old
  rw [← ht, ← h, ← packetBankPadMatrix_relabel f.symm π old]
  let A := (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (Report v)).symm
  let B := Equiv.arrowCongr f (Equiv.refl (Report v))
  ext x y
  change packetBankPadMatrix π old (A (A.symm (B.symm x))) (A (A.symm (B.symm y))) =
    packetBankPadMatrix π old (x ∘ f) (y ∘ f)
  simp only [Equiv.apply_symm_apply]
  rfl

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeControlledPadMatrix


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose Distillation
open scoped Matrix Kronecker Classical

private theorem cvqcPrivate14_kronecker_assoc_mulVec {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (S : Matrix C C ℂ)
    (φ : (A × B) × C → ℂ) (a : A) (b : B) (c : C) :
    (((P ⊗ₖ Q) ⊗ₖ S) *ᵥ φ) ((a,b),c) =
      ((P ⊗ₖ (Q ⊗ₖ S)) *ᵥ (fun z => φ ((z.1,z.2.1),z.2.2))) (a,b,c) := by
  let E := Equiv.prodAssoc A B C
  let K := (P ⊗ₖ Q) ⊗ₖ S
  have h : K.submatrix E.symm E.symm = P ⊗ₖ (Q ⊗ₖ S) := Matrix.kronecker_assoc' P Q S
  rw [← h]
  exact (congrFun (Matrix.submatrix_mulVec_equiv K (fun z => φ (E.symm z)) E.symm E.symm)
    ((a,b,c) : A × B × C)).symm

private theorem cvqcPrivate14_complementBankPadMatrix_tensor_mulVec {I Ref : Type*}
    [Fintype I] [DecidableEq I] [Fintype Ref] (j : Fin 2 ↪ I)
    (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : {i : I // i ∉ Set.range j} → Pad (Positions v)) (F : Matrix Ref Ref ℂ)
    (φ : ({i : I // i ∉ Set.range j} → Report v) × Ref → ℂ)
    (a : {i : I // i ∉ Set.range j} → Report v) (r : Ref) :
    ((packetBankPadMatrix π p ⊗ₖ F) *ᵥ φ) (a,r) =
      applyPacketPads π p (fun x t => (F *ᵥ (fun y => φ (x,y))) t) a r := by
  change (∑ z : ({i : I // i ∉ Set.range j} → Report v) × Ref,
    (packetBankPadMatrix π p ⊗ₖ F) (a,r) z * φ z) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, packetBankPadMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun i => rawZIndex π (p i) (a i))]
  · simp only [if_true, mul_assoc, ← Finset.mul_sum]
    rfl
  · intro x _ h
    simp only [h, if_false, zero_mul, Finset.sum_const_zero]
  · simp

private abbrev cvqcPrivate14_ControlledOther {n : ℕ} (select : Fin 2 ↪ Fin n) :=
  {i : Fin n // i ∉ Set.range select}

/-- Route exactly the sixteen native measured packets, keeping the four
loaded output pads and all unselected working and reference packets. -/
theorem nativeControlledPadMatrix_route {Ref : Type*} [Fintype Ref] {n : ℕ}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v))
    (keys : RegisterKeys v n) (T : Matrix Ref Ref ℂ)
    (hk : packetData p q ∘ controlledInputSites split tr = keys ∘ select)
    (φ : LoadedControlledBasis v (n := n) split tr Ref → ℂ)
    (w : Fin 8 → BellRecord v) (s : LoadedControlledSurvivors v select Ref) :
    let slot := controlledInputSites split tr
    let resource := fun j : BellResourceSite slot => packetData p q j.1
    let P := loadedControlledPreparation v select split tr Ref
    let Q₀ := (packetBankPadMatrix π resource ⊗ₖ packetBankPadMatrix π output) ⊗ₖ
      (packetBankPadMatrix π keys ⊗ₖ T)
    let Q₁ := packetBankPadMatrix π output ⊗ₖ
      (packetBankPadMatrix π (fun i : cvqcPrivate14_ControlledOther select => keys i.1) ⊗ₖ T)
    (P *ᵥ (Q₀ *ᵥ φ)) (w,s) = encryptBellPackets v 8 π p q
      (fun x => Q₁ *ᵥ (fun y => (P *ᵥ φ) (x,y))) w s := by
  dsimp only
  let resource := fun j : BellResourceSite (controlledInputSites split tr) => packetData p q j.1
  let P := loadedControlledPreparation v select split tr Ref
  let R := packetBankPadMatrix π resource
  let B := packetBankPadMatrix π output
  let S := packetBankPadMatrix π keys ⊗ₖ T
  let S' := packetBankPadMatrix π (fun i : cvqcPrivate14_ControlledOther select => keys i.1) ⊗ₖ T
  let ψ : LoadedControlledBasis v (n := n) split tr Ref → ℂ :=
    fun x => (T *ᵥ fun r => φ (x.1,x.2.1,r)) x.2.2
  have h0 : (((R ⊗ₖ B) ⊗ₖ S) *ᵥ φ) =
      fun x : LoadedControlledBasis v (n := n) split tr Ref =>
        applyPacketPads π resource (fun u (_ : Unit) =>
          applyPacketPads π output (fun y (_ : Unit) =>
            applyRegisterPads π keys (fun z r => ψ ((u,y),z,r)) x.2.1 x.2.2) x.1.2 ()) x.1.1 () := by
    funext ⟨⟨a,b⟩,c,r⟩
    rw [cvqcPrivate14_kronecker_assoc_mulVec]
    let f : (BellResourceSite (controlledInputSites split tr) → Report v) × (RegisterBasis v 4 × (RegisterBasis v n × Ref)) → ℂ :=
      fun z => φ ((z.1,z.2.1),z.2.2)
    have hr := cvqcPrivate14_complementBankPadMatrix_tensor_mulVec (controlledInputSites split tr) v π resource (B ⊗ₖ S) f a (b,c,r)
    change ((R ⊗ₖ (B ⊗ₖ S)) *ᵥ f) (a,b,c,r) = _
    dsimp only [R]
    rw [hr]
    dsimp only [B,S,f]
    simp only [applyPacketPads]
    rw [registerPads_tensor_mulVec]
    simp only [applyRegisterPads, applyPacketPads]
    rw [registerPads_tensor_mulVec]
    rfl
  have h1 (x : Fin 8 → BellRecord v) (t : LoadedControlledSurvivors v select Ref) :
      ((B ⊗ₖ S') *ᵥ (fun y => (P *ᵥ φ) (x,y))) t =
        let packet := packetData (fun j => (x j).1) (fun j => (x j).2)
        applyPacketPads π output (fun y (_ : Unit) =>
          applyPacketPads π (fun j : cvqcPrivate14_ControlledOther select => keys j.1)
            (fun u r => ψ ((fun j => packet j.1,y),
              (selectedRegister select (Report v)).symm (packet ∘ controlledInputSites split tr,u),r))
            t.2.1 t.2.2) t.1 () := by
    obtain ⟨a,b,r⟩ := t
    simp_rw [P, loadedControlledPreparation_apply]
    dsimp only [B]
    rw [registerPads_tensor_mulVec]
    let packet := packetData (fun j => (x j).1) (fun j => (x j).2)
    let ψ₀ := fun (y : RegisterBasis v 4) (z : (cvqcPrivate14_ControlledOther select → Report v) × Ref) =>
      φ ((fun j => packet j.1,y),
        (selectedRegister select (Report v)).symm (packet ∘ controlledInputSites split tr,z.1), z.2)
    have hBank (y : RegisterBasis v 4) (u : cvqcPrivate14_ControlledOther select → Report v) (t : Ref) :=
      cvqcPrivate14_complementBankPadMatrix_tensor_mulVec select v π (fun j => keys j.1) T (ψ₀ y) u t
    change applyRegisterPads π output (fun y t => (S' *ᵥ ψ₀ y) t) a (b,r) = _
    dsimp only [S']
    simp_rw [hBank]
    rfl
  change (P *ᵥ (((R ⊗ₖ B) ⊗ₖ S) *ᵥ φ)) (w,s) = _
  rw [h0]
  have ht := loadedControlledPreparation_pad_routing v select split tr π p q output keys hk ψ w s
  dsimp only at ht
  refine ht.trans ?_
  congr 1
  funext x a
  exact (h1 x a).symm

/-- The concrete controlled read transports the exact two-bank ciphertext
pads to the actual Bell read word and all four surviving output endpoints. -/
theorem nativeLoadedControlled_clearPadMatrix_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref] {n : ℕ}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v))
    (keys : RegisterKeys v n) (T : Matrix Ref Ref ℂ)
    (hk : packetData p q ∘ controlledInputSites split tr = keys ∘ select) :
    let slot := controlledInputSites split tr
    let resource := fun j : BellResourceSite slot => packetData p q j.1
    let P := loadedControlledPreparation v select split tr Ref
    let Q₀ := (packetBankPadMatrix π resource ⊗ₖ packetBankPadMatrix π output) ⊗ₖ
      (packetBankPadMatrix π keys ⊗ₖ T)
    let Q₁ := packetBankPadMatrix π output ⊗ₖ
      (packetBankPadMatrix π (fun i : cvqcPrivate14_ControlledOther select => keys i.1) ⊗ₖ T)
    let phase := ∑ j, let k := (cnotPadUpdate (p j) (q j)).1; k.x ⬝ᵥ k.z
    preparePhysicalBellRead v 8 (Equiv.refl _) P * Q₀ =
      PauliBinary.sign phase •
        ((wordPadMatrix (physicalBellWordPad v 8 p q) ⊗ₖ Q₁) * preparePhysicalBellRead v 8 π P) := by
  dsimp only
  apply nativeBell_clearPadMatrix_transport
  exact nativeControlledPadMatrix_route v select split tr π p q output keys T hk

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeFreshKeyStability


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose

private theorem cvqcPrivate15_useCNOT_at_fresh_H {v : ℕ} (a d : Fin 6) (h : a ≠ d)
    (key : NativeUseKeys v) (g : Fin 4) :
    useCNOTKeys a d h key (useHadamardEndpoint g) = key (useHadamardEndpoint g) :=
  useCNOTKeys_away a d h key _ (by simp [useWire,useHadamardEndpoint]) (by simp [useWire,useHadamardEndpoint])

private theorem cvqcPrivate15_useH_at_fresh_H {v : ℕ} (π : Equiv.Perm (Positions v)) (a : Fin 6)
    (g h : Fin 4) (hne : h ≠ g) (b : BellLabel) (key : NativeUseKeys v) :
    useHKeys π a g b key (useHadamardEndpoint h) = key (useHadamardEndpoint h) :=
  useHKeys_away π a g b key _ (by simp [useWire,useHadamardEndpoint]) (by simp [useHadamardEndpoint,hne])

private theorem cvqcPrivate15_useControlled_at_fresh_H {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (c : Fin 3) (a d : Fin 6) (b : Bool) (lab : Fin 8 → BellLabel)
    (key : NativeUseKeys v) (g : Fin 4) :
    useControlledCNOTKeys split tr π c a d b lab key (useHadamardEndpoint g) =
      key (useHadamardEndpoint g) :=
  useControlledCNOTKeys_away split tr π c a d b lab key _
    (by simp [useWire,useHadamardEndpoint]) (by simp [useWire,useHadamardEndpoint])
    (fun _ => by simp [useControlledEndpoint,useHadamardEndpoint])

private theorem cvqcPrivate15_usePauli_at_fresh_H {v : ℕ} (π : Equiv.Perm (Positions v)) (a : Fin 6)
    (x z : Bool) (key : NativeUseKeys v) (g : Fin 4) :
    usePauliKeys π a x z key (useHadamardEndpoint g) = key (useHadamardEndpoint g) :=
  usePauliKeys_away π a x z key _ (by simp [useWire,useHadamardEndpoint])

/-- The right endpoint for each Hadamard is still carrying its original pad
immediately before the invocation consuming its left partner. -/
theorem nativeUsePreGroupKeys_freshHadamard {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (key : NativeUseKeys v) (g : Fin 4) :
    nativeUsePreGroupKeys split tr π b key (.hadamard g) (useHadamardEndpoint g) =
      key (useHadamardEndpoint g) := by
  fin_cases g <;>
    simp (config := {decide := true}) [nativeUsePreGroupKeys, NativeUseGroup.keyStage, useKeyStages,
      cvqcPrivate15_useCNOT_at_fresh_H, cvqcPrivate15_useH_at_fresh_H, cvqcPrivate15_useControlled_at_fresh_H, cvqcPrivate15_usePauli_at_fresh_H]

private theorem cvqcPrivate15_useCNOT_at_fresh_controlled {v : ℕ} (a d : Fin 6) (h : a ≠ d)
    (key : NativeUseKeys v) (c : Fin 3) (j : Fin 4) :
    useCNOTKeys a d h key (useControlledEndpoint c j) = key (useControlledEndpoint c j) :=
  useCNOTKeys_away a d h key _ (by simp [useWire,useControlledEndpoint]) (by simp [useWire,useControlledEndpoint])

private theorem cvqcPrivate15_useH_at_fresh_controlled {v : ℕ} (π : Equiv.Perm (Positions v)) (a : Fin 6)
    (g : Fin 4) (b : BellLabel) (key : NativeUseKeys v) (c : Fin 3) (j : Fin 4) :
    useHKeys π a g b key (useControlledEndpoint c j) = key (useControlledEndpoint c j) :=
  useHKeys_away π a g b key _ (by simp [useWire,useControlledEndpoint])
    (by simp [useHadamardEndpoint,useControlledEndpoint])

private theorem cvqcPrivate15_useControlled_at_fresh_controlled {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (c d : Fin 3) (hne : d ≠ c) (a e : Fin 6) (b : Bool) (lab : Fin 8 → BellLabel)
    (key : NativeUseKeys v) (j : Fin 4) :
    useControlledCNOTKeys split tr π c a e b lab key (useControlledEndpoint d j) =
      key (useControlledEndpoint d j) :=
  useControlledCNOTKeys_away split tr π c a e b lab key _
    (by simp [useWire,useControlledEndpoint]) (by simp [useWire,useControlledEndpoint])
    (fun _ => by simp [useControlledEndpoint,hne])

private theorem cvqcPrivate15_usePauli_at_fresh_controlled {v : ℕ} (π : Equiv.Perm (Positions v)) (a : Fin 6)
    (x z : Bool) (key : NativeUseKeys v) (c : Fin 3) (j : Fin 4) :
    usePauliKeys π a x z key (useControlledEndpoint c j) = key (useControlledEndpoint c j) :=
  usePauliKeys_away π a x z key _ (by simp [useWire,useControlledEndpoint])

/-- All four outputs of each unopened controlled gadget retain their
original endpoint pads until the group's measured inputs are processed. -/
theorem nativeUsePreGroupKeys_freshControlled {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (key : NativeUseKeys v) (c : Fin 3) (j : Fin 4) :
    nativeUsePreGroupKeys split tr π b key (.controlled c) (useControlledEndpoint c j) =
      key (useControlledEndpoint c j) := by
  fin_cases c <;>
    simp (config := {decide := true}) [nativeUsePreGroupKeys, NativeUseGroup.keyStage, useKeyStages,
      cvqcPrivate15_useCNOT_at_fresh_controlled, cvqcPrivate15_useH_at_fresh_controlled, cvqcPrivate15_useControlled_at_fresh_controlled,
      cvqcPrivate15_usePauli_at_fresh_controlled]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeGlobalPadTransport


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate16_Word (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2
private abbrev cvqcPrivate16_GlobalWord (v : ℕ) (k : Fin (14*10)) := cvqcPrivate16_Word v (nativeUseLayerGroup k)
private abbrev cvqcPrivate16_LocalWord (v : ℕ) (k : Fin (14*10)) := cvqcPrivate16_Word v (nativeUseLayerGroup (nativeUseLayerAddress k).2)

private theorem cvqcPrivate16_cast_wordPadMatrix {v : ℕ} {g h : NativeUseGroup} (e : g = h)
    (p : cvqcPrivate16_Word v g × cvqcPrivate16_Word v g) :
    let Q := Equiv.cast (congrArg (cvqcPrivate16_Word v) e)
    (wordPadMatrix (Q p.1,Q p.2)).submatrix Q Q = wordPadMatrix p := by
  cases e
  rfl

/-- Scalar phases and pad mask coordinates are preserved by the dependent word
relabeling from the selected invocation's local cut to the global cut. -/
theorem nativeUseLayerWordPadMatrix_relabel (v : ℕ) (k : Fin (14*10))
    (p : cvqcPrivate16_GlobalWord v k × cvqcPrivate16_GlobalWord v k) :
    let Q := nativeUseLayerWordEquiv v k
    (wordPadMatrix (Q p.1,Q p.2)).submatrix Q Q = wordPadMatrix p :=
  cvqcPrivate16_cast_wordPadMatrix (nativeUseLayerGroup_eq_local k) p

private noncomputable instance cvqcPrivate16_instFintypeNativeUseLayerSpectators {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- A literal local pad transport equality lifts to the full layer with its
other thirteen invocation states and the original unmodified raw word. -/
theorem nativeUseLayerPadTransport_of_local {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (g : cvqcPrivate16_GlobalWord v k × cvqcPrivate16_GlobalWord v k)
    (hLocal : let i := (nativeUseLayerAddress k).1
      let s := (nativeUseLayerAddress k).2
      let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
      let Q := nativeUseLayerWordEquiv v k
      let P₀ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.castSucc T
      let P₁ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.succ T
      let W := nativeUsePlacedPrepare v split tr s
      let U := nativeUsePlacedDecodedPrepare v split tr π s (b i)
      ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix (Q g.1,Q g.2) ⊗ₖ P₁) * U)) :
    let P₀ := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b k
    let P₁ := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b (k.val+1)
    let W := nativeUseLayerPrepare (Ref := Ref) v split tr k
    let U := nativeUseLayerDecodedPrepare (Ref := Ref) v split tr π k b
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix g ⊗ₖ P₁) * U) := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
  let Q := nativeUseLayerWordEquiv v k
  let P₀ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.castSucc T
  let P₁ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.succ T
  let W := nativeUsePlacedPrepare (Ref := NativeUseLayerSpectators v split tr k Ref) v split tr s
  let U := nativeUsePlacedDecodedPrepare (Ref := NativeUseLayerSpectators v split tr k Ref) v split tr π s (b i)
  let src := nativeUseLayerInputEquiv v split tr Ref k
  let dst := nativeUseLayerOutputEquiv v split tr Ref k
  let row := Q.prodCongr dst
  let Pg₀ := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b k
  let Pg₁ := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b (k.val+1)
  obtain ⟨phase,h⟩ := hLocal
  refine ⟨phase,?_⟩
  have h₀ : Pg₀ = P₀.submatrix src src := nativeUseLayerOriginalPadMatrix_focus_before v split tr π p b k
  have h₁ : Pg₁ = P₁.submatrix dst dst := nativeUseLayerOriginalPadMatrix_focus_after v split tr π p b k
  have hp : (wordPadMatrix (Q g.1,Q g.2) ⊗ₖ P₁).submatrix row row =
      wordPadMatrix g ⊗ₖ Pg₁ := by
    have hh := nativeUseLayerWordPadMatrix_relabel v k g
    change (wordPadMatrix (Q g.1,Q g.2)).submatrix Q Q = wordPadMatrix g at hh
    rw [h₁, ← hh]
    rfl
  change W.submatrix row src * Pg₀ =
    PauliBinary.sign phase • ((wordPadMatrix g ⊗ₖ Pg₁) * U.submatrix row src)
  calc
    _ = (W * P₀).submatrix row src := by
      rw [h₀]
      exact Matrix.submatrix_mul_equiv W P₀ row src src
    _ = PauliBinary.sign phase • (((wordPadMatrix (Q g.1,Q g.2) ⊗ₖ P₁) * U).submatrix row src) := by
      rw [h]
      rfl
    _ = _ := by
      rw [← Matrix.submatrix_mul_equiv (wordPadMatrix (Q g.1,Q g.2) ⊗ₖ P₁) U row row src, hp]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLocalPadAssembly


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate17_CutWord (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

/-- Clear measurement basis at the addressed read after its prelude.
The actual branch correction is subsequently applied to the survivors. -/
noncomputable def nativeUseRoutedClearPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) :
    Matrix (cvqcPrivate17_CutWord v s × NativeUseRegister v split tr s.succ Ref)
      (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  (nativeUseRoutedPrepare v split tr s).submatrix
    ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)) id

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compose the exact original prelude, raw read, and decoded correction
while retaining the actual measured pad and all untouched ciphertext. -/
theorem nativeUsePlacedPadTransport_of_raw {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10)
    (T : Matrix Ref Ref ℂ) (key : cvqcPrivate17_CutWord v s × cvqcPrivate17_CutWord v s)
    (hRaw : let W := nativeUseRoutedPrepare v split tr s
      let U := nativeUseRoutedClearPrepare v split tr π s
      let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
      let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
      ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U)) :
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tr s
    let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
    let P₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
    let P₁ := nativeUseBoundaryPadMatrix v split tr π p b s.succ T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
  let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
  let P₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
  let Q := nativeUsePostPreludePadMatrix v split tr π p b s T
  let R := nativeUseRawOutputPadMatrix v split tr π p b s T
  let P₁ := nativeUseBoundaryPadMatrix v split tr π p b s.succ T
  let V := nativeUseCutPreludeMatrix (Ref := Ref) v split tr s
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
  obtain ⟨phase, h⟩ := hRaw
  obtain ⟨correction, hF⟩ := nativeUseRawOutputPadMatrix_absorb v split tr π p b s T
  have hV : V * P₀ = Q * V := nativeUseCutPreludeMatrix_pad_transport v split tr π p b s T
  have hRead : (W * V) * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ R) * (U * V)) :=
    nativePadTransport_prepend W U V P₀ Q R key phase hV h
  have hp := nativePadTransport_absorbOutput (W * V) (U * V) P₀ R P₁ F key phase correction hRead hF
  have hw : nativeUsePlacedPrepare (Ref := Ref) v split tr s = W * V :=
    nativeUsePlacedPrepare_eq_routed_mul_prelude v split tr s
  have hu : nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s = U * V :=
    nativeUsePlacedClearPrepare_eq_routed_mul_prelude v split tr π s
  refine ⟨phase + correction,?_⟩
  rw [hw, nativeUsePlacedDecodedPrepare, hu]
  exact hp

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLogicalFrames


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Kronecker Classical

/-- Apply physical packet pads to the clear, coherently encoded working
register, carrying an arbitrary spectator without tracing it out. -/
theorem packetBankPadMatrix_tensor_encodeRegister {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (key : RegisterKeys v n)
    (φ : Qubits n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    ((packetBankPadMatrix π key ⊗ₖ (1 : Matrix Ref Ref ℂ)) *ᵥ
      (fun x : RegisterBasis v n × Ref => encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2)) (a,r) =
      encodeRegister v n π key φ a r := by
  let P := packetBankPadMatrix π key
  let ψ (a : RegisterBasis v n) (r : Ref × Unit) :=
    encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a r.1
  exact (mulVec_tensoredIdentity P ψ a r ()).trans
    ((packetBankPadMatrix_mulVec π key (fun a => ψ a (r,())) a).trans
      (applyRegisterPads_encodeRegister π key φ a r))

/-- Undo the working-register frame by its adjoint even when the encoded
working register is coherently entangled with another register. -/
theorem packetBankPadMatrix_adj_tensor_decodeFrame {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (key : RegisterKeys v n)
    (φ : Qubits n → Ref → ℂ) :
    ((packetBankPadMatrix π key)ᴴ ⊗ₖ (1 : Matrix Ref Ref ℂ)) *ᵥ
      (fun x : RegisterBasis v n × Ref => encodeRegister v n π key φ x.1 x.2) =
      (fun x : RegisterBasis v n × Ref => encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2) := by
  let P := packetBankPadMatrix π key
  let ψ (x : RegisterBasis v n × Ref) := encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2
  have h : (fun x : RegisterBasis v n × Ref => encodeRegister v n π key φ x.1 x.2) =
      (P ⊗ₖ (1 : Matrix Ref Ref ℂ)) *ᵥ ψ := by
    funext x
    exact (packetBankPadMatrix_tensor_encodeRegister v n π key φ x.1 x.2).symm
  rw [h, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hP : Pᴴ * P = 1 := mul_eq_one_comm.mp (packetBankPadMatrix_mul_conjTranspose π key)
  rw [hP, Matrix.one_kronecker_one, Matrix.one_mulVec]

private theorem cvqcPrivate18_encodeRegister_logicalCNOT_clear {Ref : Type*} {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (φ : Qubits n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    physicalCNOTAt select (encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ) a r =
      encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalCNOTAt select φ) a r := by
  rw [physicalCNOTAt_factor]
  have hk : registerCNOTKeys select (fun _ => (⟨0,0⟩ : Pad (Positions v))) = fun _ => ⟨0,0⟩ := by
    funext j
    by_cases h : j ∈ Set.range select
    · obtain ⟨k,rfl⟩ := h
      fin_cases k <;> simp [registerCNOTKeys, cnotPadUpdate]
    · exact selectedRegister_symm_unused select _ _ ⟨j,h⟩
  rw [hk]

/-- The clear logical prelude obeys the same first two CNOT address lists
as the native six-wire physical prelude. Later cuts have empty preludes. -/
noncomputable def nativeUseClearLogicalPrelude {Ref : Type*} (s : Fin 10)
    (φ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) :
    Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ :=
  if h₀ : s = 0 then by
    subst s
    exact logicalCNOTAt (useAddressPair 1 4 (n := 6) (by decide))
      (logicalCNOTAt (useAddressPair 0 3 (n := 6) (by decide)) φ)
  else if h₁ : s = 1 then by
    subst s
    exact logicalCNOTAt (useAddressPair 5 2 (n := 6) (by decide)) φ
  else φ

private theorem cvqcPrivate18_nativeUseCutPrelude_other {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10)
    (h₀ : s ≠ 0) (h₁ : s ≠ 1) : nativeUseCutPrelude v split tr s Ref = Equiv.refl _ := by
  fin_cases s
  · exact False.elim (h₀ rfl)
  · exact False.elim (h₁ rfl)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option backward.isDefEq.respectTransparency false in
/-- The clear physical cut prelude is the encoded logical prelude, on the
actual working wire addresses and with an arbitrary coherent resource tail. -/
theorem nativeUseCutPreludeMatrix_encoded {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10)
    (φ : Qubits (nativeUseWorkingCount s.castSucc) →
      (NativeUseResourceTail v split tr s (10-s) × (RegisterBasis v (nativeUseLowerCount s.castSucc) × Ref)) → ℂ) :
    let n := nativeUseWorkingCount s.castSucc
    let ψ := fun x : NativeUseRegister v split tr s.castSucc Ref =>
      encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2
    nativeUseCutPreludeMatrix v split tr s *ᵥ ψ =
      (fun x : NativeUseRegister v split tr s.castSucc Ref =>
        encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (nativeUseClearLogicalPrelude s φ) x.1 x.2) := by
  dsimp only
  funext x
  rw [nativeUseCutPreludeMatrix]
  simp only [Matrix.permMatrix_mulVec]
  by_cases h₀ : s = 0
  · subst s
    let p := useAddressPair 0 3 (n := 6) (by decide)
    let q := useAddressPair 1 4 (n := 6) (by decide)
    let A := NativeUseResourceTail v split tr (0 : Fin 10) (10-(0 : Fin 10).val) ×
      (RegisterBasis v (nativeUseLowerCount (0 : Fin 10).castSucc) × Ref)
    let enc := encodeRegister (Ref := A) v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩)
    change physicalCNOTAt q (physicalCNOTAt p (enc φ)) x.1 x.2 = enc (logicalCNOTAt q (logicalCNOTAt p φ)) x.1 x.2
    have hp : physicalCNOTAt p (enc φ) = enc (logicalCNOTAt p φ) := by
      funext a r
      exact cvqcPrivate18_encodeRegister_logicalCNOT_clear p φ a r
    rw [hp]
    exact cvqcPrivate18_encodeRegister_logicalCNOT_clear q (logicalCNOTAt p φ) x.1 x.2
  by_cases h₁ : s = 1
  · subst s
    let q := useAddressPair 5 2 (n := 6) (by decide)
    let A := NativeUseResourceTail v split tr (1 : Fin 10) (10-(1 : Fin 10).val) ×
      (RegisterBasis v (nativeUseLowerCount (1 : Fin 10).castSucc) × Ref)
    let enc := encodeRegister (Ref := A) v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩)
    change physicalCNOTAt q (enc φ) x.1 x.2 = enc (logicalCNOTAt q φ) x.1 x.2
    exact cvqcPrivate18_encodeRegister_logicalCNOT_clear q φ x.1 x.2
  rw [cvqcPrivate18_nativeUseCutPrelude_other v split tr s h₀ h₁]
  simp only [Equiv.coe_refl, Function.comp_id, nativeUseClearLogicalPrelude, dif_neg h₀, dif_neg h₁]

private noncomputable instance cvqcPrivate18_instFintypeLoadedBasis {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v split tr Ref) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Apply the actual clear physical read to the exact prelude-amended
state, using the original dependent input and output routing equivalences. -/
theorem nativeUsePlacedClearPrepare_route_mulVec {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ)
    (w : Fin ((nativeUseLayerGroup s).width v) → ZMod 2) (out : NativeUseRegister v split tr s.succ Ref) :
    let E := nativeUseCutLoadEquiv v split tr s Ref
    let S := nativeUseCutSurvivorEquiv v split tr s Ref
    let g := nativeUseLayerGroup s
    let a := loadedNativeUseRound (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
      v split tr (Equiv.refl _) g default default 0
    (nativeUsePlacedClearPrepare v split tr π s *ᵥ ψ) (w,out) =
      (a.prepare *ᵥ ((nativeUseCutPreludeMatrix v split tr s *ᵥ ψ) ∘ E.symm))
        (nativeUseGroupClearWordEquiv v π g w,S.symm out) := by
  dsimp only
  rw [nativeUsePlacedClearPrepare_eq_routed_mul_prelude, ← Matrix.mulVec_mulVec]
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := nativeUseCutSurvivorEquiv v split tr s Ref
  let T := nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)
  let a := loadedNativeUseRound (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
    v split tr (Equiv.refl _) (nativeUseLayerGroup s) default default 0
  let χ := nativeUseCutPreludeMatrix v split tr s *ᵥ ψ
  change ((a.prepare.submatrix (T.prodCongr S.symm) E) *ᵥ χ) (w,out) = _
  rw [Matrix.submatrix_mulVec_equiv]
  rfl

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLowWeightControlledSlice


set_option autoImplicit false
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate19_ControlledWord (v : ℕ) := Fin (8 * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

private theorem cvqcPrivate19_decodeBell_reindex_unpadded (v : ℕ) (π : Equiv.Perm (Positions v)) (raw : BellRecord v) :
    decodeBell v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) =
      decodeBell v π ⟨0,0⟩ ⟨0,0⟩ raw := by
  simp only [decodeBell, cnotPadUpdate, add_zero, decodeRawX, decodeRawZ, rawXIndex, rawZIndex,
    Equiv.coe_refl, Function.comp_id]

private theorem cvqcPrivate19_decodeBellPairs_reindex_unpadded (v n : ℕ) (π : Equiv.Perm (Positions v))
    (raw : Fin n → BellRecord v) :
    decodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun j => ((raw j).1 ∘ π, (raw j).2 ∘ π)) =
      decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) raw := by
  cases h₁ : decodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun j => ((raw j).1 ∘ π, (raw j).2 ∘ π)) with
  | none =>
    cases h₂ : decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) raw with
    | none => rfl
    | some b =>
      exfalso
      have hs := (decodeBellPairs_eq_some v n (Equiv.refl _) _ _
        (fun j => ((raw j).1 ∘ π, (raw j).2 ∘ π)) b).2
        (fun j => (cvqcPrivate19_decodeBell_reindex_unpadded v π (raw j)).trans
          ((decodeBellPairs_eq_some v n π _ _ raw b).1 h₂ j))
      rw [h₁] at hs
      cases hs
  | some b =>
    symm
    apply (decodeBellPairs_eq_some v n π _ _ raw b).2
    intro j
    rw [← cvqcPrivate19_decodeBell_reindex_unpadded v π (raw j)]
    exact (decodeBellPairs_eq_some v n (Equiv.refl _) _ _ _ b).1 h₁ j

private theorem cvqcPrivate19_preparePhysicalBellRead_loadedControlled_apply {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (c : Bool)
    (φ : RegisterBasis v n → Ref → ℂ) (w : cvqcPrivate19_ControlledWord v) (a : RegisterBasis v n)
    (down : Fin 2 → Report v) (r : Ref) :
    let P := loadedControlledPreparation v select split tr Ref
    let zero {k : Type} : k → Pad (Positions v) := fun _ => ⟨0,0⟩
    let ψ (s : LoadedControlledBasis v (n := n) split tr Ref) :=
      φ s.2.1 s.2.2 * controlledResourceCipher split tr (Equiv.refl _) zero zero zero c s.1.1 s.1.2
    let raw := (packBellWords v 8).symm w
    let s := (loadedControlledOutputEquiv v select tr Ref).symm (down,a,r)
    (preparePhysicalBellRead v 8 π P *ᵥ ψ) (w,s) =
      physicalControlledCNOTAt select split tr (Equiv.refl _) zero zero zero c φ
        (fun j => ((raw j).1 ∘ π, (raw j).2 ∘ π)) down a r := by
  dsimp only
  rw [preparePhysicalBellRead_apply]
  simp only [loadedControlledPreparation_initialized]
  rfl

/-- The literal controlled-CNOT resource in a clear register implements the
selected logical gate on any working and private reference state. Each
individual lower-packet coordinate and raw Bell report remains present. -/
theorem loadedControlled_nativeSlice_lowWeight {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (c : Bool)
    (φ : Qubits n → Ref → ℂ) (w : cvqcPrivate19_ControlledWord v) (b : Fin 8 → BellLabel)
    (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π b)
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v)
    (a : RegisterBasis v n) (down : Fin 2 → Report v) (r : Ref) :
    let P := loadedControlledPreparation v select split tr Ref
    let zero {k : Type} : k → Pad (Positions v) := fun _ => ⟨0,0⟩
    let ψ (s : LoadedControlledBasis v (n := n) split tr Ref) :=
      encodeRegister v n (Equiv.refl _) zero φ s.2.1 s.2.2 *
        controlledResourceCipher split tr (Equiv.refl _) zero zero zero c s.1.1 s.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let s := (loadedControlledOutputEquiv v select tr Ref).symm (down,a,r)
    (preparePhysicalBellRead v 8 π P *ᵥ ψ) (y,s) =
      if bellPairHistoryPasses v 8 π e f then
        controlledCNOTRawScalar split tr (Equiv.refl _) zero zero zero c rd b down *
          encodeRegister v n (Equiv.refl _)
            (controlledRegisterKeys select split tr (Equiv.refl _) zero zero c b)
            (if c then logicalCNOTAt select φ else φ) a r
      else 0 := by
  dsimp only
  rw [cvqcPrivate19_preparePhysicalBellRead_loadedControlled_apply]
  let y := w + bellPacketFaultWord v 8 e f
  let raw := (packBellWords v 8).symm y
  let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
  let zero {k : Type} : k → Pad (Positions v) := fun _ => ⟨0,0⟩
  have hKeys : packetData (zero (k := Fin 8)) zero ∘ controlledInputSites split tr =
      zero ∘ select := by
    funext j
    simp [packetData, zero]
  have hDec := (cvqcPrivate19_decodeBellPairs_reindex_unpadded v 8 π raw).trans
    (strictBellWords_shifted_lowWeight v 8 π e f w b he hf hW)
  by_cases h : bellPairHistoryPasses v 8 π e f
  · rw [if_pos h]
    exact physicalControlledCNOTAt_factor select split tr (Equiv.refl _) zero zero zero zero c
      hKeys φ rd b (hDec.trans (if_pos h)) a down r
  · rw [if_neg h]
    exact physicalControlledCNOTAt_reject select split tr (Equiv.refl _) zero zero zero zero c
      hKeys φ rd (hDec.trans (if_neg h)) a down r

alias loadedControlledPhysicalRead_apply := cvqcPrivate19_preparePhysicalBellRead_loadedControlled_apply
alias decodeBellPairs_clearPerm := cvqcPrivate19_decodeBellPairs_reindex_unpadded

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeTerminalBoundary


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private theorem cvqcPrivate20_flattenPacketBank_matrix {I J : Type*} [Fintype I] [Fintype J]
    {v : ℕ} (π : Equiv.Perm (Positions v)) (p : I → J → Pad (Positions v))
    (a b : I → J → Report v) :
    (∏ i, packetBankPadMatrix π (p i) (a i) (b i)) =
      packetBankPadMatrix π (fun ij : I × J => p ij.1 ij.2) (fun ij => a ij.1 ij.2) (fun ij => b ij.1 ij.2) := by
  let f (i : I) := fun (j : J) => rawZIndex π (p i j) (a i j)
  have he : (∀ i, b i = f i) ↔ (fun ij : I × J => b ij.1 ij.2) = (fun ij => f ij.1 ij.2) := by
    constructor
    · intro h
      exact funext fun ij => congrFun (h ij.1) ij.2
    · intro h i
      exact funext fun j => congrFun h (i,j)
  simp only [packetBankPadMatrix, Matrix.of_apply]
  change (∏ i, if b i = f i then ∏ j,
    PauliBinary.sign ((p i j).z ⬝ᵥ (a i j + (p i j).x)) else 0) =
      if (fun ij : I × J => b ij.1 ij.2) = (fun ij => f ij.1 ij.2) then _
      else 0
  by_cases h : ∀ i, b i = f i
  · simp only [h, if_true, Fintype.prod_prod_type]
  · rw [if_neg (he.not.mp h)]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

set_option backward.isDefEq.respectTransparency false in
private theorem cvqcPrivate20_finalWorkingKey_eq {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (i : Fin 14) (j : Fin 3) :
    nativeUseBoundaryWorkingKeys split tr π (p i) (b i) (Fin.last 10) j =
      padComponents (Positions v) ((originalUseSuffixPadEquiv split tr π b p).1 i j) := by
  have he : Fin.ofNat 6 j.val = j.castAdd 3 := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by omega)
  let T := useKeyTrajectory split tr π (b i).1 (b i).2.1 (b i).2.2 (originalNativeUseKeys (p i))
  calc
    _ = nativeUseBoundaryKeys split tr π (b i) (originalNativeUseKeys (p i)) 10
        (useWire (Fin.ofNat 6 j.val)) := rfl
    _ = T (useWire (Fin.ofNat 6 j.val)) :=
      congrFun (nativeUseBoundaryKeys_last split tr π (b i) (originalNativeUseKeys (p i))) _
    _ = T (useWire (j.castAdd 3)) := congrArg (T ∘ useWire) he
    _ = _ := (originalUseSuffixPadEquiv_retained_key split tr π b p i j).symm

set_option backward.isDefEq.respectTransparency false in
private theorem cvqcPrivate20_finalRetiredKey_eq {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (i : Fin 14) (j : Fin 6) :
    nativeUseBoundaryLowerKeys split tr π (p i) (b i) (Fin.last 10) j =
      nativeUseRetiredPacketPad v (originalUseSuffixPadEquiv split tr π b p).2.2 (i,j) := by
  let z : Fin 3 × Fin 2 := finProdFinEquiv.symm j
  have he : nativeUseLowerSlot (s := Fin.last 10) tr j =
      useControlledEndpoint z.1 (tr.symm (true,z.2)) := by
    fin_cases j <;> rfl
  let T := useKeyTrajectory split tr π (b i).1 (b i).2.1 (b i).2.2 (originalNativeUseKeys (p i))
  calc
    _ = nativeUseBoundaryKeys split tr π (b i) (originalNativeUseKeys (p i)) 10
        (nativeUseLowerSlot (s := Fin.last 10) tr j) := rfl
    _ = T (nativeUseLowerSlot (s := Fin.last 10) tr j) :=
      congrFun (nativeUseBoundaryKeys_last split tr π (b i) (originalNativeUseKeys (p i))) _
    _ = T (useControlledEndpoint z.1 (tr.symm (true,z.2))) := congrArg T he
    _ = _ := (originalUseSuffixPadEquiv_retired_key split tr π b p i z.1 z.2).symm

private theorem cvqcPrivate20_nativeUseResourceTailPadMatrix_zero_entry {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (s h : ℕ) (hz : h = 0)
    (x y : NativeUseResourceTail v split tr s h) :
    nativeUseResourceTailPadMatrix v split tr π p s h x y = 1 := by
  subst h
  rw [nativeUseResourceTailPadMatrix.eq_1]
  have hf : x = y := Subsingleton.elim (α := Unit) x y
  simp only [Matrix.one_apply, hf, if_true]

private theorem cvqcPrivate20_nativeUseBoundaryPadMatrix_final_entry {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v)
    (s : Fin 11) (hs : s = Fin.last 10)
    (a c : NativeUseRegister v split tr s Unit) :
    let E := Equiv.cast (congrArg (fun t => NativeUseRegister v split tr t Unit) hs)
    let pa := nativeUseBoundaryWorkingKeys split tr π p b (Fin.last 10)
    let pc := nativeUseBoundaryLowerKeys split tr π p b (Fin.last 10)
    nativeUseBoundaryPadMatrix v split tr π p b s (1 : Matrix Unit Unit ℂ) a c =
      packetBankPadMatrix π pa (E a).1 (E c).1 * packetBankPadMatrix π pc (E a).2.2.1 (E c).2.2.1 := by
  subst s
  have h := cvqcPrivate20_nativeUseResourceTailPadMatrix_zero_entry split tr π p (Fin.last 10)
    (10 - (Fin.last 10 : ℕ)) (by simp) a.2.1 c.2.1
  have hRef : a.2.2.2 = c.2.2.2 := Subsingleton.elim _ _
  simp only [nativeUseBoundaryPadMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply, hRef,
    if_true, mul_one, h, one_mul]
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- The actual boundary encryption at the end of the fourteen invocations is
precisely the independent retained and retired pad operator of the replay. -/
theorem nativeUseLayerOriginalPadMatrix_terminal {Ref : Type*} [DecidableEq Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v) :
    let q := originalUseSuffixPadEquiv split tr π b p
    nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b (14*10) =
      nativeUseLayerTerminalPadMatrix v split tr π q.1 q.2.2 := by
  let q := originalUseSuffixPadEquiv split tr π b p
  ext x y
  let A (i : Fin 14) := Equiv.cast (congrArg (fun t => NativeUseRegister v split tr t Unit)
    (nativeUseLayerStage_terminal i)) (x.1 i)
  let B (i : Fin 14) := Equiv.cast (congrArg (fun t => NativeUseRegister v split tr t Unit)
    (nativeUseLayerStage_terminal i)) (y.1 i)
  let l (i : Fin 14) (j : Fin 3) := padComponents (Positions v) (q.1 i j)
  let d (i : Fin 14) (j : Fin 6) := nativeUseRetiredPacketPad v q.2.2 (i,j)
  have entry (i : Fin 14) :
      nativeUseBoundaryPadMatrix v split tr π (p i) (b i) (nativeUseLayerStage (14*10) i)
        (1 : Matrix Unit Unit ℂ) (x.1 i) (y.1 i) =
      packetBankPadMatrix π (l i) (A i).1 (B i).1 *
        packetBankPadMatrix π (d i) (A i).2.2.1 (B i).2.2.1 := by
    rw [cvqcPrivate20_nativeUseBoundaryPadMatrix_final_entry split tr π (b i) (p i) _ (nativeUseLayerStage_terminal i)]
    rw [show nativeUseBoundaryWorkingKeys split tr π (p i) (b i) (Fin.last 10) = l i
      from funext (cvqcPrivate20_finalWorkingKey_eq split tr π b p i)]
    rw [show nativeUseBoundaryLowerKeys split tr π (p i) (b i) (Fin.last 10) = d i
      from funext (cvqcPrivate20_finalRetiredKey_eq split tr π b p i)]
    rfl
  change ((∏ i, nativeUseBoundaryPadMatrix _ _ _ _ _ _ _ (1 : Matrix Unit Unit ℂ) (x.1 i) (y.1 i)) *
      (1 : Matrix Ref Ref ℂ) x.2 y.2) = _
  simp_rw [entry]
  rw [Finset.prod_mul_distrib]
  rw [cvqcPrivate20_flattenPacketBank_matrix π l (fun i => (A i).1) (fun i => (B i).1)]
  rw [cvqcPrivate20_flattenPacketBank_matrix π d (fun i => (A i).2.2.1) (fun i => (B i).2.2.1)]
  unfold nativeUseLayerTerminalPadMatrix
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [mul_assoc]
  rfl

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeControlledPlacement


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate21_CutWord (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

private def cvqcPrivate21_appendPackets (v m n : ℕ) :
    (RegisterBasis v m × RegisterBasis v n) ≃ RegisterBasis v (m+n) :=
  (Equiv.sumArrowEquivProdArrow _ _ (Report v)).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _))

/-- Reindex the pad matrices when the new lower packet bank is retired. -/
theorem retirePadPackets {W R Ref : Type*} {v m n : ℕ}
    (π : Equiv.Perm (Positions v)) (old : RegisterKeys v m) (new : RegisterKeys v n)
    (W₀ : Matrix W W ℂ) (R₀ : Matrix R R ℂ) (T : Matrix Ref Ref ℂ) :
    let E := cvqcPrivate21_appendPackets v m n
    let move (x : W × (R × (RegisterBasis v (m+n) × Ref))) :=
      ((E.symm x.2.2.1).2,x.1,x.2.1,(E.symm x.2.2.1).1,x.2.2.2)
    (packetBankPadMatrix π new ⊗ₖ
      (W₀ ⊗ₖ (R₀ ⊗ₖ (packetBankPadMatrix π old ⊗ₖ T)))).submatrix move move =
      W₀ ⊗ₖ (R₀ ⊗ₖ (packetBankPadMatrix π (Fin.append old new) ⊗ₖ T)) := by
  dsimp only
  let E := cvqcPrivate21_appendPackets v m n
  ext a c
  have h := congrFun (congrFun (packetBankPadMatrix_append π old new) a.2.2.1) c.2.2.1
  change packetBankPadMatrix π old (E.symm a.2.2.1).1 (E.symm c.2.2.1).1 *
    packetBankPadMatrix π new (E.symm a.2.2.1).2 (E.symm c.2.2.1).2 =
    packetBankPadMatrix π (Fin.append old new) a.2.2.1 c.2.2.1 at h
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  change packetBankPadMatrix π new (E.symm a.2.2.1).2 (E.symm c.2.2.1).2 *
    (W₀ a.1 c.1 * (R₀ a.2.1 c.2.1 *
      (packetBankPadMatrix π old (E.symm a.2.2.1).1 (E.symm c.2.2.1).1 * T a.2.2.2 c.2.2.2))) =
      W₀ a.1 c.1 * (R₀ a.2.1 c.2.1 *
        (packetBankPadMatrix π (Fin.append old new) a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2))
  rw [← h]
  ring

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The first addressed controlled read uses the actual original sixteen
word pad, both output tracks and the exact working address restoration. -/
theorem nativeUseRoutedControlledZero_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 3
    let G := nativeUseLayerGroup s
    let k := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key : cvqcPrivate21_CutWord v s × cvqcPrivate21_CutWord v s := G.physicalWordPad v k
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 3
  let n : ℕ := 5
  let select := useAddressPair (0 : Fin n) 1 (by decide)
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.controlled 0)
  let aux := (originalNativeUseAux p).2 0
  let S := nativeControlledReadKeys split tr aux K 0 1
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let out := fun j => K (useControlledEndpoint 0 j)
  let front := fun j : BellResourceSite (controlledInputSites split tr) => packetData S.1 S.2 j.1
  let keep := fun j : {j // j ∉ Set.range select} => keys j.1
  let future := nativeUseResourceTailPadMatrix v split tr π p 4 6
  let old : RegisterKeys v 0 := nativeUseBoundaryLowerKeys split tr π p b 3
  let R : Matrix A A ℂ := future ⊗ₖ (packetBankPadMatrix π old ⊗ₖ T)
  let F := loadedControlledPreparation v select split tr A
  let W := preparePhysicalBellRead v 8 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 8 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let G := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (cvqcPrivate21_CutWord v s)).prodCongr G
  let P₀ := (packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out) ⊗ₖ
    (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π out ⊗ₖ (packetBankPadMatrix π keep ⊗ₖ R)
  let key := physicalBellWordPad v 8 S.1 S.2
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 8 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 8 π F
    rw [hRotate]
    rfl
  have hKey : keys = activeUseKeys (by decide : n ≤ 6) K := by
    funext j
    apply congrArg (K ∘ useWire)
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
  have hSites : packetData S.1 S.2 ∘ controlledInputSites split tr = keys ∘ select := by
    rw [hKey]
    exact activeUseKeys_controlled_live (by decide : n ≤ 6) split tr aux K 0 1 (by decide)
  have hResource : nativeUseResourcePadMatrix v split tr π p (.controlled 0) =
      packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out := by
    rw [nativeUseResourcePadMatrix.eq_2]
    congr 2
    funext j
    exact nativeControlledReadKeys_resource_independent split tr aux (originalNativeUseKeys p) K 0 1 j
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 3 7 =
        (packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out) ⊗ₖ future := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.controlled 0) ⊗ₖ future = _
      rw [hResource]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 3 7 a.2.1 c.2.1 *
        (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (((packetBankPadMatrix π front a.2.1.1.1 c.2.1.1.1 * packetBankPadMatrix π out a.2.1.1.2 c.2.1.1.2) *
        future a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)) =
      (packetBankPadMatrix π front a.2.1.1.1 c.2.1.1.1 * packetBankPadMatrix π out a.2.1.1.2 c.2.1.1.2) *
        (packetBankPadMatrix π keys a.1 c.1 *
          (future a.2.1.2 c.2.1.2 * (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)))
    ring
  let lower := trackKeys tr out true
  let work := (selectedRegister select (Pad (Positions v))).symm (trackKeys tr out false,keep)
  have hWork : work = nativeUseRoutedWorkingKeys split tr π p b s := by
    apply (selectedRegister select (Pad (Positions v))).injective
    change (selectedRegister select (Pad (Positions v))) ((selectedRegister select _).symm _) = _
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · funext j
      rw [selectedRegister_apply_used]
      fin_cases j <;> rfl
    · funext j
      rw [selectedRegister_apply_unused]
      have ha : j.1.val ≠ 0 := fun h => j.2 ⟨0,(Fin.ext h).symm⟩
      have hb : j.1.val ≠ 1 := fun h => j.2 ⟨1,(Fin.ext h).symm⟩
      change K (useWire (Fin.ofNat 6 j.1.val)) =
        K (if j.1.val = 0 then useControlledEndpoint 0 (tr.symm (false,0))
          else if j.1.val = 1 then useControlledEndpoint 0 (tr.symm (false,1))
          else useWire (Fin.ofNat 6 j.1.val))
      rw [if_neg ha,if_neg hb]
  have hNewLower (j : Fin 2) :
      nativeUseRoutedLowerKeys split tr π p b s (Fin.natAdd 0 j) = lower j := by
    have hs : nativeUseLowerSlot (s := s.succ) tr (Fin.natAdd 0 j) =
        useControlledEndpoint 0 (tr.symm (true,j)) := by
      unfold nativeUseLowerSlot
      have ha : Fin.ofNat 3 ((Fin.natAdd 0 j).val / 2) = 0 := by
        apply Fin.ext
        change ((0+j.val) / 2) % 3 = 0
        rw [Nat.zero_add, Nat.div_eq_of_lt j.isLt]
      have hb : Fin.ofNat 2 (Fin.natAdd 0 j).val = j := by
        apply Fin.ext
        change (0+j.val) % 2 = j.val
        rw [Nat.zero_add, Nat.mod_eq_of_lt j.isLt]
      rw [ha,hb]
    unfold nativeUseRoutedLowerKeys lower trackKeys out
    rw [hs]
    rfl
  have hLower : Fin.append old lower = nativeUseRoutedLowerKeys split tr π p b s := by
    funext j
    refine Fin.addCases (m := 0) (n := 2) (fun i => i.elim0) ?_ j
    intro i
    rw [Fin.append_right]
    exact (hNewLower i).symm
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix G G := by
    let outEq := (loadedControlledOutputEquiv v select tr A).symm
    have hm := nativeControlledOutputPadMatrix_relabel v select tr π out keep R
    change P₁.submatrix outEq outEq =
      packetBankPadMatrix π lower ⊗ₖ (packetBankPadMatrix π work ⊗ₖ R) at hm
    let B := cvqcPrivate21_appendPackets v 0 2
    let move (x : NativeUseRegister v split tr s.succ Ref) :=
      ((B.symm x.2.2.1).2,x.1,x.2.1,(B.symm x.2.2.1).1,x.2.2.2)
    have hMoved :
        (packetBankPadMatrix π lower ⊗ₖ (packetBankPadMatrix π work ⊗ₖ R)).submatrix move move =
          packetBankPadMatrix π work ⊗ₖ (future ⊗ₖ (packetBankPadMatrix π (Fin.append old lower) ⊗ₖ T)) :=
      retirePadPackets π old lower (packetBankPadMatrix π work) future T
    have he : P₁.submatrix G G = (P₁.submatrix outEq outEq).submatrix move move := rfl
    rw [he,hm,hMoved,hWork,hLower]
    rfl
  let phase := ∑ j, let t := (cnotPadUpdate (S.1 j) (S.2 j)).1; t.x ⬝ᵥ t.z
  have h := nativeLoadedControlled_clearPadMatrix_transport v select split tr π S.1 S.2 out keys R hSites
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E G h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed controlled read uses the actual original sixteen
word pad, both output tracks and the exact working address restoration. -/
theorem nativeUseRoutedControlledOne_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 6
    let G := nativeUseLayerGroup s
    let k := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key : cvqcPrivate21_CutWord v s × cvqcPrivate21_CutWord v s := G.physicalWordPad v k
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 6
  let n : ℕ := 4
  let select := useAddressPair (0 : Fin n) 2 (by decide)
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.controlled 1)
  let aux := (originalNativeUseAux p).2 1
  let S := nativeControlledReadKeys split tr aux K 0 2
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let out := fun j => K (useControlledEndpoint 1 j)
  let front := fun j : BellResourceSite (controlledInputSites split tr) => packetData S.1 S.2 j.1
  let keep := fun j : {j // j ∉ Set.range select} => keys j.1
  let future := nativeUseResourceTailPadMatrix v split tr π p 7 3
  let old : RegisterKeys v 2 := nativeUseBoundaryLowerKeys split tr π p b 6
  let R : Matrix A A ℂ := future ⊗ₖ (packetBankPadMatrix π old ⊗ₖ T)
  let F := loadedControlledPreparation v select split tr A
  let W := preparePhysicalBellRead v 8 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 8 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let G := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (cvqcPrivate21_CutWord v s)).prodCongr G
  let P₀ := (packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out) ⊗ₖ
    (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π out ⊗ₖ (packetBankPadMatrix π keep ⊗ₖ R)
  let key := physicalBellWordPad v 8 S.1 S.2
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 8 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 8 π F
    rw [hRotate]
    rfl
  have hKey : keys = activeUseKeys (by decide : n ≤ 6) K := by
    funext j
    apply congrArg (K ∘ useWire)
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
  have hSites : packetData S.1 S.2 ∘ controlledInputSites split tr = keys ∘ select := by
    rw [hKey]
    exact activeUseKeys_controlled_live (by decide : n ≤ 6) split tr aux K 0 2 (by decide)
  have hResource : nativeUseResourcePadMatrix v split tr π p (.controlled 1) =
      packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out := by
    rw [nativeUseResourcePadMatrix.eq_2]
    congr 2
    funext j
    exact nativeControlledReadKeys_resource_independent split tr aux (originalNativeUseKeys p) K 0 2 j
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 6 4 =
        (packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out) ⊗ₖ future := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.controlled 1) ⊗ₖ future = _
      rw [hResource]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 6 4 a.2.1 c.2.1 *
        (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (((packetBankPadMatrix π front a.2.1.1.1 c.2.1.1.1 * packetBankPadMatrix π out a.2.1.1.2 c.2.1.1.2) *
        future a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)) =
      (packetBankPadMatrix π front a.2.1.1.1 c.2.1.1.1 * packetBankPadMatrix π out a.2.1.1.2 c.2.1.1.2) *
        (packetBankPadMatrix π keys a.1 c.1 *
          (future a.2.1.2 c.2.1.2 * (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)))
    ring
  let lower := trackKeys tr out true
  let work := (selectedRegister select (Pad (Positions v))).symm (trackKeys tr out false,keep)
  have hWork : work = nativeUseRoutedWorkingKeys split tr π p b s := by
    apply (selectedRegister select (Pad (Positions v))).injective
    change (selectedRegister select (Pad (Positions v))) ((selectedRegister select _).symm _) = _
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · funext j
      rw [selectedRegister_apply_used]
      fin_cases j <;> rfl
    · funext j
      rw [selectedRegister_apply_unused]
      have ha : j.1.val ≠ 0 := fun h => j.2 ⟨0,(Fin.ext h).symm⟩
      have hb : j.1.val ≠ 2 := fun h => j.2 ⟨1,(Fin.ext h).symm⟩
      change K (useWire (Fin.ofNat 6 j.1.val)) =
        K (if j.1.val = 0 then useControlledEndpoint 1 (tr.symm (false,0))
          else if j.1.val = 2 then useControlledEndpoint 1 (tr.symm (false,1))
          else useWire (Fin.ofNat 6 j.1.val))
      rw [if_neg ha,if_neg hb]
  have hNewLower (j : Fin 2) :
      nativeUseRoutedLowerKeys split tr π p b s (Fin.natAdd 2 j) = lower j := by
    have hs : nativeUseLowerSlot (s := s.succ) tr (Fin.natAdd 2 j) =
        useControlledEndpoint 1 (tr.symm (true,j)) := by
      unfold nativeUseLowerSlot
      have ha : Fin.ofNat 3 ((Fin.natAdd 2 j).val / 2) = 1 := by
        apply Fin.ext
        change ((2+j.val) / 2) % 3 = 1
        have h := j.isLt
        omega
      have hb : Fin.ofNat 2 (Fin.natAdd 2 j).val = j := by
        apply Fin.ext
        change (2+j.val) % 2 = j.val
        have h := j.isLt
        omega
      rw [ha,hb]
    unfold nativeUseRoutedLowerKeys lower trackKeys out
    rw [hs]
    rfl
  have hLower : Fin.append old lower = nativeUseRoutedLowerKeys split tr π p b s := by
    funext j
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ j
    · intro i
      rw [Fin.append_left]
      have h := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
      change K = nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc at h
      exact (congrFun h (nativeUseLowerSlot (s := s.castSucc) tr i)).symm
    · intro i
      rw [Fin.append_right]
      exact (hNewLower i).symm
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix G G := by
    let outEq := (loadedControlledOutputEquiv v select tr A).symm
    have hm := nativeControlledOutputPadMatrix_relabel v select tr π out keep R
    change P₁.submatrix outEq outEq =
      packetBankPadMatrix π lower ⊗ₖ (packetBankPadMatrix π work ⊗ₖ R) at hm
    let B := cvqcPrivate21_appendPackets v 2 2
    let move (x : NativeUseRegister v split tr s.succ Ref) :=
      ((B.symm x.2.2.1).2,x.1,x.2.1,(B.symm x.2.2.1).1,x.2.2.2)
    have hMoved :
        (packetBankPadMatrix π lower ⊗ₖ (packetBankPadMatrix π work ⊗ₖ R)).submatrix move move =
          packetBankPadMatrix π work ⊗ₖ (future ⊗ₖ (packetBankPadMatrix π (Fin.append old lower) ⊗ₖ T)) :=
      retirePadPackets π old lower (packetBankPadMatrix π work) future T
    have he : P₁.submatrix G G = (P₁.submatrix outEq outEq).submatrix move move := rfl
    rw [he,hm,hMoved,hWork,hLower]
    rfl
  let phase := ∑ j, let t := (cnotPadUpdate (S.1 j) (S.2 j)).1; t.x ⬝ᵥ t.z
  have h := nativeLoadedControlled_clearPadMatrix_transport v select split tr π S.1 S.2 out keys R hSites
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E G h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed controlled read uses the actual original sixteen
word pad, both output tracks and the exact working address restoration. -/
theorem nativeUseRoutedControlledTwo_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 8
    let G := nativeUseLayerGroup s
    let k := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key : cvqcPrivate21_CutWord v s × cvqcPrivate21_CutWord v s := G.physicalWordPad v k
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 8
  let n : ℕ := 3
  let select := useAddressPair (1 : Fin n) 2 (by decide)
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.controlled 2)
  let aux := (originalNativeUseAux p).2 2
  let S := nativeControlledReadKeys split tr aux K 1 2
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let out := fun j => K (useControlledEndpoint 2 j)
  let front := fun j : BellResourceSite (controlledInputSites split tr) => packetData S.1 S.2 j.1
  let keep := fun j : {j // j ∉ Set.range select} => keys j.1
  let future := nativeUseResourceTailPadMatrix v split tr π p 9 1
  let old : RegisterKeys v 4 := nativeUseBoundaryLowerKeys split tr π p b 8
  let R : Matrix A A ℂ := future ⊗ₖ (packetBankPadMatrix π old ⊗ₖ T)
  let F := loadedControlledPreparation v select split tr A
  let W := preparePhysicalBellRead v 8 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 8 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let G := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (cvqcPrivate21_CutWord v s)).prodCongr G
  let P₀ := (packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out) ⊗ₖ
    (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π out ⊗ₖ (packetBankPadMatrix π keep ⊗ₖ R)
  let key := physicalBellWordPad v 8 S.1 S.2
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 8 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 8 π F
    rw [hRotate]
    rfl
  have hKey : keys = activeUseKeys (by decide : n ≤ 6) K := by
    funext j
    apply congrArg (K ∘ useWire)
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
  have hSites : packetData S.1 S.2 ∘ controlledInputSites split tr = keys ∘ select := by
    rw [hKey]
    exact activeUseKeys_controlled_live (by decide : n ≤ 6) split tr aux K 1 2 (by decide)
  have hResource : nativeUseResourcePadMatrix v split tr π p (.controlled 2) =
      packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out := by
    rw [nativeUseResourcePadMatrix.eq_2]
    congr 2
    funext j
    exact nativeControlledReadKeys_resource_independent split tr aux (originalNativeUseKeys p) K 1 2 j
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 8 2 =
        (packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out) ⊗ₖ future := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.controlled 2) ⊗ₖ future = _
      rw [hResource]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 8 2 a.2.1 c.2.1 *
        (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (((packetBankPadMatrix π front a.2.1.1.1 c.2.1.1.1 * packetBankPadMatrix π out a.2.1.1.2 c.2.1.1.2) *
        future a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)) =
      (packetBankPadMatrix π front a.2.1.1.1 c.2.1.1.1 * packetBankPadMatrix π out a.2.1.1.2 c.2.1.1.2) *
        (packetBankPadMatrix π keys a.1 c.1 *
          (future a.2.1.2 c.2.1.2 * (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)))
    ring
  let lower := trackKeys tr out true
  let work := (selectedRegister select (Pad (Positions v))).symm (trackKeys tr out false,keep)
  have hWork : work = nativeUseRoutedWorkingKeys split tr π p b s := by
    apply (selectedRegister select (Pad (Positions v))).injective
    change (selectedRegister select (Pad (Positions v))) ((selectedRegister select _).symm _) = _
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · funext j
      rw [selectedRegister_apply_used]
      fin_cases j <;> rfl
    · funext j
      rw [selectedRegister_apply_unused]
      have ha : j.1.val ≠ 1 := fun h => j.2 ⟨0,(Fin.ext h).symm⟩
      have hb : j.1.val ≠ 2 := fun h => j.2 ⟨1,(Fin.ext h).symm⟩
      change K (useWire (Fin.ofNat 6 j.1.val)) =
        K (if j.1.val = 1 then useControlledEndpoint 2 (tr.symm (false,0))
          else if j.1.val = 2 then useControlledEndpoint 2 (tr.symm (false,1))
          else useWire (Fin.ofNat 6 j.1.val))
      rw [if_neg ha,if_neg hb]
  have hNewLower (j : Fin 2) :
      nativeUseRoutedLowerKeys split tr π p b s (Fin.natAdd 4 j) = lower j := by
    have hs : nativeUseLowerSlot (s := s.succ) tr (Fin.natAdd 4 j) =
        useControlledEndpoint 2 (tr.symm (true,j)) := by
      unfold nativeUseLowerSlot
      have ha : Fin.ofNat 3 ((Fin.natAdd 4 j).val / 2) = 2 := by
        apply Fin.ext
        change ((4+j.val) / 2) % 3 = 2
        have h := j.isLt
        omega
      have hb : Fin.ofNat 2 (Fin.natAdd 4 j).val = j := by
        apply Fin.ext
        change (4+j.val) % 2 = j.val
        have h := j.isLt
        omega
      rw [ha,hb]
    unfold nativeUseRoutedLowerKeys lower trackKeys out
    rw [hs]
    rfl
  have hLower : Fin.append old lower = nativeUseRoutedLowerKeys split tr π p b s := by
    funext j
    refine Fin.addCases (m := 4) (n := 2) ?_ ?_ j
    · intro i
      rw [Fin.append_left]
      have h := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
      change K = nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc at h
      exact (congrFun h (nativeUseLowerSlot (s := s.castSucc) tr i)).symm
    · intro i
      rw [Fin.append_right]
      exact (hNewLower i).symm
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix G G := by
    let outEq := (loadedControlledOutputEquiv v select tr A).symm
    have hm := nativeControlledOutputPadMatrix_relabel v select tr π out keep R
    change P₁.submatrix outEq outEq =
      packetBankPadMatrix π lower ⊗ₖ (packetBankPadMatrix π work ⊗ₖ R) at hm
    let B := cvqcPrivate21_appendPackets v 4 2
    let move (x : NativeUseRegister v split tr s.succ Ref) :=
      ((B.symm x.2.2.1).2,x.1,x.2.1,(B.symm x.2.2.1).1,x.2.2.2)
    have hMoved :
        (packetBankPadMatrix π lower ⊗ₖ (packetBankPadMatrix π work ⊗ₖ R)).submatrix move move =
          packetBankPadMatrix π work ⊗ₖ (future ⊗ₖ (packetBankPadMatrix π (Fin.append old lower) ⊗ₖ T)) :=
      retirePadPackets π old lower (packetBankPadMatrix π work) future T
    have he : P₁.submatrix G G = (P₁.submatrix outEq outEq).submatrix move move := rfl
    rw [he,hm,hMoved,hWork,hLower]
    rfl
  let phase := ∑ j, let t := (cnotPadUpdate (S.1 j) (S.2 j)).1; t.x ⬝ᵥ t.z
  have h := nativeLoadedControlled_clearPadMatrix_transport v select split tr π S.1 S.2 out keys R hSites
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E G h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- All three placed controlled cuts transport the original pads with the
complete two-track output and exact verifier word. -/
theorem nativeUsePlacedControlled_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) (c : Fin 3) :
    let s : Fin 10 := ![3,6,8] c
    let G := nativeUseLayerGroup s
    let k := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key := G.physicalWordPad v k
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tr s
    let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
    let P₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
    let P₁ := nativeUseBoundaryPadMatrix v split tr π p b s.succ T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  fin_cases c
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 3 T _
      (nativeUseRoutedControlledZero_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 6 T _
      (nativeUseRoutedControlledOne_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 8 T _
      (nativeUseRoutedControlledTwo_pad_transport v split tr π p b T)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalTape


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate22_WordAt (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev cvqcPrivate22_KeyAt (v k : ℕ) := cvqcPrivate22_WordAt v k × cvqcPrivate22_WordAt v k

/-- The actual grouped original pad table in chronological order. Its out
of range value is unused once the full layer ends. -/
noncomputable def nativeUseOriginalWordPadAt {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (p : Fin 14 → OriginalUsePads v) (k : ℕ) : cvqcPrivate22_KeyAt v k :=
  if hk : k < 14*10 then
    (originalUseGroupedPadEquiv split tr π (fun i => (b i).1) (fun i => (b i).2.1) (fun i => (b i).2.2) p).2.1
      ⟨k,hk⟩
  else 0

private theorem cvqcPrivate22_wordPadAt_reindex {v : ℕ} (f : ∀ k, cvqcPrivate22_KeyAt v k) {i j : ℕ} (h : i = j) :
    (Equiv.cast (congrArg (cvqcPrivate22_KeyAt v) h)) (f i) = f j := by
  cases h
  rfl

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The local table indexed by actual global stages is the same mask tape
used by the complete original-pad average. -/
theorem originalUseSuffixPadEquiv_eq_wordPadAt {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (p : Fin 14 → OriginalUsePads v) :
    (originalUseSuffixPadEquiv split tr π b p).2.1 =
      futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10)
        (fun i => nativeUseOriginalWordPadAt split tr π b p (0+i)) := by
  let table := (originalUseGroupedPadEquiv split tr π (fun i => (b i).1)
    (fun i => (b i).2.1) (fun i => (b i).2.2) p).2.1
  let key := nativeUseOriginalWordPadAt split tr π b p
  change futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10)
      (fun i => (Equiv.cast (congrArg (cvqcPrivate22_KeyAt v) (Nat.zero_add i).symm)) (table i)) =
    futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10) (fun i => key (0+i))
  apply congrArg (futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10))
  funext i
  have hi : key i = table i := by
    unfold key nativeUseOriginalWordPadAt table
    exact dif_pos i.isLt
  rw [← hi]
  exact cvqcPrivate22_wordPadAt_reindex key (Nat.zero_add i).symm

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original physical keys transport along every cut of the
complete fourteen-use layer, with their original residual keys. -/
theorem nativeUseLayer_padTransport_of_groups {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (hGroup : ∀ k : Fin (14*10), let i := (nativeUseLayerAddress k).1
      let s := (nativeUseLayerAddress k).2
      let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
      let Q := nativeUseLayerWordEquiv v k
      let g := nativeUseOriginalWordPadAt split tr π b p k
      let P₀ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.castSucc T
      let P₁ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.succ T
      let W := nativeUsePlacedPrepare v split tr s
      let U := nativeUsePlacedDecodedPrepare v split tr π s (b i)
      ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix (Q g.1,Q g.2) ⊗ₖ P₁) * U)) :
    let q := originalUseSuffixPadEquiv split tr π b p
    let P := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b
    loadedPadTransportAlong (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerPrepareAt v split tr) (nativeUseLayerDecodedPrepareAt v split tr π b)
      P (nativeUseLayerTerminalPadAt v split tr π q.1 q.2.2) 0 (14*10) q.2.1 := by
  have (k : Fin (14*10)) : Fintype (NativeUseLayerSpectators v split tr k Ref) := by
    unfold NativeUseLayerSpectators
    infer_instance
  let q := originalUseSuffixPadEquiv split tr π b p
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let P := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b
  let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π q.1 q.2.2
  let key := nativeUseOriginalWordPadAt split tr π b p
  change loadedPadTransportAlong (nativeUseLayerGroupWidth v) V W U P terminal 0 (14*10) q.2.1
  rw [originalUseSuffixPadEquiv_eq_wordPadAt]
  apply loadedPadTransportAlong_of_table (key := key)
  · have hT := nativeUseLayerOriginalPadMatrix_terminal (Ref := Ref) v split tr π b p
    change P (14*10) = terminal (14*10)
    calc
      _ = nativeUseLayerTerminalPadMatrix v split tr π q.1 q.2.2 := hT
      _ = _ := by
        symm
        unfold terminal nativeUseLayerTerminalPadAt
        exact dif_pos rfl
  · intro k _ hk
    let j : Fin (14*10) := ⟨k,hk⟩
    have hW : W k = nativeUseLayerPrepare v split tr j := by
      unfold W nativeUseLayerPrepareAt
      exact dif_pos hk
    have hU : U k = nativeUseLayerDecodedPrepare v split tr π j b := by
      unfold U nativeUseLayerDecodedPrepareAt
      exact dif_pos hk
    rw [hW,hU]
    exact nativeUseLayerPadTransport_of_local v split tr π p b j (key k) (hGroup j)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual group-wise transport implies the full original layer pad
identification for an arbitrary entangled clear input and private workspace. -/
theorem nativeUseLayer_initialPad_of_group_transports {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ)
    (hGroup : ∀ k : Fin (14*10), let i := (nativeUseLayerAddress k).1
      let s := (nativeUseLayerAddress k).2
      let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
      let Q := nativeUseLayerWordEquiv v k
      let g := nativeUseOriginalWordPadAt split tr π b p k
      let P₀ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.castSucc T
      let P₁ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.succ T
      let W := nativeUsePlacedPrepare v split tr s
      let U := nativeUsePlacedDecodedPrepare v split tr π s (b i)
      ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix (Q g.1,Q g.2) ⊗ₖ P₁) * U)) :
    let q := originalUseSuffixPadEquiv split tr π b p
    let P := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b
    ∃ phase : ZMod 2, P 0 *ᵥ ψ = PauliBinary.sign phase •
      (backwardLoadedPads (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
        (nativeUseLayerPrepareAt v split tr) (nativeUseLayerDecodedPrepareAt v split tr π b)
        (nativeUseLayerTerminalPadAt v split tr π q.1 q.2.2) 0 (14*10) q.2.1 *ᵥ ψ) :=
  nativeUseLayer_initialPad_identify v split tr π b p _ ψ (nativeUseLayer_padTransport_of_groups v split tr π b p hGroup)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedControlledSlices


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation GardenHose
open scoped Matrix Classical

private abbrev cvqcPrivate23_ControlledWord (v : ℕ) := Fin (8 * (3 * 7^v + 3 * 7^v)) → ZMod 2

/-- The retired lower packet bank has the previous packets in chronological
order followed by precisely the two newly retired packets. -/
def splitRetiredPackets (v n : ℕ) : (RegisterBasis v n × RegisterBasis v 2) ≃ RegisterBasis v (n+2) :=
  (Equiv.sumArrowEquivProdArrow _ _ (Report v)).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Report v)))

set_option backward.isDefEq.respectTransparency false in
/-- The first addressed controlled read in the actual replay keeps the past
retired packets untouched, and leaves the new lower two packets with their
original output words alongside the framed working data. -/
theorem nativeUseFirstControlled_clearSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 5 → NativeUseCutSpectators v split tr 3 Ref → ℂ)
    (w : cvqcPrivate23_ControlledWord v) (b : UseDecodedRecord) (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π (b.2.1 0))
    (he : ∀ i, ((MeasurementBasis.x).flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, ((MeasurementBasis.z).flipSupport (f i)).card < 3 ^ v)
    (out : NativeUseRegister v split tr (3 : Fin 10).succ Ref) :
    let select := useAddressPair (0 : Fin 5) 1 (by decide)
    let c := useDecodedBit b.2.2 0
    let ψ (x : NativeUseRegister v split tr (3 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let xy := (splitRetiredPackets v 0).symm out.2.2.1
    (nativeUsePlacedClearPrepare v split tr π 3 *ᵥ ψ) (y,out) =
      if bellPairHistoryPasses v 8 π e f then
        controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c rd (b.2.1 0) xy.2 *
          encodeRegister v 5 (Equiv.refl _)
            (controlledRegisterKeys select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c (b.2.1 0))
            (if c then logicalCNOTAt select φ else φ) out.1 (out.2.1,xy.1,out.2.2.2)
      else 0 := by
  dsimp only
  let R := NativeUseCutSpectators v split tr 3 Ref
  let E := nativeUseCutLoadEquiv v split tr 3 Ref
  let select := useAddressPair (0 : Fin 5) 1 (by decide)
  let c := useDecodedBit b.2.2 0
  let ψ (x : NativeUseRegister v split tr (3 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
  let χ (x : LoadedControlledBasis v (n := 5) split tr R) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.2.1 x.2.2 *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 8 e f
  have hPrep : (nativeUseCutPreludeMatrix v split tr 3 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  change (nativeUsePlacedClearPrepare v split tr π 3 *ᵥ ψ) (y,out) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedControlledPreparation v select split tr R
  let xy := (splitRetiredPackets v 0).symm out.2.2.1
  let r : R := (out.2.1,xy.1,out.2.2.2)
  let s := (loadedControlledOutputEquiv v select tr R).symm (xy.2,out.1,r)
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,s)) (preparePhysicalBellRead_clear_rows v 8 π P)
  exact hRead.symm.trans (loadedControlled_nativeSlice_lowWeight v 5 π select split tr c φ w (b.2.1 0)
    e f hW he hf out.1 xy.2 r)


set_option backward.isDefEq.respectTransparency false in
/-- The second addressed controlled read in the actual replay keeps the past
retired packets untouched, and leaves the new lower two packets with their
original output words alongside the framed working data. -/
theorem nativeUseSecondControlled_clearSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 4 → NativeUseCutSpectators v split tr 6 Ref → ℂ)
    (w : cvqcPrivate23_ControlledWord v) (b : UseDecodedRecord) (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π (b.2.1 1))
    (he : ∀ i, ((MeasurementBasis.x).flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, ((MeasurementBasis.z).flipSupport (f i)).card < 3 ^ v)
    (out : NativeUseRegister v split tr (6 : Fin 10).succ Ref) :
    let select := useAddressPair (0 : Fin 4) 2 (by decide)
    let c := useDecodedBit b.2.2 1
    let ψ (x : NativeUseRegister v split tr (6 : Fin 10).castSucc Ref) :=
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let xy := (splitRetiredPackets v 2).symm out.2.2.1
    (nativeUsePlacedClearPrepare v split tr π 6 *ᵥ ψ) (y,out) =
      if bellPairHistoryPasses v 8 π e f then
        controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c rd (b.2.1 1) xy.2 *
          encodeRegister v 4 (Equiv.refl _)
            (controlledRegisterKeys select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c (b.2.1 1))
            (if c then logicalCNOTAt select φ else φ) out.1 (out.2.1,xy.1,out.2.2.2)
      else 0 := by
  dsimp only
  let R := NativeUseCutSpectators v split tr 6 Ref
  let E := nativeUseCutLoadEquiv v split tr 6 Ref
  let select := useAddressPair (0 : Fin 4) 2 (by decide)
  let c := useDecodedBit b.2.2 1
  let ψ (x : NativeUseRegister v split tr (6 : Fin 10).castSucc Ref) :=
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
  let χ (x : LoadedControlledBasis v (n := 4) split tr R) :=
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.2.1 x.2.2 *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 8 e f
  have hPrep : (nativeUseCutPreludeMatrix v split tr 6 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  change (nativeUsePlacedClearPrepare v split tr π 6 *ᵥ ψ) (y,out) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedControlledPreparation v select split tr R
  let xy := (splitRetiredPackets v 2).symm out.2.2.1
  let r : R := (out.2.1,xy.1,out.2.2.2)
  let s := (loadedControlledOutputEquiv v select tr R).symm (xy.2,out.1,r)
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,s)) (preparePhysicalBellRead_clear_rows v 8 π P)
  exact hRead.symm.trans (loadedControlled_nativeSlice_lowWeight v 4 π select split tr c φ w (b.2.1 1)
    e f hW he hf out.1 xy.2 r)


set_option backward.isDefEq.respectTransparency false in
/-- The third addressed controlled read in the actual replay keeps the past
retired packets untouched, and leaves the new lower two packets with their
original output words alongside the framed working data. -/
theorem nativeUseThirdControlled_clearSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 3 → NativeUseCutSpectators v split tr 8 Ref → ℂ)
    (w : cvqcPrivate23_ControlledWord v) (b : UseDecodedRecord) (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π (b.2.1 2))
    (he : ∀ i, ((MeasurementBasis.x).flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, ((MeasurementBasis.z).flipSupport (f i)).card < 3 ^ v)
    (out : NativeUseRegister v split tr (8 : Fin 10).succ Ref) :
    let select := useAddressPair (1 : Fin 3) 2 (by decide)
    let c := useDecodedBit b.2.2 2
    let ψ (x : NativeUseRegister v split tr (8 : Fin 10).castSucc Ref) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let xy := (splitRetiredPackets v 4).symm out.2.2.1
    (nativeUsePlacedClearPrepare v split tr π 8 *ᵥ ψ) (y,out) =
      if bellPairHistoryPasses v 8 π e f then
        controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c rd (b.2.1 2) xy.2 *
          encodeRegister v 3 (Equiv.refl _)
            (controlledRegisterKeys select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c (b.2.1 2))
            (if c then logicalCNOTAt select φ else φ) out.1 (out.2.1,xy.1,out.2.2.2)
      else 0 := by
  dsimp only
  let R := NativeUseCutSpectators v split tr 8 Ref
  let E := nativeUseCutLoadEquiv v split tr 8 Ref
  let select := useAddressPair (1 : Fin 3) 2 (by decide)
  let c := useDecodedBit b.2.2 2
  let ψ (x : NativeUseRegister v split tr (8 : Fin 10).castSucc Ref) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
  let χ (x : LoadedControlledBasis v (n := 3) split tr R) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.2.1 x.2.2 *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 8 e f
  have hPrep : (nativeUseCutPreludeMatrix v split tr 8 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  change (nativeUsePlacedClearPrepare v split tr π 8 *ᵥ ψ) (y,out) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedControlledPreparation v select split tr R
  let xy := (splitRetiredPackets v 4).symm out.2.2.1
  let r : R := (out.2.1,xy.1,out.2.2.2)
  let s := (loadedControlledOutputEquiv v select tr R).symm (xy.2,out.1,r)
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,s)) (preparePhysicalBellRead_clear_rows v 8 π P)
  exact hRead.symm.trans (loadedControlled_nativeSlice_lowWeight v 3 π select split tr c φ w (b.2.1 2)
    e f hW he hf out.1 xy.2 r)


end QSampVerif.CCZInjection

end


