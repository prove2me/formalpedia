-- Prove2me | Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
-- name    : CVQC_QuantumCircuits_6600a8c027
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T01:10:50.120488+00:00
-- url     : https://prove2.me/theorems/51cd3410-282f-5c1b-9424-62d390bd73e8
-- title:
--   Gadget Whole Pair
-- statement:
--   - **Gadget Whole Pair.** Member, input-layer flag, lower-track flag, and the slot's position.
--   - **Gadget Whole Pair Normalization.** The physical Bell and Hadamard slots each have total Born weight one.
--   - **Gadget Physical Measurement.** The physical Hadamard on all coordinates in the binary-word basis.
--   - **Gadget Whole Pair Physical Frame.** Physical gadget-pair input before changing the basis on its public Hadamard second endpoints.
--
--   The corresponding formal source files are [Lem_QSampVerif_GadgetWholePair](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetWholePair.lean), [Lem_QSampVerif_GadgetWholePairNormalization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetWholePairNormalization.lean), [Lem_QSampVerif_GadgetPhysicalMeasurement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetPhysicalMeasurement.lean), [Lem_QSampVerif_GadgetWholePairPhysicalFrame](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetWholePairPhysicalFrame.lean), [Lem_QSampVerif_GadgetPhysicalOneFault](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetPhysicalOneFault.lean), [Lem_QSampVerif_GadgetPhysicalTree](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetPhysicalTree.lean), [Lem_QSampVerif_DistillationHonestTree](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationHonestTree.lean), [Lem_QSampVerif_DistillationTreePads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationTreePads.lean), [Lem_QSampVerif_GadgetMeasuredPad](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetMeasuredPad.lean), [Lem_QSampVerif_GadgetTerminalLowerCNOT](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetTerminalLowerCNOT.lean), [Lem_QSampVerif_BrickworkReportAddress](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkReportAddress.lean), [Lem_QSampVerif_PriorityShuffleTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PriorityShuffleTape.lean), [Lem_QSampVerif_PrioritySelection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PrioritySelection.lean), [Lem_QSampVerif_BrickworkSwapPositions](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BrickworkSwapPositions.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetWholePair.lean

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

import Definitions.hex_39.hex_f6.Def_CVQC_Authentication_631afe3e63
import Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
import Definitions.hex_e1.hex_39.Def_CVQC_Authentication_2ec33d642b
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_f7.hex_a6.Def_CVQC_Cryptography_3b64088586
import Definitions.hex_d8.hex_a0.Def_CVQC_Protocol_8de5c8fc2b
import Definitions.hex_f4.hex_80.Def_CVQC_QuantumCircuits_406c54402f
import Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_e5.hex_df.Def_CVQC_StatePreparation_fc0af10d2e


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetWholePair


set_option autoImplicit false

namespace QSampVerif.Distillation

open CSS

private abbrev cvqcPrivate1_Word (n : ℕ) := Fin n → ZMod 2

/-- Member, input-layer flag, lower-track flag, and the slot's position. -/
abbrev GadgetSlot (m : ℕ) := Bool × Bool × Bool × Fin m

/-- Physical endpoint coordinates. Endpoint zero denotes the first endpoint. -/
abbrev GadgetEndpoint (m : ℕ) := GadgetSlot m × Fin 2

private def cvqcPrivate1_switchFirstEndpoint {m : ℕ} (secret : Bool) (e : GadgetEndpoint m) : GadgetEndpoint m :=
  let (b, input, lower, i) := e.1
  if e.2 = 0 then ((b, input, lower ^^ (b ^^ secret), i), e.2) else e

/-- The private slot identification swaps just the first-endpoint tracks. -/
def gadgetEndpointLayout {m : ℕ} (secret : Bool) : Equiv.Perm (GadgetEndpoint m) where
  toFun := cvqcPrivate1_switchFirstEndpoint secret
  invFun := cvqcPrivate1_switchFirstEndpoint secret
  left_inv e := by
    rcases e with ⟨⟨b, input, lower, i⟩, j⟩
    fin_cases j <;> cases b <;> cases lower <;> cases secret <;> rfl
  right_inv e := by
    rcases e with ⟨⟨b, input, lower, i⟩, j⟩
    fin_cases j <;> cases b <;> cases lower <;> cases secret <;> rfl

/-- Exactly the lower input-track slots receive a Hadamard second endpoint. -/
def gadgetSlotIsH {m : ℕ} (targetH : Bool) (slot : GadgetSlot m) : Bool :=
  targetH && slot.2.1 && slot.2.2.1

/-- The physical pattern that selects reverse CNOT controls and exchanges X/Z. -/
def gadgetEndpointUsesX {m : ℕ} (targetH : Bool) (e : GadgetEndpoint m) : Bool :=
  decide (e.2 = 1) && gadgetSlotIsH targetH e.1

/-- Both first tracks have identical instructions, so changing the private order
leaves the public physical basis and circuit pattern unchanged. -/
theorem gadgetEndpointUsesX_layout {m : ℕ} (targetH secret : Bool) (e : GadgetEndpoint m) :
    gadgetEndpointUsesX targetH (gadgetEndpointLayout secret e) = gadgetEndpointUsesX targetH e := by
  rcases e with ⟨⟨b, input, lower, i⟩, j⟩
  fin_cases j <;> rfl

private abbrev cvqcPrivate1_Block (v : ℕ) := 3 * 7 ^ v

/-- A physical bundle contains sixteen endpoints per gadget position. -/
noncomputable def gadgetEndpointCoordinates (m v : ℕ) :
    GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin (16 * m * cvqcPrivate1_Block v) :=
  (Fintype.equivFin _).trans (finCongr (by
    simp only [GadgetEndpoint, GadgetSlot, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring))

/-- Index slot-pair coordinates within the fixed bundle of physical endpoint registers. -/
def gadgetSlotCoordinates {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (secret : Bool) : GadgetSlot m × Fin (2 * cvqcPrivate1_Block v) ≃ Fin w where
  toFun a :=
    let j := (finProdFinEquiv : Fin 2 × Fin (cvqcPrivate1_Block v) ≃ Fin (2 * cvqcPrivate1_Block v)).symm a.2
    layout (gadgetEndpointLayout secret (a.1, j.1), j.2)
  invFun k :=
    let t := layout.symm k
    let e := (gadgetEndpointLayout secret).symm t.1
    (e.1, finProdFinEquiv (e.2, t.2))
  left_inv a := by
    obtain ⟨slot, j⟩ := a
    obtain ⟨⟨side, k⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (cvqcPrivate1_Block v) ≃ _).surjective j
    simp
  right_inv k := by
    obtain ⟨⟨⟨slot, side⟩, q⟩, rfl⟩ := layout.surjective k
    simp

def gadgetSlotRead {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (secret : Bool) (slot : GadgetSlot m) : cvqcPrivate1_Word w →+ cvqcPrivate1_Word (2 * cvqcPrivate1_Block v) where
  toFun x k := x (gadgetSlotCoordinates layout secret (slot, k))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Whole-pair support in the public common CSS frame. Only the private endpoint
reindexing and the known slot type enter the plaintext support. -/
def gadgetWholePairSpace {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (secret targetH : Bool) : AddSubgroup (cvqcPrivate1_Word w) :=
  ⨅ slot : GadgetSlot m, (trapPairSpace v (gadgetSlotIsH targetH slot)).comap
    (gadgetSlotRead layout secret slot)

theorem mem_gadgetWholePairSpace {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (secret targetH : Bool) (x : cvqcPrivate1_Word w) :
    x ∈ gadgetWholePairSpace layout secret targetH ↔
      ∀ slot : GadgetSlot m, gadgetSlotRead layout secret slot x ∈ trapPairSpace v (gadgetSlotIsH targetH slot) := by
  simp [gadgetWholePairSpace]

noncomputable def gadgetSlotFrameScale (v : ℕ) (isH : Bool) : ℂ :=
  if isH then trapHadamardCommonScale v else trapPairScale v

noncomputable def gadgetSlotFrameAmplitudes (v : ℕ) (isH : Bool) : cvqcPrivate1_Word (2 * cvqcPrivate1_Block v) → ℂ :=
  if isH then trapHadamardCommonFrame v else trapPairAmplitudes v false

private theorem cvqcPrivate1_gadgetSlotFrameAmplitudes_css (v : ℕ) (isH : Bool) :
    gadgetSlotFrameAmplitudes v isH = cssAmplitudes (trapPairSpace v isH) (gadgetSlotFrameScale v isH) := by
  cases isH
  · exact trapPairAmplitudes_css v false
  · exact trapHadamardCommonFrame_css v

/-- Product over all Bell/Hadamard slots, after applying the fixed public common frame. -/
noncomputable def gadgetWholePairAmplitudes {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (secret targetH : Bool) (x : cvqcPrivate1_Word w) : ℂ :=
  ∏ slot : GadgetSlot m,
    gadgetSlotFrameAmplitudes v (gadgetSlotIsH targetH slot) (gadgetSlotRead layout secret slot x)

theorem gadgetWholePairAmplitudes_css {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (secret targetH : Bool) :
    gadgetWholePairAmplitudes layout secret targetH =
      cssAmplitudes (gadgetWholePairSpace layout secret targetH)
        (∏ slot : GadgetSlot m, gadgetSlotFrameScale v (gadgetSlotIsH targetH slot)) := by
  classical
  funext x
  rw [gadgetWholePairAmplitudes]
  simp only [cvqcPrivate1_gadgetSlotFrameAmplitudes_css, cssAmplitudes]
  rw [if_congr (mem_gadgetWholePairSpace layout secret targetH x) rfl rfl]
  split
  · rename_i h
    exact Finset.prod_congr rfl fun a _ => if_pos (h a)
  · rename_i h
    obtain ⟨a, ha⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    exact if_neg ha

private theorem cvqcPrivate1_gadgetDotProduct {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (secret : Bool) (x z : cvqcPrivate1_Word w) :
    x ⬝ᵥ z = ∑ slot : GadgetSlot m,
      gadgetSlotRead layout secret slot x ⬝ᵥ gadgetSlotRead layout secret slot z := by
  unfold dotProduct
  rw [← Equiv.sum_comp (gadgetSlotCoordinates layout secret), Fintype.sum_prod_type]
  rfl

private def cvqcPrivate1_isolatedSlot {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (secret : Bool) (slot : GadgetSlot m) (x : cvqcPrivate1_Word (2 * cvqcPrivate1_Block v)) : cvqcPrivate1_Word w :=
  fun b => let a := (gadgetSlotCoordinates layout secret).symm b; if a.1 = slot then x a.2 else 0

private theorem cvqcPrivate1_slotRead_isolatedSlot {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (secret : Bool) (slot a : GadgetSlot m) (x : cvqcPrivate1_Word (2 * cvqcPrivate1_Block v)) :
    gadgetSlotRead layout secret a (cvqcPrivate1_isolatedSlot layout secret slot x) = if a = slot then x else 0 := by
  funext j
  change (let t := (gadgetSlotCoordinates layout secret).symm (gadgetSlotCoordinates layout secret (a, j))
    ; if t.1 = slot then x t.2 else 0) = _
  simp only [Equiv.symm_apply_apply]
  split <;> rfl

/-- The whole-pair phase checks are exactly the collection of local slot phase checks.
The equivalence holds for arbitrary words on the entire gadget width. -/
theorem gadgetWholePairPhaseStabilizers_iff {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w) (secret targetH : Bool) (z : cvqcPrivate1_Word w) :
    z ∈ cssPhaseStabilizers (gadgetWholePairSpace layout secret targetH) ↔
      ∀ slot : GadgetSlot m, gadgetSlotRead layout secret slot z ∈
        cssPhaseStabilizers (trapPairSpace v (gadgetSlotIsH targetH slot)) := by
  constructor
  · intro hz slot x hx
    let y := cvqcPrivate1_isolatedSlot layout secret slot x
    have hy : y ∈ gadgetWholePairSpace layout secret targetH := by
      rw [mem_gadgetWholePairSpace]
      intro a
      rw [cvqcPrivate1_slotRead_isolatedSlot]
      by_cases ha : a = slot
      · subst a
        simpa using hx
      · simp [ha]
    have hd : z ⬝ᵥ y = 0 := hz y hy
    rw [cvqcPrivate1_gadgetDotProduct layout secret] at hd
    convert hd using 1
    rw [Finset.sum_eq_single slot]
    · rw [cvqcPrivate1_slotRead_isolatedSlot, if_pos rfl]
    · intro a _ ha
      rw [cvqcPrivate1_slotRead_isolatedSlot, if_neg ha, dotProduct_zero]
    · simp
  · intro hz x hx
    rw [mem_gadgetWholePairSpace] at hx
    rw [cvqcPrivate1_gadgetDotProduct layout secret]
    exact Finset.sum_eq_zero fun a _ => hz a _ (hx a)

/-- The verifier checks all slots in the common frame. Either basis is the exact
whole-pair CSS support test even when the prover entangles the slots. -/
theorem gadgetWholePairChecks_iff {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (secret targetH inX : Bool) (x : cvqcPrivate1_Word w) :
    (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) inX (gadgetSlotRead layout secret slot x)) ↔
      x ∈ if inX then cssPhaseStabilizers (gadgetWholePairSpace layout secret targetH)
        else gadgetWholePairSpace layout secret targetH := by
  cases inX
  · simpa only [Bool.false_eq_true, ↓reduceIte, trapPairAcceptZ_iff] using
      (mem_gadgetWholePairSpace layout secret targetH x).symm
  · simpa only [↓reduceIte, trapPairAcceptX_iff] using
      (gadgetWholePairPhaseStabilizers_iff layout secret targetH x).symm

private theorem cvqcPrivate1_gadgetSlotFrameScale_ne (v : ℕ) (isH : Bool) : gadgetSlotFrameScale v isH ≠ 0 := by
  have hNorm := trapZeroPlaintext_normalized v (Equiv.refl _)
  rw [trapZeroPlaintextAmplitudes_css] at hNorm
  have hScale : logicalNormalization v * plusTrapAmplitude (7 ^ v) ≠ 0 := by
    intro h
    simp [h, cssAmplitudes, vectorWeight] at hNorm
  cases isH
  · change trapPairScale v ≠ 0
    unfold trapPairScale
    exact mul_ne_zero
      (by exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)))
      (pow_ne_zero _ hScale)
  · exact trapHadamardCommonScale_ne v hScale

/-- The parallel decoded slot tests, expressed in their public common frame, retain
one whole pair and perform the three raw measurements on the rest. -/
noncomputable def acceptedGadgetCommonFrame {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w) (secret targetH : Bool)
    (ψ : (Fin 4 → cvqcPrivate1_Word w) → ℂ) (u : cvqcPrivate1_Word w) (r : Fin 3 → cvqcPrivate1_Word w) : ℂ :=
  open Classical in
  if (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) false (gadgetSlotRead layout secret slot (r 0))) ∧
      (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) true (gadgetSlotRead layout secret slot (r 1))) ∧
      (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) false (gadgetSlotRead layout secret slot (r 2))) then
    binaryWalsh (fun y => ψ (Fin.cons u (Function.update r 1 y))) (r 1)
  else 0

theorem acceptedGadgetCommonFrame_eq {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w) (secret targetH : Bool)
    (ψ : (Fin 4 → cvqcPrivate1_Word w) → ℂ) (u : cvqcPrivate1_Word w) (r : Fin 3 → cvqcPrivate1_Word w) :
    acceptedGadgetCommonFrame layout secret targetH ψ u r =
      acceptedPhysicalCSS (gadgetWholePairSpace layout secret targetH) ψ u r := by
  classical
  unfold acceptedGadgetCommonFrame acceptedPhysicalCSS
  simp only [gadgetWholePairChecks_iff, Bool.false_eq_true, ↓reduceIte]

/-- In the common public frame a single bad whole leaf may carry an arbitrary
coherent faulty vector across every slot. Each accepted report has the same
whole-pair output Pauli, depending only on the bad-leaf position and fixed
measured-copy Pauli masks. -/
theorem gadgetWholePair_oneFault {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w) (secret targetH : Bool)
    (P : MeasuredPaulis w) (i : Fin 4) (fault : cvqcPrivate1_Word w → ℂ) :
    let V := gadgetWholePairSpace layout secret targetH
    let s := ∏ slot : GadgetSlot m, gadgetSlotFrameScale v (gadgetSlotIsH targetH slot)
    let q := replacementLabels i P.x P.z
    let input := fun x : Fin 4 → cvqcPrivate1_Word w =>
      ∏ j : Fin 4, if j = i then fault (x j) else gadgetWholePairAmplitudes layout secret targetH (x j)
    ∃ coeff : (Fin 3 → cvqcPrivate1_Word w) → ℂ, ∀ u r,
      acceptedGadgetCommonFrame layout secret targetH
        (pauliCopies P.x P.z (input ∘ transversalBackward)) u r =
          cssWithPauli V s q.1 q.2 u * coeff r := by
  dsimp only
  have hs : (∏ slot : GadgetSlot m, gadgetSlotFrameScale v (gadgetSlotIsH targetH slot)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => cvqcPrivate1_gadgetSlotFrameScale_ne _ _)
  simp only [acceptedGadgetCommonFrame_eq, gadgetWholePairAmplitudes_css]
  exact physicalCSS_oneBad _ _ hs i fault P.x P.z P.x_survivor P.z_survivor

/-- The public mixed-control gate pullback, split into ordinary and reverse-control
coordinate blocks. -/
def mixedControlBackward {w a b : ℕ} (split : cvqcPrivate1_Word w ≃+ cvqcPrivate1_Word a × cvqcPrivate1_Word b)
    (x : Fin 4 → cvqcPrivate1_Word w) (j : Fin 4) : cvqcPrivate1_Word w :=
  split.symm (transversalBackward (fun k => (split (x k)).1) j,
    transversalBackwardReverse (fun k => (split (x k)).2) j)

/-- Apply Hadamard to just the public reverse-control coordinates on all four copies.
The rest of the physical basis is left fixed. -/
noncomputable def mixedFourWalsh {w a b : ℕ} (split : cvqcPrivate1_Word w ≃+ cvqcPrivate1_Word a × cvqcPrivate1_Word b)
    (ψ : (Fin 4 → cvqcPrivate1_Word w) → ℂ) (x : Fin 4 → cvqcPrivate1_Word w) : ℂ :=
  fourWalsh (fun y => ψ (fun j => split.symm ((split (x j)).1, y j))) (fun j => (split (x j)).2)

/-- The whole mixed-control circuit becomes the ordinary transversal circuit in
the public common frame. The vector may correlate every coordinate and copy. -/
theorem mixedFourWalsh_control_covariance {w a b : ℕ} (split : cvqcPrivate1_Word w ≃+ cvqcPrivate1_Word a × cvqcPrivate1_Word b)
    (ψ : (Fin 4 → cvqcPrivate1_Word w) → ℂ) (x : Fin 4 → cvqcPrivate1_Word w) :
    mixedFourWalsh split (ψ ∘ mixedControlBackward split) x =
      mixedFourWalsh split ψ (transversalBackward x) := by
  let z := fun j => (split (x j)).1
  let p := fun j => (split (x j)).2
  let χ := fun y : Fin 4 → cvqcPrivate1_Word b => ψ (fun j => split.symm (transversalBackward z j, y j))
  have hLeft :
      (fun y : Fin 4 → cvqcPrivate1_Word b =>
        (ψ ∘ mixedControlBackward split) (fun j => split.symm ((split (x j)).1, y j))) =
        χ ∘ transversalBackwardReverse := by
    funext y
    apply congrArg ψ
    funext j
    simp [mixedControlBackward, z]
  have hZ (j : Fin 4) : (split (transversalBackward x j)).1 = transversalBackward z j := by
    fin_cases j <;> simp [transversalBackward, z]
  have hP (j : Fin 4) : (split (transversalBackward x j)).2 = transversalBackward p j := by
    fin_cases j <;> simp [transversalBackward, p]
  unfold mixedFourWalsh
  rw [hLeft]
  change fourWalsh (χ ∘ transversalBackwardReverse) p =
    fourWalsh (fun y => ψ (fun j => split.symm ((split (transversalBackward x j)).1, y j)))
      (fun j => (split (transversalBackward x j)).2)
  rw [fourWalsh_reverseControl_covariance]
  simp only [hZ, hP, χ]

private theorem cvqcPrivate1_bool_true_of_not_false {x : Bool} (h : ¬ x = false) : x = true := by
  cases x <;> simp_all

/-- Split a physical computational basis according to a public bit pattern. -/
noncomputable def publicFrameSplit {w : ℕ} (pattern : Fin w → Bool) :
    cvqcPrivate1_Word w ≃+ cvqcPrivate1_Word (Fintype.card {j // pattern j = false}) × cvqcPrivate1_Word (Fintype.card {j // pattern j = true}) where
  toFun x :=
    (fun j => x ((Fintype.equivFin {k // pattern k = false}).symm j).1,
     fun j => x ((Fintype.equivFin {k // pattern k = true}).symm j).1)
  invFun x j :=
    if hj : pattern j = false then
      x.1 (Fintype.equivFin {k // pattern k = false} ⟨j, hj⟩)
    else x.2 (Fintype.equivFin {k // pattern k = true} ⟨j, cvqcPrivate1_bool_true_of_not_false hj⟩)
  left_inv x := by
    funext j
    by_cases hj : pattern j = false <;> simp [hj]
  right_inv x := by
    apply Prod.ext <;> funext j
    · have h := ((Fintype.equivFin {k // pattern k = false}).symm j).property
      simp [h]
    · have h := ((Fintype.equivFin {k // pattern k = true}).symm j).property
      simp [h]
  map_add' _ _ := rfl

/-- The physically indexed CNOT pullback selects the reverse controls exactly on
coordinates marked by the public basis pattern. -/
theorem mixedControlBackward_publicFrame_coordinate {w : ℕ} (pattern : Fin w → Bool)
    (x : Fin 4 → cvqcPrivate1_Word w) (copy : Fin 4) (j : Fin w) :
    mixedControlBackward (publicFrameSplit pattern) x copy j =
      if pattern j then transversalBackwardReverse x copy j else transversalBackward x copy j := by
  by_cases hj : pattern j = false
  · fin_cases copy <;> simp [mixedControlBackward, publicFrameSplit, hj, transversalBackward]
  · have ht := cvqcPrivate1_bool_true_of_not_false hj
    fin_cases copy <;> simp [mixedControlBackward, publicFrameSplit, ht, transversalBackwardReverse]

private theorem cvqcPrivate1_publicFrameSplit_dot {w : ℕ} (pattern : Fin w → Bool) (x y : cvqcPrivate1_Word w) :
    x ⬝ᵥ y = (publicFrameSplit pattern x).1 ⬝ᵥ (publicFrameSplit pattern y).1 +
      (publicFrameSplit pattern x).2 ⬝ᵥ (publicFrameSplit pattern y).2 := by
  let q := Equiv.subtypeEquivRight (fun j : Fin w => show pattern j = true ↔ ¬ pattern j = false from
    ⟨fun h => by simp [h], cvqcPrivate1_bool_true_of_not_false⟩)
  let l := (Fintype.equivFin {j // pattern j = false}).symm
  let r := (Fintype.equivFin {j // pattern j = true}).symm.trans q
  let e := (l.sumCongr r).trans (Equiv.sumCompl (fun j => pattern j = false))
  unfold dotProduct
  rw [← Equiv.sum_comp e (fun j => x j * y j), Fintype.sum_sum_type]
  rfl

/-- Split-frame conjugation exchanges the phase and shift masks on the marked
coordinates, leaving all other coordinates in their original basis. -/
noncomputable def publicFrameMaskSwap {w : ℕ} (pattern : Fin w → Bool) (a z : cvqcPrivate1_Word w) : cvqcPrivate1_Word w × cvqcPrivate1_Word w :=
  let e := publicFrameSplit pattern
  (e.symm ((e a).1, (e z).2), e.symm ((e z).1, (e a).2))

/-- Partial Hadamard on a single live whole pair. -/
noncomputable def mixedSingleWalsh {w a b : ℕ} (split : cvqcPrivate1_Word w ≃+ cvqcPrivate1_Word a × cvqcPrivate1_Word b)
    (ψ : cvqcPrivate1_Word w → ℂ) (x : cvqcPrivate1_Word w) : ℂ :=
  binaryWalsh (fun y => ψ (split.symm ((split x).1, y))) (split x).2

/-- A product of four whole-copy inputs transforms one copy at a time. Each
factor may already be entangled across the entire gadget pair. -/
theorem mixedFourWalsh_product {w a b : ℕ} (split : cvqcPrivate1_Word w ≃+ cvqcPrivate1_Word a × cvqcPrivate1_Word b)
    (ψ : Fin 4 → cvqcPrivate1_Word w → ℂ) (x : Fin 4 → cvqcPrivate1_Word w) :
    mixedFourWalsh split (fun y => ∏ j : Fin 4, ψ j (y j)) x =
      ∏ j : Fin 4, mixedSingleWalsh split (ψ j) (x j) := by
  unfold mixedFourWalsh mixedSingleWalsh fourWalsh binaryWalsh
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, PauliBinary.sign_add]
  ring

private theorem cvqcPrivate1_walsh_const_smul {n : ℕ} (ψ : cvqcPrivate1_Word n → ℂ) (s : ℂ) (y : cvqcPrivate1_Word n) :
    binaryWalsh (fun x => s * ψ x) y = s * binaryWalsh ψ y := by
  unfold binaryWalsh
  have h (x : cvqcPrivate1_Word n) : PauliBinary.sign (y ⬝ᵥ x) * (s * ψ x) =
      s * (PauliBinary.sign (y ⬝ᵥ x) * ψ x) := by ring
  simp only [h, ← Finset.mul_sum]
  ring

/-- Arbitrary Pauli labels in the public mixed frame transform by the announced
coordinatewise swap, up to a scalar of unit modulus. -/
theorem mixedSingleWalsh_publicFrame_pauli {w : ℕ} (pattern : Fin w → Bool)
    (a z : cvqcPrivate1_Word w) (ψ : cvqcPrivate1_Word w → ℂ) (x : cvqcPrivate1_Word w) :
    let e := publicFrameSplit pattern
    let q := publicFrameMaskSwap pattern a z
    mixedSingleWalsh e (fun y => PauliBinary.sign (z ⬝ᵥ (y + a)) * ψ (y + a)) x =
      PauliBinary.sign ((e z).2 ⬝ᵥ (e a).2) *
        (PauliBinary.sign (q.2 ⬝ᵥ (x + q.1)) * mixedSingleWalsh e ψ (x + q.1)) := by
  dsimp only
  let e := publicFrameSplit pattern
  let q := publicFrameMaskSwap pattern a z
  let c := PauliBinary.sign ((e z).1 ⬝ᵥ ((e x).1 + (e a).1))
  let f := fun u => ψ (e.symm ((e x).1 + (e a).1, u))
  have he (u : cvqcPrivate1_Word (Fintype.card {j // pattern j = true})) :
      e.symm ((e x).1, u) + a = e.symm ((e x).1 + (e a).1, u + (e a).2) := by
    apply e.injective
    simp only [map_add, AddEquiv.apply_symm_apply]
    rfl
  have hArg (u : cvqcPrivate1_Word (Fintype.card {j // pattern j = true})) :
      PauliBinary.sign (z ⬝ᵥ (e.symm ((e x).1, u) + a)) * ψ (e.symm ((e x).1, u) + a) =
        c * (PauliBinary.sign ((e z).2 ⬝ᵥ (u + (e a).2)) * f (u + (e a).2)) := by
    rw [he, cvqcPrivate1_publicFrameSplit_dot pattern]
    change PauliBinary.sign ((e z).1 ⬝ᵥ (e (e.symm _)).1 + (e z).2 ⬝ᵥ (e (e.symm _)).2) * _ = _
    rw [e.apply_symm_apply, PauliBinary.sign_add, mul_assoc]
  have hX : e (x + q.1) = ((e x).1 + (e a).1, (e x).2 + (e z).2) := by
    simp only [map_add, q, publicFrameMaskSwap, e, AddEquiv.apply_symm_apply]
    rfl
  have hZ : e q.2 = ((e z).1, (e a).2) := e.apply_symm_apply _
  unfold mixedSingleWalsh
  change binaryWalsh (fun u => PauliBinary.sign (z ⬝ᵥ (e.symm ((e x).1, u) + a)) *
    ψ (e.symm ((e x).1, u) + a)) (e x).2 =
      PauliBinary.sign ((e z).2 ⬝ᵥ (e a).2) *
        (PauliBinary.sign (q.2 ⬝ᵥ (x + q.1)) *
          binaryWalsh (fun u => ψ (e.symm ((e (x + q.1)).1, u))) (e (x + q.1)).2)
  simp only [hArg, cvqcPrivate1_walsh_const_smul, binaryWalsh_xz]
  rw [cvqcPrivate1_publicFrameSplit_dot pattern]
  change _ = PauliBinary.sign ((e z).2 ⬝ᵥ (e a).2) *
    (PauliBinary.sign ((e q.2).1 ⬝ᵥ (e (x + q.1)).1 + (e q.2).2 ⬝ᵥ (e (x + q.1)).2) * _)
  rw [hX, hZ]
  simp only [c, f, ← mul_assoc, ← PauliBinary.sign_add]
  congr 2
  simp only [dotProduct_add]
  rw [dotProduct_comm (e z).2 (e a).2, dotProduct_comm (e x).2 (e a).2]
  let c₀ := (e z).1 ⬝ᵥ (e x).1 + (e z).1 ⬝ᵥ (e a).1
  let t := (e a).2 ⬝ᵥ (e z).2
  let r := (e a).2 ⬝ᵥ (e x).2
  have ht : t + t = 0 := (by decide : ∀ b : ZMod 2, b + b = 0) t
  have hc : t + (r + t) = r := by
    calc
      _ = r + (t + t) := by abel
      _ = r := by rw [ht, add_zero]
  change c₀ + r = t + (c₀ + (r + t))
  calc
    _ = c₀ + (t + (r + t)) := by rw [hc]
    _ = _ := by abel

/-- The schedule of reverse controls and complementary measurements refers only
to the physical endpoint and public target. -/
def gadgetPublicPattern {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (targetH : Bool) (j : Fin w) : Bool :=
  gadgetEndpointUsesX targetH (layout.symm j).1

/-- The common trap permutation only reindexes the wires within each endpoint. -/
def gadgetPermuteEndpoints {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (π : Equiv.Perm (Fin (cvqcPrivate1_Block v))) : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w :=
  ((Equiv.refl (GadgetEndpoint m)).prodCongr π).trans layout

theorem gadgetPublicPattern_permuteEndpoints {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (π : Equiv.Perm (Fin (cvqcPrivate1_Block v))) (targetH : Bool) :
    gadgetPublicPattern (gadgetPermuteEndpoints layout π) targetH = gadgetPublicPattern layout targetH := by
  funext j
  rfl

theorem gadgetPublicPattern_slot_coordinate {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w) (secret targetH : Bool)
    (slot : GadgetSlot m) (side : Fin 2) (j : Fin (cvqcPrivate1_Block v)) :
    gadgetPublicPattern layout targetH (gadgetSlotCoordinates layout secret
      (slot, finProdFinEquiv (side, j))) = gadgetEndpointUsesX targetH (slot, side) := by
  let e : Fin 2 × Fin (cvqcPrivate1_Block v) ≃ Fin (2 * cvqcPrivate1_Block v) := finProdFinEquiv
  let p := e.symm (e (side, j))
  change gadgetEndpointUsesX targetH
    (layout.symm (layout (gadgetEndpointLayout secret (slot, p.1), p.2))).1 = _
  rw [Equiv.symm_apply_apply, gadgetEndpointUsesX_layout]
  exact congrArg (fun q : Fin 2 × Fin (cvqcPrivate1_Block v) => gadgetEndpointUsesX targetH (slot, q.1))
    (e.symm_apply_apply (side, j))

/-- Return the common-frame byproduct to the physical coordinate basis. Its
definition uses only the public pattern and the fixed ciphertext masks. -/
noncomputable def gadgetPhysicalByproduct {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w) (targetH : Bool) (i : Fin 4)
    (P : MeasuredPaulis w) : cvqcPrivate1_Word w × cvqcPrivate1_Word w :=
  let q := replacementLabels i P.x P.z
  publicFrameMaskSwap (gadgetPublicPattern layout targetH) q.1 q.2

theorem gadgetPhysicalByproduct_permuteEndpoints {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w) (π : Equiv.Perm (Fin (cvqcPrivate1_Block v)))
    (targetH : Bool) (i : Fin 4) (P : MeasuredPaulis w) :
    gadgetPhysicalByproduct (gadgetPermuteEndpoints layout π) targetH i P =
      gadgetPhysicalByproduct layout targetH i P := by
  simp only [gadgetPhysicalByproduct, gadgetPublicPattern_permuteEndpoints]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetWholePairNormalization


set_option autoImplicit false

namespace QSampVerif.Distillation

open CSS PauliBinary

private abbrev cvqcPrivate2_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate2_Block (v : ℕ) := 3 * 7 ^ v

private def cvqcPrivate2_trapCoordinateEquiv (n : ℕ) : cvqcPrivate2_Word (3 * n) ≃ TrapCode.Block (Fin n) :=
  Equiv.arrowCongr (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3 * n)).symm (Equiv.refl (ZMod 2))

private theorem cvqcPrivate2_encodedFrame_sum (v : ℕ) (ψ : Bool → ℂ) (u : cvqcPrivate2_Word (cvqcPrivate2_Block v)) :
    (∑ b : Bool, framedTrapLogical v 1 b u * ψ b) =
      TrapCode.encodeWithTraps v (fun b (_ : Unit) => ψ b) (cvqcPrivate2_trapCoordinateEquiv (7 ^ v) u) () := by
  classical
  have hz : TrapCode.zeroPart (cvqcPrivate2_trapCoordinateEquiv (7 ^ v) u) = trapBlock u 1 := rfl
  have hd : TrapCode.dataPart (cvqcPrivate2_trapCoordinateEquiv (7 ^ v) u) = trapBlock u 0 := rfl
  have ht : TrapCode.plusTrapScale (Fin (7 ^ v)) = plusTrapAmplitude (7 ^ v) := by
    simp [TrapCode.plusTrapScale, plusTrapAmplitude]
  unfold TrapCode.encodeWithTraps framedTrapLogical
  rw [TrapCode.zeroTraps_iff, hz, hd, ht]
  by_cases h : trapBlock u 1 = 0
  · simp only [if_pos h, mul_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp [h]

private theorem cvqcPrivate2_encodedFrame_weight (v : ℕ) (ψ : Bool → ℂ) :
    (∑ u : cvqcPrivate2_Word (cvqcPrivate2_Block v), ‖∑ b : Bool, framedTrapLogical v 1 b u * ψ b‖ ^ 2) = ∑ b, ‖ψ b‖ ^ 2 := by
  simp only [cvqcPrivate2_encodedFrame_sum]
  rw [Equiv.sum_comp (cvqcPrivate2_trapCoordinateEquiv (7 ^ v)) (fun u => ‖TrapCode.encodeWithTraps v
    (fun b (_ : Unit) => ψ b) u ()‖ ^ 2)]
  exact TrapCode.encodeWithTraps_preserves_weight v (fun b (_ : Unit) => ψ b) ()

private def cvqcPrivate2_pairWordEquiv (n : ℕ) : cvqcPrivate2_Word n × cvqcPrivate2_Word n ≃ cvqcPrivate2_Word (2 * n) where
  toFun p := pairJoin ![p.1, p.2]
  invFun p := (pairBlock p 0, pairBlock p 1)
  left_inv p := by simp
  right_inv x := by
    funext i
    obtain ⟨⟨j, k⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin n ≃ _).surjective i
    fin_cases j <;> simp [pairJoin, pairBlock]

private noncomputable def cvqcPrivate2_encodedPairFrame (v : ℕ) (φ : Bool → Bool → ℂ) (x : cvqcPrivate2_Word (2 * cvqcPrivate2_Block v)) : ℂ :=
  ∑ a : Bool, framedTrapLogical v 1 a (pairBlock x 0) *
    (∑ b : Bool, framedTrapLogical v 1 b (pairBlock x 1) * φ a b)

private theorem cvqcPrivate2_encodedPairFrame_weight (v : ℕ) (φ : Bool → Bool → ℂ) :
    vectorWeight (cvqcPrivate2_encodedPairFrame v φ) = ∑ a : Bool, ∑ b : Bool, ‖φ a b‖ ^ 2 := by
  unfold vectorWeight
  rw [← Equiv.sum_comp (cvqcPrivate2_pairWordEquiv (cvqcPrivate2_Block v)), Fintype.sum_prod_type]
  have h (u w : cvqcPrivate2_Word (cvqcPrivate2_Block v)) :
      cvqcPrivate2_encodedPairFrame v φ (cvqcPrivate2_pairWordEquiv (cvqcPrivate2_Block v) (u, w)) =
        ∑ a : Bool, framedTrapLogical v 1 a u * (∑ b : Bool, framedTrapLogical v 1 b w * φ a b) := by
    simp [cvqcPrivate2_encodedPairFrame, cvqcPrivate2_pairWordEquiv]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [cvqcPrivate2_encodedFrame_weight]
  rw [Finset.sum_comm]
  simp only [cvqcPrivate2_encodedFrame_weight]

private theorem cvqcPrivate2_bellFrame_normalized (v : ℕ) : vectorWeight (trapPairAmplitudes v false) = 1 := by
  let c := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let φ := fun a b : Bool => if a = b then c else 0
  have h : trapPairAmplitudes v false = cvqcPrivate2_encodedPairFrame v φ := by
    funext x
    simp [trapPairAmplitudes, cvqcPrivate2_encodedPairFrame, φ, c]
    ring
  rw [h, cvqcPrivate2_encodedPairFrame_weight]
  have hc : ‖c‖ ^ 2 = 1 / 2 := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  norm_num [φ, Fintype.sum_bool, hc]

private theorem cvqcPrivate2_hadamardRaw_normalized (v : ℕ) : vectorWeight (trapHadamardAmplitudes v) = 1 := by
  have h : trapHadamardAmplitudes v = cvqcPrivate2_encodedPairFrame v hadamardPair := by
    funext x
    rw [trapHadamardAmplitudes_eq_encoded]
    unfold cvqcPrivate2_encodedPairFrame
    simp only [Fintype.sum_bool]
    ring
  rw [h, cvqcPrivate2_encodedPairFrame_weight]
  norm_num [Fintype.sum_bool, hadamardPair, norm_div]

private theorem cvqcPrivate2_walsh_weight {n : ℕ} (ψ : cvqcPrivate2_Word n → ℂ) : vectorWeight (binaryWalsh ψ) = vectorWeight ψ := by
  have ht : TrapCode.plusTrapScale (Fin n) = plusTrapAmplitude n := by
    simp [TrapCode.plusTrapScale, plusTrapAmplitude]
  simpa only [vectorWeight, TrapCode.fourier, binaryWalsh, ht] using
    TrapCode.fourier_preserves_weight (ι := Fin n) (Ref := Unit) (fun y _ => ψ y) ()

private theorem cvqcPrivate2_hadamardFrame_normalized (v : ℕ) : vectorWeight (trapHadamardCommonFrame v) = 1 := by
  rw [← cvqcPrivate2_hadamardRaw_normalized v]
  unfold vectorWeight
  rw [← Equiv.sum_comp (cvqcPrivate2_pairWordEquiv (cvqcPrivate2_Block v)) (fun x => ‖trapHadamardCommonFrame v x‖ ^ 2),
    ← Equiv.sum_comp (cvqcPrivate2_pairWordEquiv (cvqcPrivate2_Block v)) (fun x => ‖trapHadamardAmplitudes v x‖ ^ 2)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  have h (w : cvqcPrivate2_Word (cvqcPrivate2_Block v)) : trapHadamardCommonFrame v (cvqcPrivate2_pairWordEquiv (cvqcPrivate2_Block v) (u,w)) =
      binaryWalsh (fun y => trapHadamardAmplitudes v (cvqcPrivate2_pairWordEquiv (cvqcPrivate2_Block v) (u,y))) w := by
    simp [trapHadamardCommonFrame, cvqcPrivate2_pairWordEquiv]
  simp only [h]
  exact cvqcPrivate2_walsh_weight _

theorem gadgetSlotFrame_normalized (v : ℕ) (isH : Bool) :
    vectorWeight (gadgetSlotFrameAmplitudes v isH) = 1 := by
  cases isH
  · exact cvqcPrivate2_bellFrame_normalized v
  · exact cvqcPrivate2_hadamardFrame_normalized v

/-- The physical Bell and Hadamard slots each have total Born weight one. -/
theorem gadgetSlotPhysical_normalized (v : ℕ) (isH : Bool) :
    vectorWeight (if isH then trapHadamardAmplitudes v else trapPairAmplitudes v false) = 1 := by
  cases isH
  · exact cvqcPrivate2_bellFrame_normalized v
  · exact cvqcPrivate2_hadamardRaw_normalized v

/-- The entire physical gadget pair, including every Bell and Hadamard slot,
has unit Born weight in the common frame for either secret pairing. -/
theorem gadgetWholePair_normalized {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate2_Block v) ≃ Fin w)
    (secret targetH : Bool) : vectorWeight (gadgetWholePairAmplitudes layout secret targetH) = 1 := by
  let e := (Equiv.arrowCongr (gadgetSlotCoordinates layout secret).symm (Equiv.refl (ZMod 2))).trans
    (Equiv.curry (GadgetSlot m) (Fin (2 * cvqcPrivate2_Block v)) (ZMod 2))
  let f := fun (slot : GadgetSlot m) (x : cvqcPrivate2_Word (2 * cvqcPrivate2_Block v)) =>
    ‖gadgetSlotFrameAmplitudes v (gadgetSlotIsH targetH slot) x‖ ^ 2
  unfold vectorWeight gadgetWholePairAmplitudes
  simp only [norm_prod, ← Finset.prod_pow]
  change (∑ x : cvqcPrivate2_Word w, ∏ a, f a ((e x) a)) = _
  rw [Equiv.sum_comp e (fun x => ∏ a, f a (x a)), ← Fintype.prod_sum f]
  have h (a : GadgetSlot m) : (∑ y, f a y) = 1 := gadgetSlotFrame_normalized v _
  simp only [h, Finset.prod_const_one]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetPhysicalMeasurement


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker

private abbrev cvqcPrivate3_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate3_Copies (n : ℕ) := Fin 4 → cvqcPrivate3_Word n
private abbrev cvqcPrivate3_Reports (n : ℕ) := Fin 3 → cvqcPrivate3_Word n
private abbrev cvqcPrivate3_WMat (n : ℕ) := Matrix (cvqcPrivate3_Word n) (cvqcPrivate3_Word n) ℂ

/-- The physical Hadamard on all coordinates in the binary-word basis. -/
noncomputable def wordHadamard (n : ℕ) : cvqcPrivate3_WMat n :=
  Matrix.of fun x y => plusTrapAmplitude n * PauliBinary.sign (x ⬝ᵥ y)

theorem wordHadamard_apply {n : ℕ} (ψ : cvqcPrivate3_Word n → ℂ) :
    wordHadamard n *ᵥ ψ = binaryWalsh ψ := by
  funext x
  simp only [Matrix.mulVec, dotProduct, wordHadamard, Matrix.of_apply, binaryWalsh,
    mul_assoc, Finset.mul_sum]

private theorem cvqcPrivate3_word_add_eq_zero_iff {n : ℕ} (x y : cvqcPrivate3_Word n) : x + y = 0 ↔ x = y := by
  have hh : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
  constructor
  · intro h
    funext i
    exact (hh _ _).mp (congrFun h i)
  · rintro rfl
    funext i
    exact (hh _ _).mpr rfl

private theorem cvqcPrivate3_wordHadamard_scale (n : ℕ) :
    plusTrapAmplitude n ^ 2 * (Fintype.card (cvqcPrivate3_Word n) : ℂ) = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have he : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by exact_mod_cast hs
  simp only [plusTrapAmplitude, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, Nat.cast_ofNat, Complex.ofReal_inv]
  rw [← pow_mul, mul_comm n 2, pow_mul, inv_pow, he, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]

/-- The physically indexed Walsh matrix is an involution. -/
theorem wordHadamard_sq (n : ℕ) : wordHadamard n * wordHadamard n = 1 := by
  classical
  ext x z
  have h (y : cvqcPrivate3_Word n) : wordHadamard n x y * wordHadamard n y z =
      plusTrapAmplitude n ^ 2 * PauliBinary.sign ((x + z) ⬝ᵥ y) := by
    simp only [wordHadamard, Matrix.of_apply, add_dotProduct, PauliBinary.sign_add, dotProduct_comm y z]
    ring
  simp only [Matrix.mul_apply, h, ← Finset.mul_sum, sum_character_all_words, cvqcPrivate3_word_add_eq_zero_iff,
    Matrix.one_apply]
  split
  · exact cvqcPrivate3_wordHadamard_scale n
  · simp

/-- Apply H on the second group selected by the public frame. -/
noncomputable def basisRotate {w a b : ℕ} (e : cvqcPrivate3_Word w ≃+ cvqcPrivate3_Word a × cvqcPrivate3_Word b) : cvqcPrivate3_WMat w :=
  ((1 : cvqcPrivate3_WMat a) ⊗ₖ wordHadamard b).submatrix e e

/-- Measure the complementary group in X, with the marked group read in Z. -/
noncomputable def basisComplement {w a b : ℕ} (e : cvqcPrivate3_Word w ≃+ cvqcPrivate3_Word a × cvqcPrivate3_Word b) : cvqcPrivate3_WMat w :=
  (wordHadamard a ⊗ₖ (1 : cvqcPrivate3_WMat b)).submatrix e e

private theorem cvqcPrivate3_split_card {w a b : ℕ} (e : cvqcPrivate3_Word w ≃+ cvqcPrivate3_Word a × cvqcPrivate3_Word b) : w = a + b := by
  have h := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add] at h
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) h

private theorem cvqcPrivate3_wordHadamard_split {w a b : ℕ} (e : cvqcPrivate3_Word w ≃+ cvqcPrivate3_Word a × cvqcPrivate3_Word b)
    (hDot : ∀ x y, x ⬝ᵥ y = (e x).1 ⬝ᵥ (e y).1 + (e x).2 ⬝ᵥ (e y).2) :
    wordHadamard w = (wordHadamard a ⊗ₖ wordHadamard b).submatrix e e := by
  ext x y
  have hs : plusTrapAmplitude w = plusTrapAmplitude a * plusTrapAmplitude b := by
    simp only [plusTrapAmplitude, cvqcPrivate3_split_card e, pow_add]
  simp only [wordHadamard, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    hs, hDot, PauliBinary.sign_add]
  ring

/-- Measuring X after the public rotation measures X only on the complementary
physical coordinates. -/
theorem wordHadamard_mul_basisRotate {w a b : ℕ} (e : cvqcPrivate3_Word w ≃+ cvqcPrivate3_Word a × cvqcPrivate3_Word b)
    (hDot : ∀ x y, x ⬝ᵥ y = (e x).1 ⬝ᵥ (e y).1 + (e x).2 ⬝ᵥ (e y).2) :
    wordHadamard w * basisRotate e = basisComplement e := by
  rw [cvqcPrivate3_wordHadamard_split e hDot, basisRotate, basisComplement]
  change (wordHadamard a ⊗ₖ wordHadamard b).submatrix e.toEquiv e.toEquiv *
    ((1 : cvqcPrivate3_WMat a) ⊗ₖ wordHadamard b).submatrix e.toEquiv e.toEquiv = _
  rw [Matrix.submatrix_mul_equiv _ _ e.toEquiv, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, wordHadamard_sq]
  rfl

theorem basisRotate_sq {w a b : ℕ} (e : cvqcPrivate3_Word w ≃+ cvqcPrivate3_Word a × cvqcPrivate3_Word b) :
    basisRotate e * basisRotate e = 1 := by
  let M := (1 : cvqcPrivate3_WMat a) ⊗ₖ wordHadamard b
  change M.submatrix e.toEquiv e.toEquiv * M.submatrix e.toEquiv e.toEquiv = _
  rw [Matrix.submatrix_mul_equiv _ _ e.toEquiv]
  dsimp only [M]
  rw [← Matrix.mul_kronecker_mul,
    Matrix.one_mul, wordHadamard_sq, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem productSplit_word {w a b : ℕ} (e : cvqcPrivate3_Word w ≃+ cvqcPrivate3_Word a × cvqcPrivate3_Word b)
    (ψ : cvqcPrivate3_Word w → ℂ) (x : cvqcPrivate3_Word w) :
    (basisRotate e *ᵥ ψ) x = mixedSingleWalsh e ψ x := by
  change (∑ y, ((1 : cvqcPrivate3_WMat a) ⊗ₖ wordHadamard b) (e x) (e y) * ψ y) = _
  have h := Equiv.sum_comp e.toEquiv.symm (fun y => ((1 : cvqcPrivate3_WMat a) ⊗ₖ wordHadamard b) (e x) (e y) * ψ y)
  rw [← h]
  change (∑ t : cvqcPrivate3_Word a × cvqcPrivate3_Word b, ((1 : cvqcPrivate3_WMat a) ⊗ₖ wordHadamard b) (e x) (e (e.symm t)) *
    ψ (e.symm t)) = _
  simp only [AddEquiv.apply_symm_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  have hFirst (u : cvqcPrivate3_Word a) :
      (∑ v : cvqcPrivate3_Word b, if (e x).1 = u then wordHadamard b (e x).2 v * ψ (e.symm (u, v)) else 0) =
        if (e x).1 = u then ∑ v : cvqcPrivate3_Word b, wordHadamard b (e x).2 v * ψ (e.symm (u, v)) else 0 := by
    by_cases hu : (e x).1 = u <;> simp [hu]
  simp only [hFirst, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  change (∑ y, wordHadamard b (e x).2 y * ψ (e.symm ((e x).1, y))) = _
  exact congrFun (wordHadamard_apply (fun y => ψ (e.symm ((e x).1, y)))) (e x).2

/-- Apply four possibly distinct local basis matrices, allowing arbitrary entangled inputs. -/
def measurementBank {n : ℕ} (A : Fin 4 → cvqcPrivate3_WMat n) : Matrix (cvqcPrivate3_Copies n) (cvqcPrivate3_Copies n) ℂ :=
  Matrix.of fun x y => ∏ j : Fin 4, A j (x j) (y j)

theorem measurementBank_mul {n : ℕ} (A B : Fin 4 → cvqcPrivate3_WMat n) :
    measurementBank A * measurementBank B = measurementBank (fun j => A j * B j) := by
  ext x z
  change (∑ y : cvqcPrivate3_Copies n, (∏ j : Fin 4, A j (x j) (y j)) * (∏ j : Fin 4, B j (y j) (z j))) =
    ∏ j : Fin 4, ∑ y, A j (x j) y * B j y (z j)
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

private def cvqcPrivate3_copiesTuple (n : ℕ) : cvqcPrivate3_Word n × (cvqcPrivate3_Word n × (cvqcPrivate3_Word n × cvqcPrivate3_Word n)) ≃ cvqcPrivate3_Copies n where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv _ := rfl
  right_inv x := by funext j; fin_cases j <;> rfl

private theorem cvqcPrivate3_measurementBank_entry_expand {n : ℕ} (A : Fin 4 → cvqcPrivate3_WMat n)
    (ψ : cvqcPrivate3_Copies n → ℂ) (x : cvqcPrivate3_Copies n) :
    (measurementBank A *ᵥ ψ) x =
      ∑ y0, ∑ y1, ∑ y2, ∑ y3,
        (A 0 (x 0) y0 * A 1 (x 1) y1 * A 2 (x 2) y2 * A 3 (x 3) y3) * ψ ![y0, y1, y2, y3] := by
  change (∑ y, (∏ j : Fin 4, A j (x j) (y j)) * ψ y) = _
  rw [← Equiv.sum_comp (cvqcPrivate3_copiesTuple n) (fun y => (∏ j : Fin 4, A j (x j) (y j)) * ψ y)]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_four, cvqcPrivate3_copiesTuple]
  apply Finset.sum_congr rfl
  intro y0 _
  apply Finset.sum_congr rfl
  intro y1 _
  apply Finset.sum_congr rfl
  intro y2 _
  apply Finset.sum_congr rfl
  intro y3 _
  rfl

private theorem cvqcPrivate3_tuple_update_second_report {n : ℕ} (u : cvqcPrivate3_Word n) (r : cvqcPrivate3_Reports n) (y : cvqcPrivate3_Word n) :
    ![u, r 0, y, r 2] = Fin.cons u (Function.update r 1 y) := by
  funext j
  fin_cases j <;> simp [Function.update, Fin.isValue]
  rfl

private theorem cvqcPrivate3_tuple_cons_first {n : ℕ} (r : cvqcPrivate3_Reports n) (y : cvqcPrivate3_Word n) :
    ![y, r 0, r 1, r 2] = Fin.cons y r := by
  funext j
  fin_cases j <;> rfl

private theorem cvqcPrivate3_sum_fixed_if {α : Type*} [Fintype α] (p : Prop) [Decidable p] (f : α → ℂ) :
    (∑ x, if p then f x else 0) = if p then ∑ x, f x else 0 := by
  split <;> simp

theorem measurementBank_second_report {n : ℕ} (ψ : cvqcPrivate3_Copies n → ℂ)
    (u : cvqcPrivate3_Word n) (r : cvqcPrivate3_Reports n) :
    (measurementBank ![1, 1, wordHadamard n, 1] *ᵥ ψ) (Fin.cons u r) =
      binaryWalsh (fun y => ψ (Fin.cons u (Function.update r 1 y))) (r 1) := by
  rw [cvqcPrivate3_measurementBank_entry_expand]
  change (∑ y0, ∑ y1, ∑ y2, ∑ y3,
    (((1 : cvqcPrivate3_WMat n) u y0 * (1 : cvqcPrivate3_WMat n) (r 0) y1) * wordHadamard n (r 1) y2 *
      (1 : cvqcPrivate3_WMat n) (r 2) y3) * ψ ![y0, y1, y2, y3]) = _
  simp only [Matrix.one_apply, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [cvqcPrivate3_sum_fixed_if]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, cvqcPrivate3_tuple_update_second_report]
  exact congrFun (wordHadamard_apply (fun y => ψ (Fin.cons u (Function.update r 1 y)))) (r 1)

private theorem cvqcPrivate3_measurementBank_survivor {n : ℕ} (A : cvqcPrivate3_WMat n) (ψ : cvqcPrivate3_Copies n → ℂ)
    (u : cvqcPrivate3_Word n) (r : cvqcPrivate3_Reports n) :
    (measurementBank ![A, 1, 1, 1] *ᵥ ψ) (Fin.cons u r) =
      (A *ᵥ (fun y => ψ (Fin.cons y r))) u := by
  rw [cvqcPrivate3_measurementBank_entry_expand]
  change (∑ y0, ∑ y1, ∑ y2, ∑ y3,
    (A u y0 * (1 : cvqcPrivate3_WMat n) (r 0) y1 * (1 : cvqcPrivate3_WMat n) (r 1) y2 *
      (1 : cvqcPrivate3_WMat n) (r 2) y3) * ψ ![y0, y1, y2, y3]) = _
  simp only [Matrix.one_apply, mul_ite, ite_mul, zero_mul, mul_zero, mul_one]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, cvqcPrivate3_tuple_cons_first]
  rfl

private def cvqcPrivate3_splitCopies {w a b : ℕ} (e : cvqcPrivate3_Word w ≃+ cvqcPrivate3_Word a × cvqcPrivate3_Word b) :
    cvqcPrivate3_Copies w ≃ cvqcPrivate3_Copies a × cvqcPrivate3_Copies b where
  toFun x := (fun j => (e (x j)).1, fun j => (e (x j)).2)
  invFun x := fun j => e.symm (x.1 j, x.2 j)
  left_inv x := by funext j; exact e.symm_apply_apply (x j)
  right_inv x := by
    apply Prod.ext
    · funext j
      exact congrArg Prod.fst (e.apply_symm_apply (x.1 j, x.2 j))
    · funext j
      exact congrArg Prod.snd (e.apply_symm_apply (x.1 j, x.2 j))

theorem measurementBank_basisRotate {w a b : ℕ} (e : cvqcPrivate3_Word w ≃+ cvqcPrivate3_Word a × cvqcPrivate3_Word b)
    (ψ : cvqcPrivate3_Copies w → ℂ) :
    measurementBank (fun _ => basisRotate e) *ᵥ ψ = mixedFourWalsh e ψ := by
  classical
  funext x
  let u : cvqcPrivate3_Copies a := fun j => (e (x j)).1
  let v : cvqcPrivate3_Copies b := fun j => (e (x j)).2
  change (∑ y : cvqcPrivate3_Copies w, (∏ j : Fin 4, basisRotate e (x j) (y j)) * ψ y) = _
  rw [← Equiv.sum_comp (cvqcPrivate3_splitCopies e).symm
    (fun y => (∏ j : Fin 4, basisRotate e (x j) (y j)) * ψ y)]
  change (∑ y : cvqcPrivate3_Copies a × cvqcPrivate3_Copies b,
    (∏ j : Fin 4, basisRotate e (x j) (e.symm (y.1 j, y.2 j))) *
      ψ (fun j => e.symm (y.1 j, y.2 j))) = _
  have hEntry (j : Fin 4) (p : cvqcPrivate3_Word a) (q : cvqcPrivate3_Word b) :
      basisRotate e (x j) (e.symm (p, q)) =
        if u j = p then wordHadamard b (v j) q else 0 := by
    unfold basisRotate
    simp only [Matrix.submatrix_apply, AddEquiv.apply_symm_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, u, v]
  have hAll (p : cvqcPrivate3_Copies a) : (∀ j : Fin 4, j ∈ Finset.univ → u j = p j) ↔ u = p :=
    ⟨fun h => funext fun j => h j (Finset.mem_univ _), fun h j _ => congrFun h j⟩
  have hSign (y : cvqcPrivate3_Copies b) :
      (∏ j : Fin 4, wordHadamard b (v j) (y j)) =
        plusTrapAmplitude b ^ 4 * PauliBinary.sign (∑ j : Fin 4, v j ⬝ᵥ y j) := by
    simp only [Fin.prod_univ_four, Fin.sum_univ_four, wordHadamard, Matrix.of_apply,
      PauliBinary.sign_add]
    ring
  simp only [hEntry, Finset.prod_ite_zero, hAll, hSign, ite_mul, zero_mul, Fintype.sum_prod_type]
  simp_rw [cvqcPrivate3_sum_fixed_if]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
  rfl

/-- The raw mixed-basis measurement bank for the paper's copies 2, 3, and 4.
The survivor is kept in its original physical basis. -/
noncomputable def mixedPhysicalMeasurement {w a b : ℕ} (e : cvqcPrivate3_Word w ≃+ cvqcPrivate3_Word a × cvqcPrivate3_Word b) :
    Matrix (cvqcPrivate3_Copies w) (cvqcPrivate3_Copies w) ℂ :=
  measurementBank ![1, basisRotate e, basisComplement e, basisRotate e]

private theorem cvqcPrivate3_mixedPhysicalMeasurement_frame {w a b : ℕ} (e : cvqcPrivate3_Word w ≃+ cvqcPrivate3_Word a × cvqcPrivate3_Word b)
    (hDot : ∀ x y, x ⬝ᵥ y = (e x).1 ⬝ᵥ (e y).1 + (e x).2 ⬝ᵥ (e y).2) :
    measurementBank ![basisRotate e, 1, 1, 1] * mixedPhysicalMeasurement e =
      measurementBank ![1, 1, wordHadamard w, 1] * measurementBank (fun _ => basisRotate e) := by
  unfold mixedPhysicalMeasurement
  rw [measurementBank_mul, measurementBank_mul]
  congr 1
  funext j
  fin_cases j <;> simp [wordHadamard_mul_basisRotate e hDot]

/-- Before any decoded check, the physically measured branch equals the common
Z/X/Z branch after rotating only the surviving coordinates. -/
theorem rawMixedMeasurement_frame {w a b : ℕ} (e : cvqcPrivate3_Word w ≃+ cvqcPrivate3_Word a × cvqcPrivate3_Word b)
    (hDot : ∀ x y, x ⬝ᵥ y = (e x).1 ⬝ᵥ (e y).1 + (e x).2 ⬝ᵥ (e y).2)
    (ψ : cvqcPrivate3_Copies w → ℂ) (r : cvqcPrivate3_Reports w) (u : cvqcPrivate3_Word w) :
    mixedSingleWalsh e (fun y => (mixedPhysicalMeasurement e *ᵥ ψ) (Fin.cons y r)) u =
      binaryWalsh (fun y => mixedFourWalsh e ψ (Fin.cons u (Function.update r 1 y))) (r 1) := by
  rw [← productSplit_word, ← cvqcPrivate3_measurementBank_survivor]
  rw [Matrix.mulVec_mulVec, cvqcPrivate3_mixedPhysicalMeasurement_frame e hDot, ← Matrix.mulVec_mulVec,
    measurementBank_basisRotate]
  exact measurementBank_second_report _ u r

theorem publicSplit_dot {w : ℕ} (pattern : Fin w → Bool) (x y : cvqcPrivate3_Word w) :
    x ⬝ᵥ y = (publicFrameSplit pattern x).1 ⬝ᵥ (publicFrameSplit pattern y).1 +
      (publicFrameSplit pattern x).2 ⬝ᵥ (publicFrameSplit pattern y).2 := by
  let q := Equiv.subtypeEquivRight (fun j : Fin w => show pattern j = true ↔ ¬ pattern j = false from
    ⟨fun h => by simp [h], fun h => by cases e : pattern j <;> simp_all⟩)
  let l := (Fintype.equivFin {j // pattern j = false}).symm
  let r := (Fintype.equivFin {j // pattern j = true}).symm.trans q
  let e := (l.sumCongr r).trans (Equiv.sumCompl (fun j => pattern j = false))
  unfold dotProduct
  rw [← Equiv.sum_comp e (fun j => x j * y j), Fintype.sum_sum_type]
  rfl

private abbrev cvqcPrivate3_Block (v : ℕ) := 3 * 7 ^ v

/-- All strict slot checks on a decoded physical three-copy report. -/
def gadgetStrictAccept {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate3_Block v) ≃ Fin w) (secret targetH : Bool) (r : cvqcPrivate3_Reports w) : Prop :=
  (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) false (gadgetSlotRead layout secret slot (r 0))) ∧
    (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) true (gadgetSlotRead layout secret slot (r 1))) ∧
    (∀ slot, trapPairAccept v (gadgetSlotIsH targetH slot) false (gadgetSlotRead layout secret slot (r 2)))

/-- The original physical-basis measured branch, followed by all the actual
strict decoded slot acceptance tests. -/
noncomputable def acceptedGadgetPhysical {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate3_Block v) ≃ Fin w) (secret targetH : Bool)
    (ψ : cvqcPrivate3_Copies w → ℂ) (r : cvqcPrivate3_Reports w) : cvqcPrivate3_Word w → ℂ :=
  open Classical in
  if gadgetStrictAccept layout secret targetH r then
    fun u => (mixedPhysicalMeasurement (publicFrameSplit (gadgetPublicPattern layout targetH)) *ᵥ ψ) (Fin.cons u r)
  else 0

/-- Exact physical accepted-branch equality, keeping every reported bit and
allowing arbitrary joint amplitudes across slots and copies. -/
theorem acceptedGadgetPhysical_frame {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate3_Block v) ≃ Fin w) (secret targetH : Bool)
    (ψ : cvqcPrivate3_Copies w → ℂ) (r : cvqcPrivate3_Reports w) (u : cvqcPrivate3_Word w) :
    let e := publicFrameSplit (gadgetPublicPattern layout targetH)
    mixedSingleWalsh e (acceptedGadgetPhysical layout secret targetH ψ r) u =
      acceptedGadgetCommonFrame layout secret targetH (mixedFourWalsh e ψ) u r := by
  classical
  dsimp only
  unfold acceptedGadgetPhysical acceptedGadgetCommonFrame gadgetStrictAccept
  split
  · exact rawMixedMeasurement_frame _ (publicSplit_dot _) ψ r u
  · simp [mixedSingleWalsh, binaryWalsh]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetWholePairPhysicalFrame


set_option autoImplicit false

namespace QSampVerif.Distillation

private abbrev cvqcPrivate4_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate4_Block (v : ℕ) := 3 * 7 ^ v

private abbrev cvqcPrivate4_HSlot (m : ℕ) (targetH : Bool) :=
  { k : GadgetSlot m // gadgetSlotIsH targetH k = true }

private abbrev cvqcPrivate4_PhysicalX {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w) (targetH : Bool) :=
  { j : Fin w // gadgetPublicPattern layout targetH j = true }

private theorem cvqcPrivate4_physicalX_endpoint {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w)
    (targetH : Bool) (j : cvqcPrivate4_PhysicalX layout targetH) :
    (layout.symm j.1).1.2 = 1 ∧ gadgetSlotIsH targetH (layout.symm j.1).1.1 = true := by
  simpa [gadgetPublicPattern, gadgetEndpointUsesX] using j.2

private theorem cvqcPrivate4_activeSlot_coordinate_true {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w)
    (targetH : Bool) (h : cvqcPrivate4_HSlot m targetH) (q : Fin (cvqcPrivate4_Block v)) :
    gadgetPublicPattern layout targetH (layout ((h.1,1),q)) = true := by
  simp [gadgetPublicPattern, gadgetEndpointUsesX, h.2]

private def cvqcPrivate4_activeCoordinates {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w)
    (targetH : Bool) : cvqcPrivate4_PhysicalX layout targetH ≃ cvqcPrivate4_HSlot m targetH × Fin (cvqcPrivate4_Block v) where
  toFun j := (⟨(layout.symm j.1).1.1, (cvqcPrivate4_physicalX_endpoint layout targetH j).2⟩, (layout.symm j.1).2)
  invFun p := ⟨layout ((p.1.1, 1), p.2), cvqcPrivate4_activeSlot_coordinate_true layout targetH p.1 p.2⟩
  left_inv j := by
    apply Subtype.ext
    change layout (((layout.symm j.1).1.1, 1), (layout.symm j.1).2) = j.1
    rw [← (cvqcPrivate4_physicalX_endpoint layout targetH j).1]
    exact layout.apply_symm_apply _
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change (layout.symm (layout ((p.1.1, 1), p.2))).1.1 = p.1.1
      rw [Equiv.symm_apply_apply]
    · change (layout.symm (layout ((p.1.1, 1), p.2))).2 = p.2
      rw [Equiv.symm_apply_apply]

private noncomputable def cvqcPrivate4_activeWords {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w)
    (targetH : Bool) : cvqcPrivate4_Word (Fintype.card (cvqcPrivate4_PhysicalX layout targetH)) ≃ (cvqcPrivate4_HSlot m targetH → cvqcPrivate4_Word (cvqcPrivate4_Block v)) :=
  let e := (Fintype.equivFin (cvqcPrivate4_PhysicalX layout targetH)).symm.trans (cvqcPrivate4_activeCoordinates layout targetH)
  (Equiv.arrowCongr e (Equiv.refl (ZMod 2))).trans
    (Equiv.curry (cvqcPrivate4_HSlot m targetH) (Fin (cvqcPrivate4_Block v)) (ZMod 2))

private theorem cvqcPrivate4_activeWord_projection {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w)
    (targetH : Bool) (x : cvqcPrivate4_Word w) (s : cvqcPrivate4_HSlot m targetH) (j : Fin (cvqcPrivate4_Block v)) :
    cvqcPrivate4_activeWords layout targetH ((publicFrameSplit (gadgetPublicPattern layout targetH) x).2) s j =
      x (layout ((s.1,1),j)) := by
  let e := Fintype.equivFin (cvqcPrivate4_PhysicalX layout targetH)
  let t : cvqcPrivate4_PhysicalX layout targetH := (cvqcPrivate4_activeCoordinates layout targetH).symm (s, j)
  change x (e.symm (e t)).1 = x (layout ((s.1,1),j))
  rw [Equiv.symm_apply_apply]
  rfl

private theorem cvqcPrivate4_replace_unmarked {w : ℕ} (pattern : Fin w → Bool) (x : cvqcPrivate4_Word w)
    (u : cvqcPrivate4_Word (Fintype.card { j // pattern j = true })) (j : Fin w) (h : pattern j = false) :
    (publicFrameSplit pattern).symm ((publicFrameSplit pattern x).1, u) j = x j := by
  simp [publicFrameSplit, h]

private theorem cvqcPrivate4_replace_active {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w)
    (targetH : Bool) (x : cvqcPrivate4_Word w) (u : cvqcPrivate4_Word (Fintype.card (cvqcPrivate4_PhysicalX layout targetH)))
    (s : cvqcPrivate4_HSlot m targetH) (j : Fin (cvqcPrivate4_Block v)) :
    (publicFrameSplit (gadgetPublicPattern layout targetH)).symm
      ((publicFrameSplit (gadgetPublicPattern layout targetH) x).1, u) (layout ((s.1,1),j)) =
        cvqcPrivate4_activeWords layout targetH u s j := by
  have h := cvqcPrivate4_activeSlot_coordinate_true layout targetH s j
  have he : (cvqcPrivate4_activeCoordinates layout targetH).symm (s, j) =
      ⟨layout ((s.1, 1), j), h⟩ := rfl
  change _ = u ((Fintype.equivFin (cvqcPrivate4_PhysicalX layout targetH)) ((cvqcPrivate4_activeCoordinates layout targetH).symm (s,j)))
  rw [he]
  simp [publicFrameSplit, h]

private theorem cvqcPrivate4_slotCoordinate_endpoint {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w)
    (secret : Bool) (slot : GadgetSlot m) (side : Fin 2) (j : Fin (cvqcPrivate4_Block v)) :
    gadgetSlotCoordinates layout secret (slot, finProdFinEquiv (side, j)) =
      layout (gadgetEndpointLayout secret (slot, side),j) := by
  let e : Fin 2 × Fin (cvqcPrivate4_Block v) ≃ Fin (2 * cvqcPrivate4_Block v) := finProdFinEquiv
  change layout (gadgetEndpointLayout secret (slot, (e.symm (e (side,j))).1), (e.symm (e (side,j))).2) = _
  rw [Equiv.symm_apply_apply]

private theorem cvqcPrivate4_slotRead_endpoint {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w)
    (secret : Bool) (x : cvqcPrivate4_Word w) (slot : GadgetSlot m) (side : Fin 2) (j : Fin (cvqcPrivate4_Block v)) :
    pairBlock (gadgetSlotRead layout secret slot x) side j =
      x (layout (gadgetEndpointLayout secret (slot, side),j)) := by
  change x (gadgetSlotCoordinates layout secret (slot, finProdFinEquiv (side, j))) = _
  rw [cvqcPrivate4_slotCoordinate_endpoint]

private theorem cvqcPrivate4_endpoint_second_fixed {m : ℕ} (secret : Bool) (slot : GadgetSlot m) :
    gadgetEndpointLayout secret (slot, 1) = (slot, 1) := by
  rcases slot with ⟨b, layer, track, i⟩
  rfl

private theorem cvqcPrivate4_unmarked_slot_replace {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w)
    (secret targetH : Bool) (x : cvqcPrivate4_Word w) (u : cvqcPrivate4_Word (Fintype.card (cvqcPrivate4_PhysicalX layout targetH)))
    (slot : GadgetSlot m) (h : ¬ gadgetSlotIsH targetH slot = true) :
    let e := publicFrameSplit (gadgetPublicPattern layout targetH)
    gadgetSlotRead layout secret slot (e.symm ((e x).1,u)) = gadgetSlotRead layout secret slot x := by
  dsimp only
  funext i
  obtain ⟨⟨side,j⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (cvqcPrivate4_Block v) ≃ _).surjective i
  have hFalse : gadgetEndpointUsesX targetH (slot,side) = false := by
    simp [gadgetEndpointUsesX, h]
  change _ = x (gadgetSlotCoordinates layout secret (slot, finProdFinEquiv (side,j)))
  exact cvqcPrivate4_replace_unmarked _ x u _ ((gadgetPublicPattern_slot_coordinate layout secret targetH slot side j).trans hFalse)

private theorem cvqcPrivate4_marked_slot_replace {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w)
    (secret targetH : Bool) (x : cvqcPrivate4_Word w) (u : cvqcPrivate4_Word (Fintype.card (cvqcPrivate4_PhysicalX layout targetH)))
    (slot : cvqcPrivate4_HSlot m targetH) :
    let e := publicFrameSplit (gadgetPublicPattern layout targetH)
    gadgetSlotRead layout secret slot.1 (e.symm ((e x).1,u)) =
      pairJoin ![pairBlock (gadgetSlotRead layout secret slot.1 x) 0, cvqcPrivate4_activeWords layout targetH u slot] := by
  dsimp only
  funext i
  obtain ⟨⟨side,j⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (cvqcPrivate4_Block v) ≃ _).surjective i
  let e := publicFrameSplit (gadgetPublicPattern layout targetH)
  change e.symm ((e x).1,u) (gadgetSlotCoordinates layout secret (slot.1, finProdFinEquiv (side,j))) = _
  have hRight : pairJoin ![pairBlock (gadgetSlotRead layout secret slot.1 x) 0, cvqcPrivate4_activeWords layout targetH u slot]
      (finProdFinEquiv (side,j)) =
      (![pairBlock (gadgetSlotRead layout secret slot.1 x) 0, cvqcPrivate4_activeWords layout targetH u slot] : Fin 2 → cvqcPrivate4_Word (cvqcPrivate4_Block v))
        side j := by
    exact congrFun (pairBlock_pairJoin _ side) j
  rw [hRight]
  fin_cases side
  · have hFalse : gadgetEndpointUsesX targetH (slot.1,0) = false := rfl
    exact cvqcPrivate4_replace_unmarked _ x u _ ((gadgetPublicPattern_slot_coordinate layout secret targetH _ _ _).trans hFalse)
  · rw [cvqcPrivate4_slotCoordinate_endpoint]
    change e.symm ((e x).1, u) (layout (gadgetEndpointLayout secret (slot.1, (1 : Fin 2)),j)) =
      cvqcPrivate4_activeWords layout targetH u slot j
    rw [cvqcPrivate4_endpoint_second_fixed]
    exact cvqcPrivate4_replace_active layout targetH x u slot j

/-- Physical gadget-pair input before changing the basis on its public
Hadamard second endpoints. -/
noncomputable def gadgetWholePairPhysicalAmplitudes {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w) (secret targetH : Bool) (x : cvqcPrivate4_Word w) : ℂ :=
  ∏ s : GadgetSlot m,
    if gadgetSlotIsH targetH s then trapHadamardAmplitudes v (gadgetSlotRead layout secret s x)
    else trapPairAmplitudes v false (gadgetSlotRead layout secret s x)

private abbrev cvqcPrivate4_BellSlot (m : ℕ) (targetH : Bool) :=
  { k : GadgetSlot m // ¬ gadgetSlotIsH targetH k = true }

private theorem cvqcPrivate4_product_split_slots {m : ℕ} (targetH : Bool) (f : GadgetSlot m → ℂ) :
    (∏ j, f j) = (∏ j : cvqcPrivate4_HSlot m targetH, f j.1) * ∏ j : cvqcPrivate4_BellSlot m targetH, f j.1 := by
  rw [← Equiv.prod_comp (Equiv.sumCompl (fun j : GadgetSlot m => gadgetSlotIsH targetH j = true)) f,
    Fintype.prod_sum_type]
  rfl

private theorem cvqcPrivate4_sign_sum_slots {I : Type*} [Fintype I] (f : I → ZMod 2) :
    PauliBinary.sign (∑ j, f j) = ∏ j, PauliBinary.sign (f j) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, PauliBinary.sign_add, ih]

private theorem cvqcPrivate4_activeDotProduct {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w)
    (targetH : Bool) (x u : cvqcPrivate4_Word (Fintype.card (cvqcPrivate4_PhysicalX layout targetH))) :
    x ⬝ᵥ u = ∑ s : cvqcPrivate4_HSlot m targetH, cvqcPrivate4_activeWords layout targetH x s ⬝ᵥ cvqcPrivate4_activeWords layout targetH u s := by
  let e := (Fintype.equivFin (cvqcPrivate4_PhysicalX layout targetH)).symm.trans (cvqcPrivate4_activeCoordinates layout targetH)
  unfold dotProduct
  rw [← Equiv.sum_comp e.symm (fun j => x j * u j), Fintype.sum_prod_type]
  rfl

/-- Applying the public partial Hadamard to the actual tensor of privately
paired Bell and Hadamard slots yields the exact common-frame CSS amplitudes. -/
theorem gadgetWholePairPhysical_to_common {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate4_Block v) ≃ Fin w)
    (secret targetH : Bool) (x : cvqcPrivate4_Word w) :
    mixedSingleWalsh (publicFrameSplit (gadgetPublicPattern layout targetH))
      (gadgetWholePairPhysicalAmplitudes layout secret targetH) x =
        gadgetWholePairAmplitudes layout secret targetH x := by
  classical
  let e := publicFrameSplit (gadgetPublicPattern layout targetH)
  let U := cvqcPrivate4_activeWords layout targetH
  let A := cvqcPrivate4_HSlot m targetH
  let slots := fun s => gadgetSlotRead layout secret s x
  let c := ∏ j : cvqcPrivate4_BellSlot m targetH, trapPairAmplitudes v false (slots j.1)
  let f := fun (j : cvqcPrivate4_HSlot m targetH) (u : cvqcPrivate4_Word (cvqcPrivate4_Block v)) =>
    PauliBinary.sign (pairBlock (slots j.1) 1 ⬝ᵥ u) *
      trapHadamardAmplitudes v (pairJoin ![pairBlock (slots j.1) 0, u])
  have hWords (j : cvqcPrivate4_HSlot m targetH) : U (e x).2 j = pairBlock (slots j.1) 1 := by
    funext k
    change cvqcPrivate4_activeWords layout targetH ((publicFrameSplit (gadgetPublicPattern layout targetH) x).2) j k =
      pairBlock (gadgetSlotRead layout secret j.1 x) 1 k
    rw [cvqcPrivate4_activeWord_projection, cvqcPrivate4_slotRead_endpoint, cvqcPrivate4_endpoint_second_fixed]
  have hTerm (u : cvqcPrivate4_Word (Fintype.card (cvqcPrivate4_PhysicalX layout targetH))) :
      PauliBinary.sign ((e x).2 ⬝ᵥ u) *
        gadgetWholePairPhysicalAmplitudes layout secret targetH (e.symm ((e x).1, u)) =
      (∏ j : cvqcPrivate4_HSlot m targetH, f j (U u j)) * c := by
    have hDot := cvqcPrivate4_activeDotProduct layout targetH (e x).2 u
    change (e x).2 ⬝ᵥ u = ∑ j : cvqcPrivate4_HSlot m targetH, U (e x).2 j ⬝ᵥ U u j at hDot
    rw [hDot, cvqcPrivate4_sign_sum_slots]
    simp only [hWords]
    unfold gadgetWholePairPhysicalAmplitudes
    rw [cvqcPrivate4_product_split_slots targetH]
    have hA (j : cvqcPrivate4_HSlot m targetH) :
        (if gadgetSlotIsH targetH j.1 then
          trapHadamardAmplitudes v (gadgetSlotRead layout secret j.1 (e.symm ((e x).1, u)))
         else trapPairAmplitudes v false (gadgetSlotRead layout secret j.1 (e.symm ((e x).1, u)))) =
        trapHadamardAmplitudes v (pairJoin ![pairBlock (slots j.1) 0, U u j]) := by
      rw [if_pos j.2]
      exact congrArg (trapHadamardAmplitudes v) (cvqcPrivate4_marked_slot_replace layout secret targetH x u j)
    have hB (j : cvqcPrivate4_BellSlot m targetH) :
        (if gadgetSlotIsH targetH j.1 then
          trapHadamardAmplitudes v (gadgetSlotRead layout secret j.1 (e.symm ((e x).1, u)))
         else trapPairAmplitudes v false (gadgetSlotRead layout secret j.1 (e.symm ((e x).1, u)))) =
        trapPairAmplitudes v false (slots j.1) := by
      rw [if_neg j.2]
      exact congrArg (trapPairAmplitudes v false) (cvqcPrivate4_unmarked_slot_replace layout secret targetH x u j.1 j.2)
    simp only [hA, hB, c, f, Finset.prod_mul_distrib, mul_assoc]
  have hGoal : gadgetWholePairAmplitudes layout secret targetH x =
      (∏ j : cvqcPrivate4_HSlot m targetH, plusTrapAmplitude (cvqcPrivate4_Block v) * ∑ u : cvqcPrivate4_Word (cvqcPrivate4_Block v), f j u) * c := by
    unfold gadgetWholePairAmplitudes
    rw [cvqcPrivate4_product_split_slots targetH]
    have hA (j : cvqcPrivate4_HSlot m targetH) :
        gadgetSlotFrameAmplitudes v (gadgetSlotIsH targetH j.1) (slots j.1) =
          plusTrapAmplitude (cvqcPrivate4_Block v) * ∑ u : cvqcPrivate4_Word (cvqcPrivate4_Block v), f j u := by
      rw [j.2]
      rfl
    have hB (j : cvqcPrivate4_BellSlot m targetH) :
        gadgetSlotFrameAmplitudes v (gadgetSlotIsH targetH j.1) (slots j.1) =
          trapPairAmplitudes v false (slots j.1) := by
      unfold gadgetSlotFrameAmplitudes
      rw [if_neg j.2]
    simp only [hA, hB, c, slots]
  have hCard : Fintype.card (cvqcPrivate4_PhysicalX layout targetH) = cvqcPrivate4_Block v * Fintype.card (cvqcPrivate4_HSlot m targetH) := by
    rw [Fintype.card_congr (cvqcPrivate4_activeCoordinates layout targetH), Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  have hScale : plusTrapAmplitude (Fintype.card (cvqcPrivate4_PhysicalX layout targetH)) =
      ∏ _ : cvqcPrivate4_HSlot m targetH, plusTrapAmplitude (cvqcPrivate4_Block v) := by
    rw [Finset.prod_const, Finset.card_univ]
    simp only [plusTrapAmplitude, hCard, pow_mul]
  change plusTrapAmplitude (Fintype.card (cvqcPrivate4_PhysicalX layout targetH)) *
    (∑ u : cvqcPrivate4_Word (Fintype.card (cvqcPrivate4_PhysicalX layout targetH)),
      PauliBinary.sign ((e x).2 ⬝ᵥ u) *
        gadgetWholePairPhysicalAmplitudes layout secret targetH (e.symm ((e x).1,u))) = _
  simp only [hTerm, ← Finset.sum_mul]
  rw [Equiv.sum_comp U (fun u => ∏ j : cvqcPrivate4_HSlot m targetH, f j (u j)), ← Fintype.prod_sum f, hScale,
    ← mul_assoc, ← Finset.prod_mul_distrib, hGoal]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetPhysicalOneFault


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev cvqcPrivate5_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate5_Key (n : ℕ) := cvqcPrivate5_Word n × cvqcPrivate5_Word n
private abbrev cvqcPrivate5_Copies (n : ℕ) := Fin 4 → cvqcPrivate5_Word n
private abbrev cvqcPrivate5_Reports (n : ℕ) := Fin 3 → cvqcPrivate5_Word n
private abbrev cvqcPrivate5_Block (v : ℕ) := 3 * 7 ^ v

theorem wordPadMatrix_apply {w : ℕ} (p : cvqcPrivate5_Key w) (ψ : cvqcPrivate5_Word w → ℂ) (x : cvqcPrivate5_Word w) :
    (wordPadMatrix p *ᵥ ψ) x = PauliBinary.sign (p.2 ⬝ᵥ (x + p.1)) * ψ (x + p.1) := by
  change (∑ y : cvqcPrivate5_Word w, wordPadMatrix p x y * ψ y) = _
  simp only [wordPadMatrix_entry, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem bank_wordPad_apply {w : ℕ} (a z : cvqcPrivate5_Copies w) (ψ : cvqcPrivate5_Copies w → ℂ) :
    measurementBank (fun j => wordPadMatrix (a j, z j)) *ᵥ ψ = pauliCopies a z ψ := by
  classical
  funext x
  change (∑ y : cvqcPrivate5_Copies w, (∏ j : Fin 4, wordPadMatrix (a j, z j) (x j) (y j)) * ψ y) = _
  rw [Finset.sum_eq_single (x + a)]
  · simp [pauliCopies, wordPadMatrix_entry]
  · intro y _ hy
    have hj : ∃ j : Fin 4, y j ≠ x j + a j := by
      by_contra! h
      exact hy (funext h)
    obtain ⟨j,hj⟩ := hj
    have h0 : wordPadMatrix (a j, z j) (x j) (y j) = 0 := by
      rw [wordPadMatrix_entry, if_neg hj]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
  · simp

theorem bank_scaled {w : ℕ} (c : Fin 4 → ℂ) (T : Fin 4 → Matrix (cvqcPrivate5_Word w) (cvqcPrivate5_Word w) ℂ) :
    measurementBank (fun j => c j • T j) = (∏ j, c j) • measurementBank T := by
  ext x y
  simp only [measurementBank, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

noncomputable def framePadSign {w : ℕ} (pattern : Fin w → Bool) (p : cvqcPrivate5_Key w) : ℂ :=
  let e := publicFrameSplit pattern
  PauliBinary.sign ((e p.2).2 ⬝ᵥ (e p.1).2)

theorem framePadSign_norm {w : ℕ} (pattern : Fin w → Bool) (p : cvqcPrivate5_Key w) :
    ‖framePadSign pattern p‖ = 1 := by
  unfold framePadSign
  dsimp only
  generalize ((publicFrameSplit pattern p.2).2 ⬝ᵥ (publicFrameSplit pattern p.1).2) = a
  obtain ha | ha := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a
  all_goals simp [ha]

theorem basisRotate_wordPad {w : ℕ} (pattern : Fin w → Bool) (p : cvqcPrivate5_Key w) :
    let e := publicFrameSplit pattern
    basisRotate e * wordPadMatrix p =
      framePadSign pattern p • (wordPadMatrix (publicFrameMaskSwap pattern p.1 p.2) * basisRotate e) := by
  dsimp only
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext x
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul,
    productSplit_word, wordPadMatrix_apply, framePadSign]
  have hp : wordPadMatrix p *ᵥ ψ =
      fun y => PauliBinary.sign (p.2 ⬝ᵥ (y + p.1)) * ψ (y + p.1) :=
    funext fun y => wordPadMatrix_apply p ψ y
  rw [hp]
  exact mixedSingleWalsh_publicFrame_pauli pattern p.1 p.2 ψ x

/-- Conjugating the measured-copy Paulis by the public partial Hadamard neither
factors the incoming state nor loses its correlations among the four copies. -/
theorem mixedFourWalsh_wordPad {w : ℕ} (pattern : Fin w → Bool) (a z : cvqcPrivate5_Copies w) (ψ : cvqcPrivate5_Copies w → ℂ) :
    let e := publicFrameSplit pattern
    let p := fun j => publicFrameMaskSwap pattern (a j) (z j)
    let c := ∏ j : Fin 4, framePadSign pattern (a j, z j)
    mixedFourWalsh e (pauliCopies a z ψ) =
      c • pauliCopies (fun j => (p j).1) (fun j => (p j).2) (mixedFourWalsh e ψ) := by
  dsimp only
  let e := publicFrameSplit pattern
  let p := fun j => publicFrameMaskSwap pattern (a j) (z j)
  rw [← measurementBank_basisRotate, ← bank_wordPad_apply, Matrix.mulVec_mulVec, measurementBank_mul]
  have he : (fun j : Fin 4 => basisRotate (publicFrameSplit pattern) * wordPadMatrix (a j,z j)) =
      fun j : Fin 4 => framePadSign pattern (a j,z j) • (wordPadMatrix (p j) * basisRotate e) :=
    funext fun j => basisRotate_wordPad pattern (a j,z j)
  rw [he]
  rw [bank_scaled, ← measurementBank_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← measurementBank_basisRotate, bank_wordPad_apply]

private theorem cvqcPrivate5_swap_masks_zero {w : ℕ} (p : Fin w → Bool) :
    publicFrameMaskSwap p 0 0 = (0,0) := by
  unfold publicFrameMaskSwap
  simp

/-- Express a measured-only physical Pauli in the public common coordinates. -/
noncomputable def commonFramePaulis {w : ℕ} (p : Fin w → Bool) (Q : MeasuredPaulis w) :
    MeasuredPaulis w where
  x := fun j => (publicFrameMaskSwap p (Q.x j) (Q.z j)).1
  z := fun j => (publicFrameMaskSwap p (Q.x j) (Q.z j)).2
  x_survivor := by simp only [Q.x_survivor, Q.z_survivor, cvqcPrivate5_swap_masks_zero]
  z_survivor := by simp only [Q.x_survivor, Q.z_survivor, cvqcPrivate5_swap_masks_zero]

theorem acceptedCommonFrame_smul {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate5_Block v) ≃ Fin w)
    (secret targetH : Bool) (ψ : cvqcPrivate5_Copies w → ℂ) (c : ℂ) (u : cvqcPrivate5_Word w) (r : cvqcPrivate5_Reports w) :
    acceptedGadgetCommonFrame layout secret targetH (c • ψ) u r =
      c * acceptedGadgetCommonFrame layout secret targetH ψ u r := by
  unfold acceptedGadgetCommonFrame
  split
  · unfold binaryWalsh
    simp only [Pi.smul_apply, smul_eq_mul]
    have h (x : cvqcPrivate5_Word w) :
        PauliBinary.sign (r 1 ⬝ᵥ x) * (c * ψ (Fin.cons u (Function.update r 1 x))) =
          c * (PauliBinary.sign (r 1 ⬝ᵥ x) * ψ (Fin.cons u (Function.update r 1 x))) := by ring
    simp only [h, ← Finset.mul_sum]
    ring
  · simp

theorem mixedSingleWalsh_smul {w a b : ℕ} (e : cvqcPrivate5_Word w ≃+ cvqcPrivate5_Word a × cvqcPrivate5_Word b)
    (c : ℂ) (ψ : cvqcPrivate5_Word w → ℂ) : mixedSingleWalsh e (c • ψ) = c • mixedSingleWalsh e ψ := by
  funext x
  rw [← productSplit_word, Matrix.mulVec_smul, Pi.smul_apply, productSplit_word]
  rfl

theorem mixedSingleWalsh_involutive {w a b : ℕ} (e : cvqcPrivate5_Word w ≃+ cvqcPrivate5_Word a × cvqcPrivate5_Word b)
    (ψ : cvqcPrivate5_Word w → ℂ) : mixedSingleWalsh e (mixedSingleWalsh e ψ) = ψ := by
  funext x
  rw [← productSplit_word]
  have h : mixedSingleWalsh e ψ = basisRotate e *ᵥ ψ := funext fun y => (productSplit_word e ψ y).symm
  rw [h, Matrix.mulVec_mulVec, basisRotate_sq, Matrix.one_mulVec]

theorem mixedSingleWalsh_weight {w a b : ℕ} (e : cvqcPrivate5_Word w ≃+ cvqcPrivate5_Word a × cvqcPrivate5_Word b) (ψ : cvqcPrivate5_Word w → ℂ) :
    vectorWeight (mixedSingleWalsh e ψ) = vectorWeight ψ := by
  unfold vectorWeight
  rw [← Equiv.sum_comp e.toEquiv.symm (fun x => ‖mixedSingleWalsh e ψ x‖ ^ 2),
    ← Equiv.sum_comp e.toEquiv.symm (fun x => ‖ψ x‖ ^ 2)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have he (y : cvqcPrivate5_Word b) :
      mixedSingleWalsh e ψ (e.toEquiv.symm (x,y)) =
        binaryWalsh (fun z => ψ (e.symm (x,z))) y := by
    change binaryWalsh (fun z => ψ (e.symm ((e (e.symm (x,y))).1,z))) (e (e.symm (x,y))).2 = _
    rw [AddEquiv.apply_symm_apply]
  simp only [he]
  change (∑ y : cvqcPrivate5_Word b, ‖binaryWalsh (fun z => ψ (e.symm (x,z))) y‖ ^ 2) =
    ∑ y : cvqcPrivate5_Word b, ‖ψ (e.symm (x,y))‖ ^ 2
  have hScale : TrapCode.plusTrapScale (Fin b) = plusTrapAmplitude b := by
    simp [TrapCode.plusTrapScale, plusTrapAmplitude]
  simpa only [TrapCode.fourier, binaryWalsh, hScale] using
    TrapCode.fourier_preserves_weight (ι := Fin b) (Ref := Unit) (fun z _ => ψ (e.symm (x,z))) ()

theorem mixedSingleWalsh_wordPad {w : ℕ} (pattern : Fin w → Bool) (p : cvqcPrivate5_Key w) (ψ : cvqcPrivate5_Word w → ℂ) :
    let e := publicFrameSplit pattern
    mixedSingleWalsh e (wordPadMatrix p *ᵥ ψ) =
      framePadSign pattern p • (wordPadMatrix (publicFrameMaskSwap pattern p.1 p.2) *ᵥ mixedSingleWalsh e ψ) := by
  dsimp only
  have hp : wordPadMatrix p *ᵥ ψ =
      fun y => PauliBinary.sign (p.2 ⬝ᵥ (y + p.1)) * ψ (y + p.1) :=
    funext fun y => wordPadMatrix_apply p ψ y
  rw [hp]
  funext x
  simp only [framePadSign, Pi.smul_apply, smul_eq_mul, wordPadMatrix_apply]
  exact mixedSingleWalsh_publicFrame_pauli pattern p.1 p.2 ψ x

/-- The actual mixed-control physical protocol reduces one arbitrary faulty
whole gadget pair to the ideal physical output times a fixed public Pauli and
a report-dependent scalar. The fault may entangle every slot. -/
theorem gadgetWholePair_physical_oneFault {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate5_Block v) ≃ Fin w)
    (secret targetH : Bool) (P : MeasuredPaulis w) (i : Fin 4) (fault : cvqcPrivate5_Word w → ℂ) :
    let pattern := gadgetPublicPattern layout targetH
    let e := publicFrameSplit pattern
    let physical := gadgetWholePairPhysicalAmplitudes layout secret targetH
    let seed := fun x : cvqcPrivate5_Copies w =>
      ∏ j : Fin 4, if j = i then fault (x j) else physical (x j)
    let Q := commonFramePaulis pattern P
    let byproduct := gadgetPhysicalByproduct layout targetH i Q
    let ψ := pauliCopies P.x P.z (seed ∘ mixedControlBackward e)
    ∃ coeff : cvqcPrivate5_Reports w → ℂ, (∀ r u,
      acceptedGadgetPhysical layout secret targetH ψ r u =
        (wordPadMatrix byproduct *ᵥ physical) u * coeff r) ∧
      (∑ r, ‖coeff r‖ ^ 2) ≤ vectorWeight fault := by
  dsimp only
  let pattern := gadgetPublicPattern layout targetH
  let e := publicFrameSplit pattern
  let physical := gadgetWholePairPhysicalAmplitudes layout secret targetH
  let common := gadgetWholePairAmplitudes layout secret targetH
  let seed := fun x : cvqcPrivate5_Copies w => ∏ j : Fin 4, if j = i then fault (x j) else physical (x j)
  let seed₁ := fun x : cvqcPrivate5_Copies w => ∏ j : Fin 4, if j = i then mixedSingleWalsh e fault (x j) else common (x j)
  let Q := commonFramePaulis pattern P
  let q := replacementLabels i Q.x Q.z
  let Δ := ∏ j : Fin 4, framePadSign pattern (P.x j, P.z j)
  let ψ := pauliCopies P.x P.z (seed ∘ mixedControlBackward e)
  let χ := pauliCopies Q.x Q.z (seed₁ ∘ transversalBackward)
  have hBody : mixedFourWalsh e seed = seed₁ := by
    funext x
    have hSeed : seed = fun y : cvqcPrivate5_Copies w => ∏ j : Fin 4,
        (fun j : Fin 4 => if j = i then fault else physical) j (y j) := by
      funext y
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i <;> simp [h]
    rw [hSeed, mixedFourWalsh_product]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : j = i
    · simp [h]
    · simp only [if_neg h]
      exact gadgetWholePairPhysical_to_common layout secret targetH (x j)
  have hFrame : mixedFourWalsh e ψ = Δ • χ := by
    have h := mixedFourWalsh_wordPad pattern P.x P.z (seed ∘ mixedControlBackward e)
    change mixedFourWalsh e ψ =
      Δ • pauliCopies Q.x Q.z (mixedFourWalsh e (seed ∘ mixedControlBackward e)) at h
    have hc : mixedFourWalsh e (seed ∘ mixedControlBackward e) =
        (mixedFourWalsh e seed) ∘ transversalBackward :=
      funext fun x => mixedFourWalsh_control_covariance e seed x
    rw [hc, hBody] at h
    exact h
  let V := gadgetWholePairSpace layout secret targetH
  let normCoeff := ∏ slot : GadgetSlot m, gadgetSlotFrameScale v (gadgetSlotIsH targetH slot)
  have hCommon : common = cssAmplitudes V normCoeff := gadgetWholePairAmplitudes_css layout secret targetH
  have hNorm : (∑ x, ‖cssAmplitudes V normCoeff x‖ ^ 2) = 1 := by
    rw [← hCommon]
    exact gadgetWholePair_normalized layout secret targetH
  have hs : normCoeff ≠ 0 := by
    intro hz
    simp [hz, cssAmplitudes] at hNorm
  obtain ⟨coeff, hCoeff, hMass⟩ := physicalCSS_oneBad_mass V normCoeff hs hNorm i (mixedSingleWalsh e fault)
    Q.x Q.z Q.x_survivor Q.z_survivor
  have hSeed₁ : seed₁ = oneFaultInput V normCoeff i (mixedSingleWalsh e fault) := by
    funext x
    simp only [seed₁, oneFaultInput, hCommon]
  have hLocal (x : cvqcPrivate5_Word w) (r : cvqcPrivate5_Reports w) :
      acceptedGadgetCommonFrame layout secret targetH χ x r =
        cssWithPauli V normCoeff q.1 q.2 x * coeff r := by
    unfold χ
    rw [acceptedGadgetCommonFrame_eq, hSeed₁]
    exact hCoeff x r
  have hKept (u : cvqcPrivate5_Word w) : (wordPadMatrix q *ᵥ common) u =
      cssWithPauli (gadgetWholePairSpace layout secret targetH)
        (∏ slot : GadgetSlot m, gadgetSlotFrameScale v (gadgetSlotIsH targetH slot)) q.1 q.2 u := by
    rw [wordPadMatrix_apply, show common = _ from gadgetWholePairAmplitudes_css layout secret targetH]
    rfl
  have hPhysicalFrame : mixedSingleWalsh e physical = common :=
    funext fun x => gadgetWholePairPhysical_to_common layout secret targetH x
  have hReturn : mixedSingleWalsh e common = physical := by
    rw [← hPhysicalFrame, mixedSingleWalsh_involutive]
  let rPhys := publicFrameMaskSwap pattern q.1 q.2
  have hKeptReturn : mixedSingleWalsh e (wordPadMatrix q *ᵥ common) =
      framePadSign pattern q • (wordPadMatrix rPhys *ᵥ physical) := by
    exact (mixedSingleWalsh_wordPad pattern q common).trans (by rw [hReturn])
  refine ⟨fun r => Δ * coeff r * framePadSign pattern q, fun r u => ?_, ?_⟩
  swap
  · have hΔ : ‖Δ‖ = 1 := by
      simp only [Δ, norm_prod, framePadSign_norm, Finset.prod_const_one]
    simp only [norm_mul, hΔ, one_mul, framePadSign_norm, mul_one]
    exact hMass.trans_eq (mixedSingleWalsh_weight e fault)
  let out := acceptedGadgetPhysical layout secret targetH ψ r
  have hOut : mixedSingleWalsh e out = (Δ * coeff r) • (wordPadMatrix q *ᵥ common) := by
    funext x
    have h := acceptedGadgetPhysical_frame layout secret targetH ψ r x
    change mixedSingleWalsh e out x = acceptedGadgetCommonFrame layout secret targetH (mixedFourWalsh e ψ) x r at h
    rw [h, hFrame, acceptedCommonFrame_smul]
    simp only [Pi.smul_apply, smul_eq_mul, hKept]
    rw [hLocal]
    ring
  have hRaw := congrArg (mixedSingleWalsh e) hOut
  rw [mixedSingleWalsh_involutive, mixedSingleWalsh_smul, hKeptReturn, smul_smul] at hRaw
  have hu := congrFun hRaw u
  change out u = (wordPadMatrix rPhys *ᵥ physical) u * (Δ * coeff r * framePadSign pattern q)
  rw [hu, Pi.smul_apply, smul_eq_mul, mul_comm]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetPhysicalTree


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev cvqcPrivate6_Word (w : ℕ) := Fin w → ZMod 2
private abbrev cvqcPrivate6_Key (w : ℕ) := cvqcPrivate6_Word w × cvqcPrivate6_Word w
private abbrev cvqcPrivate6_Copies (w : ℕ) := Fin 4 → cvqcPrivate6_Word w
private abbrev cvqcPrivate6_Reports (w : ℕ) := Fin 3 → cvqcPrivate6_Word w
private abbrev cvqcPrivate6_Block (v : ℕ) := 3 * 7 ^ v

/-- Put the fixed outer Pauli history and arbitrary leaf faults in the public
common frame. The latent fault support is unchanged. -/
noncomputable def gadgetTreeCommon {w : ℕ} (pattern : Fin w → Bool) :
    {h : ℕ} → AcceptedCSSTree w h → AcceptedCSSTree w h
  | _, .leaf fault => .leaf (fault.map (mixedSingleWalsh (publicFrameSplit pattern)))
  | _, .node Q children => .node (commonFramePaulis pattern Q) (fun j => gadgetTreeCommon pattern (children j))

theorem gadgetTreeCommon_support {w h : ℕ} (pattern : Fin w → Bool) (T : AcceptedCSSTree w h) :
    (gadgetTreeCommon pattern T).supportTree = T.supportTree := by
  induction T with
  | leaf fault => cases fault <;> rfl
  | node Q children ih => simp only [gadgetTreeCommon, AcceptedCSSTree.supportTree, ih]

/-- The constant amplitude of the full common CSS gadget pair. -/
noncomputable def gadgetTreeScale (v m : ℕ) (targetH : Bool) : ℂ :=
  ∏ slot : GadgetSlot m, gadgetSlotFrameScale v (gadgetSlotIsH targetH slot)

private theorem cvqcPrivate6_gadgetTreeScale_normalized {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate6_Block v) ≃ Fin w) (secret targetH : Bool) :
    vectorWeight (cssAmplitudes (gadgetWholePairSpace layout secret targetH) (gadgetTreeScale v m targetH)) = 1 := by
  unfold gadgetTreeScale
  rw [← gadgetWholePairAmplitudes_css layout secret targetH]
  exact gadgetWholePair_normalized layout secret targetH

private theorem cvqcPrivate6_gadgetTreeScale_ne {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate6_Block v) ≃ Fin w) (secret targetH : Bool) :
    gadgetTreeScale v m targetH ≠ 0 := by
  have h := cvqcPrivate6_gadgetTreeScale_normalized layout secret targetH
  intro he
  simp [he, vectorWeight, cssAmplitudes] at h

/-- Each child output is represented on the physical wires, with cleaned
byproducts moved into the outer operation before its use by the next block. -/
noncomputable def framedGadgetTree {v m w h : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate6_Block v) ≃ Fin w)
    (secret targetH : Bool) (T : AcceptedCSSTree w h) (r : TreeReports w h) : cvqcPrivate6_Word w → ℂ :=
  let pattern := gadgetPublicPattern layout targetH
  mixedSingleWalsh (publicFrameSplit pattern)
    (framedTree (gadgetWholePairSpace layout secret targetH) (gadgetTreeScale v m targetH)
      (gadgetTreeCommon pattern T) r)

/-- At the final node, execute the actual mixed-control and measured basis
circuit on the physical child vectors before recording its outer correction. -/
noncomputable def rawGadgetTreeRoot {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate6_Block v) ≃ Fin w)
    (secret targetH : Bool) : {h : ℕ} → AcceptedCSSTree w h → TreeReports w h → cvqcPrivate6_Word w → ℂ
  | _, .leaf fault, _ => fault.getD (gadgetWholePairPhysicalAmplitudes layout secret targetH)
  | _, .node Q children, r =>
    let e := publicFrameSplit (gadgetPublicPattern layout targetH)
    let seed := fun x : cvqcPrivate6_Copies w => ∏ j : Fin 4,
      framedGadgetTree layout secret targetH (children j) (r.1 j) (x j)
    acceptedGadgetPhysical layout secret targetH (pauliCopies Q.x Q.z (seed ∘ mixedControlBackward e)) r.2

/-- Rephasing from the public Pauli frame. It is fixed by the outer history
before any plaintext outcome is known. -/
noncomputable def gadgetTreeFrameSign {w : ℕ} (pattern : Fin w → Bool) :
    {h : ℕ} → AcceptedCSSTree w h → ℂ
  | _, .leaf _ => 1
  | _, .node Q _ => ∏ j : Fin 4, framePadSign pattern (Q.x j, Q.z j)

private theorem cvqcPrivate6_gadgetTreeFrameSign_norm {w h : ℕ} (pattern : Fin w → Bool) (T : AcceptedCSSTree w h) :
    ‖gadgetTreeFrameSign pattern T‖ = 1 := by
  cases T with
  | leaf _ => simp [gadgetTreeFrameSign]
  | node Q _ => simp only [gadgetTreeFrameSign, norm_prod, framePadSign_norm, Finset.prod_const_one]

/-- The locally correct physical replay and the CSS replay coincide at every
accepted report and for all physical leaf faults, up to the public fixed sign. -/
theorem rawGadgetTreeRoot_common {v m w h : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate6_Block v) ≃ Fin w)
    (secret targetH : Bool) (T : AcceptedCSSTree w h) (r : TreeReports w h) :
    let pattern := gadgetPublicPattern layout targetH
    let e := publicFrameSplit pattern
    let c := gadgetTreeFrameSign pattern T
    mixedSingleWalsh e (rawGadgetTreeRoot layout secret targetH T r) =
      c • rawTreeRoot (gadgetWholePairSpace layout secret targetH) (gadgetTreeScale v m targetH)
        (gadgetTreeCommon pattern T) r := by
  dsimp only
  let pattern := gadgetPublicPattern layout targetH
  let e := publicFrameSplit pattern
  let V := gadgetWholePairSpace layout secret targetH
  let s := gadgetTreeScale v m targetH
  cases T with
  | leaf fault =>
    cases fault with
    | none =>
      simp only [rawGadgetTreeRoot, gadgetTreeCommon, gadgetTreeFrameSign, rawTreeRoot,
        Option.map_none, Option.getD_none, one_smul]
      exact (funext fun x => gadgetWholePairPhysical_to_common layout secret targetH x).trans
        (gadgetWholePairAmplitudes_css layout secret targetH)
    | some f => simp [rawGadgetTreeRoot, gadgetTreeCommon, gadgetTreeFrameSign, rawTreeRoot]
  | node Q children =>
    let seed := fun x : cvqcPrivate6_Copies w => ∏ j : Fin 4,
      framedGadgetTree layout secret targetH (children j) (r.1 j) (x j)
    let framed := fun j => framedTree V s (gadgetTreeCommon pattern (children j)) (r.1 j)
    let c := ∏ j : Fin 4, framePadSign pattern (Q.x j,Q.z j)
    let ψ := pauliCopies Q.x Q.z (seed ∘ mixedControlBackward e)
    let P := commonFramePaulis pattern Q
    have h1 : mixedFourWalsh e seed = fun y => ∏ j : Fin 4, framed j (y j) := by
      funext x
      rw [show seed = (fun y : cvqcPrivate6_Copies w => ∏ j : Fin 4,
        framedGadgetTree layout secret targetH (children j) (r.1 j) (y j)) from rfl, mixedFourWalsh_product]
      exact Finset.prod_congr rfl fun j _ =>
        congrFun (mixedSingleWalsh_involutive e (framed j)) (x j)
    have h2 : mixedFourWalsh e (seed ∘ mixedControlBackward e) =
        (mixedFourWalsh e seed) ∘ transversalBackward :=
      funext fun x => mixedFourWalsh_control_covariance e seed x
    have h3 : mixedFourWalsh e ψ =
        c • pauliCopies P.x P.z ((fun y => ∏ j : Fin 4, framed j (y j)) ∘ transversalBackward) := by
      have h := mixedFourWalsh_wordPad pattern Q.x Q.z (seed ∘ mixedControlBackward e)
      change mixedFourWalsh e ψ =
        c • pauliCopies P.x P.z (mixedFourWalsh e (seed ∘ mixedControlBackward e)) at h
      rw [h2,h1] at h
      exact h
    funext x
    have hr := acceptedGadgetPhysical_frame layout secret targetH ψ r.2 x
    change mixedSingleWalsh e (acceptedGadgetPhysical layout secret targetH ψ r.2) x =
      (c • acceptedNode V P framed r.2) x
    rw [show mixedSingleWalsh e (acceptedGadgetPhysical layout secret targetH ψ r.2) x =
      acceptedGadgetCommonFrame layout secret targetH (mixedFourWalsh e ψ) x r.2 from hr,
      h3, acceptedCommonFrame_smul, acceptedGadgetCommonFrame_eq]
    rfl

/-- At every intermediate node, the actual physical accepted output and its
framed recursive representation differ only by the recorded fixed Pauli
when the parent is cleaned, and by a unit phase. -/
theorem rawGadgetTreeRoot_node_frame {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate6_Block v) ≃ Fin w) (secret targetH : Bool)
    (Q : MeasuredPaulis w) (children : Fin 4 → AcceptedCSSTree w h)
    (r : TreeReports w (h + 1)) :
    let T := AcceptedCSSTree.node Q children
    let p := gadgetPublicPattern layout targetH
    let H := gadgetTreeCommon p T
    let q := rootReplacement H
    let c := gadgetTreeFrameSign p T
    let framed := framedGadgetTree layout secret targetH T r
    rawGadgetTreeRoot layout secret targetH T r =
      if H.supportTree.rootBad then c • framed else
        (c * framePadSign p q) • (wordPadMatrix (publicFrameMaskSwap p q.1 q.2) *ᵥ framed) := by
  dsimp only
  let T := AcceptedCSSTree.node Q children
  let p := gadgetPublicPattern layout targetH
  let e := publicFrameSplit p
  let H := gadgetTreeCommon p T
  let G := fun j => gadgetTreeCommon p (children j)
  let P := commonFramePaulis p Q
  let bad := fun j => (G j).supportTree.rootBad
  let V := gadgetWholePairSpace layout secret targetH
  let s := gadgetTreeScale v m targetH
  let states := fun j => framedTree V s (G j) (r.1 j)
  let q := replacementLabels (selectedBadChild bad) P.x P.z
  let c := gadgetTreeFrameSign p T
  let framed := framedNode V s P bad states r.2
  let out := rawGadgetTreeRoot layout secret targetH T r
  change out = if parentBad bad then c • mixedSingleWalsh e framed else
    (c * framePadSign p q) • (wordPadMatrix (publicFrameMaskSwap p q.1 q.2) *ᵥ mixedSingleWalsh e framed)
  have he : mixedSingleWalsh e out = c • acceptedNode V P states r.2 :=
    rawGadgetTreeRoot_common layout secret targetH T r
  by_cases hBad : parentBad bad = true
  · rw [if_pos hBad]
    have hEq : framed = acceptedNode V P states r.2 := by simp [framed, framedNode, hBad]
    rw [← hEq] at he
    have ht := congrArg (mixedSingleWalsh e) he
    rwa [mixedSingleWalsh_involutive, mixedSingleWalsh_smul] at ht
  · rw [if_neg hBad]
    have hFalse : parentBad bad = false := by
      cases he : parentBad bad <;> simp_all
    have hStates (j : Fin 4) (hj : bad j = false) :
        ∃ a : ℂ, states j = fun x => cssAmplitudes V s x * a :=
      framedTree_clean V s (G j) hj (r.1 j)
    have hPauli : acceptedNode V P states r.2 = wordPadMatrix q *ᵥ framed := by
      funext u
      rw [acceptedNode_clean_factor V s (cvqcPrivate6_gadgetTreeScale_ne layout secret targetH) P bad states hFalse
        hStates r.2 u, wordPadMatrix_apply]
      simp only [framed, framedNode, hFalse, Bool.false_eq_true, ↓reduceIte, cssWithPauli, q]
      ring
    rw [hPauli] at he
    have ht := congrArg (mixedSingleWalsh e) he
    rwa [mixedSingleWalsh_involutive, mixedSingleWalsh_smul, mixedSingleWalsh_wordPad, smul_smul] at ht

/-- Acceptance mass in the physical measurement basis equals the common
replay's mass and is bounded by the original leaf tensor weight. -/
theorem rawGadgetTreeRoot_physical_mass {v m w h : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate6_Block v) ≃ Fin w)
    (secret targetH : Bool) (T : AcceptedCSSTree w h) :
    let H := gadgetTreeCommon (gadgetPublicPattern layout targetH) T
    let V := gadgetWholePairSpace layout secret targetH
    let s := gadgetTreeScale v m targetH
    (∑ r : TreeReports w h, vectorWeight (rawGadgetTreeRoot layout secret targetH T r)) =
      treeMass V s H ∧ treeMass V s H ≤ leafMass V s H := by
  dsimp only
  let pattern := gadgetPublicPattern layout targetH
  let H := gadgetTreeCommon pattern T
  let e := publicFrameSplit pattern
  let V := gadgetWholePairSpace layout secret targetH
  let s := gadgetTreeScale v m targetH
  have hs : s ≠ 0 := cvqcPrivate6_gadgetTreeScale_ne layout secret targetH
  refine ⟨?_, treeMass_le_leafMass V s hs H⟩
  rw [← rawTreeRoot_mass_eq V s hs H]
  apply Finset.sum_congr rfl
  intro r _
  have he := rawGadgetTreeRoot_common layout secret targetH T r
  change mixedSingleWalsh e (rawGadgetTreeRoot layout secret targetH T r) =
    gadgetTreeFrameSign pattern T • rawTreeRoot V s H r at he
  rw [← mixedSingleWalsh_weight e (rawGadgetTreeRoot layout secret targetH T r), he]
  simp only [vectorWeight, Pi.smul_apply, smul_eq_mul, norm_mul, cvqcPrivate6_gadgetTreeFrameSign_norm, one_mul]

/-- Fewer than (2^h) faulty whole gadget pairs leave a fixed physical Pauli
translate of the ideal root on every accepted plaintext report. The byproduct
uses the public pattern and shared outer history. -/
theorem rawGadgetTreeRoot_below_threshold {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate6_Block v) ≃ Fin w) (secret targetH : Bool)
    (T : AcceptedCSSTree w h) (hCount : T.supportTree.badLeafCount < 2 ^ h) (r : TreeReports w h) :
    let pattern := gadgetPublicPattern layout targetH
    let q := rootReplacement (gadgetTreeCommon pattern T)
    let physicalQ := publicFrameMaskSwap pattern q.1 q.2
    ∃ c : ℂ, ∀ u, rawGadgetTreeRoot layout secret targetH T r u =
      (wordPadMatrix physicalQ *ᵥ gadgetWholePairPhysicalAmplitudes layout secret targetH) u * c := by
  dsimp only
  let pattern := gadgetPublicPattern layout targetH
  let H := gadgetTreeCommon pattern T
  let e := publicFrameSplit pattern
  let V := gadgetWholePairSpace layout secret targetH
  let s := gadgetTreeScale v m targetH
  let q := rootReplacement H
  let physical := gadgetWholePairPhysicalAmplitudes layout secret targetH
  let common := gadgetWholePairAmplitudes layout secret targetH
  have hFrame : mixedSingleWalsh e physical = common :=
    funext fun x => gadgetWholePairPhysical_to_common layout secret targetH x
  have hReturn : mixedSingleWalsh e common = physical := by
    rw [← hFrame, mixedSingleWalsh_involutive]
  have hd : H.supportTree.badLeafCount < 2 ^ h := by
    change (gadgetTreeCommon pattern T).supportTree.badLeafCount < 2 ^ h
    rw [gadgetTreeCommon_support]
    exact hCount
  obtain ⟨d, hd⟩ := rawTreeRoot_below_threshold V s (cvqcPrivate6_gadgetTreeScale_ne layout secret targetH) H hd r
  have hRaw : rawTreeRoot V s H r = d • (wordPadMatrix q *ᵥ common) := by
    funext u
    rw [hd u, Pi.smul_apply, smul_eq_mul, wordPadMatrix_apply,
      show common = cssAmplitudes V s from gadgetWholePairAmplitudes_css layout secret targetH]
    change _ = d * cssWithPauli V s q.1 q.2 u
    rw [mul_comm]
  have he := rawGadgetTreeRoot_common layout secret targetH T r
  change mixedSingleWalsh e (rawGadgetTreeRoot layout secret targetH T r) =
    gadgetTreeFrameSign pattern T • rawTreeRoot V s H r at he
  rw [hRaw, smul_smul] at he
  have hBack := congrArg (mixedSingleWalsh e) he
  rw [mixedSingleWalsh_involutive, mixedSingleWalsh_smul, mixedSingleWalsh_wordPad, hReturn, smul_smul] at hBack
  refine ⟨gadgetTreeFrameSign pattern T * d * framePadSign pattern q, fun u => ?_⟩
  exact (congrFun hBack u).trans (mul_comm _ _)

private theorem cvqcPrivate6_wordPadMatrix_weight {w : ℕ} (q : cvqcPrivate6_Key w) (ψ : cvqcPrivate6_Word w → ℂ) :
    vectorWeight (wordPadMatrix q *ᵥ ψ) = vectorWeight ψ := by
  have hn (z : ZMod 2) : ‖PauliBinary.sign z‖ = 1 := by
    obtain h | h := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z
    all_goals simp [h]
  simp only [vectorWeight, wordPadMatrix_apply, norm_mul, hn, one_mul]
  exact Equiv.sum_comp (Equiv.addRight q.1) (fun x => ‖ψ x‖ ^ 2)

/-- Norm of the physical product of the original whole-gadget leaf amplitudes. -/
noncomputable def gadgetTreeLeafWeight {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate6_Block v) ≃ Fin w)
    (secret targetH : Bool) : {h : ℕ} → AcceptedCSSTree w h → ℝ
  | _, .leaf fault => vectorWeight (fault.getD (gadgetWholePairPhysicalAmplitudes layout secret targetH))
  | _, .node _ children => ∏ j, gadgetTreeLeafWeight layout secret targetH (children j)

private theorem cvqcPrivate6_gadgetTreeLeafWeight_common {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate6_Block v) ≃ Fin w) (secret targetH : Bool) (T : AcceptedCSSTree w h) :
    let p := gadgetPublicPattern layout targetH
    leafMass (gadgetWholePairSpace layout secret targetH) (gadgetTreeScale v m targetH)
      (gadgetTreeCommon p T) = gadgetTreeLeafWeight layout secret targetH T := by
  dsimp only
  induction T with
  | leaf fault =>
    cases fault with
    | some f =>
      exact mixedSingleWalsh_weight (publicFrameSplit (gadgetPublicPattern layout targetH)) f
    | none =>
      let physical := gadgetWholePairPhysicalAmplitudes layout secret targetH
      let e := publicFrameSplit (gadgetPublicPattern layout targetH)
      have he : mixedSingleWalsh e physical =
          cssAmplitudes (gadgetWholePairSpace layout secret targetH) (gadgetTreeScale v m targetH) :=
        (funext fun u => gadgetWholePairPhysical_to_common layout secret targetH u).trans
          (gadgetWholePairAmplitudes_css layout secret targetH)
      change vectorWeight (cssAmplitudes _ _) = vectorWeight physical
      rw [← he]
      exact mixedSingleWalsh_weight e physical
  | node Q children ih => simp only [gadgetTreeCommon, leafMass, gadgetTreeLeafWeight, ih]

/-- The sum over physical plaintext reports is exactly a single ideal root
dyad with fixed Pauli. Its scalar is the accepted mass, bounded by the product
of the original leaf weights. -/
theorem rawGadgetTreeRoot_density_below_threshold {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate6_Block v) ≃ Fin w) (secret targetH : Bool)
    (T : AcceptedCSSTree w h) (hCount : T.supportTree.badLeafCount < 2 ^ h) :
    let p := gadgetPublicPattern layout targetH
    let q := rootReplacement (gadgetTreeCommon p T)
    let physicalQ := publicFrameMaskSwap p q.1 q.2
    let kept := wordPadMatrix physicalQ *ᵥ gadgetWholePairPhysicalAmplitudes layout secret targetH
    let mass := ∑ r : TreeReports w h, vectorWeight (rawGadgetTreeRoot layout secret targetH T r)
    (∀ x y, (∑ r : TreeReports w h,
      rawGadgetTreeRoot layout secret targetH T r x * star (rawGadgetTreeRoot layout secret targetH T r y)) =
      (kept x * star (kept y)) * (mass : ℂ)) ∧
      0 ≤ mass ∧ mass ≤ gadgetTreeLeafWeight layout secret targetH T := by
  dsimp only
  let p := gadgetPublicPattern layout targetH
  let q := rootReplacement (gadgetTreeCommon p T)
  let physical := gadgetWholePairPhysicalAmplitudes layout secret targetH
  let kept := wordPadMatrix (publicFrameMaskSwap p q.1 q.2) *ᵥ physical
  let out := rawGadgetTreeRoot layout secret targetH T
  let mass := ∑ r : TreeReports w h, vectorWeight (out r)
  have hPhysical : vectorWeight physical = 1 := by
    rw [← mixedSingleWalsh_weight (publicFrameSplit p) physical]
    have he : mixedSingleWalsh (publicFrameSplit p) physical = gadgetWholePairAmplitudes layout secret targetH :=
      funext fun x => gadgetWholePairPhysical_to_common layout secret targetH x
    rw [he, gadgetWholePair_normalized]
  have hKept : vectorWeight kept = 1 := (cvqcPrivate6_wordPadMatrix_weight _ _).trans hPhysical
  choose coeff hCoeff using rawGadgetTreeRoot_below_threshold layout secret targetH T hCount
  have hOut (r : TreeReports w h) (x : cvqcPrivate6_Word w) : out r x = kept x * coeff r := hCoeff r x
  have hB : mass = ∑ r, ‖coeff r‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro r _
    simp only [vectorWeight, hOut, norm_mul, mul_pow, ← Finset.sum_mul]
    change vectorWeight kept * ‖coeff r‖ ^ 2 = _
    rw [hKept, one_mul]
  have hCap : mass ≤ gadgetTreeLeafWeight layout secret targetH T := by
    obtain ⟨he, hLe⟩ := rawGadgetTreeRoot_physical_mass layout secret targetH T
    rw [← cvqcPrivate6_gadgetTreeLeafWeight_common]
    exact he.le.trans hLe
  refine ⟨fun x y => ?_, Finset.sum_nonneg (fun _ _ => vectorWeight_nonneg _), hCap⟩
  change (∑ r : TreeReports w h, out r x * star (out r y)) = (kept x * star (kept y)) * (mass : ℂ)
  rw [hB, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [hOut r x, hOut r y, star_mul]
  have hs : coeff r * star (coeff r) = (‖coeff r‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hs]
  ring

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationHonestTree


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev cvqcPrivate7_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate7_Copies (n : ℕ) := Fin 4 → cvqcPrivate7_Word n
private abbrev cvqcPrivate7_Reports (n : ℕ) := Fin 3 → cvqcPrivate7_Word n
private abbrev cvqcPrivate7_Block (v : ℕ) := 3 * 7 ^ v

/-- The honest outer history has no measured-copy Pauli. -/
def noMeasuredPaulis (n : ℕ) : MeasuredPaulis n where
  x := 0
  z := 0
  x_survivor := rfl
  z_survivor := rfl

/-- All leaves in an honest tree are the ideal state. -/
def honestTree (n : ℕ) : (h : ℕ) → AcceptedCSSTree n h
  | 0 => .leaf none
  | h + 1 => .node (noMeasuredPaulis n) (fun _ => honestTree n h)

private theorem cvqcPrivate7_rawCSSBasis_smul {n : ℕ} (ψ : cvqcPrivate7_Copies n → ℂ) (c : ℂ)
    (u : cvqcPrivate7_Word n) (r : cvqcPrivate7_Reports n) :
    rawCSSBasis (fun x => c * ψ x) u r = c * rawCSSBasis ψ u r := by
  unfold rawCSSBasis binaryWalsh
  have he (x : cvqcPrivate7_Word n) : PauliBinary.sign (r 1 ⬝ᵥ x) * (c * ψ (Fin.cons u (Function.update r 1 x))) =
      c * (PauliBinary.sign (r 1 ⬝ᵥ x) * ψ (Fin.cons u (Function.update r 1 x))) := by ring
  simp only [he, ← Finset.mul_sum]
  ring

private theorem cvqcPrivate7_all_css_measurement {n : ℕ} (V : AddSubgroup (cvqcPrivate7_Word n)) (s : ℂ)
    (u : cvqcPrivate7_Word n) (r : cvqcPrivate7_Reports n) :
    rawCSSBasis (fun x : cvqcPrivate7_Copies n => ∏ j : Fin 4, cssAmplitudes V s (x j)) u r =
      cssAmplitudes V s u *
        (cssAmplitudes V s (r 0) * binaryWalsh (cssAmplitudes V s) (r 1) * cssAmplitudes V s (r 2)) := by
  let a := cssAmplitudes V s
  have he (y : cvqcPrivate7_Word n) :
      (∏ j : Fin 4, a ((Fin.cons u (Function.update r 1 y) : cvqcPrivate7_Copies n) j)) =
        (a u * a (r 0) * a (r 2)) * a y := by
    have hTuple : Fin.cons u (Function.update r 1 y) = ![u, r 0, y, r 2] := by
      funext j
      fin_cases j <;> simp [Function.update, Fin.isValue]
      rfl
    rw [hTuple]
    simp only [Fin.prod_univ_four]
    change a u * a (r 0) * a y * a (r 2) = _
    ring
  unfold rawCSSBasis
  change binaryWalsh (fun y => ∏ j : Fin 4, a ((Fin.cons u (Function.update r 1 y) : cvqcPrivate7_Copies n) j)) (r 1) =
    a u * (a (r 0) * binaryWalsh a (r 1) * a (r 2))
  simp only [he]
  change rawCSSBasis (fun x => (a u * a (r 0) * a (r 2)) * a (x 2)) u r = _
  rw [cvqcPrivate7_rawCSSBasis_smul]
  have hMid : rawCSSBasis (fun x : cvqcPrivate7_Copies n => a (x 2)) u r = binaryWalsh a (r 1) := by
    unfold rawCSSBasis
    congr 1
  rw [hMid]
  ring

noncomputable def honestReportAmplitude {n : ℕ} (V : AddSubgroup (cvqcPrivate7_Word n)) (s : ℂ)
    (r : cvqcPrivate7_Reports n) : ℂ :=
  cssAmplitudes V s (r 0) * binaryWalsh (cssAmplitudes V s) (r 1) * cssAmplitudes V s (r 2)

private theorem cvqcPrivate7_honestReportAmplitude_reject_eq_zero {n : ℕ} (V : AddSubgroup (cvqcPrivate7_Word n)) (s : ℂ)
    (r : cvqcPrivate7_Reports n) (h : ¬(r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)) :
    honestReportAmplitude V s r = 0 := by
  classical
  unfold honestReportAmplitude
  by_cases h0 : r 0 ∈ V
  · by_cases h2 : r 2 ∈ V
    · have h1 : r 1 ∉ cssPhaseStabilizers V := fun h1 => h ⟨h0,h1,h2⟩
      have he := binaryWalsh_css_character V s (0 : cvqcPrivate7_Word n) (r 1)
      simp only [zero_dotProduct, PauliBinary.sign_zero, one_mul, add_zero, if_neg h1] at he
      simp only [he, mul_zero, zero_mul]
    · simp [cssAmplitudes, h2]
  · simp [cssAmplitudes, h0]

/-- Every physical test on an honest CSS node accepts on its support, and the
surviving state is unchanged on every branch, with the explicit report amplitude. -/
theorem acceptedHonestNode {n : ℕ} (V : AddSubgroup (cvqcPrivate7_Word n)) (s : ℂ)
    (coeff : Fin 4 → ℂ) (r : cvqcPrivate7_Reports n) (u : cvqcPrivate7_Word n) :
    acceptedNode V (noMeasuredPaulis n) (fun j x => cssAmplitudes V s x * coeff j) r u =
      cssAmplitudes V s u * ((∏ j, coeff j) * honestReportAmplitude V s r) := by
  classical
  let a := cssAmplitudes V s
  let c := ∏ j : Fin 4, coeff j
  have hTensor :
      ((fun x : cvqcPrivate7_Copies n => ∏ j : Fin 4, a (x j) * coeff j) ∘ transversalBackward) =
        fun x : cvqcPrivate7_Copies n => c * ∏ j : Fin 4, a (x j) := by
    funext x
    simp only [Function.comp_apply, Finset.prod_mul_distrib, fourCSS_ideal_transversalBackward, c, a, mul_comm]
  have hPauli (f : cvqcPrivate7_Copies n → ℂ) : pauliCopies (0 : cvqcPrivate7_Copies n) (0 : cvqcPrivate7_Copies n) f = f := by
    funext x
    simp [pauliCopies]
  unfold acceptedNode
  change acceptedPhysicalCSS V (pauliCopies (0 : cvqcPrivate7_Copies n) 0
    ((fun x : cvqcPrivate7_Copies n => ∏ j : Fin 4, a (x j) * coeff j) ∘ transversalBackward)) u r = _
  rw [hPauli, hTensor]
  unfold acceptedPhysicalCSS
  split
  · change rawCSSBasis (fun x : cvqcPrivate7_Copies n => c * ∏ j : Fin 4, a (x j)) u r = _
    rw [cvqcPrivate7_rawCSSBasis_smul, cvqcPrivate7_all_css_measurement]
    simp only [honestReportAmplitude, c]
    ring
  · rename_i h
    rw [cvqcPrivate7_honestReportAmplitude_reject_eq_zero V s r h, mul_zero, mul_zero]

/-- The complete strict CSS report law carries unit mass for a
normalized input ciphertext. -/
theorem honestReportAmplitude_weight {n : ℕ} (V : AddSubgroup (cvqcPrivate7_Word n)) (s : ℂ)
    (hNorm : vectorWeight (cssAmplitudes V s) = 1) :
    (∑ r, ‖honestReportAmplitude V s r‖ ^ 2) = 1 := by
  let a := cssAmplitudes V s
  have hWeight : (∑ x, ‖a x‖ ^ 2) = 1 := hNorm
  have hWalsh : (∑ r, ‖binaryWalsh a r‖ ^ 2) = 1 := by
    have hScale : TrapCode.plusTrapScale (Fin n) = plusTrapAmplitude n := by
      simp [TrapCode.plusTrapScale, plusTrapAmplitude]
    have h := TrapCode.fourier_preserves_weight (ι := Fin n) (Ref := Unit) (fun y _ => a y) ()
    simpa only [TrapCode.fourier, binaryWalsh, hScale, hWeight] using h
  let e : cvqcPrivate7_Word n × (cvqcPrivate7_Word n × cvqcPrivate7_Word n) ≃ cvqcPrivate7_Reports n :=
    { toFun := fun r => ![r.1,r.2.1,r.2.2]
      invFun := fun r => (r 0,r 1,r 2)
      left_inv := fun _ => rfl
      right_inv := fun r => by funext j; fin_cases j <;> rfl }
  rw [← Equiv.sum_comp e (fun r => ‖honestReportAmplitude V s r‖ ^ 2)]
  simp only [Fintype.sum_prod_type]
  change (∑ u : cvqcPrivate7_Word n, ∑ v : cvqcPrivate7_Word n, ∑ w : cvqcPrivate7_Word n,
    ‖a u * binaryWalsh a v * a w‖ ^ 2) = _
  simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
  simp only [hWeight, mul_one]
  simp_rw [← Finset.mul_sum, hWalsh, mul_one, hWeight]

private theorem cvqcPrivate7_honestTree_clean_support {n : ℕ} (h : ℕ) :
    (honestTree n h).supportTree.rootBad = false := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change parentBad (fun _ : Fin 4 => (honestTree n h).supportTree.rootBad) = false
    simp [parentBad, ih]

private theorem cvqcPrivate7_honestTree_zero_count {n : ℕ} (h : ℕ) :
    (honestTree n h).supportTree.badLeafCount = 0 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp [honestTree, AcceptedCSSTree.supportTree, DistillationTree.badLeafCount, ih]

private theorem cvqcPrivate7_replacementLabels_zero {n : ℕ} (i : Fin 4) :
    replacementLabels i (0 : cvqcPrivate7_Copies n) (0 : cvqcPrivate7_Copies n) = (0,0) := by
  fin_cases i <;> rfl

private theorem cvqcPrivate7_honestTree_replacement {n : ℕ} (h : ℕ) :
    rootReplacement (honestTree n h) = (0,0) := by
  cases h with
  | zero => rfl
  | succ h =>
    change replacementLabels _ (0 : cvqcPrivate7_Copies n) (0 : cvqcPrivate7_Copies n) = _
    exact cvqcPrivate7_replacementLabels_zero _

/-- The unnormalized amplitude indexed by each complete honest report. -/
noncomputable def honestTreeReportAmplitude {n : ℕ} (V : AddSubgroup (cvqcPrivate7_Word n)) (s : ℂ) :
    (h : ℕ) → TreeReports n h → ℂ
  | 0, _ => 1
  | h + 1, r => (∏ j, honestTreeReportAmplitude V s h (r.1 j)) * honestReportAmplitude V s r.2

private theorem cvqcPrivate7_honestTree_framed {n : ℕ} (V : AddSubgroup (cvqcPrivate7_Word n)) (s : ℂ) (hs : s ≠ 0)
    (h : ℕ) (r : TreeReports n h) :
    framedTree V s (honestTree n h) r = fun x => cssAmplitudes V s x * honestTreeReportAmplitude V s h r := by
  induction h with
  | zero => simp [framedTree, honestTree, honestTreeReportAmplitude]
  | succ h ih =>
    let bad := fun j : Fin 4 => (honestTree n h).supportTree.rootBad
    let coeff := fun j : Fin 4 => honestTreeReportAmplitude V s h (r.1 j)
    let children := fun j => framedTree V s (honestTree n h) (r.1 j)
    have hGood : parentBad bad = false := by simp [bad, cvqcPrivate7_honestTree_clean_support, parentBad]
    have hChild : children = fun j x => cssAmplitudes V s x * coeff j :=
      funext fun j => ih (r.1 j)
    have ha : acceptedNodeScalar V s (noMeasuredPaulis n) bad children r.2 =
        (∏ j, coeff j) * honestReportAmplitude V s r.2 := by
      unfold acceptedNodeScalar
      have hp : replacementLabels (selectedBadChild bad) (noMeasuredPaulis n).x (noMeasuredPaulis n).z = (0,0) :=
        cvqcPrivate7_replacementLabels_zero _
      rw [hp, hChild, acceptedHonestNode]
      change cssAmplitudes V s 0 * _ / s = _
      simp only [cssAmplitudes, V.zero_mem, if_true]
      rw [mul_comm, mul_div_cancel_right₀ _ hs]
    funext x
    change framedNode V s (noMeasuredPaulis n) bad children r.2 x = _
    simp only [framedNode, hGood, Bool.false_eq_true, ↓reduceIte, ha, honestTreeReportAmplitude, coeff]

theorem honestTreeReportAmplitude_weight {n : ℕ} (V : AddSubgroup (cvqcPrivate7_Word n)) (s : ℂ)
    (hNorm : vectorWeight (cssAmplitudes V s) = 1) (h : ℕ) :
    (∑ r : TreeReports n h, ‖honestTreeReportAmplitude V s h r‖ ^ 2) = 1 := by
  induction h with
  | zero =>
    change (∑ _ : Unit, ‖(1 : ℂ)‖ ^ 2) = 1
    simp
  | succ h ih =>
    change (∑ r : (Fin 4 → TreeReports n h) × cvqcPrivate7_Reports n,
      ‖(∏ j, honestTreeReportAmplitude V s h (r.1 j)) * honestReportAmplitude V s r.2‖ ^ 2) = 1
    rw [Fintype.sum_prod_type]
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, honestReportAmplitude_weight V s hNorm, mul_one]
    simp only [norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun (_ : Fin 4) r => ‖honestTreeReportAmplitude V s h r‖ ^ 2)]
    simp only [ih, Finset.prod_const_one]

/-- Every honest recursive CSS distillation accepts with probability one. -/
theorem honestTree_mass {n : ℕ} (V : AddSubgroup (cvqcPrivate7_Word n)) (s : ℂ) (hs : s ≠ 0)
    (hNorm : vectorWeight (cssAmplitudes V s) = 1) (h : ℕ) : treeMass V s (honestTree n h) = 1 := by
  unfold treeMass
  simp only [cvqcPrivate7_honestTree_framed V s hs, vectorWeight, norm_mul, mul_pow, ← Finset.sum_mul]
  have hOne := hNorm
  unfold vectorWeight at hOne
  simp only [hOne, one_mul]
  exact honestTreeReportAmplitude_weight V s hNorm h

private theorem cvqcPrivate7_honestTree_common {w : ℕ} (p : Fin w → Bool) (h : ℕ) :
    gadgetTreeCommon p (honestTree w h) = honestTree w h := by
  have hz : publicFrameMaskSwap p 0 0 = (0,0) := by simp [publicFrameMaskSwap]
  have hP : commonFramePaulis p (noMeasuredPaulis w) = noMeasuredPaulis w := by
    simp [commonFramePaulis, noMeasuredPaulis, hz]
    rfl
  induction h with
  | zero => rfl
  | succ k ih => simp only [honestTree, gadgetTreeCommon, hP, ih]

/-- In an honest execution there is no residual Pauli or frame phase at any
intermediate root, so its literal physical output can feed the next round. -/
theorem rawGadgetTreeRoot_honest_eq_framed {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate7_Block v) ≃ Fin w) (secret targetH : Bool) (h : ℕ)
    (r : TreeReports w h) :
    rawGadgetTreeRoot layout secret targetH (honestTree w h) r =
      framedGadgetTree layout secret targetH (honestTree w h) r := by
  let p := gadgetPublicPattern layout targetH
  cases h with
  | zero =>
    have he := rawGadgetTreeRoot_common layout secret targetH (honestTree w 0) r
    change mixedSingleWalsh (publicFrameSplit p) (rawGadgetTreeRoot layout secret targetH
      (honestTree w 0) r) = (1 : ℂ) • _ at he
    rw [one_smul] at he
    have ht := congrArg (mixedSingleWalsh (publicFrameSplit p)) he
    rw [mixedSingleWalsh_involutive] at ht
    exact ht
  | succ k =>
    have he := rawGadgetTreeRoot_node_frame layout secret targetH (noMeasuredPaulis w)
      (fun _ => honestTree w k) r
    have hc : gadgetTreeCommon (gadgetPublicPattern layout targetH)
        (.node (noMeasuredPaulis w) (fun _ => honestTree w k)) = honestTree w (k+1) :=
      cvqcPrivate7_honestTree_common _ _
    have hs : gadgetTreeFrameSign (gadgetPublicPattern layout targetH)
        (.node (noMeasuredPaulis w) (fun _ => honestTree w k)) = 1 := by
      simp [gadgetTreeFrameSign, noMeasuredPaulis, framePadSign]
    have hSign : framePadSign (gadgetPublicPattern layout targetH) (0,0) = 1 := by simp [framePadSign]
    have hPad : publicFrameMaskSwap (gadgetPublicPattern layout targetH) 0 0 = (0,0) := by
      simp [publicFrameMaskSwap]
    simp only [hc, cvqcPrivate7_honestTree_clean_support, Bool.false_eq_true, ↓reduceIte, hs,
      cvqcPrivate7_honestTree_replacement, hSign, one_mul, one_smul, hPad] at he
    funext x
    simpa only [honestTree, wordPadMatrix_apply, zero_dotProduct, PauliBinary.sign_zero, one_mul, add_zero] using
      congrFun he x

/-- The honest Bell/Hadamard gadget pair is retained exactly. This is the
physical mixed-basis output before the optional final free CNOT. -/
theorem honestGadgetTree_physical {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate7_Block v) ≃ Fin w) (secret targetH : Bool) (h : ℕ) :
    let T := honestTree w h
    let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
    (∑ r : TreeReports w h, vectorWeight (rawGadgetTreeRoot layout secret targetH T r)) = 1 ∧
      ∀ u y, (∑ r : TreeReports w h, rawGadgetTreeRoot layout secret targetH T r u *
        star (rawGadgetTreeRoot layout secret targetH T r y)) = ideal u * star (ideal y) := by
  dsimp only
  let V := gadgetWholePairSpace layout secret targetH
  let s := gadgetTreeScale v m targetH
  have hNorm : vectorWeight (cssAmplitudes V s) = 1 := by
    change vectorWeight (cssAmplitudes (gadgetWholePairSpace layout secret targetH)
      (gadgetTreeScale v m targetH)) = 1
    unfold gadgetTreeScale
    rw [← gadgetWholePairAmplitudes_css]
    exact gadgetWholePair_normalized layout secret targetH
  have hs : s ≠ 0 := by
    intro hz
    simp [hz, vectorWeight, cssAmplitudes] at hNorm
  have hm := (rawGadgetTreeRoot_physical_mass layout secret targetH (honestTree w h)).1
  change _ = treeMass V s (gadgetTreeCommon (gadgetPublicPattern layout targetH) (honestTree w h)) at hm
  rw [cvqcPrivate7_honestTree_common, honestTree_mass V s hs hNorm h] at hm
  refine ⟨hm, fun u y => ?_⟩
  have hCount : (honestTree w h).supportTree.badLeafCount < 2 ^ h := by
    rw [cvqcPrivate7_honestTree_zero_count]
    positivity
  have he := (rawGadgetTreeRoot_density_below_threshold layout secret targetH (honestTree w h) hCount).1 u y
  change _ = _ * (↑(∑ r : TreeReports w h, vectorWeight
    (rawGadgetTreeRoot layout secret targetH (honestTree w h) r)) : ℂ) at he
  rw [hm, Complex.ofReal_one, mul_one, cvqcPrivate7_honestTree_common, cvqcPrivate7_honestTree_replacement] at he
  have hz : publicFrameMaskSwap (gadgetPublicPattern layout targetH) 0 0 = (0,0) := by
    simp [publicFrameMaskSwap]
  simpa only [hz, wordPadMatrix_apply, zero_dotProduct, PauliBinary.sign_zero, one_mul, add_zero] using he

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationTreePads


set_option autoImplicit false

namespace QSampVerif.Distillation

private abbrev cvqcPrivate8_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate8_Copies (n : ℕ) := Fin 4 → cvqcPrivate8_Word n
private abbrev cvqcPrivate8_Key (n : ℕ) := cvqcPrivate8_Word n × cvqcPrivate8_Word n
private abbrev cvqcPrivate8_FourKeys (n : ℕ) := cvqcPrivate8_Copies n × cvqcPrivate8_Copies n

private def cvqcPrivate8_transposeKeys (n : ℕ) : cvqcPrivate8_FourKeys n ≃ (Fin 4 → cvqcPrivate8_Key n) where
  toFun p j := (p.1 j, p.2 j)
  invFun p := (fun j => (p j).1, fun j => (p j).2)
  left_inv _ := rfl
  right_inv _ := rfl

private def cvqcPrivate8_swapCopyKeys {n : ℕ} (pattern : Fin n → Bool) : Equiv.Perm (cvqcPrivate8_FourKeys n) :=
  (cvqcPrivate8_transposeKeys n).trans
    ((Equiv.piCongrRight fun _ : Fin 4 => measurementPadEquiv pattern).trans (cvqcPrivate8_transposeKeys n).symm)

/-- Correct physical pad-key update for the mixed-control CNOT bank. Its inputs and
outputs are in their original physical coordinates. -/
def mixedDistillationPadUpdate {n : ℕ} (pattern : Fin n → Bool) : Equiv.Perm (cvqcPrivate8_FourKeys n) :=
  (cvqcPrivate8_swapCopyKeys pattern).trans ((distillationPadUpdate n).trans (cvqcPrivate8_swapCopyKeys pattern))

private theorem cvqcPrivate8_distillationPadUpdate_apply {n : ℕ} (p : cvqcPrivate8_FourKeys n) :
    distillationPadUpdate n p = (propagateXLabels p.1, propagateZLabels p.2) := rfl

theorem mixedDistillationPadUpdate_shift {n : ℕ} (pattern : Fin n → Bool)
    (p : cvqcPrivate8_FourKeys n) (i : Fin 4) (j : Fin n) :
    (mixedDistillationPadUpdate pattern p).1 i j =
      if pattern j then propagateZLabels p.1 i j else propagateXLabels p.1 i j := by
  cases h : pattern j <;> fin_cases i <;>
    simp [mixedDistillationPadUpdate, cvqcPrivate8_swapCopyKeys, cvqcPrivate8_transposeKeys, measurementPadEquiv,
      cvqcPrivate8_distillationPadUpdate_apply, propagateZLabels, propagateXLabels, h]

theorem mixedDistillationPadUpdate_phase {n : ℕ} (pattern : Fin n → Bool)
    (p : cvqcPrivate8_FourKeys n) (i : Fin 4) (j : Fin n) :
    (mixedDistillationPadUpdate pattern p).2 i j =
      if pattern j then propagateXLabels p.2 i j else propagateZLabels p.2 i j := by
  cases h : pattern j <;> fin_cases i <;>
    simp [mixedDistillationPadUpdate, cvqcPrivate8_swapCopyKeys, cvqcPrivate8_transposeKeys, measurementPadEquiv,
      cvqcPrivate8_distillationPadUpdate_apply, propagateZLabels, propagateXLabels, h]

private theorem cvqcPrivate8_mixedControlBackward_add {n : ℕ} (pattern : Fin n → Bool) (x y : cvqcPrivate8_Copies n) :
    mixedControlBackward (publicFrameSplit pattern) (x + y) =
      mixedControlBackward (publicFrameSplit pattern) x + mixedControlBackward (publicFrameSplit pattern) y := by
  funext i j
  simp only [Pi.add_apply, mixedControlBackward_publicFrame_coordinate]
  cases h : pattern j <;> fin_cases i <;>
    simp [transversalBackward, transversalBackwardReverse] <;> abel

private theorem cvqcPrivate8_mixedControlBackward_shift {n : ℕ} (pattern : Fin n → Bool) (p : cvqcPrivate8_FourKeys n) :
    mixedControlBackward (publicFrameSplit pattern) (mixedDistillationPadUpdate pattern p).1 = p.1 := by
  funext i j
  rw [mixedControlBackward_publicFrame_coordinate]
  cases h : pattern j <;> fin_cases i <;>
    simp [h, transversalBackward, transversalBackwardReverse, mixedDistillationPadUpdate_shift,
      propagateXLabels, propagateZLabels] <;> ring_nf
  all_goals simp [show (2 : ZMod 2) = 0 by decide]

private theorem cvqcPrivate8_mixedControlBackward_phase {n : ℕ} (pattern : Fin n → Bool) (p : cvqcPrivate8_FourKeys n) (y : cvqcPrivate8_Copies n) :
    (∑ i : Fin 4, p.2 i ⬝ᵥ mixedControlBackward (publicFrameSplit pattern) y i) =
      ∑ i : Fin 4, (mixedDistillationPadUpdate pattern p).2 i ⬝ᵥ y i := by
  simp only [dotProduct]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mixedControlBackward_publicFrame_coordinate, mixedDistillationPadUpdate_phase]
  cases h : pattern j <;>
    simp [Fin.sum_univ_four, transversalBackward, transversalBackwardReverse,
      propagateXLabels, propagateZLabels] <;> ring

/-- The physical mixed-control bank propagates the one-time pad using the mixed
key update. No tensor factorization of the incoming amplitudes is required. -/
theorem pauliCopies_mixedDistillationPadUpdate {n : ℕ} (pattern : Fin n → Bool) (p : cvqcPrivate8_FourKeys n)
    (ψ : cvqcPrivate8_Copies n → ℂ) :
    pauliCopies p.1 p.2 ψ ∘ mixedControlBackward (publicFrameSplit pattern) =
      pauliCopies (mixedDistillationPadUpdate pattern p).1 (mixedDistillationPadUpdate pattern p).2
        (ψ ∘ mixedControlBackward (publicFrameSplit pattern)) := by
  funext x
  let U := mixedControlBackward (publicFrameSplit pattern)
  let q := mixedDistillationPadUpdate pattern p
  have hx : U x + p.1 = U (x + q.1) := by
    dsimp only [U, q]
    rw [cvqcPrivate8_mixedControlBackward_add, cvqcPrivate8_mixedControlBackward_shift]
  change (∏ i : Fin 4, PauliBinary.sign (p.2 i ⬝ᵥ (U x + p.1) i)) * ψ (U x + p.1) =
    (∏ i : Fin 4, PauliBinary.sign (q.2 i ⬝ᵥ (x + q.1) i)) * ψ (U (x + q.1))
  rw [hx]
  have h := congrArg PauliBinary.sign (cvqcPrivate8_mixedControlBackward_phase pattern p (x + q.1))
  apply congrArg (fun t => t * ψ (U (x + q.1)))
  simpa only [Fin.sum_univ_four, Fin.prod_univ_four, PauliBinary.sign_add, mul_assoc, U, q] using h

def measuredPattern {n : ℕ} (p : Fin n → Bool) (i : Fin (3 * n)) : Bool :=
  let q := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3 * n)).symm i
  if q.1 = 1 then !p q.2 else p q.2

/-- Separate the updated live pad from the consumed pad, with the consumed bits
written in the coordinates of the actual public physical measurement. -/
def distillationMixedKeySplit {n : ℕ} (pattern : Fin n → Bool) :
    (Fin 4 → cvqcPrivate8_Key n) ≃ cvqcPrivate8_Key n × cvqcPrivate8_Key (3 * n) :=
  (cvqcPrivate8_transposeKeys n).symm.trans ((mixedDistillationPadUpdate pattern).trans
    ((splitDistillationKeys n).trans ((Equiv.refl _).prodCongr (measurementPadEquiv (measuredPattern pattern)))))

/-- Independent initial leaf pads. -/
def LeafPads (n : ℕ) : ℕ → Type
  | 0 => cvqcPrivate8_Key n
  | h + 1 => Fin 4 → LeafPads n h

/-- Consumed measurement pads, stored with the same tree shape and independently
of the last live pad. -/
def ConsumedPads (n : ℕ) : ℕ → Type
  | 0 => Unit
  | h + 1 => (Fin 4 → ConsumedPads n h) × cvqcPrivate8_Key (3 * n)

noncomputable instance (n h : ℕ) : Fintype (LeafPads n h) := by
  induction h with
  | zero => change Fintype (cvqcPrivate8_Key n); infer_instance
  | succ h ih => letI := ih; change Fintype (Fin 4 → LeafPads n h); infer_instance

noncomputable instance (n h : ℕ) : Fintype (ConsumedPads n h) := by
  induction h with
  | zero => change Fintype Unit; infer_instance
  | succ h ih =>
    letI := ih
    change Fintype ((Fin 4 → ConsumedPads n h) × cvqcPrivate8_Key (3 * n))
    infer_instance

private def cvqcPrivate8_splitChildPads {A B : Type*} : (Fin 4 → A × B) ≃ (Fin 4 → A) × (Fin 4 → B) where
  toFun x := (fun j => (x j).1, fun j => (x j).2)
  invFun x := fun j => (x.1 j, x.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A single bijection simultaneously accounts for every honest Clifford update,
every consumed basis key, and the root pad. -/
def distillationTreePadEquiv {n : ℕ} (pattern : Fin n → Bool) :
    (h : ℕ) → LeafPads n h ≃ cvqcPrivate8_Key n × ConsumedPads n h
  | 0 => (Equiv.prodPUnit (cvqcPrivate8_Key n)).symm
  | h + 1 =>
    (Equiv.piCongrRight fun _ : Fin 4 => distillationTreePadEquiv pattern h).trans
      (cvqcPrivate8_splitChildPads.trans (((distillationMixedKeySplit pattern).prodCongr (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)))))

/-- The exact original independent uniform leaf-pad sum is the product sum over
the single retained root pad and one fresh consumed pad at every node. The
function may be an arbitrary adaptive calculation on those keys. -/
theorem distillationTree_uniformPads {n h : ℕ} {A : Type*} [AddCommMonoid A]
    (pattern : Fin n → Bool) (f : cvqcPrivate8_Key n → ConsumedPads n h → A) :
    (∑ p : LeafPads n h, f (distillationTreePadEquiv pattern h p).1 (distillationTreePadEquiv pattern h p).2) =
      ∑ root : cvqcPrivate8_Key n, ∑ c : ConsumedPads n h, f root c := by
  rw [Equiv.sum_comp (distillationTreePadEquiv pattern h) (fun p => f p.1 p.2), Fintype.sum_prod_type]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetMeasuredPad


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev cvqcPrivate9_Word (w : ℕ) := Fin w → ZMod 2
private abbrev cvqcPrivate9_Key (w : ℕ) := cvqcPrivate9_Word w × cvqcPrivate9_Word w
private abbrev cvqcPrivate9_Copies (w : ℕ) := Fin 4 → cvqcPrivate9_Word w
private abbrev cvqcPrivate9_Reports (w : ℕ) := Fin 3 → cvqcPrivate9_Word w
private abbrev cvqcPrivate9_Block (v : ℕ) := 3 * 7 ^ v

private theorem cvqcPrivate9_binary_cancel (x : ZMod 2) : x + x = 0 :=
  (by decide : ∀ x : ZMod 2, x + x = 0) x

private theorem cvqcPrivate9_sign_norm (x : ZMod 2) : ‖PauliBinary.sign x‖ = 1 := by
  obtain hx | hx := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x
  all_goals simp [hx]

theorem publicFrameMaskSwap_eq_measurementPadEquiv {w : ℕ} (p : Fin w → Bool) (k : cvqcPrivate9_Key w) :
    publicFrameMaskSwap p k.1 k.2 = measurementPadEquiv p k := by
  apply Prod.ext <;> funext j <;> cases hp : p j <;>
    simp [publicFrameMaskSwap, publicFrameSplit, measurementPadEquiv, hp]

private theorem cvqcPrivate9_wordHadamard_wordPad {w : ℕ} (k : cvqcPrivate9_Key w) :
    wordHadamard w * wordPadMatrix k =
      PauliBinary.sign (k.1 ⬝ᵥ k.2) • (wordPadMatrix (k.2,k.1) * wordHadamard w) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext x
  have hk : wordPadMatrix k *ᵥ ψ =
      fun y => PauliBinary.sign (k.2 ⬝ᵥ (y + k.1)) * ψ (y + k.1) :=
    funext (wordPadMatrix_apply k ψ)
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul,
    hk, wordHadamard_apply, wordPadMatrix_apply, binaryWalsh_xz]
  rw [← mul_assoc, ← PauliBinary.sign_add, dotProduct_add, dotProduct_comm x k.1]
  rw [← add_assoc, add_comm (k.1 ⬝ᵥ k.2) (k.1 ⬝ᵥ x), add_assoc, cvqcPrivate9_binary_cancel, add_zero]

private theorem cvqcPrivate9_basisComplement_wordPad {w : ℕ} (p : Fin w → Bool) (k : cvqcPrivate9_Key w) :
    let e := publicFrameSplit p
    let q := measurementPadEquiv p k
    basisComplement e * wordPadMatrix k =
      (framePadSign p k * PauliBinary.sign (q.1 ⬝ᵥ q.2)) •
        (wordPadMatrix (measurementPadEquiv (fun i => !p i) k) * basisComplement e) := by
  dsimp only
  let e := publicFrameSplit p
  let q := measurementPadEquiv p k
  have he := basisRotate_wordPad p k
  dsimp only at he
  rw [publicFrameMaskSwap_eq_measurementPadEquiv] at he
  have hSwap : (q.2,q.1) = measurementPadEquiv (fun i => !p i) k := by
    apply Prod.ext <;> funext i <;> cases hp : p i <;> simp [q, measurementPadEquiv, hp]
  change basisComplement e * wordPadMatrix k =
    (framePadSign p k * PauliBinary.sign (q.1 ⬝ᵥ q.2)) •
      (wordPadMatrix (measurementPadEquiv (fun i => !p i) k) * basisComplement e)
  rw [← wordHadamard_mul_basisRotate e (publicSplit_dot p), Matrix.mul_assoc, he, Matrix.mul_smul,
    ← Matrix.mul_assoc, cvqcPrivate9_wordHadamard_wordPad, Matrix.smul_mul, smul_smul, ← Matrix.mul_assoc, hSwap]

private def cvqcPrivate9_measurementBasis {w : ℕ} (p : Fin w → Bool) (j : Fin 4) : Fin w → Bool :=
  if j = 0 then fun _ => false else if j = 2 then fun i => !p i else p

private noncomputable def cvqcPrivate9_measurementPhase {w : ℕ} (p : Fin w → Bool) (j : Fin 4) (k : cvqcPrivate9_Key w) : ℂ :=
  if j = 0 then 1 else if j = 2 then
    let q := measurementPadEquiv p k
    framePadSign p k * PauliBinary.sign (q.1 ⬝ᵥ q.2)
  else framePadSign p k

private theorem cvqcPrivate9_measurementPhase_norm {w : ℕ} (p : Fin w → Bool) (j : Fin 4) (k : cvqcPrivate9_Key w) :
    ‖cvqcPrivate9_measurementPhase p j k‖ = 1 := by
  unfold cvqcPrivate9_measurementPhase
  split
  · simp
  · split
    · simp only [norm_mul, framePadSign_norm, cvqcPrivate9_sign_norm, mul_one]
    · exact framePadSign_norm p k

set_option maxHeartbeats 800000 in
private theorem cvqcPrivate9_mixedBank_wordPad {w : ℕ} (p : Fin w → Bool) (a z : cvqcPrivate9_Copies w) (ψ : cvqcPrivate9_Copies w → ℂ) :
    let e := publicFrameSplit p
    let q := fun j => measurementPadEquiv (cvqcPrivate9_measurementBasis p j) (a j,z j)
    let c := ∏ j, cvqcPrivate9_measurementPhase p j (a j,z j)
    mixedPhysicalMeasurement e *ᵥ pauliCopies a z ψ =
      c • pauliCopies (fun j => (q j).1) (fun j => (q j).2) (mixedPhysicalMeasurement e *ᵥ ψ) := by
  dsimp only
  let e := publicFrameSplit p
  let T : Fin 4 → Matrix (cvqcPrivate9_Word w) (cvqcPrivate9_Word w) ℂ := ![1, basisRotate e, basisComplement e, basisRotate e]
  let q := fun j => measurementPadEquiv (cvqcPrivate9_measurementBasis p j) (a j,z j)
  let c := fun j => cvqcPrivate9_measurementPhase p j (a j,z j)
  change measurementBank T *ᵥ pauliCopies a z ψ =
    (∏ j, c j) • pauliCopies (fun j => (q j).1) (fun j => (q j).2) (measurementBank T *ᵥ ψ)
  have h (j : Fin 4) : T j * wordPadMatrix (a j,z j) = c j • (wordPadMatrix (q j) * T j) := by
    fin_cases j
    · change 1 * wordPadMatrix (a 0,z 0) = (1 : ℂ) • (wordPadMatrix (a 0,z 0) * 1)
      rw [Matrix.one_mul, Matrix.mul_one, one_smul]
    · have h₁ := basisRotate_wordPad p (a 1,z 1)
      rw [publicFrameMaskSwap_eq_measurementPadEquiv] at h₁
      exact h₁
    · exact cvqcPrivate9_basisComplement_wordPad p (a 2,z 2)
    · have h₃ := basisRotate_wordPad p (a 3,z 3)
      rw [publicFrameMaskSwap_eq_measurementPadEquiv] at h₃
      exact h₃
  rw [← bank_wordPad_apply, Matrix.mulVec_mulVec, measurementBank_mul, funext h,
    bank_scaled, ← measurementBank_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, bank_wordPad_apply]

/-- Read a full pad in the actual measured bases, using the same live/consumed
key splitting as the chronological protocol. -/
theorem mixedMeasurement_splitPad {w : ℕ} (p : Fin w → Bool)
    (k : Fin 4 → cvqcPrivate9_Key w) (j : Fin 3) :
    let a := mixedDistillationPadUpdate p (fun j => (k j).1, fun j => (k j).2)
    let q := measurementPadEquiv (cvqcPrivate9_measurementBasis p j.succ) (a.1 j.succ,a.2 j.succ)
    let b := (distillationMixedKeySplit p k).2
    q = (trapBlock b.1 j,trapBlock b.2 j) := by
  dsimp only
  let a := mixedDistillationPadUpdate p (fun j => (k j).1, fun j => (k j).2)
  apply Prod.ext <;> funext i
  · change (if cvqcPrivate9_measurementBasis p j.succ i then a.2 j.succ i else a.1 j.succ i) =
      (if measuredPattern p (finProdFinEquiv (j,i)) then
        trapJoin (fun j => a.2 j.succ) (finProdFinEquiv (j,i))
      else trapJoin (fun j => a.1 j.succ) (finProdFinEquiv (j,i)))
    simp only [measuredPattern, trapJoin, Equiv.symm_apply_apply]
    fin_cases j <;> rfl
  · change (if cvqcPrivate9_measurementBasis p j.succ i then a.1 j.succ i else a.2 j.succ i) =
      (if measuredPattern p (finProdFinEquiv (j,i)) then
        trapJoin (fun j => a.1 j.succ) (finProdFinEquiv (j,i))
      else trapJoin (fun j => a.2 j.succ) (finProdFinEquiv (j,i)))
    simp only [measuredPattern, trapJoin, Equiv.symm_apply_apply]
    fin_cases j <;> rfl

/-- The actual report is decoded by the shift masks in the public measurement
basis. This reindexing preserves the full set of measured outcomes. -/
def decodeGadgetReport {w : ℕ} (k : cvqcPrivate9_Key (3 * w)) : Equiv.Perm (cvqcPrivate9_Reports w) :=
  Equiv.addRight (trapBlock k.1)

/-- Apply the actual mixed CNOT and measurement banks to the four ciphertexts,
then accept or reject from the verifier's strictly decoded physical report. -/
noncomputable def acceptedGadgetPadded {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate9_Block v) ≃ Fin w)
    (secret targetH : Bool) (k : Fin 4 → cvqcPrivate9_Key w) (seed : cvqcPrivate9_Copies w → ℂ) (r : cvqcPrivate9_Reports w) : cvqcPrivate9_Word w → ℂ :=
  open Classical in
  let p := gadgetPublicPattern layout targetH
  let e := publicFrameSplit p
  let decoded := decodeGadgetReport (distillationMixedKeySplit p k).2 r
  if gadgetStrictAccept layout secret targetH decoded then
    fun u => (mixedPhysicalMeasurement e *ᵥ (seed ∘ mixedControlBackward e)) (Fin.cons u r)
  else 0

/-- The physical mixed-basis measurement followed by its chosen strict check. -/
noncomputable def acceptedDistillationBasis {w : ℕ} (p : Fin w → Bool) (check : cvqcPrivate9_Reports w → Prop)
    (ψ : cvqcPrivate9_Copies w → ℂ) (r : cvqcPrivate9_Reports w) : cvqcPrivate9_Word w → ℂ :=
  open Classical in
  if check r then fun u => (mixedPhysicalMeasurement (publicFrameSplit p) *ᵥ ψ) (Fin.cons u r) else 0

/-- The corresponding keyed mixed-control round, with its check on decoded
physical reports after using the exact updated consumed mask. -/
noncomputable def acceptedDistillationPadded {w : ℕ} (p : Fin w → Bool) (check : cvqcPrivate9_Reports w → Prop)
    (k : Fin 4 → cvqcPrivate9_Key w) (seed : cvqcPrivate9_Copies w → ℂ) (r : cvqcPrivate9_Reports w) : cvqcPrivate9_Word w → ℂ :=
  open Classical in
  let decoded := decodeGadgetReport (distillationMixedKeySplit p k).2 r
  let e := publicFrameSplit p
  if check decoded then
    fun u => (mixedPhysicalMeasurement e *ᵥ (seed ∘ mixedControlBackward e)) (Fin.cons u r)
  else 0

set_option maxHeartbeats 800000 in
/-- Arbitrary joint amplitudes give exactly the decrypted accepted branch with
its updated live pad, times a report-dependent unit phase. -/
theorem acceptedDistillationPadded_factor {w : ℕ} (p : Fin w → Bool) (check : cvqcPrivate9_Reports w → Prop)
    (k : Fin 4 → cvqcPrivate9_Key w) (seed : cvqcPrivate9_Copies w → ℂ) (r : cvqcPrivate9_Reports w) :
    let e := publicFrameSplit p
    let updated := distillationMixedKeySplit p k
    let decoded := decodeGadgetReport updated.2 r
    ∃ c : ℂ, ‖c‖ = 1 ∧
      acceptedDistillationPadded p check k (pauliCopies (fun j => (k j).1) (fun j => (k j).2) seed) r =
        c • (wordPadMatrix updated.1 *ᵥ acceptedDistillationBasis p check
          (seed ∘ mixedControlBackward e) decoded) := by
  classical
  dsimp only
  let e := publicFrameSplit p
  let updated := distillationMixedKeySplit p k
  let d := decodeGadgetReport updated.2 r
  let a := mixedDistillationPadUpdate p (fun j => (k j).1, fun j => (k j).2)
  let q := fun j => measurementPadEquiv (cvqcPrivate9_measurementBasis p j) (a.1 j,a.2 j)
  let C := ∏ j, cvqcPrivate9_measurementPhase p j (a.1 j,a.2 j)
  let D := ∏ j : Fin 3, PauliBinary.sign ((q j.succ).2 ⬝ᵥ d j)
  let ψ := seed ∘ mixedControlBackward e
  refine ⟨C * D, by simp only [C,D,norm_mul,norm_prod,cvqcPrivate9_measurementPhase_norm,cvqcPrivate9_sign_norm,Finset.prod_const_one,mul_one], ?_⟩
  unfold acceptedDistillationPadded acceptedDistillationBasis
  by_cases hAccept : check (decodeGadgetReport (distillationMixedKeySplit p k).2 r)
  · simp only [if_pos hAccept]
    have h₁ := pauliCopies_mixedDistillationPadUpdate p
      ((fun j => (k j).1), (fun j => (k j).2)) seed
    change _ = pauliCopies a.1 a.2 ψ at h₁
    rw [h₁, cvqcPrivate9_mixedBank_wordPad p a.1 a.2 ψ]
    have hq (j : Fin 3) : q j.succ = (trapBlock updated.2.1 j,trapBlock updated.2.2 j) :=
      mixedMeasurement_splitPad p k j
    have hq0 : q 0 = updated.1 := rfl
    funext u
    have hIndex : Fin.cons u r + (fun j => (q j).1) = Fin.cons (u + updated.1.1) d := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Pi.add_apply, Fin.cons_zero, hq0]
      · change r i + (q i.succ).1 = d i
        rw [hq]
        rfl
    let x : cvqcPrivate9_Copies w := Fin.cons (u + updated.1.1) d
    have hPoint (j : Fin 4) : (Fin.cons u r : cvqcPrivate9_Copies w) j + (q j).1 = x j := by
      simpa only [Pi.add_apply] using congrFun hIndex j
    let M := mixedPhysicalMeasurement e *ᵥ ψ
    change C * pauliCopies (fun j => (q j).1) (fun j => (q j).2) M (Fin.cons u r) =
      (C * D) * (wordPadMatrix updated.1 *ᵥ (fun y => M (Fin.cons y d))) u
    rw [wordPadMatrix_apply]
    unfold pauliCopies
    simp only [hPoint, hIndex]
    rw [Fin.prod_univ_succ (fun j : Fin 4 =>
      PauliBinary.sign ((q j).2 ⬝ᵥ x j))]
    simp only [x, Fin.cons_zero, Fin.cons_succ, hq0]
    change C * ((PauliBinary.sign (updated.1.2 ⬝ᵥ (u + updated.1.1)) * D) * M (Fin.cons (u + updated.1.1) d)) =
      (C * D) * (PauliBinary.sign (updated.1.2 ⬝ᵥ (u + updated.1.1)) * M (Fin.cons (u + updated.1.1) d))
    ac_rfl
  · simp only [hAccept, ↓reduceIte, Matrix.mulVec_zero, smul_zero]

/-- Specialization of the exact physical pad update to the strict privately
paired whole-gadget acceptance test. -/
theorem acceptedGadgetPadded_factor {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate9_Block v) ≃ Fin w)
    (secret targetH : Bool) (k : Fin 4 → cvqcPrivate9_Key w) (seed : cvqcPrivate9_Copies w → ℂ) (r : cvqcPrivate9_Reports w) :
    let p := gadgetPublicPattern layout targetH
    let e := publicFrameSplit p
    let updated := distillationMixedKeySplit p k
    let decoded := decodeGadgetReport updated.2 r
    ∃ c : ℂ, ‖c‖ = 1 ∧
      acceptedGadgetPadded layout secret targetH k (pauliCopies (fun j => (k j).1) (fun j => (k j).2) seed) r =
        c • (wordPadMatrix updated.1 *ᵥ acceptedGadgetPhysical layout secret targetH
          (seed ∘ mixedControlBackward e) decoded) :=
  acceptedDistillationPadded_factor (gadgetPublicPattern layout targetH) (gadgetStrictAccept layout secret targetH)
    k seed r

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetTerminalLowerCNOT


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate10_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate10_Block (v : ℕ) := 3 * 7 ^ v
private abbrev cvqcPrivate10_Key (n : ℕ) := cvqcPrivate10_Word n × cvqcPrivate10_Word n

/-- A parallel layer of disjoint CNOTs, with its source-target pairing and
its set of target wires. -/
structure CNOTLayer (n : ℕ) where
  pairing : Equiv.Perm (Fin n)
  pairing_twice : ∀ i, pairing (pairing i) = i
  target : Fin n → Bool
  separation : ∀ i, target i = true → target (pairing i) = false

/-- The binary pullback of the layer on the computational basis. -/
def CNOTLayer.pullback {n : ℕ} (L : CNOTLayer n) (x : cvqcPrivate10_Word n) : cvqcPrivate10_Word n :=
  fun i => x i + if L.target i then x (L.pairing i) else 0

private theorem cvqcPrivate10_binary_add_cancel (a : ZMod 2) : a + a = 0 :=
  (by decide : ∀ a : ZMod 2, a + a = 0) a

private theorem CNOTLayer.cvqcPrivate10_pullback_involutive {n : ℕ} (L : CNOTLayer n) (x : cvqcPrivate10_Word n) :
    L.pullback (L.pullback x) = x := by
  funext j
  by_cases h : L.target j = true
  · have hz := L.separation j h
    simp [CNOTLayer.pullback, h, hz, add_assoc, cvqcPrivate10_binary_add_cancel]
  · simp [CNOTLayer.pullback, h]

private theorem CNOTLayer.cvqcPrivate10_pullback_add {n : ℕ} (L : CNOTLayer n) (a b : cvqcPrivate10_Word n) :
    L.pullback (a + b) = L.pullback a + L.pullback b := by
  funext j
  by_cases h : L.target j = true
  · simp [CNOTLayer.pullback, h]
    abel
  · simp [CNOTLayer.pullback, h]

private def CNOTLayer.cvqcPrivate10_transpose {n : ℕ} (L : CNOTLayer n) : CNOTLayer n :=
  ⟨L.pairing, L.pairing_twice, fun i => L.target (L.pairing i), fun i hi => by
    rw [L.pairing_twice]
    simpa only [L.pairing_twice] using L.separation (L.pairing i) hi⟩

private theorem CNOTLayer.cvqcPrivate10_dot_transport {n : ℕ} (L : CNOTLayer n) (x z : cvqcPrivate10_Word n) :
    z ⬝ᵥ L.pullback x = L.cvqcPrivate10_transpose.pullback z ⬝ᵥ x := by
  unfold dotProduct CNOTLayer.pullback
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  have he := Equiv.sum_comp L.pairing (fun i =>
    (if L.target (L.pairing i) then z (L.pairing i) else 0) * x i)
  simp only [L.pairing_twice, mul_ite, ite_mul, zero_mul, mul_zero] at he ⊢
  simpa only [CNOTLayer.cvqcPrivate10_transpose, mul_comm] using he

/-- The original two mask arrays undergo a bijection with the usual reversed
CNOT controls on their phase masks. -/
def CNOTLayer.padUpdate {n : ℕ} (L : CNOTLayer n) : Equiv.Perm (cvqcPrivate10_Key n) where
  toFun k := (L.pullback k.1, L.cvqcPrivate10_transpose.pullback k.2)
  invFun k := (L.pullback k.1, L.cvqcPrivate10_transpose.pullback k.2)
  left_inv _ := Prod.ext (L.cvqcPrivate10_pullback_involutive _) (L.cvqcPrivate10_transpose.cvqcPrivate10_pullback_involutive _)
  right_inv _ := Prod.ext (L.cvqcPrivate10_pullback_involutive _) (L.cvqcPrivate10_transpose.cvqcPrivate10_pullback_involutive _)

private def CNOTLayer.cvqcPrivate10_basis {n : ℕ} (L : CNOTLayer n) : Equiv.Perm (cvqcPrivate10_Word n) :=
  ⟨L.pullback,L.pullback,L.cvqcPrivate10_pullback_involutive,L.cvqcPrivate10_pullback_involutive⟩

/-- The public layer itself, acting on every live word and leaving all memory
coordinates unchanged. -/
def CNOTLayer.matrix {n : ℕ} (L : CNOTLayer n) (S : Type*) [DecidableEq S] :
    Matrix (cvqcPrivate10_Word n × S) (cvqcPrivate10_Word n × S) ℂ :=
  Equiv.Perm.permMatrix ℂ (L.cvqcPrivate10_basis.prodCongr (Equiv.refl S))

theorem CNOTLayer.matrix_isometry {n : ℕ} (L : CNOTLayer n) (S : Type*) [Fintype S] [DecidableEq S] :
    (L.matrix S)ᴴ * L.matrix S = 1 := by
  unfold CNOTLayer.matrix
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- The physical layer applies the update to the retained pad on an arbitrary
entangled state, including an arbitrary auxiliary system. -/
theorem CNOTLayer.matrix_rootPad {n : ℕ} (L : CNOTLayer n) {S : Type*} [Fintype S] [DecidableEq S]
    (p : cvqcPrivate10_Key n) (ψ : cvqcPrivate10_Word n × S → ℂ) :
    L.matrix S *ᵥ rootPad p ψ = rootPad (L.padUpdate p) (L.matrix S *ᵥ ψ) := by
  unfold CNOTLayer.matrix
  rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  funext x
  have hArgs : L.pullback x.1 + p.1 = L.pullback (x.1 + L.pullback p.1) := by
    rw [L.cvqcPrivate10_pullback_add, L.cvqcPrivate10_pullback_involutive]
  change PauliBinary.sign (p.2 ⬝ᵥ (L.pullback x.1 + p.1)) * ψ (L.pullback x.1 + p.1,x.2) =
    PauliBinary.sign (L.cvqcPrivate10_transpose.pullback p.2 ⬝ᵥ (x.1 + L.pullback p.1)) *
      ψ (L.pullback (x.1 + L.pullback p.1),x.2)
  rw [hArgs, L.cvqcPrivate10_dot_transport]

theorem CNOTLayer.wordPad {n : ℕ} (L : CNOTLayer n) (p : cvqcPrivate10_Key n) (ψ : cvqcPrivate10_Word n → ℂ) :
    (wordPadMatrix p *ᵥ ψ) ∘ L.pullback = wordPadMatrix (L.padUpdate p) *ᵥ (ψ ∘ L.pullback) := by
  funext x
  simp only [Function.comp_apply, wordPadMatrix_apply]
  have hArgs : L.pullback x + p.1 = L.pullback (x + L.pullback p.1) := by
    rw [L.cvqcPrivate10_pullback_add, L.cvqcPrivate10_pullback_involutive]
  change PauliBinary.sign (p.2 ⬝ᵥ (L.pullback x + p.1)) * ψ (L.pullback x + p.1) =
    PauliBinary.sign (L.cvqcPrivate10_transpose.pullback p.2 ⬝ᵥ (x + L.pullback p.1)) *
      ψ (L.pullback (x + L.pullback p.1))
  rw [hArgs, L.cvqcPrivate10_dot_transport]

theorem CNOTLayer.weight_pullback {n : ℕ} (L : CNOTLayer n) (ψ : cvqcPrivate10_Word n → ℂ) :
    vectorWeight (ψ ∘ L.pullback) = vectorWeight ψ :=
  Equiv.sum_comp L.cvqcPrivate10_basis (fun x => ‖ψ x‖ ^ 2)

/-- A public terminal CNOT layer preserves a ciphertext-level component, with
the exact updated key and a conjugated, still contractive residual. -/
theorem CNOTLayer.after_outer {n : ℕ} (L : CNOTLayer n) {S : Type*} [Fintype S] [DecidableEq S]
    (p : cvqcPrivate10_Key n) (ψ : cvqcPrivate10_Word n × S → ℂ) (A : Matrix (cvqcPrivate10_Word n × S) (cvqcPrivate10_Word n × S) ℂ)
    (hA : IsKrausContraction A) :
    let U := L.matrix S
    let Aout := U * A * Uᴴ
    U *ᵥ (A *ᵥ rootPad p ψ) =
      Aout *ᵥ rootPad (L.padUpdate p) (U *ᵥ ψ) ∧ IsKrausContraction Aout := by
  dsimp only
  let U := L.matrix S
  let Aout := U * A * Uᴴ
  have hU := L.matrix_isometry S
  refine ⟨?_, IsKrausContraction.mul _ _ (IsKrausContraction.mul _ _ hU.le hA) ?_⟩
  · rw [← L.matrix_rootPad, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change (U * A) *ᵥ rootPad p ψ = (Aout * U) *ᵥ rootPad p ψ
    have he : Aout * U = U * A := by
      dsimp only [Aout]
      rw [Matrix.mul_assoc (U * A), hU, Matrix.mul_one]
    rw [he]
  · unfold IsKrausContraction
    rw [Matrix.conjTranspose_conjTranspose, mul_eq_one_comm.mp hU]

private def cvqcPrivate10_gadgetEndpointIndexSwap {m : ℕ} (a b : Fin m) : Equiv.Perm (GadgetEndpoint m) :=
  (((Equiv.refl Bool).prodCongr ((Equiv.refl Bool).prodCongr ((Equiv.refl Bool).prodCongr (Equiv.swap a b))))).prodCongr
    (Equiv.refl (Fin 2))

private theorem cvqcPrivate10_gadgetEndpointIndexSwap_twice {m : ℕ} (a b : Fin m) (x : GadgetEndpoint m) :
    cvqcPrivate10_gadgetEndpointIndexSwap a b (cvqcPrivate10_gadgetEndpointIndexSwap a b x) = x := by
  rcases x with ⟨⟨member, input, lower, i⟩, side⟩
  simp [cvqcPrivate10_gadgetEndpointIndexSwap]

private def cvqcPrivate10_lowerTarget {m : ℕ} (tgt : Fin m) (x : GadgetEndpoint m) : Bool :=
  x.1.2.1 && x.1.2.2.1 && decide (x.2 = 1) && decide (x.1.2.2.2 = tgt)

/-- Section 8's final CNOT on each member's lower input track, at its public
second endpoints. Only the selected target positions are modified. -/
def gadgetTerminalLowerCNOT {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate10_Block v) ≃ Fin w)
    (ctrl tgt : Fin m) (h : ctrl ≠ tgt) : CNOTLayer w where
  pairing := (layout.symm.trans ((cvqcPrivate10_gadgetEndpointIndexSwap ctrl tgt).prodCongr (Equiv.refl _))).trans layout
  pairing_twice j := by
    obtain ⟨⟨e,k⟩,rfl⟩ := layout.surjective j
    simp [cvqcPrivate10_gadgetEndpointIndexSwap_twice]
  target := fun j => cvqcPrivate10_lowerTarget tgt (layout.symm j).1
  separation j hj := by
    obtain ⟨⟨⟨⟨member,input,lower,i⟩,side⟩,k⟩,rfl⟩ := layout.surjective j
    simp only [Equiv.symm_apply_apply] at hj
    have hi : i = tgt := by
      simp [cvqcPrivate10_lowerTarget] at hj
      tauto
    subst i
    simp [cvqcPrivate10_lowerTarget, cvqcPrivate10_gadgetEndpointIndexSwap, h]

/-- The literal update of every lower input-layer target block is the aligned
bitwise CNOT from its companion control block, in either gadget member. -/
theorem gadgetTerminalLowerCNOT_target {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate10_Block v) ≃ Fin w)
    (ctrl tgt : Fin m) (h : ctrl ≠ tgt) (x : cvqcPrivate10_Word w) (member : Bool) (j : Fin (cvqcPrivate10_Block v)) :
    (gadgetTerminalLowerCNOT layout ctrl tgt h).pullback x (layout (((member,true,true,tgt),1),j)) =
      x (layout (((member,true,true,tgt),1),j)) + x (layout (((member,true,true,ctrl),1),j)) := by
  simp [CNOTLayer.pullback, gadgetTerminalLowerCNOT, cvqcPrivate10_lowerTarget, cvqcPrivate10_gadgetEndpointIndexSwap]

/-- The terminal decoration acts separately on each member at its original
physical endpoint addresses. -/
theorem gadgetTerminalLowerCNOT_at {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate10_Block v) ≃ Fin w)
    (ctrl tgt : Fin m) (h : ctrl ≠ tgt) (x : cvqcPrivate10_Word w) (member input lower : Bool) (i : Fin m)
    (side : Fin 2) (j : Fin (cvqcPrivate10_Block v)) :
    (gadgetTerminalLowerCNOT layout ctrl tgt h).pullback x (layout (((member,input,lower,i),side),j)) =
      if input && lower && decide (side = 1) && decide (i = tgt) then
        x (layout (((member,input,lower,i),side),j)) + x (layout (((member,input,lower,ctrl),side),j))
      else x (layout (((member,input,lower,i),side),j)) := by
  by_cases hi : i = tgt
  · subst i
    cases input <;> cases lower <;> fin_cases side <;>
      simp [CNOTLayer.pullback, gadgetTerminalLowerCNOT, cvqcPrivate10_lowerTarget, cvqcPrivate10_gadgetEndpointIndexSwap]
  · simp [CNOTLayer.pullback, gadgetTerminalLowerCNOT, cvqcPrivate10_lowerTarget, hi]

/-- The map is performed through the same secret within-endpoint permutation
simultaneously on the control and target, so the public layer is unchanged. -/
theorem gadgetTerminalLowerCNOT_permuteEndpoints {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate10_Block v) ≃ Fin w) (π : Equiv.Perm (Fin (cvqcPrivate10_Block v)))
    (ctrl tgt : Fin m) (h : ctrl ≠ tgt) (x : cvqcPrivate10_Word w) :
    (gadgetTerminalLowerCNOT (gadgetPermuteEndpoints layout π) ctrl tgt h).pullback x =
      (gadgetTerminalLowerCNOT layout ctrl tgt h).pullback x := by
  funext j
  obtain ⟨⟨e,k⟩,rfl⟩ := layout.surjective j
  simp [CNOTLayer.pullback, gadgetTerminalLowerCNOT, gadgetPermuteEndpoints]

/-- An honest controlled-CNOT tree accepts with probability one and returns
the bare teleportation network with the required lower-track gate applied. -/
theorem honestGadgetTree_terminalCNOT {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate10_Block v) ≃ Fin w) (secret : Bool)
    (ctrl tgt : Fin m) (hDistinct : ctrl ≠ tgt) (h : ℕ) :
    let C := (gadgetTerminalLowerCNOT layout ctrl tgt hDistinct).pullback
    let target := gadgetWholePairPhysicalAmplitudes layout secret false ∘ C
    let out := fun r => rawGadgetTreeRoot layout secret false (honestTree w h) r ∘ C
    (∑ r : TreeReports w h, vectorWeight (out r)) = 1 ∧
      ∀ x y, (∑ r : TreeReports w h, out r x * star (out r y)) = target x * star (target y) := by
  dsimp only
  let L := gadgetTerminalLowerCNOT layout ctrl tgt hDistinct
  let out := rawGadgetTreeRoot layout secret false (honestTree w h)
  obtain ⟨hMass,hDyad⟩ := honestGadgetTree_physical layout secret false h
  refine ⟨?_, fun x y => hDyad (L.pullback x) (L.pullback y)⟩
  change (∑ r, vectorWeight (out r ∘ L.pullback)) = 1
  simp only [L.weight_pullback]
  exact hMass

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkReportAddress


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def brickworkHorizontalRound (rows row column : ℕ) : ℕ := (brickworkEdges rows (column+1)).length + row

/-- The literal edge stream lists all current-column vertical instructions
before its first outgoing horizontal instruction. -/
theorem brickworkEdges_split_horizontal (rows columns column : ℕ) (hc : column+1 < columns) :
    ∃ later : List BrickworkEdge, brickworkEdges rows columns =
      brickworkEdges rows (column+1) ++ (List.range rows).map (fun row => .horizontal row column) ++ later := by
  let rest := (List.range (columns-(column+1))).map ((column+1) + ·)
  refine ⟨rest.flatMap (brickworkColumnEdges rows columns),?_⟩
  have hRange : List.range columns = List.range (column+1) ++ rest := by
    conv_lhs => rw [show columns = column+1+(columns-(column+1)) by omega]
    exact List.range_add
  have hEarly : (List.range column).flatMap (brickworkColumnEdges rows columns) =
      (List.range column).flatMap (brickworkColumnEdges rows (column+1)) := by
    apply List.flatMap_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    simp [brickworkColumnEdges,show j+1 < columns by omega,show j+1 < column+1 by omega]
  have hCurrent : brickworkColumnEdges rows columns column =
      brickworkColumnEdges rows (column+1) column ++ (List.range rows).map (fun row => .horizontal row column) := by
    simp [brickworkColumnEdges,hc]
  simp only [brickworkEdges]
  rw [hRange,List.range_succ (n := column)]
  simp only [List.flatMap_append,List.flatMap_singleton,hEarly,hCurrent,List.append_assoc]

/-- The horizontal report's true round in the original edge schedule. The
last-column graph with the same prefix counts all preceding vertical edges. -/
theorem brickworkHorizontalRound_getElem? {rows columns row column : ℕ} (hr : row < rows) (hc : column+1 < columns) :
    (brickworkEdges rows columns)[brickworkHorizontalRound rows row column]? = some (.horizontal row column) := by
  obtain ⟨rest,he⟩ := brickworkEdges_split_horizontal rows columns column hc
  let first := brickworkEdges rows (column+1)
  let measured := (List.range rows).map (fun r => BrickworkEdge.horizontal r column)
  change (brickworkEdges rows columns)[first.length+row]? = _
  rw [he,List.append_assoc,List.getElem?_append_right (by omega : first.length ≤ first.length+row)]
  rw [Nat.add_sub_cancel_left]
  have hMeas : row < measured.length := by simpa only [measured,List.length_map,List.length_range] using hr
  rw [List.getElem?_append_left hMeas,List.getElem?_map,List.getElem?_range hr]
  rfl

/-- Every horizontal report from an earlier column precedes the first
horizontal instruction in the current column. -/
theorem brickworkHorizontalRound_before {rows r previous col : ℕ} (hr : r < rows) (hc : previous < col) :
    brickworkHorizontalRound rows r previous < (brickworkEdges rows (col+1)).length := by
  obtain ⟨rest,he⟩ := brickworkEdges_split_horizontal rows (col+1) previous (by omega)
  unfold brickworkHorizontalRound
  rw [he]
  simp only [List.length_append,List.length_map,List.length_range]
  omega

private theorem cvqcPrivate11_brickworkColumn_owns {rows cols c : ℕ} {edge : BrickworkEdge}
    (h : edge ∈ brickworkColumnEdges rows cols c) : edge.left.2 = c := by
  rw [brickworkColumnEdges,List.mem_append] at h
  rcases h with hv | hh
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    rfl
  · by_cases hCol : c+1 < cols
    · rw [if_pos hCol] at hh
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hh
      rfl
    · simp [hCol] at hh

private theorem cvqcPrivate11_brickworkColumn_nodup (rows cols c : ℕ) : (brickworkColumnEdges rows cols c).Nodup := by
  unfold brickworkColumnEdges
  let vertical := (List.range (rows-1)).filter (fun row => brickworkVertical row c)
  have hV : (vertical.map fun row => BrickworkEdge.vertical row c).Nodup :=
    ((List.nodup_range).filter _).map (fun _ _ h => congrArg (fun e : BrickworkEdge => e.left.1) h)
  by_cases h : c+1 < cols
  · rw [if_pos h]
    have hH : ((List.range rows).map fun row => BrickworkEdge.horizontal row c).Nodup :=
      List.nodup_range.map (f := fun row => BrickworkEdge.horizontal row c)
        (fun _ _ he => congrArg (fun e : BrickworkEdge => e.left.1) he)
    apply hV.append hH
    intro edge hv hh
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨u,_,he⟩ := List.mem_map.mp hh
    cases he
  · simpa only [if_neg h,List.append_nil] using hV

theorem brickworkEdges_nodup (rows cols : ℕ) : (brickworkEdges rows cols).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun c _ => cvqcPrivate11_brickworkColumn_nodup rows cols c, ?_⟩
  apply (List.nodup_range (n := cols)).imp
  intro a b h e ha hb
  exact h ((cvqcPrivate11_brickworkColumn_owns ha).symm.trans (cvqcPrivate11_brickworkColumn_owns hb))

theorem brickworkHorizontalRound_of_index {rows cols row col i : ℕ}
    (hr : row < rows) (hc : col+1 < cols)
    (h : (brickworkEdges rows cols)[i]? = some (.horizontal row col)) : i = brickworkHorizontalRound rows row col := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hj,hExpected⟩ := List.getElem?_eq_some_iff.mp (brickworkHorizontalRound_getElem? hr hc)
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (brickworkEdges_nodup rows cols))
    (he.trans hExpected.symm) : (⟨i,hi⟩ : Fin (brickworkEdges rows cols).length) = ⟨_,hj⟩)

theorem brickworkHorizontalRound_program :
    HasProgram (fun a : Fin 3 → ℕ => brickworkHorizontalRound (a 0) (a 1) (a 2)) := by
  let args : Fin 2 → (Fin 3 → ℕ) → ℕ := ![fun a => a 0,fun a => a 2+1]
  have hArgs (j : Fin 2) : HasProgram (args j) := by
    fin_cases j
    · exact argument 0
    · exact add (argument 2) (constant 1)
  exact add (reindex brickworkEdgeCount_program args hArgs) (argument 1)

/-- Read an already completed horizontal reply from the original clipped
verifier view, including the rounds before this copy began. -/
theorem brickworkReportBit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    (∀ w, ∃ b : Bool, f w = [b]) ∧
    ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (rows row col offset : ℕ)
      (h : offset + brickworkHorizontalRound rows row col < tr.length),
      f (tup [input (![rows,row,col] : Fin 3 → ℕ),unary offset,V.view x tape tr]) =
        [((tr[offset + brickworkHorizontalRound rows row col].2).take (V.msgBound x)).getD 0 false] := by
  obtain ⟨round,hRound,hr⟩ := brickworkHorizontalRound_program
  obtain ⟨reply,hReply,hp⟩ := verifierReplyField_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let head (w : Str) := [(w.foldl (fun (s : Option Bool) b => s.or (some b)) none).getD false]
  have hHead : PolyTimeComputable head :=
    FiniteStateReadout.polytime (fun (s : Option Bool) b => s.or (some b)) (fun s => [s.getD false]) none
  have hHeadEq (w : Str) : head w = [w.getD 0 false] := by
    have hc (w : Str) (b : Bool) : w.foldl (fun (s : Option Bool) a => s.or (some a)) (some b) = some b := by
      induction w with
      | nil => rfl
      | cons _ _ ih => exact ih
    cases w with
    | nil => rfl
    | cons b w =>
      change [(w.foldl (fun (s : Option Bool) a => s.or (some a)) (some b)).getD false] = [b]
      rw [hc]
      rfl
  let index (w : Str) := field 1 w ++ round (field 0 w)
  let frame := TicketWordAssembly.affineField 2 1
  have hIndex : PolyTimeComputable index := (hField 1).append (hRound.comp (hField 0))
  have hFrame : PolyTimeComputable frame := TicketWordAssembly.affineField_polytime 2 1
  let packet (w : Str) := tup [frame (index w),field 2 w]
  have hPacket : PolyTimeComputable packet := (hFrame.comp hIndex).tup2 (hField 2)
  refine ⟨head ∘ reply ∘ packet,hHead.comp (hReply.comp hPacket),fun w => ⟨_,hHeadEq _⟩,?_⟩
  intro V x tape tr rows row col offset hn
  let params : Fin 3 → ℕ := ![rows,row,col]
  let i := offset + brickworkHorizontalRound rows row col
  let fields : Fin 3 → Str := ![input params,unary offset,V.view x tape tr]
  let w := tup (List.ofFn fields)
  have h₀ : field 0 w = input params := hF 0 fields
  have h₁ : field 1 w = unary offset := hF 1 fields
  have h₂ : field 2 w = V.view x tape tr := hF 2 fields
  have hI : index w = unary i := by
    dsimp only [index]
    rw [h₀,h₁,hr]
    exact (List.replicate_add offset (brickworkHorizontalRound rows row col) true).symm
  let past := tr.take i
  let cut := tr[i]
  let rest := tr.drop (i+1)
  have hi : i < tr.length := hn
  have hPast : past.length = i := by simp [past,Nat.min_eq_left hi.le]
  have hTr : past ++ cut :: rest = tr := by
    dsimp only [past,cut,rest]
    rw [← List.drop_eq_getElem_cons hn,List.take_append_drop]
  change head (reply (tup [frame (index w),field 2 w])) = [((cut.2).take (V.msgBound x)).getD 0 false]
  rw [hI,show frame (unary i) = encNat (2*i+1) from TicketWordAssembly.affineField_spec 2 1 i,h₂,← hPast]
  have hReplyEq := hp V x tape past rest cut.1 cut.2
  rw [Prod.mk.eta,hTr] at hReplyEq
  rw [hReplyEq,hHeadEq]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PriorityShuffleTape


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

noncomputable def priorityWordEquiv (width : ℕ) : Fin (2^width) ≃ Qubits width :=
  Equiv.ofBijective (fun p i => p.val.testBit i.val) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro a b h
    apply Fin.ext
    have hWords : thresholdBits width a.val = thresholdBits width b.val := congrArg List.ofFn h
    exact (thresholdNumber_thresholdBits _ _ a.isLt).symm.trans
      ((congrArg thresholdNumber hWords).trans (thresholdNumber_thresholdBits _ _ b.isLt)),by simp⟩)

/-- Consecutive tape blocks have independent fair priorities under the
uniform law on the entire bit tape. The order within a word is little-endian. -/
noncomputable def priorityTapeEquiv (n width : ℕ) : Qubits (n*width) ≃ (Fin n → Fin (2^width)) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    ((Equiv.curry (Fin n) (Fin width) Bool).trans (Equiv.piCongrRight fun _ => (priorityWordEquiv width).symm))

def priorityWordBank (tape : Str) (start width n : ℕ) : Str :=
  tup (List.ofFn fun i : Fin n => List.ofFn fun j : Fin width => tape.getD (start+i.val*width+j.val) false)

/-- Cut a private fair tape into fixed-width word fields with public offsets. -/
theorem priorityWordBank_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (tape : Str) (start width n : ℕ), f (tup [tup [tape,unary start,unary width],unary n]) =
      priorityWordBank tape start width n := by
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  obtain ⟨offset,hOffset,ho⟩ := add (argument (0 : Fin 3))
    (mul (argument 1) (argument 2))
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose data hData hD using (fun j : Fin 3 => tupField_polytime j)
  let param (j : Fin 3) := data j ∘ field 0
  have hParam (j : Fin 3) : PolyTimeComputable (param j) := (hData j).comp (hField 0)
  let address (w : Str) := tup [param 1 w,field 1 w,param 2 w]
  have hAddress : PolyTimeComputable address := by
    apply tuple_polytime [param 1,field 1,param 2]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hParam 1
    · exact hField 1
    · exact hParam 2
  let close := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  let packet (w : Str) := close (offset (address w)) ++ (close (param 2 w) ++ param 0 w)
  have hPacket : PolyTimeComputable packet :=
    (hClose.comp (hOffset.comp hAddress)).append ((hClose.comp (hParam 2)).append (hParam 0))
  let emit := selfDelim ∘ read ∘ packet
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hRead.comp hPacket)
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  refine ⟨f,hf,?_⟩
  intro tape start width n
  let a : Fin 3 → Str := ![tape,unary start,unary width]
  let header := tup (List.ofFn a)
  have hEmitEq (i : ℕ) : emit (tup [header,unary i]) = selfDelim (List.ofFn fun j : Fin width =>
      tape.getD (start+i*width+j.val) false) := by
    let w := tup [header,unary i]
    have h0 : field 0 w = header := hF 0 ![header,unary i]
    have h1 : field 1 w = unary i := hF 1 ![header,unary i]
    have hParamEq (j : Fin 3) : param j w = a j := by
      change data j (field 0 w) = _
      rw [h0]
      exact hD j a
    have hOff : offset (address w) = unary (start+i*width) := by
      dsimp only [address]
      rw [hParamEq 1,h1,hParamEq 2]
      exact ho ![start,i,width]
    have hCloseEq (r : ℕ) : close (unary r) = encNat r := by simp [close,StringTransducers.rewriteBits,encNat,unary]
    change selfDelim (read (close (offset (address w)) ++ (close (param 2 w) ++ param 0 w))) = _
    rw [hOff,show param 2 w = unary width from hParamEq 2,show param 0 w = tape from hParamEq 0,hCloseEq,hCloseEq,hr]
  change f (tup [header,unary n]) = _
  rw [hs,List.flatMap_congr (fun i _ => hEmitEq i)]
  unfold priorityWordBank
  rw [List.ofFn_eq_map]
  simp only [tup,List.flatMap_map]
  have hIndices : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_finRange,List.getElem_range]
      rfl
  rw [← hIndices,List.flatMap_map]

theorem priorityWordBank_fromFairTape (n width : ℕ) (bits : Qubits (n*width)) :
    priorityWordBank (List.ofFn bits) 0 width n =
      tup (List.ofFn fun i => thresholdBits width (priorityTapeEquiv n width bits i).val) := by
  unfold priorityWordBank
  congr 1
  apply congrArg List.ofFn
  funext i
  unfold thresholdBits
  apply congrArg List.ofFn
  funext j
  have hDecode : priorityWordEquiv width (priorityTapeEquiv n width bits i) j = bits (finProdFinEquiv (i,j)) := by
    change priorityWordEquiv width ((priorityWordEquiv width).symm _) j = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hIndex : (finProdFinEquiv (i,j)).val = 0+i.val*width+j.val := by
    change j.val+width*i.val = 0+i.val*width+j.val
    simp only [Nat.zero_add]
    ac_rfl
  have hj : 0+i.val*width+j.val < (List.ofFn bits).length := by
    rw [List.length_ofFn]
    rw [← hIndex]
    exact (finProdFinEquiv (i,j)).isLt
  rw [List.getD_eq_getElem _ _ hj,List.getElem_ofFn]
  have hSame : (⟨0+i.val*width+j.val,by simpa only [List.length_ofFn] using hj⟩ : Fin (n*width)) =
      finProdFinEquiv (i,j) := Fin.ext hIndex.symm
  rw [hSame]
  exact hDecode.symm

/-- Compile the approximate shuffle from the actual fair-tape bits. -/
theorem priorityShuffleFromTape_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n width : ℕ) (bits : Qubits (n*width)),
      f (tup [tup [List.ofFn bits,unary 0,unary width],unary n]) =
        tup (List.ofFn fun i => unary (priorityOrder (priorityTapeEquiv n width bits) i).val) := by
  obtain ⟨bank,hBank,hb⟩ := priorityWordBank_polytime
  obtain ⟨rank,hRank,hr⟩ := priorityRanks_polytime
  obtain ⟨size,hSize,hs⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨fun w => rank (tup [bank w,size w]),hRank.comp (hBank.tup2 hSize),?_⟩
  intro n width bits
  let header := tup [List.ofFn bits,unary 0,unary width]
  let w := tup [header,unary n]
  change rank (tup [bank w,size w]) = _
  rw [show size w = unary n from hs ![header,unary n],hb (List.ofFn bits) 0 width n,priorityWordBank_fromFairTape]
  exact hr width n _

/-- The permutation read by the executable fair-tape program is within
`n² / 2^width` total variation of the paper's exact uniform draw. -/
theorem priorityShuffleFromTape_tv_le (n width : ℕ) :
    finiteTvDist (fun π : Equiv.Perm (Fin n) =>
      (Fintype.card {b : Qubits (n*width) // priorityOrder (priorityTapeEquiv n width b) = π} : ℝ) /
        Fintype.card (Qubits (n*width)))
      (fun _ => 1/(n.factorial : ℝ)) ≤ (n : ℝ)^2 / (2 : ℝ)^width := by
  classical
  let e := priorityTapeEquiv n width
  have hLaw (π : Equiv.Perm (Fin n)) :
      (Fintype.card {b : Qubits (n*width) // priorityOrder (e b) = π} : ℝ) /
        Fintype.card (Qubits (n*width)) = priorityLaw (Fin (2^width)) n π := by
    unfold priorityLaw
    have hCard : Fintype.card {b : Qubits (n*width) // priorityOrder (e b) = π} =
        Fintype.card {a : Fin n → Fin (2^width) // priorityOrder a = π} :=
      Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
    rw [hCard,Fintype.card_subtype,Fintype.card_congr e]
  have hTV := (priorityLaw_tv_le (α := Fin (2^width)) (n := n)).trans
    (priorityCollision_le (α := Fin (2^width)) (n := n))
  rw [show (fun π : Equiv.Perm (Fin n) =>
    (Fintype.card {b : Qubits (n*width) // priorityOrder (e b) = π} : ℝ) /
      Fintype.card (Qubits (n*width))) = priorityLaw (Fin (2^width)) n from funext hLaw]
  simpa only [Fintype.card_perm,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using hTV

/-- A linear word width leaves at most `2⁻ᵖ` statistical error even
after allowing for every pair of positions in the priority table. -/
theorem priorityTapeWidth_error (n precision : ℕ) :
    (n : ℝ)^2 / (2 : ℝ)^(2*n+precision) ≤ ((2 : ℝ)^precision)⁻¹ := by
  have hn : n ≤ 2^n := by simpa only [Nat.choose_one_right] using Nat.choose_le_two_pow n 1
  have hR : (n : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast hn
  have hs : (n : ℝ)^2 ≤ (2 : ℝ)^(2*n) := by
    rw [Nat.mul_comm 2 n,pow_mul]
    gcongr
  calc
    _ ≤ (2 : ℝ)^(2*n)/(2 : ℝ)^(2*n+precision) := div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by rw [pow_add]; field_simp

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PrioritySelection


set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

variable {n k : ℕ}

private theorem cvqcPrivate13_card_initialSegment (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  have h : Fintype.card {i : Fin n // i.val < k} = Fintype.card (Fin k) := Fintype.card_congr
    { toFun := fun i => ⟨i.val.val,i.property⟩
      invFun := fun i => ⟨Fin.castLE hk i,i.isLt⟩
      left_inv := fun i => Subtype.ext (Fin.ext rfl)
      right_inv := fun i => Fin.ext rfl }
  simpa only [Fintype.card_subtype,Fintype.card_fin] using h

/-- Choose exactly `k` positions by taking the first `k` ranks of the
private permutation. The membership word is in public position order. -/
def permutationSelection (hk : k ≤ n) (π : Equiv.Perm (Fin n)) : FixedSelection n k :=
  ⟨fun i => decide ((π i).val < k),by
    rw [selectionCount_eq_card]
    simp only [decide_eq_true_eq]
    exact (Finset.card_bijective π π.bijective (fun i => by simp :
      ∀ i, i ∈ Finset.univ.filter (fun j => (π j).val < k) ↔ π i ∈ Finset.univ.filter (fun j => j.val < k))).trans
      (cvqcPrivate13_card_initialSegment hk)⟩

private theorem cvqcPrivate13_card_selected (w : FixedSelection n k) :
    Fintype.card {i : Fin n // w.val i = true} = k := by
  rw [Fintype.card_subtype,← selectionCount_eq_card]
  exact w.property

private theorem cvqcPrivate13_card_unselected (w : FixedSelection n k) :
    Fintype.card {i : Fin n // ¬ w.val i = true} = n-k := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun i : Fin n => w.val i = true))
  rw [Fintype.card_sum,Fintype.card_fin,cvqcPrivate13_card_selected w] at h
  omega

private noncomputable def cvqcPrivate13_selectionRelabel (w z : FixedSelection n k) : Equiv.Perm (Fin n) :=
  (Equiv.sumCompl (fun i : Fin n => w.val i = true)).symm.trans
    ((Equiv.sumCongr
      (Fintype.equivOfCardEq ((cvqcPrivate13_card_selected w).trans (cvqcPrivate13_card_selected z).symm))
      (Fintype.equivOfCardEq ((cvqcPrivate13_card_unselected w).trans (cvqcPrivate13_card_unselected z).symm))).trans
      (Equiv.sumCompl (fun i : Fin n => z.val i = true)))

private theorem cvqcPrivate13_selectionRelabel_membership (w z : FixedSelection n k) (i : Fin n) :
    z.val (cvqcPrivate13_selectionRelabel w z i) = w.val i := by
  by_cases h : w.val i = true
  · rw [h]
    unfold cvqcPrivate13_selectionRelabel
    simp only [Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i => w.val i = true) h]
    exact ((Fintype.equivOfCardEq ((cvqcPrivate13_card_selected w).trans (cvqcPrivate13_card_selected z).symm)) ⟨i,h⟩).property
  · rw [Bool.eq_false_of_not_eq_true h]
    apply Bool.eq_false_of_not_eq_true
    unfold cvqcPrivate13_selectionRelabel
    simp only [Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i => w.val i = true) h]
    exact ((Fintype.equivOfCardEq ((cvqcPrivate13_card_unselected w).trans (cvqcPrivate13_card_unselected z).symm)) ⟨i,h⟩).property

private theorem cvqcPrivate13_selectionFiber_count_eq (hk : k ≤ n) (w z : FixedSelection n k) :
    Fintype.card {π : Equiv.Perm (Fin n) // permutationSelection hk π = w} =
      Fintype.card {π : Equiv.Perm (Fin n) // permutationSelection hk π = z} := by
  let σ := cvqcPrivate13_selectionRelabel z w
  have hMap (π : Equiv.Perm (Fin n)) (h : permutationSelection hk π = w) :
      permutationSelection hk (σ.trans π) = z := by
    apply Subtype.ext
    funext i
    change (permutationSelection hk π).val (σ i) = z.val i
    rw [h]
    exact cvqcPrivate13_selectionRelabel_membership z w i
  have hInv (π : Equiv.Perm (Fin n)) (h : permutationSelection hk π = z) :
      permutationSelection hk (σ.symm.trans π) = w := by
    apply Subtype.ext
    funext i
    change (permutationSelection hk π).val (σ.symm i) = w.val i
    rw [h]
    have h' := cvqcPrivate13_selectionRelabel_membership z w (σ.symm i)
    change w.val (σ (σ.symm i)) = _ at h'
    rw [σ.apply_symm_apply] at h'
    exact h'.symm
  exact Fintype.card_congr
    { toFun := fun π => ⟨σ.trans π.val,hMap π.val π.property⟩
      invFun := fun π => ⟨σ.symm.trans π.val,hInv π.val π.property⟩
      left_inv := fun π => Subtype.ext (by ext i; simp)
      right_inv := fun π => Subtype.ext (by ext i; simp) }

noncomputable def permutationSelectionKernel (hk : k ≤ n) (π : Equiv.Perm (Fin n)) (w : FixedSelection n k) : ℝ := by
  classical
  exact if permutationSelection hk π = w then 1 else 0

theorem permutationSelectionKernel_nonneg (hk : k ≤ n) (π : Equiv.Perm (Fin n)) (w : FixedSelection n k) :
    0 ≤ permutationSelectionKernel hk π w := by
  unfold permutationSelectionKernel
  split <;> norm_num

theorem permutationSelectionKernel_sum (hk : k ≤ n) (π : Equiv.Perm (Fin n)) :
    ∑ w, permutationSelectionKernel hk π w = 1 := by
  classical
  simp [permutationSelectionKernel]

/-- Uniform permutations give the exact uniform fixed-size trap set. -/
theorem permutationSelection_uniform (hk : k ≤ n) :
    applyFiniteKernel (fun _ => 1/(n.factorial : ℝ)) (permutationSelectionKernel hk) =
      fun _ => 1/(n.choose k : ℝ) := by
  classical
  let f := permutationSelection hk
  let count (w : FixedSelection n k) := (Finset.univ.filter fun π => f π = w).card
  have hEq (w z : FixedSelection n k) : count w = count z := by
    simpa only [Fintype.card_subtype] using cvqcPrivate13_selectionFiber_count_eq hk w z
  have hCard : Fintype.card (FixedSelection n k) = n.choose k :=
    (Fintype.card_congr (selectionRank n k)).trans (Fintype.card_fin _)
  have hTotal : (∑ w : FixedSelection n k, count w) = n.factorial := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := f) (fun w _ => Finset.mem_univ (f w)),
      Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  funext w
  have hw : (n.choose k : ℝ) * (count w : ℝ) = (n.factorial : ℝ) := by
    have h : n.choose k * count w = n.factorial := by
      rw [← hTotal]
      simp only [hEq _ w,Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul]
      rfl
    exact_mod_cast h
  simp only [applyFiniteKernel,permutationSelectionKernel,mul_ite,mul_one,mul_zero,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]
  change (count w : ℝ) * (1/(n.factorial : ℝ)) = 1/(n.choose k : ℝ)
  have hN : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hK : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  field_simp
  linarith

/-- The same fixed-tape construction samples the trap set with the
permutation's error bound, including the paper's half-size case. -/
theorem prioritySelection_tv_le {α : Type*} [LinearOrder α] [Fintype α] [Nonempty α] (hk : k ≤ n) :
    finiteTvDist (applyFiniteKernel (priorityLaw α n) (permutationSelectionKernel hk))
      (fun _ => 1/(n.choose k : ℝ)) ≤ (n : ℝ)^2 / Fintype.card α := by
  rw [← permutationSelection_uniform hk]
  apply (finiteTvDist_applyFiniteKernel_le _ _ _ (permutationSelectionKernel_nonneg hk)
    (permutationSelectionKernel_sum hk)).trans
  simpa only [Fintype.card_perm,Fintype.card_fin] using (priorityLaw_tv_le (α := α) (n := n)).trans
    (priorityCollision_le (α := α) (n := n))

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Translate the shuffle's unary rank table into the fixed-size trap mask. -/
theorem permutationSelectionWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n k : ℕ) (hk : k ≤ n) (π : Equiv.Perm (Fin n)),
      f (tup [unary k,tup (List.ofFn fun i => unary (π i).val)]) = List.ofFn (permutationSelection hk π).val := by
  obtain ⟨less,hLess,hl⟩ := ifLt (argument (1 : Fin 2)) (argument 0) (constant 1) (constant 0)
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => [w.getD 0 false])
  obtain ⟨share,hShare,hs⟩ := TupleSharedHeader.prependHeader_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let splice (w : Str) := selfDelim (field 0 w) ++ field 1 w
  have hSplice : PolyTimeComputable splice := (StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1)
  obtain ⟨rows,hRows,hr⟩ := StackMachineComposition.TupleMap.map_polytime (hBit.comp hLess)
  refine ⟨rows ∘ share ∘ splice,hRows.comp (hShare.comp hSplice),?_⟩
  intro n k hk π
  let fields := List.ofFn fun i => unary (π i).val
  let w := tup [unary k,tup fields]
  have hPacket : splice w = selfDelim (unary k) ++ tup fields := by
    change selfDelim (field 0 w) ++ field 1 w = _
    rw [show field 0 w = unary k from hF 0 ![unary k,tup fields],
      show field 1 w = tup fields from hF 1 ![unary k,tup fields]]
  have hCell (i : Fin n) : bit (less (tup [unary k,unary (π i).val])) = [(permutationSelection hk π).val i] := by
    rw [show less (tup [unary k,unary (π i).val]) = _ from hl ![k,(π i).val]]
    change bit (unary (if (π i).val < k then 1 else 0)) = _
    by_cases h : (π i).val < k
    · rw [if_pos h,hb _ (by decide)]
      simp [permutationSelection,h,unary]
    · rw [if_neg h,hb _ (by decide)]
      simp [permutationSelection,h,unary]
  change rows (share (splice w)) = _
  rw [hPacket,hs,hr]
  simp only [fields,List.ofFn_eq_map,List.flatMap_map,Function.comp_apply,hCell]
  induction List.finRange n with
  | nil => rfl
  | cons i is ih => simp only [List.flatMap_cons,List.singleton_append,List.map_cons,ih]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BrickworkSwapPositions


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The adjacent swaps of an interval go from its first edge to its last
edge and back, using the last edge only once. -/
def brickworkSwapPositions (start distance : ℕ) : List ℕ :=
  ((List.range distance).map (start+·)) ++ ((List.range (distance-1)).map (start+·)).reverse

theorem brickworkSwapPositions_succ_succ (start d : ℕ) :
    brickworkSwapPositions start (d+2) = [start] ++ brickworkSwapPositions (start+1) (d+1) ++ [start] := by
  rw [brickworkSwapPositions,brickworkSwapPositions]
  rw [List.range_succ_eq_map (n := d+1),show d+2-1 = d+1 by omega,List.range_succ_eq_map (n := d)]
  simp only [List.map_cons,List.map_map,List.reverse_cons,List.cons_append,List.nil_append,List.append_assoc,
    Function.comp_def,Nat.succ_eq_add_one,Nat.add_right_comm,Nat.add_assoc,Nat.add_zero,Nat.add_sub_cancel]

/-- Record each adjacent CNOT by its upper row and whether the control is
on the upper row. The other native gates have a separate encoding. -/
def brickworkCnotPosition {n : ℕ} : Instr n → ℕ × Bool
  | .cnot i j _ => (min i.val j.val,decide (i.val < j.val))
  | _ => (0,false)

def brickworkAdjacentSwapTokens (upper : ℕ) : List (ℕ × Bool) :=
  [(upper,true),(upper,false),(upper,true)]

/-- The list of addressed CNOT tiles exactly follows the literal native
swap interval, including the middle transposition. -/
theorem brickworkSwapInterval_tokens {n : ℕ} (start distance : ℕ) (h : start + distance < n) :
    (brickworkSwapInterval start distance h).map brickworkCnotPosition =
      (brickworkSwapPositions start distance).flatMap brickworkAdjacentSwapTokens := by
  have hSwap (j : ℕ) (hj : j+1 < n) :
      (brickworkSwap (⟨j,by omega⟩ : Fin n) ⟨j+1,hj⟩ (by
          intro h; have hv := congrArg Fin.val h; change j = j+1 at hv; omega)).map brickworkCnotPosition =
        brickworkAdjacentSwapTokens j := by
    simp [brickworkSwap,brickworkCnotPosition,brickworkAdjacentSwapTokens]
  induction distance using Nat.strong_induction_on generalizing start with
  | h distance ih =>
    cases distance with
    | zero => rw [brickworkSwapInterval]; rfl
    | succ distance =>
      cases distance with
      | zero =>
        rw [brickworkSwapInterval,hSwap]
        simp [brickworkSwapPositions,List.range_succ]
      | succ d =>
        rw [brickworkSwapInterval,brickworkSwapPositions_succ_succ]
        simp only [List.map_append,List.flatMap_append,List.flatMap_singleton]
        rw [hSwap,ih (d+1) (by omega) (start+1) (by omega) hSwap]

def brickworkCnotTokenCode (token : ℕ × Bool) : Str := tup [unary token.1,[token.2]]

private theorem cvqcPrivate14_brickworkSwapEdgeCode_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ i : ℕ,
      f (unary i) = tup ((brickworkAdjacentSwapTokens i).map brickworkCnotTokenCode) := by
  let high := StringTransducers.rewriteBits [] (selfDelim [true]) (fun b => [b])
  let low := StringTransducers.rewriteBits [] (selfDelim [false]) (fun b => [b])
  let f := fun w => tup [high (selfDelim w),low (selfDelim w),high (selfDelim w)]
  have hHigh : PolyTimeComputable (high ∘ selfDelim) :=
    (StringTransducers.rewriteBits_polytime ..).comp StringTransducers.selfDelim_polytime
  have hLow : PolyTimeComputable (low ∘ selfDelim) :=
    (StringTransducers.rewriteBits_polytime ..).comp StringTransducers.selfDelim_polytime
  have hf : PolyTimeComputable f := by
    apply tuple_polytime [high ∘ selfDelim,low ∘ selfDelim,high ∘ selfDelim]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hHigh
    · exact hLow
    · exact hHigh
  refine ⟨f,hf,?_⟩
  intro i
  simp [f,high,low,StringTransducers.rewriteBits,brickworkAdjacentSwapTokens,brickworkCnotTokenCode,tup]

private theorem cvqcPrivate14_swapRows_reverse (start count : ℕ) :
    ((List.range count).map fun i => start+(count-1-i)) = ((List.range count).map (start+·)).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [List.getElem_map,List.getElem_reverse,List.getElem_map,List.getElem_range,List.getElem_range]
    simp only [List.length_map,List.length_range]

/-- Emit the nearest-row CNOTs of a native transposition from its public
interval. Each of the forward and return sweeps is a bounded unary loop. -/
theorem brickworkSwapIntervalTokens_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ start distance,
      f (tup [unary start,unary distance]) =
        tup (((brickworkSwapPositions start distance).flatMap brickworkAdjacentSwapTokens).map brickworkCnotTokenCode) := by
  obtain ⟨emit,hEmit,he⟩ := cvqcPrivate14_brickworkSwapEdgeCode_polytime
  obtain ⟨forward,hForward,hf⟩ := add (argument (0 : Fin 2)) (argument 1)
  obtain ⟨reverse,hReverse,hr⟩ := add (argument (0 : Fin 3))
    (sub (sub (argument 1) (constant 2)) (argument 2))
  obtain ⟨count,hCount,hc⟩ := sub (argument (1 : Fin 2)) (constant 1)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let ahead (w : Str) := emit (forward (tup [field 0 (field 0 w),field 1 w]))
  have hAhead : PolyTimeComputable ahead :=
    hEmit.comp (hForward.comp (((hField 0).comp (hField 0)).tup2 (hField 1)))
  let back (w : Str) := emit (reverse (tup [field 0 (field 0 w),field 1 (field 0 w),field 1 w]))
  have hBack : PolyTimeComputable back := by
    apply hEmit.comp
    apply hReverse.comp
    apply tuple_polytime [field 0 ∘ field 0,field 1 ∘ field 0,field 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact (hField 0).comp (hField 0)
    · exact (hField 1).comp (hField 0)
    · exact hField 1
  obtain ⟨up,hUp,hu⟩ := NativeTemplateStream.indexedRows_polytime hAhead
  obtain ⟨down,hDown,hd⟩ := NativeTemplateStream.indexedRows_polytime hBack
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => up (tup [ident w,field 1 w]) ++ down (tup [ident w,count w]),
    (hUp.comp (hIdent.tup2 (hField 1))).append (hDown.comp (hIdent.tup2 hCount)),?_⟩
  intro start distance
  let w := tup [unary start,unary distance]
  have hw : ident w = w := by simp [ident,StringTransducers.rewriteBits]
  have hCountEq : count w = unary (distance-1) := hc ![start,distance]
  have hAheadEq (i : ℕ) :
      ahead (tup [w,unary i]) = tup ((brickworkAdjacentSwapTokens (start+i)).map brickworkCnotTokenCode) := by
    change emit (forward (tup [field 0 (field 0 (tup [w,unary i])),field 1 (tup [w,unary i])])) = _
    rw [show field 0 (tup [w,unary i]) = w from hF 0 ![w,unary i],
      show field 0 w = unary start from hF 0 ![unary start,unary distance],
      show field 1 (tup [w,unary i]) = unary i from hF 1 ![w,unary i]]
    rw [show forward (tup [unary start,unary i]) = unary (start+i) from hf ![start,i],he]
  have hBackEq (i : ℕ) :
      back (tup [w,unary i]) =
        tup ((brickworkAdjacentSwapTokens (start+(distance-1-1-i))).map brickworkCnotTokenCode) := by
    change emit (reverse (tup [field 0 (field 0 (tup [w,unary i])),
      field 1 (field 0 (tup [w,unary i])),field 1 (tup [w,unary i])])) = _
    rw [show field 0 (tup [w,unary i]) = w from hF 0 ![w,unary i],
      show field 0 w = unary start from hF 0 ![unary start,unary distance],
      show field 1 w = unary distance from hF 1 ![unary start,unary distance],
      show field 1 (tup [w,unary i]) = unary i from hF 1 ![w,unary i]]
    have hSub : distance-2-i = distance-1-1-i := by omega
    rw [show reverse (tup [unary start,unary distance,unary i]) = unary (start+(distance-2-i))
      from hr ![start,distance,i],he,hSub]
  change up (tup [ident w,field 1 w]) ++ down (tup [ident w,count w]) = _
  rw [hw,show field 1 w = unary distance from hF 1 ![unary start,unary distance],hCountEq,hu,hd]
  rw [List.flatMap_congr (fun i _ => hAheadEq i),List.flatMap_congr (fun i _ => hBackEq i)]
  simp only [brickworkSwapPositions,List.flatMap_append,List.map_append,tup,List.flatMap_append,
    List.flatMap_map]
  rw [← cvqcPrivate14_swapRows_reverse]
  simp only [List.flatMap_map,List.flatMap_assoc]

end QSampVerif

end


