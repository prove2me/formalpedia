-- Prove2me | Definitions.hex_52.hex_79.Def_CVQC_CCZ_ad479dd2fc
-- name    : CVQC_CCZ_ad479dd2fc
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:32:48.996064+00:00
-- url     : https://prove2.me/theorems/5279ace0-10b5-5ca0-8136-c06c1a6863e3
-- title:
--   Triorthogonal Syndrome
-- statement:
--   - **Triorthogonal Syndrome.** The three X check rows are the three even rows of the printed generator.
--   - **Triorthogonal Decoder.** The exact completed generator used by the source's reversible outer encoder.
--   - **CCZ Decoder History.** The bit in each of the outer wires at one inner physical position.
--   - **CCZ Injection.** Coordinates of the three data or magic-state wires, ordered as in Section 10.
--
--   The corresponding formal source files are [Lem_QSampVerif_TriorthogonalSyndrome](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalSyndrome.lean), [Lem_QSampVerif_TriorthogonalDecoder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalDecoder.lean), [Lem_QSampVerif_CCZDecoderHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZDecoderHistory.lean), [Lem_QSampVerif_CCZInjection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZInjection.lean), [Lem_QSampVerif_CCZDecoderPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZDecoderPads.lean), [Lem_QSampVerif_CCZUseRecordProfile](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseRecordProfile.lean), [Lem_QSampVerif_CCZUseKeyTrajectory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseKeyTrajectory.lean), [Lem_QSampVerif_CCZUseHonestChronology](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseHonestChronology.lean), [Lem_QSampVerif_CCZUseOriginalPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseOriginalPads.lean), [Lem_QSampVerif_CCZPhysicalHonestControlled](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalHonestControlled.lean), [Lem_QSampVerif_CCZUseHonestVerifier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseHonestVerifier.lean), [Lem_QSampVerif_CCZUseHonestWeight](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseHonestWeight.lean), [Lem_QSampVerif_CCZUseHonestNormalization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseHonestNormalization.lean), [Lem_QSampVerif_CCZUseTensorFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseTensorFactor.lean), [Lem_QSampVerif_CCZUseRetainedLayer](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseRetainedLayer.lean), [Lem_QSampVerif_CCZUseComplexChronology](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseComplexChronology.lean), [Lem_QSampVerif_CCZUseReferenceKernel](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseReferenceKernel.lean), [Lem_QSampVerif_CCZPhysicalBellMatrices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalBellMatrices.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalSyndrome.lean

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

import Definitions.hex_9b.hex_66.Def_QSampVerif_TriorthogonalCCZ
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_0f.hex_6c.Def_CVQC_Authentication_56177f1584
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_9e.hex_3e.Def_CVQC_Authentication_38f8c303ce
import Definitions.hex_f7.hex_a6.Def_CVQC_Cryptography_3b64088586
import Definitions.hex_4b.hex_6b.Def_CVQC_QuantumCircuits_6f0b53bf15
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_89.hex_72.Def_CVQC_Authentication_e05bbf2760


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalSyndrome


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary
open scoped Matrix Classical

/-- The three X check rows are the three even rows of the printed generator. -/
def xCheck : Matrix (Fin 3) (Fin 14) (ZMod 2) :=
  fun c i => generator (Fin.natAdd 2 c) i

/-- The nine Z check rows printed in Section 10, in order. -/
def zCheck : Matrix (Fin 9) (Fin 14) (ZMod 2) :=
  !![0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0;
     1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0;
     1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0;
     1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0;
     0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0;
     0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]

/-- The first X-check row incident to each of the fourteen data coordinates. -/
def selectedX : Fin 14 → Fin 3 := ![0, 1, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0]

/-- The first Z-check row incident to each of the fourteen data coordinates. -/
def selectedZ : Fin 14 → Fin 9 := ![1, 0, 0, 0, 0, 1, 2, 3, 3, 4, 5, 6, 7, 8]

set_option maxRecDepth 16000 in
theorem selectedX_correct :
    ∀ i : Fin 14, xCheck (selectedX i) i = 1 ∧
      ∀ a : Fin 3, xCheck a i = 1 → selectedX i ≤ a := by
  decide

set_option maxRecDepth 16000 in
theorem selectedZ_correct :
    ∀ i : Fin 14, zCheck (selectedZ i) i = 1 ∧
      ∀ a : Fin 9, zCheck a i = 1 → selectedZ i ≤ a := by
  decide

def xPivot : Fin 3 → Fin 14 := ![0, 1, 3]

def zPivot : Fin 9 → Fin 14 := ![4, 5, 6, 8, 9, 10, 11, 12, 13]

set_option maxRecDepth 16000 in
theorem xCheck_pivot : ∀ a b : Fin 3, xCheck a (xPivot b) = if a = b then 1 else 0 := by
  decide

set_option maxRecDepth 16000 in
theorem zCheck_pivot : ∀ a b : Fin 9, zCheck a (zPivot b) = if a = b then 1 else 0 := by
  decide

set_option maxRecDepth 16000 in
theorem zCheck_generator_orthogonal :
    ∀ a : Fin 9, ∀ b : Fin 5, zCheck a ⬝ᵥ generator b = 0 := by
  decide

theorem css_orthogonal (a : Fin 9) (b : Fin 3) : zCheck a ⬝ᵥ xCheck b = 0 :=
  zCheck_generator_orthogonal a (Fin.natAdd 2 b)

/-- The nine printed Z checks have trivial syndrome on every encoded row combination. -/
theorem zCheck_encodeRows (a : Fin 9) (l : Fin 5 → ZMod 2) :
    zCheck a ⬝ᵥ encodeRows l = 0 := by
  simp only [dotProduct, encodeRows, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  have h : (∑ i, zCheck a i * (l b * generator b i)) = l b * (zCheck a ⬝ᵥ generator b) := by
    rw [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, zCheck_generator_orthogonal, mul_zero]

/-- Pure bit-label propagation for a collection of syndrome CNOTs incident to one check.
Each active wire adds its mask into the outcome-flipping mask on that ancilla. -/
def gatherMasks {ι : Type*} (H : Fin 14 → ZMod 2) (mask : Fin 14 → BinaryWord ι) :
    BinaryWord ι :=
  fun j => ∑ k : Fin 14, H k * mask k j

theorem gatherMasks_single {ι : Type*} (H : Fin 14 → ZMod 2) (i : Fin 14)
    (w : BinaryWord ι) :
    gatherMasks H (Pi.single i w) = fun j => H i * w j := by
  funext j
  unfold gatherMasks
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

/-- The X-type frame on a data coordinate propagates to the Z-check targets. -/
def zCheckFlip {ι : Type*} (i : Fin 14) (w : BinaryWord ι) (a : Fin 9) : BinaryWord ι :=
  gatherMasks (zCheck a) (Pi.single i w)

/-- The Z-type frame on a data coordinate propagates to the X-check controls. -/
def xCheckFlip {ι : Type*} (i : Fin 14) (w : BinaryWord ι) (a : Fin 3) : BinaryWord ι :=
  gatherMasks (xCheck a) (Pi.single i w)

theorem zCheckFlip_selected {ι : Type*} (i : Fin 14) (w : BinaryWord ι) :
    zCheckFlip i w (selectedZ i) = w := by
  rw [zCheckFlip, gatherMasks_single, (selectedZ_correct i).1]
  simp

theorem xCheckFlip_selected {ι : Type*} (i : Fin 14) (w : BinaryWord ι) :
    xCheckFlip i w (selectedX i) = w := by
  rw [xCheckFlip, gatherMasks_single, (selectedX_correct i).1]
  simp

/-- Reconstruct the data-coordinate Pauli from the outcome-flipping components of the
post-extraction syndrome Pauli, in bit-flip then phase-flip order. -/
def reconstructedMask {ι : Type*} (i : Fin 14)
    (zPauli : Fin 9 → BinaryWord ι) (xPauli : Fin 3 → BinaryWord ι) : BinaryWord ι × BinaryWord ι :=
  (zPauli (selectedZ i), xPauli (selectedX i))

/-- The recorded outcome disappears from the quotient only after its propagated flip
lies in the appropriate visible support. This gives exactly the two reconstructed
components in the paper for every factored Pauli that passes all checks. -/
theorem oneCoordinate_accepted_masks {ι : Type*}
    (Sx Sz : AddSubgroup (BinaryWord ι)) (i : Fin 14)
    (a b : BinaryWord ι) (u : Fin 9 → BinaryWord ι) (v : Fin 3 → BinaryWord ι)
    (hz : ∀ c, zCheckFlip i a c + u c ∈ Sx)
    (hx : ∀ c, xCheckFlip i b c + v c ∈ Sz) :
    a + (reconstructedMask i u v).1 ∈ Sx ∧
      b + (reconstructedMask i u v).2 ∈ Sz := by
  constructor
  · simpa only [reconstructedMask, zCheckFlip_selected] using hz (selectedZ i)
  · simpa only [reconstructedMask, xCheckFlip_selected] using hx (selectedX i)

/-- A measured honest support word and a reported accepted support word can differ only
by an element of the support subgroup. Useful on individual fine-grained branches. -/
theorem supportShift_of_two_reports {ι : Type*} (S : AddSubgroup (BinaryWord ι))
    (w shift : BinaryWord ι) (h : w ∈ S) (h' : w + shift ∈ S) : shift ∈ S := by
  have h'' := S.sub_mem h' h
  rwa [add_comm, add_sub_cancel_right] at h''

/-- Simultaneous reconstruction for the three independently checked encoded blocks. -/
theorem threeCoordinate_accepted_masks {ι : Type*}
    (Sx Sz : AddSubgroup (BinaryWord ι)) (i : Fin 14)
    (a b : Fin 3 → BinaryWord ι) (u : Fin 3 → Fin 9 → BinaryWord ι)
    (v : Fin 3 → Fin 3 → BinaryWord ι)
    (hz : ∀ r c, zCheckFlip i (a r) c + u r c ∈ Sx)
    (hx : ∀ r c, xCheckFlip i (b r) c + v r c ∈ Sz) :
    ∀ r, a r + (reconstructedMask i (u r) (v r)).1 ∈ Sx ∧
      b r + (reconstructedMask i (u r) (v r)).2 ∈ Sz :=
  fun r => oneCoordinate_accepted_masks Sx Sz i (a r) (b r) (u r) (v r) (hz r) (hx r)

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalDecoder


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open PauliBinary
open scoped Matrix

/-- The exact completed generator used by the source's reversible outer encoder. -/
def encoderMatrix : Matrix (Fin 14) (Fin 14) (ZMod 2) :=
  Fin.addCases (motive := fun _ : Fin (5 + 9) => Physical) generator
    (fun r j => if zPivot r = j then 1 else 0)

/-- The inverse over the binary field, certified by the two matrix products below. -/
def decoderMatrix : Matrix (Fin 14) (Fin 14) (ZMod 2) :=
  !![1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0;
     1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1;
     1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

set_option maxRecDepth 16000 in
theorem encoder_mul_decoder : encoderMatrix * decoderMatrix = 1 := by
  have h : ∀ i j : Fin 14, ((encoderMatrix * decoderMatrix) i j) =
      if i = j then 1 else 0 := by decide
  ext i j
  simpa only [Matrix.one_apply] using h i j

set_option maxRecDepth 16000 in
theorem decoder_mul_encoder : decoderMatrix * encoderMatrix = 1 := by
  have h : ∀ i j : Fin 14, ((decoderMatrix * encoderMatrix) i j) =
      if i = j then 1 else 0 := by decide
  ext i j
  simpa only [Matrix.one_apply] using h i j

/-- Column elimination of the displayed encoder, expanded into CNOTs in execution order. -/
def decoderCnots : List (Fin 14 × Fin 14) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 7), (7, 1), (1, 7),
   (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (2, 3), (3, 2), (2, 3),
   (2, 0), (2, 1), (2, 5), (2, 7), (2, 8), (2, 10), (2, 12), (3, 5), (3, 6),
   (3, 7), (3, 8), (3, 9), (3, 12), (3, 13), (4, 0), (4, 1), (4, 2), (4, 6),
   (4, 7), (4, 8), (4, 11), (4, 13), (5, 6), (6, 5), (5, 6), (5, 0), (5, 1),
   (5, 2), (5, 4), (5, 7), (5, 8), (5, 11), (5, 13), (7, 0), (7, 1), (7, 2),
   (7, 4), (7, 5), (7, 8), (7, 11), (7, 13)]

set_option maxRecDepth 16000 in
theorem decoderCnots_distinct : ∀ g ∈ decoderCnots, g.1 ≠ g.2 := by decide

/-- A CNOT acts on a binary row by adding its control bit into its target. -/
def cnotRow (g : Fin 14 × Fin 14) (a : Physical) : Physical :=
  Function.update a g.2 (a g.2 + a g.1)

private theorem cvqcPrivate2_cnotRow_vecMul (g : Fin 14 × Fin 14) (a : Physical)
    (M : Matrix (Fin 14) (Fin 14) (ZMod 2)) :
    cnotRow g (a ᵥ* M) = a ᵥ* (fun i => cnotRow g (M i)) := by
  funext j
  change Function.update (a ᵥ* M) g.2 ((a ᵥ* M) g.2 + (a ᵥ* M) g.1) j =
    ∑ i, a i * Function.update (M i) g.2 (M i g.2 + M i g.1) j
  by_cases h : j = g.2
  · subst j
    simp [Matrix.vecMul, dotProduct, Function.update_self, mul_add, Finset.sum_add_distrib]
  · simp [Function.update_of_ne h, Matrix.vecMul, dotProduct]

private theorem cvqcPrivate2_foldRows (word : List (Fin 14 × Fin 14)) (a : Physical)
    (M : Matrix (Fin 14) (Fin 14) (ZMod 2)) :
    word.foldl (fun a g => cnotRow g a) (a ᵥ* M) =
      a ᵥ* word.foldl (fun M g i => cnotRow g (M i)) M := by
  induction word generalizing M with
  | nil => rfl
  | cons g gs ih =>
    let N : Matrix (Fin 14) (Fin 14) (ZMod 2) := fun i => cnotRow g (M i)
    change gs.foldl (fun a g => cnotRow g a) (cnotRow g (a ᵥ* M)) =
      a ᵥ* gs.foldl (fun M g i => cnotRow g (M i)) N
    rw [cvqcPrivate2_cnotRow_vecMul]
    exact ih N

private def cvqcPrivate2_foldedDecoder : Matrix (Fin 14) (Fin 14) (ZMod 2) :=
  decoderCnots.foldl (fun M g i => cnotRow g (M i)) 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem cvqcPrivate2_decoderRowMatrix : cvqcPrivate2_foldedDecoder = decoderMatrix := by
  have h :
      (List.finRange 14).all (fun i => (List.finRange 14).all
        (fun j => decide (cvqcPrivate2_foldedDecoder i j = decoderMatrix i j))) = true := by decide
  ext i j
  exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp h) i (List.mem_finRange i))) j
    (List.mem_finRange j))

/-- The written-out native CNOT decoder acts by exactly the certified inverse. -/
theorem decoderCnots_action (a : Physical) :
    decoderCnots.foldl (fun a g => cnotRow g a) a = a ᵥ* decoderMatrix := by
  have h := cvqcPrivate2_foldRows decoderCnots a 1
  rw [Matrix.vecMul_one] at h
  change decoderCnots.foldl (fun a g => cnotRow g a) a = a ᵥ* cvqcPrivate2_foldedDecoder at h
  simpa only [cvqcPrivate2_decoderRowMatrix] using h

/-- Ket-label row transform across the inverse encoder. -/
def decoderPullback {Ref : Type*} (ψ : Physical → Ref → ℂ) (a : Physical) (r : Ref) : ℂ :=
  ψ (a ᵥ* encoderMatrix) r

/-- Phase labels propagate by the transpose, and bit-flip labels by the inverse. -/
theorem decoderPauliPropagation {Ref : Type*} (x z : Physical) (ψ : Physical → Ref → ℂ)
    (a : Physical) (r : Ref) :
    decoderPullback (GardenHose.frame (z, x) ψ) a r =
      GardenHose.frame (encoderMatrix *ᵥ z, x ᵥ* decoderMatrix) (decoderPullback ψ) a r := by
  unfold decoderPullback GardenHose.frame
  have hX : (a + x ᵥ* decoderMatrix) ᵥ* encoderMatrix = a ᵥ* encoderMatrix + x := by
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, decoder_mul_encoder, Matrix.vecMul_one]
  have hPhase : z ⬝ᵥ (a ᵥ* encoderMatrix + x) =
      (encoderMatrix *ᵥ z) ⬝ᵥ (a + x ᵥ* decoderMatrix) := by
    rw [← hX, dotProduct_comm z, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  simp only [hX, hPhase]

/-- The first retained logical coordinate before the final Hadamard. -/
theorem decoderFirstMask (i : Fin 14) (a b : ZMod 2) :
    ((Pi.single i a : Physical) ᵥ* decoderMatrix) 0 = a * decoderMatrix i 0 ∧
      (encoderMatrix *ᵥ (Pi.single i b : Physical)) 0 = encoderMatrix 0 i * b := by
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply, ite_mul, mul_ite]

/-- The physical coordinates whose reconstructed mask reaches the first retained wire. -/
theorem decoder_retained_support : ∀ i : Fin 14,
    decoderMatrix i 0 = (if i.val < 3 then 1 else 0) ∧
      encoderMatrix 0 i = (if i.val < 7 then 1 else 0) := by
  decide

/-- First-output masks including the final Hadamard on the third track. The masks are
fixed by the public coordinate and selected syndrome-register labels. -/
def retainedCoordinatePauli {ι : Type*} (i : Fin 14)
    (a b : Fin 3 → TrapCode.BinaryWord ι) :
    (Fin 3 → TrapCode.BinaryWord ι) × (Fin 3 → TrapCode.BinaryWord ι) :=
  let x := fun r j => a r j * decoderMatrix i 0
  let z := fun r j => encoderMatrix 0 i * b r j
  (fun r => if r = 2 then z r else x r, fun r => if r = 2 then x r else z r)

theorem retainedCoordinatePauli_bits {ι : Type*} (i : Fin 14)
    (a b : Fin 3 → TrapCode.BinaryWord ι) (r : Fin 3) (j : ι) :
    let x := ((Pi.single i (a r j) : Physical) ᵥ* decoderMatrix) 0
    let z := (encoderMatrix *ᵥ (Pi.single i (b r j) : Physical)) 0
    ((retainedCoordinatePauli i a b).1 r j, (retainedCoordinatePauli i a b).2 r j) =
      if r = 2 then (z, x) else (x, z) := by
  simp only [retainedCoordinatePauli, (decoderFirstMask i (a r j) (b r j)).1,
    (decoderFirstMask i (a r j) (b r j)).2]
  split <;> rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZDecoderHistory


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary
open scoped Matrix

/-- The physical data packets of one outer-code block. -/
abbrev Packets (ι : Type*) := Fin 14 → BinaryWord ι

/-- The bit in each of the outer wires at one inner physical position. -/
def packetColumn {ι : Type*} (a : Packets ι) (k : ι) : Physical :=
  fun j => a j k

/-- A single decoder CNOT acts transversally over the entire packets. -/
def packetCNOT {ι : Type*} (g : Fin 14 × Fin 14) (a : Packets ι) : Packets ι :=
  Function.update a g.2 (a g.2 + a g.1)

/-- The physical CNOT word acts independently on each inner position of
the packet bank, in the same chronological order as the public word. -/
theorem packetCNOT_fold_column {ι : Type*} (gates : List (Fin 14 × Fin 14))
    (a : Packets ι) (k : ι) :
    packetColumn (gates.foldl (fun a g => packetCNOT g a) a) k =
      gates.foldl (fun x g => cnotRow g x) (packetColumn a k) := by
  induction gates generalizing a with
  | nil => rfl
  | cons g gs ih =>
    have h : packetColumn (packetCNOT g a) k = cnotRow g (packetColumn a k) := by
      funext j
      by_cases hj : j = g.2
      · subst j
        simp [packetColumn, packetCNOT, cnotRow]
      · simp [packetColumn, packetCNOT, cnotRow, Function.update_of_ne hj]
    simp only [List.foldl_cons, ih, h]

/-- The literal 59 CNOTs realize the inverse encoder on each physical position. -/
theorem decodePacketColumn {ι : Type*} (a : Packets ι) (k : ι) :
    packetColumn (decoderCnots.foldl (fun a g => packetCNOT g a) a) k =
      packetColumn a k ᵥ* decoderMatrix := by
  rw [packetCNOT_fold_column, decoderCnots_action]

/-- Actual row and column Pauli labels leaving the CNOT-synthesis part of the decoder. -/
def decodePacketPads {ι : Type*} (p : Fin 14 → Pad ι) : Fin 14 → Pad ι :=
  fun j => ⟨fun k => (packetColumn (fun i => (p i).x) k ᵥ* decoderMatrix) j,
    fun k => (encoderMatrix *ᵥ packetColumn (fun i => (p i).z) k) j⟩

/-- Computational-basis pullback of the full transversal decoder CNOT word. -/
def decodePackets {ι Ref : Type*} (φ : Packets ι → Ref → ℂ) (y : Packets ι) (r : Ref) : ℂ :=
  φ (fun j k => (packetColumn y k ᵥ* encoderMatrix) j) r

/-- Pauli action on all packets, in the physical ciphertext coordinate system. -/
noncomputable def packetPauli {ι Ref : Type*} [Fintype ι] (p : Fin 14 → Pad ι)
    (φ : Packets ι → Ref → ℂ) (y : Packets ι) (r : Ref) : ℂ :=
  sign (∑ k : ι, packetColumn (fun j => (p j).z) k ⬝ᵥ
    (packetColumn y k + packetColumn (fun j => (p j).x) k)) *
      φ (fun j => y j + (p j).x) r

/-- The complete physical packet Pauli propagates through the decoder CNOT network
exactly, retaining arbitrary entanglement with the untouched reference. -/
theorem decodePackets_pauli {ι Ref : Type*} [Fintype ι] (p : Fin 14 → Pad ι)
    (φ : Packets ι → Ref → ℂ) (y : Packets ι) (r : Ref) :
    decodePackets (packetPauli p φ) y r = packetPauli (decodePacketPads p) (decodePackets φ) y r := by
  let X := packetColumn (fun j => (p j).x)
  let Z := packetColumn (fun j => (p j).z)
  let Y := packetColumn y
  have hr (k : ι) : (Y k + X k ᵥ* decoderMatrix) ᵥ* encoderMatrix = Y k ᵥ* encoderMatrix + X k := by
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, decoder_mul_encoder, Matrix.vecMul_one]
  have hp (k : ι) : Z k ⬝ᵥ (Y k ᵥ* encoderMatrix + X k) =
      (encoderMatrix *ᵥ Z k) ⬝ᵥ (Y k + X k ᵥ* decoderMatrix) := by
    rw [← hr, dotProduct_comm (Z k), ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have he : (fun j => (fun k => (Y k ᵥ* encoderMatrix) j) + (p j).x) =
      fun j k => ((Y k + X k ᵥ* decoderMatrix) ᵥ* encoderMatrix) j := by
    funext j k
    exact (congrFun (hr k) j).symm
  unfold decodePackets packetPauli
  change sign (∑ k : ι, Z k ⬝ᵥ (Y k ᵥ* encoderMatrix + X k)) *
      φ (fun j => (fun k => (Y k ᵥ* encoderMatrix) j) + (p j).x) r =
    sign (∑ k : ι, (encoderMatrix *ᵥ Z k) ⬝ᵥ (Y k + X k ᵥ* decoderMatrix)) *
      φ (fun j k => ((Y k + X k ᵥ* decoderMatrix) ᵥ* encoderMatrix) j) r
  simp only [hp, he]

/-- The source's absolute ordering of the eleven Hadamard consumptions. The first nine
are on the three ancilla wires of each block, then both logical wires of the third block. -/
def decoderHadamards : List (Fin 3 × Fin 14) :=
  [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (2, 0), (2, 1)]

theorem decoderHadamards_nodup : decoderHadamards.Nodup := by decide

/-- A fault entering a plain Hadamard Bell gadget moves to the two measured packets.
The fresh output endpoint belongs to the reference and gets no Pauli. -/
theorem bellInputPauli {ι Ref : Type*} [Fintype ι] (p : Pad ι)
    (ψ : BinaryWord ι → BinaryWord ι → Ref → ℂ) (a b : BinaryWord ι) (r : Ref) :
    cnot (fun x y t => encrypt (Equiv.refl ι) p (fun x (s : Ref) => ψ x y s) x t) a b r =
      encryptPair (Equiv.refl ι) p ⟨p.x, 0⟩ (cnot ψ) a b r := by
  have he : (fun x y t => encrypt (Equiv.refl ι) p (fun x (s : Ref) => ψ x y s) x t) =
      encryptPair (Equiv.refl ι) p ⟨0, 0⟩ ψ := by
    funext x y t
    simp [encrypt, encryptPair, rawZIndex]
  rw [he, cnot_encryptPair]
  simp [cnotPadUpdate]

/-- Pauli history entries from an incoming fault of the CNOT decoder, in the two actual
measurement bases of each consumed Hadamard. -/
def propagatedDecoderMeasurements {ι : Type*} (p : Fin 3 → Fin 14 → Pad ι) :
    List (MeasurementBasis × Pad ι) :=
  decoderHadamards.flatMap fun (r,j) =>
    let q := decodePacketPads (p r) j
    [(MeasurementBasis.x, q), (MeasurementBasis.z, ⟨q.x, 0⟩)]

theorem propagatedDecoderMeasurements_length {ι : Type*} (p : Fin 3 → Fin 14 → Pad ι) :
    (propagatedDecoderMeasurements p).length = 22 := by rfl

/-- Terminal residual on the unmeasured packets. Hadamard output endpoints are fresh
and distinct from their consumed inputs. -/
def propagatedDecoderOutputs {ι : Type*} (p : Fin 3 → Fin 14 → Pad ι) :
    Fin 3 → Fin 14 → Pad ι :=
  fun r j => if (r,j) ∈ decoderHadamards then ⟨0, 0⟩ else decodePacketPads (p r) j

/-- Addition of physical Pauli labels describes their composition up to a global phase. -/
def addPhysicalPads {ι : Type*} (p q : Pad ι) : Pad ι :=
  ⟨p.x + q.x, p.z + q.z⟩

/-- Exact product underlying the effective measured Pauli history. -/
theorem composedPhysicalPaulis {ι Ref : Type*} [Fintype ι] (p q : Pad ι)
    (ψ : BinaryWord ι → Ref → ℂ) (a : BinaryWord ι) (r : Ref) :
    encrypt (Equiv.refl ι) p (encrypt (Equiv.refl ι) q ψ) a r =
      sign (p.z ⬝ᵥ q.x) * encrypt (Equiv.refl ι) (addPhysicalPads p q) ψ a r := by
  have he := GardenHose.frame_merge (p.z, p.x) (q.z, q.x) ψ a r
  exact he

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZInjection


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms
open scoped Matrix

/-- Coordinates of the three data or magic-state wires, ordered as in Section 10. -/
abbrev Bits := Bool × Bool × Bool

/-- The three reports in Fig. 3, ordered as `(X_c, Z_b, Z_a)`. -/
abbrev Reports := Bool × Bool × Bool

/-- The phase obtained by adding a Boolean exponent to a sign. -/
def sign (x : Bool) : ℝ := if x then -1 else 1

private theorem cvqcPrivate4_sign_sq (a : Bool) : sign a ^ 2 = 1 := by
  cases a <;> norm_num [sign]

/-- The real Hadamard entry with row equal to its output bit. -/
noncomputable def hadamardEntry (a b : Bool) : ℝ := (Real.sqrt 2)⁻¹ * sign (a && b)

private theorem cvqcPrivate4_invSqrtTwo_sq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

theorem hadamardEntry_mul_hadamardEntry (a c : Bool) :
    (∑ k : Bool, hadamardEntry a k * hadamardEntry k c) = if a = c then 1 else 0 := by
  cases a <;> cases c <;> simp [hadamardEntry, sign] <;>
    ring_nf <;> rw [cvqcPrivate4_invSqrtTwo_sq] <;> norm_num

/-- The magic state is an equal superposition of the triples `(x,y,x && y)`. -/
noncomputable def magicState (x : Bits) : ℝ := if x.2.2 = (x.1 && x.2.1) then 1 / 2 else 0

/-- Translate between the circuit's wire indexing and the three-bit injection model. -/
def wireBasis : Qubits 3 ≃ Bits where
  toFun x := (x 0, x 1, x 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv x := rfl

/-- The basis formula is the paper's `(I ⊗ I ⊗ H) CCZ |+++⟩`. -/
theorem magicState_eq_realCircuit :
    (magicState ∘ wireBasis) =
      (RealInstr.h (2 : Fin 3)).apply
        ((RealInstr.ccz 0 1 2).apply (fun _ => (Real.sqrt 2)⁻¹ ^ 3)) := by
  funext x
  change (if x 2 = (x 0 && x 1) then (1 : ℝ) / 2 else 0) = _
  have hFourth : ((Real.sqrt 2)⁻¹ : ℝ) ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, cvqcPrivate4_invSqrtTwo_sq]
    norm_num
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [RealInstr.apply, h0, h1, h2] <;>
    ring_nf <;> rw [hFourth] <;> norm_num

/-- The resource and input amplitudes after both resource-to-data CNOTs and after Hadamard
on the third input and its CNOT back to the third magic-state wire. -/
noncomputable def beforeMeasurement {Ref : Type*} (ψ : Bits → Ref → ℝ)
    (m d : Bits) (r : Ref) : ℝ :=
  ∑ c : Bool, hadamardEntry d.2.2 c *
    (magicState (m.1, m.2.1, xor m.2.2 d.2.2) *
      ψ (xor d.1 m.1, xor d.2.1 m.2.1, c) r)

/-- Read `w, v` in the Z basis and `u` in the X basis, discarding the measured input
register. This is the unnormalized amplitude vector for that measurement branch. -/
noncomputable def measuredBranch {Ref : Type*} (reports : Reports)
    (ψ : Bits → Ref → ℝ) (m : Bits) (r : Ref) : ℝ :=
  ∑ k : Bool, hadamardEntry reports.1 k *
    beforeMeasurement ψ m (reports.2.2, reports.2.1, k) r

private theorem cvqcPrivate4_xor_eq_iff_eq_xor (a b c : Bool) : xor a b = c ↔ b = xor a c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem cvqcPrivate4_hadamard_measurement_coeff (u k c : Bool) :
    hadamardEntry u k * (hadamardEntry k c * (1 / 2)) =
      (1 / 4) * sign (xor c u && k) := by
  cases u <;> cases k <;> cases c <;> simp [hadamardEntry, sign] <;>
    ring_nf <;> rw [cvqcPrivate4_invSqrtTwo_sq] <;> norm_num

/-- For basis input `(a,b,c)`, this expression selects `x=a⊕w`, `y=b⊕v` and leaves the
coefficient `(-1)^((c⊕u)(k⊕xy))/4` on the resource output `(x,y,k)`. -/
theorem measuredBranch_eq {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (x y k : Bool) (r : Ref) :
    measuredBranch reports ψ (x, y, k) r =
      ∑ c : Bool, (1 / 4) * sign (xor c reports.1 && xor k (x && y)) *
        ψ (xor reports.2.2 x, xor reports.2.1 y, c) r := by
  unfold measuredBranch beforeMeasurement
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp only [magicState, cvqcPrivate4_xor_eq_iff_eq_xor, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← mul_assoc (hadamardEntry (xor k (x && y)) c), ← mul_assoc,
    cvqcPrivate4_hadamard_measurement_coeff]

/-- The two diagonal corrections controlled by the X report, `CZ_AB^u` and `Z_C^u`. -/
noncomputable def correctXReport {Ref : Type*} (u : Bool) (φ : Bits → Ref → ℝ)
    (m : Bits) (r : Ref) : ℝ :=
  sign (u && (m.1 && m.2.1)) * (sign (u && m.2.2) * φ m r)

/-- The middle correction `X_B^v CNOT_(A,C)^v`. -/
def correctMiddleReport {Ref : Type*} (v : Bool) (φ : Bits → Ref → ℝ)
    (m : Bits) (r : Ref) : ℝ :=
  φ (m.1, xor m.2.1 v, xor m.2.2 (v && m.1)) r

/-- The last correction `X_A^w CNOT_(B,C)^w`. -/
def correctLastReport {Ref : Type*} (w : Bool) (φ : Bits → Ref → ℝ)
    (m : Bits) (r : Ref) : ℝ :=
  φ (xor m.1 w, m.2.1, xor m.2.2 (w && m.2.1)) r

private theorem cvqcPrivate4_report_phase_cancel (u x y k c : Bool) :
    sign (u && (x && y)) * (sign (u && k) * sign (xor c u && xor k (x && y))) =
      sign (c && xor k (x && y)) := by
  cases u <;> cases x <;> cases y <;> cases k <;> cases c <;> norm_num [sign]

/-- Correcting the X report removes its phase at every value of the third output bit. -/
theorem correctXReport_measuredBranch_eq {Ref : Type*} (reports : Reports)
    (ψ : Bits → Ref → ℝ) (x y k : Bool) (r : Ref) :
    correctXReport reports.1 (measuredBranch reports ψ) (x, y, k) r =
      ∑ c : Bool, (1 / 4) * sign (c && xor k (x && y)) *
        ψ (xor reports.2.2 x, xor reports.2.1 y, c) r := by
  simp only [correctXReport, measuredBranch_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [show sign (reports.1 && (x && y)) *
      (sign (reports.1 && k) *
        (1 / 4 * sign (xor c reports.1 && xor k (x && y)) *
          ψ (xor reports.2.2 x, xor reports.2.1 y, c) r)) =
      (1 / 4) * (sign (reports.1 && (x && y)) *
        (sign (reports.1 && k) * sign (xor c reports.1 && xor k (x && y)))) *
          ψ (xor reports.2.2 x, xor reports.2.1 y, c) r from by ring,
    cvqcPrivate4_report_phase_cancel]

/-- The phase identity for the three conditional CNOT/Z/bit-flip corrections. -/
theorem corrected_parity (a b k v w : Bool) :
    xor (xor (xor k (w && b)) (v && xor a w)) (xor a w && xor b v) = xor k (a && b) := by
  cases a <;> cases b <;> cases k <;> cases v <;> cases w <;> decide

/-- Resource amplitudes after all report-dependent operations and before the last Hadamard. -/
noncomputable def correctedBeforeHadamard {Ref : Type*} (reports : Reports)
    (ψ : Bits → Ref → ℝ) : Bits → Ref → ℝ :=
  correctLastReport reports.2.2
    (correctMiddleReport reports.2.1 (correctXReport reports.1 (measuredBranch reports ψ)))

/-- After the middle and last reports are corrected, the same input bits are restored and
only the ideal CCZ phase and the final Hadamard on the third wire remain. -/
theorem correctedBeforeHadamard_eq {Ref : Type*} (reports : Reports)
    (ψ : Bits → Ref → ℝ) (a b k : Bool) (r : Ref) :
    correctedBeforeHadamard reports ψ (a, b, k) r =
      ∑ c : Bool, (1 / 4) * sign (c && xor k (a && b)) * ψ (a, b, c) r := by
  simp only [correctedBeforeHadamard, correctLastReport, correctMiddleReport,
    correctXReport_measuredBranch_eq, corrected_parity]
  have h (x y : Bool) : xor x (xor y x) = y := by
    cases x <;> cases y <;> decide
  simp only [h]

/-- The final reduced vector on the unmeasured resource register and the untouched reference. -/
noncomputable def correctedBranch {Ref : Type*} (reports : Reports)
    (ψ : Bits → Ref → ℝ) (m : Bits) (r : Ref) : ℝ :=
  ∑ k : Bool, hadamardEntry m.2.2 k *
    correctedBeforeHadamard reports ψ (m.1, m.2.1, k) r

/-- The common scalar for every one of the eight corrected Kraus branches. -/
noncomputable def branchScale : ℝ := (Real.sqrt 8)⁻¹

private theorem cvqcPrivate4_branchScale_eq : branchScale = (Real.sqrt 2)⁻¹ / 2 := by
  unfold branchScale
  rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by norm_num]
  ring

private theorem cvqcPrivate4_beforeHadamard_coeff (a b k c : Bool) :
    (1 / 4 : ℝ) * sign (c && xor k (a && b)) =
      branchScale * hadamardEntry k c * sign (a && b && c) := by
  rw [cvqcPrivate4_branchScale_eq]
  cases a <;> cases b <;> cases k <;> cases c <;> simp [hadamardEntry, sign] <;>
    ring_nf <;> rw [cvqcPrivate4_invSqrtTwo_sq] <;> norm_num

/-- Section 10's branchwise identity, including coherent reference amplitudes. -/
theorem correctedBranch_eq {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (a b c : Bool) (r : Ref) :
    correctedBranch reports ψ (a, b, c) r =
      branchScale * sign (a && b && c) * ψ (a, b, c) r := by
  simp only [correctedBranch, correctedBeforeHadamard_eq, cvqcPrivate4_beforeHadamard_coeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ d : Bool, (∑ k : Bool, hadamardEntry c k * hadamardEntry k d) *
        (branchScale * sign (a && b && d) * ψ (a, b, d) r) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [hadamardEntry_mul_hadamardEntry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]


/-- The ideal real CCZ matrix, tensored with the identity on a reference register. -/
def cczOnReference (Ref : Type*) [DecidableEq Ref] : Matrix (Bits × Ref) (Bits × Ref) ℝ :=
  Matrix.diagonal (fun x => sign (x.1.1 && x.1.2.1 && x.1.2.2))

/-- The branch matrix obtained by feeding each basis vector into the actual corrected branch. -/
noncomputable def kraus (Ref : Type*) [DecidableEq Ref] (reports : Reports) :
    Matrix (Bits × Ref) (Bits × Ref) ℝ :=
  Matrix.of fun x y => correctedBranch reports
    (fun d r => if (d, r) = y then 1 else 0) x.1 x.2

theorem kraus_eq (Ref : Type*) [DecidableEq Ref] (reports : Reports) :
    kraus Ref reports = branchScale • cczOnReference Ref := by
  ext ⟨⟨a, b, c⟩, r⟩ y
  simp only [kraus, Matrix.of_apply, correctedBranch_eq, Matrix.smul_apply, smul_eq_mul,
    cczOnReference, Matrix.diagonal_apply]
  split <;> simp_all

/-- Extend the real Kraus matrix to complex amplitudes. -/
noncomputable def krausComplex (Ref : Type*) [DecidableEq Ref] (reports : Reports) :
    Matrix (Bits × Ref) (Bits × Ref) ℂ :=
  (kraus Ref reports).map Complex.ofReal

/-- The ideal CCZ unitary on the data and reference. -/
def cczOnReferenceComplex (Ref : Type*) [DecidableEq Ref] :
    Matrix (Bits × Ref) (Bits × Ref) ℂ :=
  (cczOnReference Ref).map Complex.ofReal

theorem krausComplex_eq (Ref : Type*) [DecidableEq Ref] (reports : Reports) :
    krausComplex Ref reports = (branchScale : ℂ) • cczOnReferenceComplex Ref := by
  rw [krausComplex, kraus_eq]
  ext x y
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    cczOnReferenceComplex]

private theorem cvqcPrivate4_branchScale_sq : branchScale ^ 2 = 1 / 8 := by
  rw [branchScale, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), one_div]

/-- With wire-indexed amplitudes, the corrected branch is the repository's CCZ instruction
with the common Kraus scalar. -/
theorem correctedBranch_eq_realInstr {Ref : Type*} (reports : Reports)
    (ψ : Qubits 3 → Ref → ℝ) (x : Qubits 3) (r : Ref) :
    correctedBranch reports (fun m s => ψ (wireBasis.symm m) s) (wireBasis x) r =
      branchScale * (RealInstr.ccz 0 1 2).apply (fun y => ψ y r) x := by
  have hx : wireBasis x = (x 0, x 1, x 2) := rfl
  rw [hx, correctedBranch_eq, ← hx, wireBasis.symm_apply_apply]
  simp only [RealInstr.apply, sign]
  split <;> ring

/-- A normalized input gives a uniform measurement report, even with reference amplitudes. -/
theorem correctedBranch_weight {Ref : Type*} [Fintype Ref] (reports : Reports)
    (ψ : Bits → Ref → ℝ) :
    (∑ m : Bits, ∑ r, (correctedBranch reports ψ m r) ^ 2) =
      (1 / 8) * ∑ m : Bits, ∑ r, (ψ m r) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a, b, c⟩ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [correctedBranch_eq, mul_pow, mul_pow, cvqcPrivate4_branchScale_sq, cvqcPrivate4_sign_sq, mul_one]

/-- The unnormalized density operator in every reported branch is exactly one eighth
of the ideal CCZ output. This law holds for arbitrary data–reference density operators. -/
theorem reportedChannel_eq {Ref : Type*} [DecidableEq Ref] [Fintype Ref]
    (reports : Reports) (ρ : Matrix (Bits × Ref) (Bits × Ref) ℂ) :
    krausComplex Ref reports * ρ * (krausComplex Ref reports)ᴴ =
      (1 / 8 : ℂ) • (cczOnReferenceComplex Ref * ρ * (cczOnReferenceComplex Ref)ᴴ) := by
  rw [krausComplex_eq]
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  have hScale : (branchScale : ℂ) * (branchScale : ℂ) = 1 / 8 := by
    rw [← Complex.ofReal_mul, ← pow_two, cvqcPrivate4_branchScale_sq, Complex.ofReal_div]
    norm_num
  rw [hScale]

/-- Run the injection protocol without conditioning on a report. -/
noncomputable def channel {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (ρ : Matrix (Bits × Ref) (Bits × Ref) ℂ) : Matrix (Bits × Ref) (Bits × Ref) ℂ :=
  ∑ reports : Reports, krausComplex Ref reports * ρ * (krausComplex Ref reports)ᴴ

/-- Section 10's channel identity after discarding the three measurement reports. -/
theorem channel_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (ρ : Matrix (Bits × Ref) (Bits × Ref) ℂ) :
    channel ρ = cczOnReferenceComplex Ref * ρ * (cczOnReferenceComplex Ref)ᴴ := by
  simp only [channel, reportedChannel_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool]
  norm_num [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

/-- Run one measured case on a chosen triple while all other coordinates act as a reference. -/
noncomputable def correctedBranchAt {Sites Ref : Type*} [DecidableEq Sites]
    (i : Sites) (reports : Reports) (ψ : (Sites → Bits) → Ref → ℝ)
    (x : Sites → Bits) (r : Ref) : ℝ :=
  correctedBranch reports (fun m s => ψ (Function.update x i m) s) (x i) r

theorem correctedBranchAt_eq {Sites Ref : Type*} [DecidableEq Sites]
    (i : Sites) (reports : Reports) (ψ : (Sites → Bits) → Ref → ℝ)
    (x : Sites → Bits) (r : Ref) :
    correctedBranchAt i reports ψ x r =
      branchScale * sign ((x i).1 && (x i).2.1 && (x i).2.2) * ψ x r := by
  rcases h : x i with ⟨a,b,c⟩
  simp only [correctedBranchAt, h, correctedBranch_eq]
  rw [← h, Function.update_eq_self]

/-- The corrected branches on a list of physical triples apply the corresponding transversal
product of CCZ phases. This specializes to the fourteen physical triples in the paper. -/
theorem transversal_branches_eq {Sites Ref : Type*} [DecidableEq Sites]
    (sites : List Sites) (reports : Sites → Reports) (ψ : (Sites → Bits) → Ref → ℝ)
    (x : Sites → Bits) (r : Ref) :
    sites.foldl (fun φ i => correctedBranchAt i (reports i) φ) ψ x r =
      branchScale ^ sites.length *
        (sites.map fun i => sign ((x i).1 && (x i).2.1 && (x i).2.2)).prod * ψ x r := by
  induction sites generalizing ψ with
  | nil => simp
  | cons i sites ih =>
    rw [List.foldl_cons, ih, correctedBranchAt_eq, List.map_cons, List.prod_cons,
      List.length_cons, pow_succ]
    ring


open QAlgorithms.Complexity

private theorem cvqcPrivate4_hMat_eq_hadamardEntry (a b : Bool) :
    hMat a b = (hadamardEntry a b : ℂ) := by
  cases a <;> cases b <;> simp [hMat, hadamardEntry, sign,
    Complex.ofReal_inv, Complex.ofReal_neg]

/-- The Clifford circuit before the measurements, with magic wires 0–2 and data wires 3–5. -/
def beforeMeasurementCircuit : Layered 6 :=
  [[.cnot 0 3 (by decide), .cnot 1 4 (by decide)], [.h 5], [.cnot 5 2 (by decide)]]

/-- The basis formula used for the branch is the actual premeasurement Clifford evolution. -/
theorem run_beforeMeasurementCircuit {Ref : Type*} (ψ : Bits → Ref → ℝ) (z : Qubits 6) (r : Ref) :
    runLayered beforeMeasurementCircuit (fun x =>
      ((magicState (x 0, x 1, x 2) * ψ (x 3, x 4, x 5) r : ℝ) : ℂ)) z =
      (beforeMeasurement ψ (z 0, z 1, z 2) (z 3, z 4, z 5) r : ℂ) := by
  simp [beforeMeasurementCircuit, runLayered, runLayer, Instr.apply, cnotState, apply1,
    cvqcPrivate4_hMat_eq_hadamardEntry, beforeMeasurement, Function.update, Complex.ofReal_mul]

/-- An X measurement is the final Hadamard followed by computational-basis readout.
The component on the reported data bits equals the branch contraction. -/
theorem run_reportCircuit {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (m : Bits) (r : Ref) :
    runLayered (beforeMeasurementCircuit ++ [[.h 5]]) (fun x =>
      ((magicState (x 0, x 1, x 2) * ψ (x 3, x 4, x 5) r : ℝ) : ℂ))
      ![m.1, m.2.1, m.2.2, reports.2.2, reports.2.1, reports.1] =
      (measuredBranch reports ψ m r : ℂ) := by
  let φ : QState 6 := fun x => ((magicState (x 0, x 1, x 2) * ψ (x 3, x 4, x 5) r : ℝ) : ℂ)
  change (Instr.h (5 : Fin 6)).apply (runLayered beforeMeasurementCircuit φ)
    ![m.1, m.2.1, m.2.2, reports.2.2, reports.2.1, reports.1] = _
  have hNative (x : Qubits 6) : runLayered beforeMeasurementCircuit φ x =
    (beforeMeasurement ψ (x 0, x 1, x 2) (x 3, x 4, x 5) r : ℂ) :=
    run_beforeMeasurementCircuit ψ x r
  simp only [Instr.apply, apply1, cvqcPrivate4_hMat_eq_hadamardEntry]
  simp_rw [hNative]
  simp [measuredBranch, Function.update, Complex.ofReal_mul]


private theorem cvqcPrivate4_sApply_eq {n : ℕ} (i : Fin n) (φ : QState n) (x : Qubits n) :
    (Instr.s i).apply φ x = (if x i then Complex.I else 1) * φ x := by
  have hUpdate (b : Bool) (hb : x i = b) : Function.update x i b = x := by
    rw [← hb, Function.update_eq_self]
  cases hx : x i <;> simp [Instr.apply, apply1, sMat, hx, hUpdate]

private theorem cvqcPrivate4_xApply_eq {n : ℕ} (i : Fin n) (φ : QState n) (x : Qubits n) :
    (Instr.x i).apply φ x = φ (Function.update x i (xor (x i) true)) := by
  cases hx : x i <;> simp [Instr.apply, apply1, xMat, hx]

private theorem cvqcPrivate4_hApply_eq {n : ℕ} (i : Fin n) (φ : QState n) (x : Qubits n) :
    (Instr.h i).apply φ x = ∑ k : Bool, (hadamardEntry (x i) k : ℂ) *
      φ (Function.update x i k) := by
  simp only [Instr.apply, apply1, cvqcPrivate4_hMat_eq_hadamardEntry]

/-- The controlled CZ correction is a selected CNOT between two unconditional Hadamards. -/
def controlledCZCorrection (u : Bool) : Layered 3 :=
  [[.h 1]] ++ (if u then [[.cnot 0 1 (by decide)]] else []) ++ [[.h 1]]

theorem run_controlledCZCorrection (u : Bool) (φ : QState 3) (x : Qubits 3) :
    runLayered (controlledCZCorrection u) φ x = (sign (u && x 0 && x 1) : ℂ) * φ x := by
  have hUpdate (b : Bool) (hb : x 1 = b) : Function.update x 1 b = x := by
    rw [← hb, Function.update_eq_self]
  have hSq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, cvqcPrivate4_invSqrtTwo_sq, Complex.ofReal_div]
    norm_num
  cases u <;> cases h0 : x 0 <;> cases h1 : x 1 <;>
    simp [controlledCZCorrection, runLayered, runLayer, Instr.apply, apply1, cnotState,
      cvqcPrivate4_hMat_eq_hadamardEntry, hadamardEntry, sign, Function.update_idem,
      Function.update_self, hUpdate, h0, h1, Complex.ofReal_neg] <;>
    ring_nf <;> rw [hSq] <;> ring

/-- The first report uses two unconditional Hadamards and at most one CNOT, followed by its Z frame. -/
def xReportCircuit (u : Bool) : Layered 3 :=
  controlledCZCorrection u ++ (if u then [[.s 2], [.s 2]] else [])

/-- The middle report's CNOT and X update use different target wires. -/
def middleReportCircuit (v : Bool) : Layered 3 :=
  if v then [[.cnot 0 2 (by decide)], [.x 1]] else []

/-- The last report's CNOT and X update use different target wires. -/
def lastReportCircuit (w : Bool) : Layered 3 :=
  if w then [[.cnot 1 2 (by decide)], [.x 0]] else []

private theorem cvqcPrivate4_runLayered_append {n : ℕ} (a b : Layered n) (φ : QState n) :
    runLayered (a ++ b) φ = runLayered b (runLayered a φ) := List.foldl_append ..

private theorem cvqcPrivate4_run_xReportCircuit {Ref : Type*} (u : Bool) (φ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    runLayered (xReportCircuit u) (fun z => (φ (wireBasis z) r : ℂ)) x =
      (correctXReport u φ (wireBasis x) r : ℂ) := by
  have hWire : wireBasis x = (x 0, x 1, x 2) := rfl
  change runLayered (xReportCircuit u) (fun z => (φ (wireBasis z) r : ℂ)) x =
    (correctXReport u φ (x 0, x 1, x 2) r : ℂ)
  rw [xReportCircuit, cvqcPrivate4_runLayered_append]
  cases u
  · change runLayered (controlledCZCorrection false) (fun z => (φ (wireBasis z) r : ℂ)) x = _
    simp [run_controlledCZCorrection, correctXReport, sign, hWire]
  · change (Instr.s (2 : Fin 3)).apply ((Instr.s 2).apply
      (runLayered (controlledCZCorrection true) (fun z => (φ (wireBasis z) r : ℂ)))) x = _
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [cvqcPrivate4_sApply_eq, run_controlledCZCorrection, correctXReport, sign, h0, h1, h2,
        ← mul_assoc, Complex.I_mul_I, hWire]

private theorem cvqcPrivate4_run_middleReportCircuit {Ref : Type*} (v : Bool) (φ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    runLayered (middleReportCircuit v) (fun z => (φ (wireBasis z) r : ℂ)) x =
      (correctMiddleReport v φ (wireBasis x) r : ℂ) := by
  have hWire (z : Qubits 3) : wireBasis z = (z 0, z 1, z 2) := rfl
  cases v
  · simp [middleReportCircuit, runLayered, correctMiddleReport, hWire]
  · change (Instr.x (1 : Fin 3)).apply ((Instr.cnot 0 2 (by decide)).apply
      (fun z => (φ (wireBasis z) r : ℂ))) x = _
    rw [cvqcPrivate4_xApply_eq]
    simp [Instr.apply, cnotState, correctMiddleReport, hWire, Function.update]

private theorem cvqcPrivate4_run_lastReportCircuit {Ref : Type*} (w : Bool) (φ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    runLayered (lastReportCircuit w) (fun z => (φ (wireBasis z) r : ℂ)) x =
      (correctLastReport w φ (wireBasis x) r : ℂ) := by
  have hWire (z : Qubits 3) : wireBasis z = (z 0, z 1, z 2) := rfl
  cases w
  · simp [lastReportCircuit, runLayered, correctLastReport, hWire]
  · change (Instr.x (0 : Fin 3)).apply ((Instr.cnot 1 2 (by decide)).apply
      (fun z => (φ (wireBasis z) r : ℂ))) x = _
    rw [cvqcPrivate4_xApply_eq]
    simp [Instr.apply, cnotState, correctLastReport, hWire, Function.update]

/-- The report-dependent correction circuit followed by the final Hadamard. Pauli-frame
updates are represented by their logical X and Z actions. -/
def correctionCircuit (reports : Reports) : Layered 3 :=
  xReportCircuit reports.1 ++ middleReportCircuit reports.2.1 ++
    lastReportCircuit reports.2.2 ++ [[.h 2]]

/-- The native Clifford correction circuit is the corrected branch map of Section 10. -/
theorem run_correctionCircuit {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    runLayered (correctionCircuit reports) (fun z => (measuredBranch reports ψ (wireBasis z) r : ℂ)) x =
      (correctedBranch reports ψ (wireBasis x) r : ℂ) := by
  have hX (φ : Bits → Ref → ℝ) :
      runLayered (xReportCircuit reports.1) (fun z => (φ (wireBasis z) r : ℂ)) =
        fun z => (correctXReport reports.1 φ (wireBasis z) r : ℂ) :=
    funext fun z => cvqcPrivate4_run_xReportCircuit reports.1 φ z r
  have hMiddle (φ : Bits → Ref → ℝ) :
      runLayered (middleReportCircuit reports.2.1) (fun z => (φ (wireBasis z) r : ℂ)) =
        fun z => (correctMiddleReport reports.2.1 φ (wireBasis z) r : ℂ) :=
    funext fun z => cvqcPrivate4_run_middleReportCircuit reports.2.1 φ z r
  have hLast (φ : Bits → Ref → ℝ) :
      runLayered (lastReportCircuit reports.2.2) (fun z => (φ (wireBasis z) r : ℂ)) =
        fun z => (correctLastReport reports.2.2 φ (wireBasis z) r : ℂ) :=
    funext fun z => cvqcPrivate4_run_lastReportCircuit reports.2.2 φ z r
  simp only [correctionCircuit, cvqcPrivate4_runLayered_append, hX, hMiddle, hLast]
  change (Instr.h (2 : Fin 3)).apply
      (fun z => (correctedBeforeHadamard reports ψ (wireBasis z) r : ℂ)) x = _
  have hWire (z : Qubits 3) : wireBasis z = (z 0, z 1, z 2) := rfl
  simp [cvqcPrivate4_hApply_eq, correctedBranch, hWire, Function.update, Complex.ofReal_mul]

/-- The reported branch of the full native plaintext circuit, including gate-by-gate
corrections, is the same subnormalized CCZ output for every report. -/
theorem run_reported_injectionCircuit {Ref : Type*} (reports : Reports)
    (ψ : Bits → Ref → ℝ) (x : Qubits 3) (r : Ref) :
    runLayered (correctionCircuit reports) (fun z =>
      runLayered (beforeMeasurementCircuit ++ [[.h 5]]) (fun y =>
        ((magicState (y 0, y 1, y 2) * ψ (y 3, y 4, y 5) r : ℝ) : ℂ))
        ![z 0, z 1, z 2, reports.2.2, reports.2.1, reports.1]) x =
      ((branchScale * sign (x 0 && x 1 && x 2) * ψ (x 0, x 1, x 2) r : ℝ) : ℂ) := by
  have hRead (z : Qubits 3) :
      runLayered (beforeMeasurementCircuit ++ [[.h 5]]) (fun y =>
        ((magicState (y 0, y 1, y 2) * ψ (y 3, y 4, y 5) r : ℝ) : ℂ))
        ![z 0, z 1, z 2, reports.2.2, reports.2.1, reports.1] =
      (measuredBranch reports ψ (wireBasis z) r : ℂ) :=
    run_reportCircuit reports ψ (z 0, z 1, z 2) r
  simp_rw [hRead]
  rw [run_correctionCircuit]
  change ((correctedBranch reports ψ (x 0, x 1, x 2) r : ℝ) : ℂ) = _
  rw [correctedBranch_eq]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZDecoderPads


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode
open scoped Matrix Classical

private def cvqcPrivate5_decodePacketPadsInverse {ι : Type*} (p : Fin 14 → Pad ι) : Fin 14 → Pad ι :=
  fun j => ⟨fun k => (packetColumn (fun i => (p i).x) k ᵥ* encoderMatrix) j,
    fun k => (decoderMatrix *ᵥ packetColumn (fun i => (p i).z) k) j⟩

private theorem cvqcPrivate5_pad_eq {ι : Type*} {p q : Pad ι} (hx : p.x = q.x) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  cases hx
  cases hz
  rfl

/-- The transversal CNOT decoder preserves the independent uniform keys on every
data packet, before the prescribed Hadamard consumptions. -/
def decodePacketPadsEquiv (ι : Type*) : Equiv.Perm (Fin 14 → Pad ι) where
  toFun := decodePacketPads
  invFun := cvqcPrivate5_decodePacketPadsInverse
  left_inv p := by
    funext j
    apply cvqcPrivate5_pad_eq <;> funext k
    · change ((packetColumn (fun i => (p i).x) k ᵥ* decoderMatrix) ᵥ* encoderMatrix) j = _
      rw [Matrix.vecMul_vecMul, decoder_mul_encoder, Matrix.vecMul_one]
      rfl
    · change (decoderMatrix *ᵥ (encoderMatrix *ᵥ packetColumn (fun i => (p i).z) k)) j = _
      rw [Matrix.mulVec_mulVec, decoder_mul_encoder, Matrix.one_mulVec]
      rfl
  right_inv p := by
    funext j
    apply cvqcPrivate5_pad_eq <;> funext k
    · change ((packetColumn (fun i => (p i).x) k ᵥ* encoderMatrix) ᵥ* decoderMatrix) j = _
      rw [Matrix.vecMul_vecMul, encoder_mul_decoder, Matrix.vecMul_one]
      rfl
    · change (encoderMatrix *ᵥ (decoderMatrix *ᵥ packetColumn (fun i => (p i).z) k)) j = _
      rw [Matrix.mulVec_mulVec, encoder_mul_decoder, Matrix.one_mulVec]
      rfl

/-- The source's eleven data endpoints are pairwise disjoint and have definite slots
in the live key table. -/
def decoderHadamardWire : Fin 11 ↪ Fin 3 × Fin 14 :=
  ⟨fun i => decoderHadamards.get i, fun _ _ h => (List.Nodup.get_inj_iff decoderHadamards_nodup).mp h⟩

private noncomputable def cvqcPrivate5_swapEndpointPads {A B K : Type*} (site : A ↪ B) :
    Equiv.Perm ((B → K) × (A → K)) := by
  let swap : (B → K) × (A → K) → (B → K) × (A → K) :=
    fun p => (fun b => if h : ∃ i, site i = b then p.2 (Classical.choose h) else p.1 b,
      fun i => p.1 (site i))
  refine (show Function.Involutive swap from ?_).toPerm
  intro p
  apply Prod.ext
  · funext b
    change (if h : ∃ i, site i = b then p.1 (site (Classical.choose h))
      else (if h : ∃ i, site i = b then p.2 (Classical.choose h) else p.1 b)) = p.1 b
    by_cases h : ∃ i, site i = b
    · rw [dif_pos h, Classical.choose_spec h]
    · rw [dif_neg h, dif_neg h]
  · funext i
    change (if h : ∃ a, site a = site i then p.2 (Classical.choose h) else p.1 (site i)) = p.2 i
    have h : ∃ a, site a = site i := ⟨i, rfl⟩
    rw [dif_pos h, site.injective (Classical.choose_spec h)]

private theorem cvqcPrivate5_swapEndpointPads_at {A B K : Type*} (site : A ↪ B)
    (data : B → K) (fresh : A → K) (i : A) :
    (cvqcPrivate5_swapEndpointPads site (data, fresh)).1 (site i) = fresh i := by
  unfold cvqcPrivate5_swapEndpointPads
  dsimp only [Function.Involutive.coe_toPerm]
  have h : ∃ j, site j = site i := ⟨i, rfl⟩
  rw [dif_pos h, site.injective (Classical.choose_spec h)]

/-- A fixed decoded Bell record translates the fresh endpoint pad by an independent
logical Pauli mask. -/
def absorbLogicalFrameEquiv {ι : Type*} (π : Equiv.Perm (Fin 3 × ι)) (x z : Bool) :
    Equiv.Perm (Pad (Fin 3 × ι)) :=
  Function.Involutive.toPerm (fun p => absorbLogicalFrame π p x z) (by
    intro p
    have h (a : BinaryWord (Fin 3 × ι)) : a + a = 0 :=
      funext fun i => (show ∀ b : ZMod 2, b + b = 0 by decide) (a i)
    cases p
    simp [absorbLogicalFrame, add_assoc, h])

private def cvqcPrivate5_packetTableCurry (ι : Type*) : ((Fin 3 × Fin 14) → Pad ι) ≃ (Fin 3 → Fin 14 → Pad ι) where
  toFun p r i := p (r,i)
  invFun p ri := p ri.1 ri.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Joint bijection from the incoming data pads and fresh output endpoint pads to
the final live pad table and the eleven consumed incoming pads, pointwise in the
decoded Bell transcript. Pads of the first gadget endpoints are untouched by this map. -/
noncomputable def decoderKeyTableEquiv {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (t : Fin 11 → Bool × Bool) :
    Equiv.Perm (((Fin 3 × Fin 14) → Pad (Fin 3 × ι)) × (Fin 11 → Pad (Fin 3 × ι))) := by
  let D := cvqcPrivate5_packetTableCurry (Fin 3 × ι)
  let D' := (D.trans (Equiv.piCongrRight (fun _ : Fin 3 => decodePacketPadsEquiv (Fin 3 × ι)))).trans D.symm
  let E := Equiv.piCongrRight (fun i : Fin 11 => absorbLogicalFrameEquiv π (t i).1 (t i).2)
  exact (D'.prodCongr E).trans (cvqcPrivate5_swapEndpointPads decoderHadamardWire)

/-- Each fresh H endpoint goes into exactly its public table position, and the displaced
packet pad is consumed. -/
theorem decoderKeyTableEquiv_atHadamard {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (t : Fin 11 → Bool × Bool) (data : (Fin 3 × Fin 14) → Pad (Fin 3 × ι))
    (fresh : Fin 11 → Pad (Fin 3 × ι)) (i : Fin 11) :
    (decoderKeyTableEquiv π t (data, fresh)).1 (decoderHadamardWire i) =
      absorbLogicalFrame π (fresh i) (t i).1 (t i).2 ∧
    (decoderKeyTableEquiv π t (data, fresh)).2 i =
      decodePacketPads (fun j => data ((decoderHadamardWire i).1, j)) (decoderHadamardWire i).2 := by
  constructor
  · unfold decoderKeyTableEquiv
    rw [Equiv.trans_apply]
    exact cvqcPrivate5_swapEndpointPads_at decoderHadamardWire _ _ i
  · rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseRecordProfile


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open PauliBinary TrapCode
open scoped Matrix Classical

/-- The raw report of an injection contains four Hadamard Bell pairs, the two
four-pair layers of each of three selected CNOTs, and the direct X/Z/Z reports. -/
abbrev UseRawRecord (v : ℕ) :=
  (Fin 4 → BellRecord v) × (Fin 3 → Fin 8 → BellRecord v) × (Fin 3 → Report v)

/-- The Bell labels are retained alongside the native injection's three logical readouts. -/
abbrev UseDecodedRecord := (Fin 4 → BellLabel) × (Fin 3 → Fin 8 → BellLabel) × Reports

theorem card_useRawRecord (v : ℕ) :
    Fintype.card (UseRawRecord v) = Fintype.card (Report v) ^ 59 := by
  simp only [UseRawRecord, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

theorem card_useDecodedRecord : Fintype.card UseDecodedRecord = 2 ^ 59 := by
  norm_num [UseDecodedRecord, Reports, Fintype.card_prod, Fintype.card_fun]

private theorem cvqcPrivate6_cnot_report_weight : (plusTrapScale (Fin 2) ^ 8) *
    star (plusTrapScale (Fin 2) ^ 8) = ((2 : ℂ) ^ 16)⁻¹ := by
  have he : (plusTrapScale (Fin 2)) = (2 : ℂ)⁻¹ := by
    unfold plusTrapScale
    rw [Fintype.card_fin, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [he, star_pow, star_inv₀, star_ofNat, ← pow_add, inv_pow]

/-- Joint raw and decoded weight of a complete ideal use transcript after pulling out
its three native logical measurement amplitudes. The four Hadamard branches have
weight 1/4, and the three controlled CNOTs have weight 1/65536 each. -/
noncomputable def idealUseReportScale (v : ℕ) : ℂ :=
  (((Fintype.card (BellRecord v) : ℂ)⁻¹ * (4 : ℂ)⁻¹) ^ 4) *
  (((Fintype.card (Fin 8 → BellRecord v) : ℂ)⁻¹ *
      ((plusTrapScale (Fin 2) ^ 8) * star (plusTrapScale (Fin 2) ^ 8))) ^ 3) *
  ((Fintype.card (Report v) : ℂ)⁻¹ ^ 3)

/-- The exact scalar product assembled from the published four H, three controlled
CNOT and three direct basis-readout subroutines. -/
theorem idealUseReportScale_eq (v : ℕ) :
    idealUseReportScale v = (Fintype.card (UseRawRecord v) : ℂ)⁻¹ * ((2 : ℂ) ^ 56)⁻¹ := by
  rw [idealUseReportScale, card_useRawRecord, cvqcPrivate6_cnot_report_weight]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Nat.cast_mul, Nat.cast_pow]
  have ht : (4 : ℂ)⁻¹ = ((2 : ℂ) ^ 2)⁻¹ := by norm_num
  rw [ht]
  simp only [mul_pow, ← inv_pow, ← pow_mul]
  ring

/-- The ideal complete recorded branch, with the arbitrary data/reference density kept. -/
noncomputable def idealRecordedUseDensity {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {v : ℕ} (_raw : UseRawRecord v) (b : UseDecodedRecord)
    (ρ : Matrix (Bits × Ref) (Bits × Ref) ℂ) : Matrix (Bits × Ref) (Bits × Ref) ℂ :=
  idealUseReportScale v • (krausComplex Ref b.2.2 * ρ * (krausComplex Ref b.2.2)ᴴ)

/-- Each complete ideal recorded branch is the same CCZ channel, with exact
uniform weight over both retained raw and decoded transcripts. -/
theorem idealRecordedUseDensity_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {v : ℕ} (raw : UseRawRecord v) (b : UseDecodedRecord)
    (ρ : Matrix (Bits × Ref) (Bits × Ref) ℂ) :
    idealRecordedUseDensity raw b ρ =
      ((Fintype.card (UseRawRecord v) : ℂ)⁻¹ * (Fintype.card UseDecodedRecord : ℂ)⁻¹) •
        (cczOnReferenceComplex Ref * ρ * (cczOnReferenceComplex Ref)ᴴ) := by
  have hScale : (branchScale : ℂ) * star (branchScale : ℂ) = ((2 : ℂ) ^ 3)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, branchScale, ← pow_two, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Complex.ofReal_inv]
    norm_num
  simp only [idealRecordedUseDensity, krausComplex_eq, Matrix.smul_mul, Matrix.conjTranspose_smul,
    Matrix.mul_smul, smul_smul]
  rw [mul_comm (star (branchScale : ℂ)), hScale, idealUseReportScale_eq, card_useDecodedRecord]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_assoc, ← mul_inv_rev, ← pow_add]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseKeyTrajectory


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open PauliBinary TrapCode GardenHose
open TriorthogonalCCZ (absorbLogicalFrameEquiv)
open scoped Classical

private def cvqcPrivate7_editKeyPair {A K : Type*} [DecidableEq A] (a b : A)
    (E : Equiv.Perm (K × K)) (p : A → K) (i : A) : K :=
  if i = a then (E (p a,p b)).1 else if i = b then (E (p a,p b)).2 else p i

private theorem cvqcPrivate7_editKeyPair_left {A K : Type*} [DecidableEq A] {a b : A}
    (E : Equiv.Perm (K × K)) (p : A → K) :
    cvqcPrivate7_editKeyPair a b E p a = (E (p a,p b)).1 := by simp [cvqcPrivate7_editKeyPair]

private theorem cvqcPrivate7_editKeyPair_right {A K : Type*} [DecidableEq A] {a b : A} (h : a ≠ b)
    (E : Equiv.Perm (K × K)) (p : A → K) :
    cvqcPrivate7_editKeyPair a b E p b = (E (p a,p b)).2 := by simp [cvqcPrivate7_editKeyPair, Ne.symm h]

private theorem cvqcPrivate7_editKeyPair_cancel {A K : Type*} [DecidableEq A] {a b : A} (h : a ≠ b)
    (E : Equiv.Perm (K × K)) (p : A → K) :
    cvqcPrivate7_editKeyPair a b E.symm (cvqcPrivate7_editKeyPair a b E p) = p := by
  have hp : (cvqcPrivate7_editKeyPair a b E p a, cvqcPrivate7_editKeyPair a b E p b) = E (p a,p b) :=
    Prod.ext (cvqcPrivate7_editKeyPair_left E p) (cvqcPrivate7_editKeyPair_right h E p)
  funext i
  by_cases ha : i = a
  · subst i
    rw [cvqcPrivate7_editKeyPair_left, hp, Equiv.symm_apply_apply]
  by_cases hb : i = b
  · subst i
    rw [cvqcPrivate7_editKeyPair_right h, hp, Equiv.symm_apply_apply]
  · simp [cvqcPrivate7_editKeyPair, ha, hb]

private def cvqcPrivate7_keyPairEquiv {A K : Type*} [DecidableEq A] (a b : A) (h : a ≠ b)
    (E : Equiv.Perm (K × K)) : Equiv.Perm (A → K) where
  toFun := cvqcPrivate7_editKeyPair a b E
  invFun := cvqcPrivate7_editKeyPair a b E.symm
  left_inv := cvqcPrivate7_editKeyPair_cancel h E
  right_inv := cvqcPrivate7_editKeyPair_cancel h E.symm

private def cvqcPrivate7_translateKeysAt {A K : Type*} (E : A → Equiv.Perm K) : Equiv.Perm (A → K) :=
  Equiv.piCongrRight E

/-- Virtual key slots retain the prior data pads and all newly added output endpoints.
The measured first endpoints and initial lower tracks can be adjoined independently. -/
abbrev UsePadSlot := Fin 6 ⊕ (Fin 4 ⊕ (Fin 3 × Fin 4))

def useWire (i : Fin 6) : UsePadSlot := .inl i

def useHadamardEndpoint (i : Fin 4) : UsePadSlot := .inr (.inl i)

def useControlledEndpoint (g : Fin 3) (i : Fin 4) : UsePadSlot := .inr (.inr (g,i))

/-- The three native unconditioned CNOTs propagate X masks forward and Z masks backward. -/
def useCNOTKeys {ι : Type*} (a b : Fin 6) (h : a ≠ b) :
    Equiv.Perm (UsePadSlot → Pad ι) :=
  cvqcPrivate7_keyPairEquiv (useWire a) (useWire b) (fun he => h (Sum.inl.inj he)) (cnotPadEquiv ι)

theorem useCNOTKeys_left {ι : Type*} (a b : Fin 6) (h : a ≠ b) (p : UsePadSlot → Pad ι) :
    useCNOTKeys a b h p (useWire a) = (cnotPadUpdate (p (useWire a)) (p (useWire b))).1 :=
  cvqcPrivate7_editKeyPair_left _ _

theorem useCNOTKeys_right {ι : Type*} (a b : Fin 6) (h : a ≠ b) (p : UsePadSlot → Pad ι) :
    useCNOTKeys a b h p (useWire b) = (cnotPadUpdate (p (useWire a)) (p (useWire b))).2 :=
  cvqcPrivate7_editKeyPair_right (fun he => h (Sum.inl.inj he)) _ _

/-- The decoded Pauli correction updates the key on one live wire. -/
def usePauliKeys {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (i : Fin 6) (x z : Bool) : Equiv.Perm (UsePadSlot → Pad (Fin 3 × ι)) :=
  cvqcPrivate7_translateKeysAt fun s => if s = useWire i then absorbLogicalFrameEquiv π x z else Equiv.refl _

/-- A Hadamard keeps the fresh endpoint pad after its decoded frame update and
parks the consumed incoming pad in the former endpoint slot. -/
def useHKeys {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (i : Fin 6) (g : Fin 4) (b : BellLabel) : Equiv.Perm (UsePadSlot → Pad (Fin 3 × ι)) :=
  (cvqcPrivate7_keyPairEquiv (useWire i) (useHadamardEndpoint g) (by decide +revert)
    (Equiv.prodComm _ _)).trans (usePauliKeys π i b.1 b.2)

theorem useHKeys_live {ι : Type*} (π : Equiv.Perm (Fin 3 × ι)) (i : Fin 6) (g : Fin 4)
    (b : BellLabel) (p : UsePadSlot → Pad (Fin 3 × ι)) :
    useHKeys π i g b p (useWire i) = absorbLogicalFrame π (p (useHadamardEndpoint g)) b.1 b.2 := by
  simp only [useHKeys, Equiv.trans_apply, usePauliKeys, cvqcPrivate7_translateKeysAt, Equiv.piCongrRight_apply, Pi.map_apply,
    if_true, cvqcPrivate7_keyPairEquiv, Equiv.coe_fn_mk, cvqcPrivate7_editKeyPair_left, Equiv.prodComm_apply]
  rfl

theorem useHKeys_consumed {ι : Type*} (π : Equiv.Perm (Fin 3 × ι)) (i : Fin 6) (g : Fin 4)
    (b : BellLabel) (p : UsePadSlot → Pad (Fin 3 × ι)) :
    useHKeys π i g b p (useHadamardEndpoint g) = p (useWire i) := by
  have hn : useHadamardEndpoint g ≠ useWire i := by decide +revert
  simp only [useHKeys, Equiv.trans_apply, usePauliKeys, cvqcPrivate7_translateKeysAt, Equiv.piCongrRight_apply, Pi.map_apply,
    hn, if_false, Equiv.refl_apply, cvqcPrivate7_keyPairEquiv, Equiv.coe_fn_mk, cvqcPrivate7_editKeyPair_right (Ne.symm hn),
    Equiv.prodComm_apply]
  rfl

private def cvqcPrivate7_useControlledSwap {ι : Type*} (tr : Fin 4 ≃ Bool × Fin 2)
    (g : Fin 3) (a b : Fin 6) : Equiv.Perm (UsePadSlot → Pad ι) :=
  let a' := useControlledEndpoint g (tr.symm (false,0))
  let b' := useControlledEndpoint g (tr.symm (false,1))
  (cvqcPrivate7_keyPairEquiv (useWire a) a' (by simp [useWire, a', useControlledEndpoint]) (Equiv.prodComm _ _)).trans
    (cvqcPrivate7_keyPairEquiv (useWire b) b' (by simp [useWire, b', useControlledEndpoint]) (Equiv.prodComm _ _))

/-- Use the precise decoded garden-hose output frames on all four fresh endpoints. The
upper endpoints replace the two working wires. The lower endpoints stay parked. -/
def useControlledCNOTKeys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (g : Fin 3) (a b : Fin 6) (c : Bool)
    (t : Fin 8 → BellLabel) : Equiv.Perm (UsePadSlot → Pad (Positions v)) :=
  let i := layerReports tr (splitLayerLabels split t).1
  let j := layerReports tr (splitLayerLabels split t).2
  let f := gadgetOutputFrames cnotFrameUpdate c i j
  let E : UsePadSlot → Equiv.Perm (Pad (Positions v)) := fun s =>
    match s with
    | .inr (.inr (g', k)) =>
      if g' = g then absorbLogicalFrameEquiv π (trackBitsEquiv tr f.2 k) (trackBitsEquiv tr f.1 k)
      else Equiv.refl _
    | _ => Equiv.refl _
  (cvqcPrivate7_translateKeysAt E).trans (cvqcPrivate7_useControlledSwap tr g a b)

theorem useControlledCNOTKeys_live {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (g : Fin 3)
    (a b : Fin 6) (h : a ≠ b) (c : Bool) (t : Fin 8 → BellLabel)
    (p : UsePadSlot → Pad (Positions v)) :
    let i := layerReports tr (splitLayerLabels split t).1
    let j := layerReports tr (splitLayerLabels split t).2
    let out := updateOutputKeys tr π (fun k => p (useControlledEndpoint g k))
      (gadgetOutputFrames cnotFrameUpdate c i j)
    (useControlledCNOTKeys split tr π g a b c t p (useWire a),
      useControlledCNOTKeys split tr π g a b c t p (useWire b)) =
      (trackKeys tr out false 0, trackKeys tr out false 1) := by
  have h' : tr.symm (false, (1 : Fin 2)) ≠ tr.symm (false, (0 : Fin 2)) :=
    fun he => (by decide : (false, (1 : Fin 2)) ≠ (false, (0 : Fin 2))) (tr.symm.injective he)
  apply Prod.ext
  · simp [useControlledCNOTKeys, cvqcPrivate7_translateKeysAt, cvqcPrivate7_useControlledSwap, cvqcPrivate7_keyPairEquiv, cvqcPrivate7_editKeyPair,
      useControlledEndpoint, useWire, h, updateOutputKeys, trackKeys, absorbLogicalFrameEquiv]
    rfl
  · simp [useControlledCNOTKeys, cvqcPrivate7_translateKeysAt, cvqcPrivate7_useControlledSwap, cvqcPrivate7_keyPairEquiv, cvqcPrivate7_editKeyPair,
      useControlledEndpoint, useWire, h', updateOutputKeys, trackKeys, absorbLogicalFrameEquiv]
    rfl

/-- Both incoming controlled-gate pads remain recoverable in the parked upper
endpoint slots. This holds for both values of its private selector. -/
theorem useControlledCNOTKeys_consumed {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (g : Fin 3)
    (a b : Fin 6) (h : a ≠ b) (c : Bool) (t : Fin 8 → BellLabel)
    (p : UsePadSlot → Pad (Positions v)) :
    (useControlledCNOTKeys split tr π g a b c t p
        (useControlledEndpoint g (tr.symm (false,0))),
      useControlledCNOTKeys split tr π g a b c t p
        (useControlledEndpoint g (tr.symm (false,1)))) =
      (p (useWire a), p (useWire b)) := by
  have h' : tr.symm (false, (0 : Fin 2)) ≠ tr.symm (false, (1 : Fin 2)) :=
    fun he => (by decide : (false, (0 : Fin 2)) ≠ (false, (1 : Fin 2))) (tr.symm.injective he)
  apply Prod.ext
  · simp [useControlledCNOTKeys, cvqcPrivate7_translateKeysAt, cvqcPrivate7_useControlledSwap, cvqcPrivate7_keyPairEquiv, cvqcPrivate7_editKeyPair,
      useControlledEndpoint, useWire, h']
  · simp [useControlledCNOTKeys, cvqcPrivate7_translateKeysAt, cvqcPrivate7_useControlledSwap, cvqcPrivate7_keyPairEquiv, cvqcPrivate7_editKeyPair,
      useControlledEndpoint, useWire, Ne.symm h]

theorem useCNOTKeys_away {ι : Type*} (a b : Fin 6) (h : a ≠ b)
    (p : UsePadSlot → Pad ι) (s : UsePadSlot) (ha : s ≠ useWire a) (hb : s ≠ useWire b) :
    useCNOTKeys a b h p s = p s := by
  simp [useCNOTKeys, cvqcPrivate7_keyPairEquiv, cvqcPrivate7_editKeyPair, ha, hb]

theorem usePauliKeys_away {ι : Type*} (π : Equiv.Perm (Fin 3 × ι)) (i : Fin 6) (x z : Bool)
    (p : UsePadSlot → Pad (Fin 3 × ι)) (s : UsePadSlot) (hs : s ≠ useWire i) :
    usePauliKeys π i x z p s = p s := by
  simp [usePauliKeys, cvqcPrivate7_translateKeysAt, hs]

theorem usePauliKeys_at {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (i : Fin 6) (x z : Bool) (p : UsePadSlot → Pad (Fin 3 × ι)) :
    usePauliKeys π i x z p (useWire i) = absorbLogicalFrame π (p (useWire i)) x z := by
  simp [usePauliKeys, cvqcPrivate7_translateKeysAt, absorbLogicalFrameEquiv]
  rfl

theorem useHKeys_away {ι : Type*} (π : Equiv.Perm (Fin 3 × ι)) (i : Fin 6) (g : Fin 4) (b : BellLabel)
    (p : UsePadSlot → Pad (Fin 3 × ι)) (s : UsePadSlot)
    (ha : s ≠ useWire i) (hb : s ≠ useHadamardEndpoint g) :
    useHKeys π i g b p s = p s := by
  simp [useHKeys, usePauliKeys, cvqcPrivate7_translateKeysAt, cvqcPrivate7_keyPairEquiv, cvqcPrivate7_editKeyPair, ha, hb]

theorem useControlledCNOTKeys_away {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (g : Fin 3)
    (a b : Fin 6) (c : Bool) (t : Fin 8 → BellLabel) (p : UsePadSlot → Pad (Positions v))
    (s : UsePadSlot) (ha : s ≠ useWire a) (hb : s ≠ useWire b)
    (hg : ∀ j, s ≠ useControlledEndpoint g j) :
    useControlledCNOTKeys split tr π g a b c t p s = p s := by
  have hnot (j : Fin 4) := hg j
  simp only [useControlledCNOTKeys, Equiv.trans_apply, cvqcPrivate7_useControlledSwap, cvqcPrivate7_keyPairEquiv, Equiv.coe_fn_mk,
    cvqcPrivate7_editKeyPair, ha, hb, hnot, if_false, cvqcPrivate7_translateKeysAt, Equiv.piCongrRight_apply, Pi.map_apply]
  rcases s with w | (g₀ | ⟨g₁,j⟩)
  · rfl
  · rfl
  · have hu : g₁ ≠ g := fun h => hg j (by simp [h, useControlledEndpoint])
    simp only [hu, if_false, Equiv.refl_apply]

/-- Lower-track endpoints receive the same decoded output-frame update as
upper endpoints. Their key slots are left in place when upper data are
swapped into the working wires. -/
theorem useControlledCNOTKeys_lower {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (g : Fin 3)
    (a b : Fin 6) (c : Bool) (t : Fin 8 → BellLabel)
    (p : UsePadSlot → Pad (Positions v)) (j : Fin 2) :
    let i := layerReports tr (splitLayerLabels split t).1
    let s := layerReports tr (splitLayerLabels split t).2
    let out := updateOutputKeys tr π (fun k => p (useControlledEndpoint g k))
      (gadgetOutputFrames cnotFrameUpdate c i s)
    useControlledCNOTKeys split tr π g a b c t p (useControlledEndpoint g (tr.symm (true,j))) =
      trackKeys tr out true j := by
  have hLower (k : Fin 2) : tr.symm (true,j) ≠ tr.symm (false,k) := by
    intro h
    have hh := congrArg Prod.fst (tr.symm.injective h)
    cases hh
  simp [useControlledCNOTKeys, cvqcPrivate7_translateKeysAt, cvqcPrivate7_useControlledSwap, cvqcPrivate7_keyPairEquiv, cvqcPrivate7_editKeyPair,
    useControlledEndpoint, useWire, hLower, updateOutputKeys, trackKeys, absorbLogicalFrameEquiv]
  rfl

/-- The ordered pad updates in the fixed native CCZ-use circuit. -/
def useKeyStages {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel)
    (t : Reports) : List (Equiv.Perm (UsePadSlot → Pad (Positions v))) :=
  [useCNOTKeys 0 3 (by decide), useCNOTKeys 1 4 (by decide), useHKeys π 5 0 (h 0),
   useCNOTKeys 5 2 (by decide), useHKeys π 1 1 (h 1),
   useControlledCNOTKeys split tr π 0 0 1 t.1 (c 0), useHKeys π 1 2 (h 2),
   usePauliKeys π 2 false t.1, useControlledCNOTKeys split tr π 1 0 2 t.2.1 (c 1),
   usePauliKeys π 1 t.2.1 false, useControlledCNOTKeys split tr π 2 1 2 t.2.2 (c 2),
   usePauliKeys π 0 t.2.2 false, useHKeys π 2 3 (h 3)]

/-- Literal key trajectory of the fixed CCZ-use circuit, retaining all parked keys.
Direct X/Z/Z reads consume their slots without changing a subsequent live assignment. -/
def useKeyTrajectory {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel)
    (t : Reports) : Equiv.Perm (UsePadSlot → Pad (Positions v)) :=
  (useKeyStages split tr π h c t).foldl Equiv.trans (Equiv.refl _)

/-- Separate the three surviving magic-side outputs from all parked and consumed slots. -/
def useLiveSlots : UsePadSlot ≃ Fin 3 ⊕ (Fin 3 ⊕ (Fin 4 ⊕ (Fin 3 × Fin 4))) :=
  (((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm).sumCongr (Equiv.refl _)).trans
    (Equiv.sumAssoc _ _ _)

private abbrev cvqcPrivate7_ParkedUseSlots := Fin 3 ⊕ (Fin 4 ⊕ (Fin 3 × Fin 4))

/-- At a fixed decoded trajectory, reindex jointly uniform key coordinates into
independent surviving and parked keys. The trajectory keeps the original raw report
fixed while later checks and corrections use its decoded public schedule. -/
noncomputable def useKeyTables {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports) :
    (UsePadSlot → Report v × Report v) ≃
      (Fin 3 → Report v × Report v) × (cvqcPrivate7_ParkedUseSlots → Report v × Report v) :=
  let K := Equiv.piCongrRight (fun _ : UsePadSlot => padComponents (Positions v))
  let advance := K.trans ((useKeyTrajectory split tr π h c t).trans K.symm)
  advance.trans <| (Equiv.arrowCongr useLiveSlots (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem useKeyTables_live {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports)
    (p : UsePadSlot → Report v × Report v) (j : Fin 3) :
    padComponents (Positions v) ((useKeyTables split tr π h c t p).1 j) =
      useKeyTrajectory split tr π h c t (fun k => padComponents (Positions v) (p k))
        (useWire (j.castAdd 3)) := by
  let K := padComponents (Positions v)
  let Q := useKeyTrajectory split tr π h c t (fun k => K (p k))
  change K (K.symm (Q (useLiveSlots.symm (.inl j)))) = Q (useWire (j.castAdd 3))
  rw [K.apply_symm_apply]
  rfl

theorem sum_useKeyTables {v : ℕ} {T : Type*} [AddCommMonoid T]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports)
    (F : (Fin 3 → Report v × Report v) → (cvqcPrivate7_ParkedUseSlots → Report v × Report v) → T) :
    (∑ p : UsePadSlot → Report v × Report v,
      F (useKeyTables split tr π h c t p).1 (useKeyTables split tr π h c t p).2) =
      ∑ live, ∑ parked, F live parked := by
  calc
    _ = ∑ p, F p.1 p.2 := Equiv.sum_comp (useKeyTables split tr π h c t) _
    _ = _ := Fintype.sum_prod_type _

private theorem cvqcPrivate7_foldKeyStages_away {A K : Type*}
    (updates : List (Equiv.Perm (A → K))) (initial : Equiv.Perm (A → K))
    (p : A → K) (s : A) (clear : ∀ E ∈ updates, ∀ q : A → K, E q s = q s) :
    (updates.foldl Equiv.trans initial) p s = initial p s := by
  induction updates generalizing initial with
  | nil => rfl
  | cons E rest ih =>
    simp only [List.foldl_cons, ih _ (fun F h => clear F (List.mem_cons_of_mem E h)),
      Equiv.trans_apply]
    exact clear E List.mem_cons_self (initial p)

private theorem cvqcPrivate7_unchangedAfterPrefix {A K : Type*} (updates : List (Equiv.Perm (A → K)))
    (n : ℕ) (p : A → K) (s : A)
    (clear : ∀ E ∈ updates.drop n, ∀ q : A → K, E q s = q s) :
    (updates.foldl Equiv.trans (Equiv.refl _)) p s =
      ((updates.take n).foldl Equiv.trans (Equiv.refl _)) p s := by
  conv_lhs => rw [← List.take_append_drop n updates, List.foldl_append]
  exact cvqcPrivate7_foldKeyStages_away _ _ p s clear

/-- A Hadamard's parked incoming pad is never used or changed by any later gate. -/
theorem useKeyTrajectory_hParked {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports)
    (p : UsePadSlot → Pad (Positions v)) (g : Fin 4) :
    useKeyTrajectory split tr π h c t p (useHadamardEndpoint g) =
      (((useKeyStages split tr π h c t).take (![3,5,7,13] g)).foldl Equiv.trans (Equiv.refl _))
        p (useHadamardEndpoint g) := by
  apply cvqcPrivate7_unchangedAfterPrefix
  intro E hE q
  fin_cases g <;> simp [useKeyStages, List.drop] at hE
  · rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | apply useCNOTKeys_away <;> decide
      | apply useHKeys_away <;> decide
      | apply usePauliKeys_away <;> decide
      | apply useControlledCNOTKeys_away <;> decide
  · rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | apply useHKeys_away <;> decide
      | apply usePauliKeys_away <;> decide
      | apply useControlledCNOTKeys_away <;> decide
  · rcases hE with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | apply useHKeys_away <;> decide
      | apply usePauliKeys_away <;> decide
      | apply useControlledCNOTKeys_away <;> decide

/-- Parked endpoints of a controlled CNOT, including those of the lower track,
are no longer touched by any later gate in the same use gadget. -/
theorem useKeyTrajectory_controlledParked {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports)
    (p : UsePadSlot → Pad (Positions v)) (g : Fin 3) (j : Fin 4) :
    useKeyTrajectory split tr π h c t p (useControlledEndpoint g j) =
      (((useKeyStages split tr π h c t).take (![6,9,11] g)).foldl Equiv.trans (Equiv.refl _))
        p (useControlledEndpoint g j) := by
  apply cvqcPrivate7_unchangedAfterPrefix
  intro E hE q
  fin_cases g <;> simp [useKeyStages, List.drop] at hE
  · rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | apply useHKeys_away <;> decide +revert
      | apply usePauliKeys_away <;> decide +revert
      | apply useControlledCNOTKeys_away <;> decide +revert
  · rcases hE with rfl | rfl | rfl | rfl
    all_goals
      first
      | apply useHKeys_away <;> decide +revert
      | apply usePauliKeys_away <;> decide +revert
      | apply useControlledCNOTKeys_away <;> decide +revert
  · rcases hE with rfl | rfl
    all_goals
      first
      | apply useHKeys_away <;> decide +revert
      | apply usePauliKeys_away ; decide +revert

/-- The parked Hadamard key is exactly the incoming key at that position of the
original chronological circuit, before the corresponding Bell readout. -/
theorem useKeyTrajectory_hChronologicalConsumed {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports)
    (p : UsePadSlot → Pad (Positions v)) (g : Fin 4) :
    useKeyTrajectory split tr π h c t p (useHadamardEndpoint g) =
      (((useKeyStages split tr π h c t).take (![2,4,6,12] g)).foldl Equiv.trans (Equiv.refl _))
        p (useWire (![5,1,1,2] g)) := by
  rw [useKeyTrajectory_hParked]
  fin_cases g <;> simp [useKeyStages, List.take, useHKeys_consumed]

/-- The two parked upper keys are exactly the two incoming data keys at the
corresponding chronological controlled-CNOT call. -/
theorem useKeyTrajectory_controlledChronologicalConsumed {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel)
    (c : Fin 3 → Fin 8 → BellLabel) (t : Reports) (p : UsePadSlot → Pad (Positions v))
    (g : Fin 3) :
    let before := (((useKeyStages split tr π h c t).take (![5,8,10] g)).foldl Equiv.trans (Equiv.refl _)) p
    (useKeyTrajectory split tr π h c t p (useControlledEndpoint g (tr.symm (false,0))),
      useKeyTrajectory split tr π h c t p (useControlledEndpoint g (tr.symm (false,1)))) =
      (before (useWire (![0,0,1] g)), before (useWire (![1,2,2] g))) := by
  dsimp only
  rw [useKeyTrajectory_controlledParked, useKeyTrajectory_controlledParked]
  fin_cases g <;> (simp [useKeyStages, List.take, -Prod.mk.injEq]; apply useControlledCNOTKeys_consumed; decide)

/-- The three direct X/Z/Z readouts take exactly the parked data keys at the
end of the preparation Clifford prefix, in measurement order. -/
theorem useKeyTrajectory_directChronologicalConsumed {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel)
    (c : Fin 3 → Fin 8 → BellLabel) (t : Reports) (p : UsePadSlot → Pad (Positions v))
    (j : Fin 3) :
    useKeyTrajectory split tr π h c t p (useWire (Fin.natAdd 3 j.rev)) =
      (((useKeyStages split tr π h c t).take 4).foldl Equiv.trans (Equiv.refl _))
        p (useWire (Fin.natAdd 3 j.rev)) := by
  apply cvqcPrivate7_unchangedAfterPrefix
  intro E hE q
  simp [useKeyStages, List.drop] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | apply useHKeys_away <;> decide +revert
    | apply usePauliKeys_away <;> decide +revert
    | apply useControlledCNOTKeys_away <;> decide +revert

private def cvqcPrivate7_splitCoordinatePads {I L D : Type*} : (I → L × D) ≃ (I → L) × (I → D) where
  toFun x := (fun j => (x j).1, fun j => (x j).2)
  invFun x j := (x.1 j,x.2 j)
  left_inv x := funext fun j => Prod.eta (x j)
  right_inv _ := rfl

/-- Apply the exact pad-table permutation jointly at all fourteen injection
coordinates, for any fixed original raw report and matching decoded history. -/
noncomputable def useLayerKeyTables {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 14 → Fin 4 → BellLabel) (c : Fin 14 → Fin 3 → Fin 8 → BellLabel)
    (t : Fin 14 → Reports) :
    (Fin 14 → UsePadSlot → Report v × Report v) ≃
      (Fin 14 → Fin 3 → Report v × Report v) × (Fin 14 → cvqcPrivate7_ParkedUseSlots → Report v × Report v) :=
  (Equiv.piCongrRight fun j => useKeyTables split tr π (h j) (c j) (t j)).trans cvqcPrivate7_splitCoordinatePads

/-- The global average over the original physical pad table separates into independent
live keys and parked keys. The tested quantity may use all coordinates jointly. -/
theorem sum_useLayerKeyTables {v : ℕ} {T : Type*} [AddCommMonoid T]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports)
    (F : (Fin 14 → Fin 3 → Report v × Report v) →
      (Fin 14 → cvqcPrivate7_ParkedUseSlots → Report v × Report v) → T) :
    (∑ p : Fin 14 → UsePadSlot → Report v × Report v,
      F (useLayerKeyTables split tr π h c t p).1 (useLayerKeyTables split tr π h c t p).2) =
      ∑ live, ∑ parked, F live parked := by
  calc
    _ = ∑ p, F p.1 p.2 := Equiv.sum_comp (useLayerKeyTables split tr π h c t) _
    _ = _ := Fintype.sum_prod_type _

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseHonestChronology


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode

/-- The measurements in the injection figure, in chronologically decoded
order X on c, Z on b, and Z on a. -/
def useDecodedBit (reports : Reports) (i : Fin 3) : Bool :=
  ![reports.1, reports.2.1, reports.2.2] i

/-- Primitive actions of the literal six-wire injection schedule. Wires 0–2
start as the magic state, and wires 3–5 start as the input data. -/
inductive NativeUseInstruction
  | cnot (control target : Fin 6) (distinct : control ≠ target)
  | hadamard (wire : Fin 6) (resource : Fin 4)
  | measure (wire : Fin 6) (basis : MeasurementBasis) (report : Fin 3)
  | controlledCNOT (resource : Fin 3) (control target : Fin 6) (distinct : control ≠ target) (report : Fin 3)
  | pauli (wire : Fin 6) (x z : Bool) (report : Fin 3)

/-- The chronological instructions in Section 10's injection figure after
implementing the first controlled CZ by two mandatory H gates around a
controlled CNOT. The three reads stay in the order used by the verifier. -/
def nativeUseInstructions : List NativeUseInstruction :=
  [.cnot 0 3 (by decide), .cnot 1 4 (by decide), .hadamard 5 0, .cnot 5 2 (by decide),
   .measure 5 .x 0, .hadamard 1 1, .controlledCNOT 0 0 1 (by decide) 0, .hadamard 1 2,
   .pauli 2 false true 0, .measure 4 .z 1, .controlledCNOT 1 0 2 (by decide) 1, .pauli 1 true false 1,
   .measure 3 .z 2, .controlledCNOT 2 1 2 (by decide) 2, .pauli 0 true false 2, .hadamard 2 3]

/-- Every primitive uses the same verifier key operation as the chronological
physical replay. A direct read leaves the parked key in place. -/
def NativeUseInstruction.keyDelta {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (reports : Reports) :
    NativeUseInstruction → Option (Equiv.Perm (UsePadSlot → Pad (Positions v)))
  | .cnot i j distinct => some (useCNOTKeys i j distinct)
  | .hadamard i g => some (useHKeys π i g (h g))
  | .measure _ _ _ => none
  | .controlledCNOT g i j _ q => some (useControlledCNOTKeys split tr π g i j (useDecodedBit reports q) (c g))
  | .pauli i x z q => some (usePauliKeys π i (x && useDecodedBit reports q) (z && useDecodedBit reports q))

/-- The original report order and the key update sequence agree with the
checked verifier trajectory, including the three in-place Pauli corrections. -/
theorem nativeUseInstructions_keyStages {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (reports : Reports) :
    nativeUseInstructions.filterMap (NativeUseInstruction.keyDelta split tr π h c reports) =
      useKeyStages split tr π h c reports := by
  rfl

/-- The chronological logical branch retains the measured data as spectators
until each actual measurement. It runs the first correction before reading
the middle control and the second correction before reading the last. -/
noncomputable def nativeChronologicalUse {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) : ℂ :=
  let before := runLayered (beforeMeasurementCircuit ++ [[.h 5]]) (fun y =>
    ((magicState (y 0, y 1, y 2) * ψ (y 3, y 4, y 5) r : ℝ) : ℂ))
  let afterX (a b : Bool) := runLayered (xReportCircuit reports.1) (fun z =>
    before ![z 0, z 1, z 2, a, b, reports.1])
  let afterZb (a : Bool) := runLayered (middleReportCircuit reports.2.1) (afterX a reports.2.1)
  let afterZa := runLayered (lastReportCircuit reports.2.2) (afterZb reports.2.2)
  runLayered [[.h 2]] afterZa x

/-- Interleaving the actual X/Z/Z reads and the corrections has the same
subnormalized action as the selected CCZ branch. Arbitrary reference
amplitudes pass through each gate and read. -/
theorem nativeChronologicalUse_eq {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    nativeChronologicalUse reports ψ x r =
      ((branchScale * sign (x 0 && x 1 && x 2) * ψ (x 0, x 1, x 2) r : ℝ) : ℂ) := by
  have h := run_reported_injectionCircuit reports ψ x r
  unfold nativeChronologicalUse
  simp only [correctionCircuit, runLayered, List.foldl_append] at h ⊢
  exact h

private def cvqcPrivate8_magicWire (i : Fin 3) : Fin 6 := Fin.castLE (by decide) i

private def cvqcPrivate8_usePack (x : Qubits 3) (d : Bits) : Qubits 6 :=
  ![x 0, x 1, x 2, d.1, d.2.1, d.2.2]

private def cvqcPrivate8_useSlice (f : QState 6) (d : Bits) : QState 3 := fun x => f (cvqcPrivate8_usePack x d)

private theorem cvqcPrivate8_usePack_magic (x : Qubits 3) (d : Bits) (i : Fin 3) :
    cvqcPrivate8_usePack x d (cvqcPrivate8_magicWire i) = x i := by
  fin_cases i <;> rfl

private theorem cvqcPrivate8_usePack_update (x : Qubits 3) (d : Bits) (i : Fin 3) (b : Bool) :
    Function.update (cvqcPrivate8_usePack x d) (cvqcPrivate8_magicWire i) b = cvqcPrivate8_usePack (Function.update x i b) d := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

private def cvqcPrivate8_liftUseGate : Instr 3 → Instr 6
  | .h i => .h (cvqcPrivate8_magicWire i)
  | .s i => .s (cvqcPrivate8_magicWire i)
  | .t i => .t (cvqcPrivate8_magicWire i)
  | .x i => .x (cvqcPrivate8_magicWire i)
  | .cnot i j h => .cnot (cvqcPrivate8_magicWire i) (cvqcPrivate8_magicWire j) (fun he => h (Fin.ext (congrArg (fun k : Fin 6 => k.val) he)))

private theorem cvqcPrivate8_useSlice_apply1 (U : Matrix Bool Bool ℂ) (i : Fin 3) (f : QState 6) (d : Bits) :
    cvqcPrivate8_useSlice (apply1 U (cvqcPrivate8_magicWire i) f) d = apply1 U i (cvqcPrivate8_useSlice f d) := by
  funext x
  unfold cvqcPrivate8_useSlice apply1
  simp only [cvqcPrivate8_usePack_magic, cvqcPrivate8_usePack_update]

private theorem cvqcPrivate8_useSlice_gate (g : Instr 3) (f : QState 6) (d : Bits) :
    cvqcPrivate8_useSlice ((cvqcPrivate8_liftUseGate g).apply f) d = g.apply (cvqcPrivate8_useSlice f d) := by
  cases g <;> simp only [cvqcPrivate8_liftUseGate, Instr.apply, cvqcPrivate8_useSlice_apply1]
  funext x
  simp only [cvqcPrivate8_useSlice, cnotState, cvqcPrivate8_usePack_magic, cvqcPrivate8_usePack_update]

private theorem cvqcPrivate8_useSlice_layer (l : List (Instr 3)) (f : QState 6) (d : Bits) :
    cvqcPrivate8_useSlice (runLayer (l.map cvqcPrivate8_liftUseGate) f) d = runLayer l (cvqcPrivate8_useSlice f d) := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih =>
    change cvqcPrivate8_useSlice (runLayer (l.map cvqcPrivate8_liftUseGate) ((cvqcPrivate8_liftUseGate g).apply f)) d =
      runLayer l (g.apply (cvqcPrivate8_useSlice f d))
    rw [ih, cvqcPrivate8_useSlice_gate]

private def cvqcPrivate8_liftUseLayers (ls : Layered 3) : Layered 6 := ls.map (List.map cvqcPrivate8_liftUseGate)

private theorem cvqcPrivate8_useSlice_layers (ls : Layered 3) (f : QState 6) (d : Bits) :
    cvqcPrivate8_useSlice (runLayered (cvqcPrivate8_liftUseLayers ls) f) d = runLayered ls (cvqcPrivate8_useSlice f d) := by
  induction ls generalizing f with
  | nil => rfl
  | cons l ls ih =>
    change cvqcPrivate8_useSlice (runLayered (cvqcPrivate8_liftUseLayers ls) (runLayer (l.map cvqcPrivate8_liftUseGate) f)) d =
      runLayered ls (runLayer l (cvqcPrivate8_useSlice f d))
    rw [ih, cvqcPrivate8_useSlice_layer]

private def cvqcPrivate8_readUseBit (i : Fin 6) (b : Bool) (f : QState 6) : QState 6 :=
  fun s => if s i = b then f s else 0

private theorem cvqcPrivate8_useSlice_read (i : Fin 6) (b : Bool) (f : QState 6) (d : Bits)
    (h : ∀ x : Qubits 3, cvqcPrivate8_usePack x d i = b) :
    cvqcPrivate8_useSlice (cvqcPrivate8_readUseBit i b f) d = cvqcPrivate8_useSlice f d := by
  funext x
  simp only [cvqcPrivate8_useSlice, cvqcPrivate8_readUseBit, if_pos (h x)]

/-- A literal native six-wire instruction interpreter. It projects each
measurement at its own chronological position and leaves its wire parked. -/
noncomputable def NativeUseInstruction.apply (reports : Reports) : NativeUseInstruction → QState 6 → QState 6
  | .cnot i j h => Instr.apply (.cnot i j h)
  | .hadamard i _ => Instr.apply (.h i)
  | .measure i .x q => fun f => cvqcPrivate8_readUseBit i (useDecodedBit reports q) (Instr.apply (.h i) f)
  | .measure i .z q => cvqcPrivate8_readUseBit i (useDecodedBit reports q)
  | .controlledCNOT _ i j h q => if useDecodedBit reports q then Instr.apply (.cnot i j h) else id
  | .pauli i x z q => fun f =>
    let f := if x && useDecodedBit reports q then Instr.apply (.x i) f else f
    if z && useDecodedBit reports q then Instr.apply (.s i) (Instr.apply (.s i) f) else f

private theorem cvqcPrivate8_nativeUse_shape (reports : Reports) (f : QState 6) :
    nativeUseInstructions.foldl (fun g op => op.apply reports g) f =
      let before := runLayered (beforeMeasurementCircuit ++ [[.h 5]]) f
      let fx := runLayered (cvqcPrivate8_liftUseLayers (xReportCircuit reports.1)) (cvqcPrivate8_readUseBit 5 reports.1 before)
      let fy := runLayered (cvqcPrivate8_liftUseLayers (middleReportCircuit reports.2.1)) (cvqcPrivate8_readUseBit 4 reports.2.1 fx)
      let fz := runLayered (cvqcPrivate8_liftUseLayers (lastReportCircuit reports.2.2)) (cvqcPrivate8_readUseBit 3 reports.2.2 fy)
      runLayered (cvqcPrivate8_liftUseLayers [[.h 2]]) fz := by
  rcases reports with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [nativeUseInstructions, NativeUseInstruction.apply, useDecodedBit, beforeMeasurementCircuit,
      xReportCircuit, middleReportCircuit, lastReportCircuit, controlledCZCorrection, cvqcPrivate8_liftUseLayers, cvqcPrivate8_liftUseGate,
      runLayered, runLayer, cvqcPrivate8_magicWire]

/-- The exact native gate list and each actual measurement together realize
the chronological CCZ branch described above. -/
theorem nativeUseInstructions_apply {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    (nativeUseInstructions.foldl (fun g op => op.apply reports g) (fun y =>
      ((magicState (y 0, y 1, y 2) * ψ (y 3, y 4, y 5) r : ℝ) : ℂ)))
      (cvqcPrivate8_usePack x (reports.2.2,reports.2.1,reports.1)) = nativeChronologicalUse reports ψ x r := by
  rw [cvqcPrivate8_nativeUse_shape]
  let d : Bits := (reports.2.2,reports.2.1,reports.1)
  have h3 : ∀ y, cvqcPrivate8_usePack y d 3 = reports.2.2 := fun _ => rfl
  have h4 : ∀ y, cvqcPrivate8_usePack y d 4 = reports.2.1 := fun _ => rfl
  have h5 : ∀ y, cvqcPrivate8_usePack y d 5 = reports.1 := fun _ => rfl
  change cvqcPrivate8_useSlice (runLayered (cvqcPrivate8_liftUseLayers [[.h 2]]) _) d x = _
  rw [cvqcPrivate8_useSlice_layers, cvqcPrivate8_useSlice_layers, cvqcPrivate8_useSlice_read 3 _ _ d h3, cvqcPrivate8_useSlice_layers, cvqcPrivate8_useSlice_read 4 _ _ d h4,
    cvqcPrivate8_useSlice_layers, cvqcPrivate8_useSlice_read 5 _ _ d h5]
  rfl

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseOriginalPads


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose PauliBinary
open scoped Classical Matrix

/-- Physical pads consumed by a controlled-gate invocation that never become live
data keys. The lower inputs are the two prepared zero packets. -/
@[ext] structure ControlledUseAuxiliaryPads (K : Type*) where
  lowerInput : Fin 2 → K
  firstLeft : Fin 4 → K
  firstRight : Fin 4 → K
  secondLeft : Fin 4 → K
  deriving Fintype

/-- The first endpoints of the four H pairs and all controlled-gate auxiliary pads. -/
abbrev UseAuxiliaryPads (K : Type*) := (Fin 4 → K) × (Fin 3 → ControlledUseAuxiliaryPads K)

/-- The 59 original physical pads consumed by the four H, three controlled CNOT,
and three direct measurement calls, indexed in each prescribed readout order. -/
abbrev UseConsumedPads (K : Type*) :=
  (Fin 4 → K × K) × (Fin 3 → Fin 8 → K × K) × (Fin 3 → K)

private instance cvqcPrivate9_instFintypeUseConsumedPads {K : Type*} [Fintype K] : Fintype (UseConsumedPads K) :=
  inferInstanceAs (Fintype ((Fin 4 → K × K) × (Fin 3 → Fin 8 → K × K) × (Fin 3 → K)))

abbrev UseParkedSlot := Fin 3 ⊕ (Fin 4 ⊕ (Fin 3 × Fin 4))
abbrev UseDiscardedPads (K : Type*) := Fin 3 → Fin 2 → K

private def cvqcPrivate9_arrangeUseConsumed {K : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (p : (UseParkedSlot → K) × UseAuxiliaryPads K) :
    UseConsumedPads K × UseDiscardedPads K :=
  let h (g : Fin 4) := (p.1 (.inr (.inl g)), p.2.1 g)
  let c (g : Fin 3) (j : Fin 8) := match split j with
    | .inl k => (if (tr k).1 then (p.2.2 g).lowerInput (tr k).2 else p.1 (.inr (.inr (g,k))),
        (p.2.2 g).firstLeft k)
    | .inr k => ((p.2.2 g).firstRight k, (p.2.2 g).secondLeft k)
  ((h,c,fun j => p.1 (.inl j.rev)), fun g i => p.1 (.inr (.inr (g,tr.symm (true,i)))))

private def cvqcPrivate9_recoverUseConsumed {K : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (p : UseConsumedPads K × UseDiscardedPads K) :
    (UseParkedSlot → K) × UseAuxiliaryPads K :=
  let park (s : UseParkedSlot) := match s with
    | .inl j => p.1.2.2 j.rev
    | .inr (.inl g) => (p.1.1 g).1
    | .inr (.inr (g,k)) =>
      if (tr k).1 then p.2 g (tr k).2 else (p.1.2.1 g (split.symm (.inl k))).1
  (park, fun g => (p.1.1 g).2, fun g =>
    { lowerInput := fun i => (p.1.2.1 g (split.symm (.inl (tr.symm (true,i))))).1
      firstLeft := fun j => (p.1.2.1 g (split.symm (.inl j))).2
      firstRight := fun j => (p.1.2.1 g (split.symm (.inr j))).1
      secondLeft := fun j => (p.1.2.1 g (split.symm (.inr j))).2 })

/-- Reorder the original parked and auxiliary pads into the actual measurement
sequence plus the separately discarded lower-track output pads. -/
def useConsumedPadEquiv {K : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    ((UseParkedSlot → K) × UseAuxiliaryPads K) ≃ UseConsumedPads K × UseDiscardedPads K where
  toFun := cvqcPrivate9_arrangeUseConsumed split tr
  invFun := cvqcPrivate9_recoverUseConsumed split tr
  left_inv p := by
    apply Prod.ext
    · funext s
      rcases s with j | (k | ⟨g,k⟩)
      · simp [cvqcPrivate9_arrangeUseConsumed, cvqcPrivate9_recoverUseConsumed, Fin.rev_rev]
      · rfl
      · have aux (h : (tr k).1 = true) : tr.symm (true,(tr k).2) = k := by
          apply tr.injective
          simp [← h]
        cases he : (tr k).1 <;> simp [cvqcPrivate9_arrangeUseConsumed, cvqcPrivate9_recoverUseConsumed, he, aux]
    · apply Prod.ext
      · rfl
      · funext g
        apply ControlledUseAuxiliaryPads.ext <;> funext j <;>
          simp [cvqcPrivate9_arrangeUseConsumed, cvqcPrivate9_recoverUseConsumed]
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · funext g j
          cases he : split j with
          | inl k =>
            have aux (h : (tr k).1 = true) : tr.symm (true,(tr k).2) = k := by
              apply tr.injective
              simp [← h]
            have hf : split.symm (.inl k) = j := by simp [← he]
            cases hh : (tr k).1 <;>
              simp [cvqcPrivate9_arrangeUseConsumed, cvqcPrivate9_recoverUseConsumed, he, aux, hf, hh]
          | inr k =>
            have hf : split.symm (.inr k) = j := by simp [← he]
            simp [cvqcPrivate9_arrangeUseConsumed, cvqcPrivate9_recoverUseConsumed, he, hf]
        · funext j
          simp [cvqcPrivate9_arrangeUseConsumed, cvqcPrivate9_recoverUseConsumed, Fin.rev_rev]
    · funext g j
      simp [cvqcPrivate9_arrangeUseConsumed, cvqcPrivate9_recoverUseConsumed]

/-- The original physical input and fresh-pad table for one invocation. -/
abbrev OriginalUsePads (v : ℕ) :=
  (UsePadSlot → Report v × Report v) × UseAuxiliaryPads (Report v × Report v)

/-- At a fixed use report, the original pads bijectively yield the surviving data
pads, the complete ordered measured-pad table, and the independent discarded pads. -/
noncomputable def originalUsePadEquiv {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports) :
    OriginalUsePads v ≃
      (Fin 3 → Report v × Report v) ×
        UseConsumedPads (Report v × Report v) × UseDiscardedPads (Report v × Report v) :=
  ((useKeyTables split tr π h c t).prodCongr (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (useConsumedPadEquiv split tr)))

private def cvqcPrivate9_splitUsePadFamilies {I L C D : Type*} :
    (I → L × C × D) ≃ (I → L) × (I → C) × (I → D) where
  toFun x := (fun i => (x i).1, fun i => (x i).2.1, fun i => (x i).2.2)
  invFun x i := (x.1 i, x.2.1 i, x.2.2 i)
  left_inv x := funext fun i => Prod.ext rfl (Prod.eta (x i).2)
  right_inv _ := rfl

/-- Simultaneously reindex the independent original pad variables for all fourteen
uses, keeping the same raw selectors and each matched decoded record. -/
noncomputable def originalUseLayerPadEquiv {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 14 → Fin 4 → BellLabel) (c : Fin 14 → Fin 3 → Fin 8 → BellLabel)
    (t : Fin 14 → Reports) :
    (Fin 14 → OriginalUsePads v) ≃
      (Fin 14 → Fin 3 → Report v × Report v) ×
        (Fin 14 → UseConsumedPads (Report v × Report v)) ×
        (Fin 14 → UseDiscardedPads (Report v × Report v)) :=
  (Equiv.piCongrRight fun i => originalUsePadEquiv split tr π (h i) (c i) (t i)).trans cvqcPrivate9_splitUsePadFamilies

/-- Reindex the full original pad sum without changing its dependence on the raw report
or the untouched reference. Every consumed pad is now at its exact H, CNOT or direct
readout coordinate. The surviving and discarded pad families are independent. -/
theorem sum_originalUseLayerPads {v : ℕ} {T : Type*} [AddCommMonoid T]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports)
    (F : (Fin 14 → Fin 3 → Report v × Report v) →
      (Fin 14 → UseConsumedPads (Report v × Report v)) →
      (Fin 14 → UseDiscardedPads (Report v × Report v)) → T) :
    (∑ p : Fin 14 → OriginalUsePads v,
      let a := originalUseLayerPadEquiv split tr π h c t p
      F a.1 a.2.1 a.2.2) = ∑ live, ∑ consumed, ∑ discarded, F live consumed discarded := by
  rw [Equiv.sum_comp (originalUseLayerPadEquiv split tr π h c t) (fun a => F a.1 a.2.1 a.2.2)]
  simp only [Fintype.sum_prod_type]

private abbrev cvqcPrivate9_PhysicalPadComponents (v : ℕ) := Report v × Report v

/-- Change key coordinates to the measurement basis. For an X read, the Z
mask becomes the raw-record flip and the X mask remains its phase coordinate. -/
def useBasisPad (v : ℕ) (basis : MeasurementBasis) : Equiv.Perm (cvqcPrivate9_PhysicalPadComponents v) :=
  match basis with
  | .x => Equiv.prodComm _ _
  | .z => Equiv.refl _

theorem useBasisPad_flip (v : ℕ) (basis : MeasurementBasis) (p : cvqcPrivate9_PhysicalPadComponents v) :
    (useBasisPad v basis p).1 = basis.flipMask (padComponents (Positions v) p) := by
  cases basis <;> rfl

/-- Moving the original physical pad through its chosen measurement basis gives
the oriented pad on the unpadded amplitude and only a unit sign. This also holds
for each slice of an arbitrary entangled reference. -/
theorem useBasisPad_amplitude {Ref : Type*} (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (p : cvqcPrivate9_PhysicalPadComponents v)
    (ψ : Report v → Ref → ℂ) (raw : Report v) (r : Ref) :
    basis.amplitude (encrypt π (padComponents (Positions v) p) ψ) raw r =
      PauliBinary.sign (if basis = .x then p.1 ⬝ᵥ p.2 else 0) *
        encrypt π (padComponents (Positions v) (useBasisPad v basis p)) (basis.amplitude ψ) raw r := by
  cases basis
  · simp [MeasurementBasis.amplitude, useBasisPad]
  · simp only [MeasurementBasis.amplitude, fourier_encrypt, useBasisPad, rawXIndex, encrypt,
      rawZIndex, if_true, Equiv.prodComm_apply, padComponents, Equiv.coe_fn_mk]
    have h (a : ZMod 2) : a + a = 0 := (by decide : ∀ z : ZMod 2, z + z = 0) a
    have he : p.1 ⬝ᵥ p.2 + p.1 ⬝ᵥ (raw + p.2) = raw ⬝ᵥ p.1 := by
      rw [dotProduct_add, dotProduct_comm p.1 raw, add_left_comm, h, add_zero]
    rw [← mul_assoc, ← sign_add]
    change _ = PauliBinary.sign (p.1 ⬝ᵥ p.2 + p.1 ⬝ᵥ (raw + p.2)) *
      fourier ψ ((raw + p.2) ∘ π) r
    rw [he]

/-- First propagate both pads through the prescribed Bell CNOT, then put the
control's readout in the X basis and the target's readout in the Z basis. -/
def useBellMeasuredPad (v : ℕ) : Equiv.Perm (cvqcPrivate9_PhysicalPadComponents v × cvqcPrivate9_PhysicalPadComponents v) :=
  let P := (padComponents (Positions v)).prodCongr (padComponents (Positions v))
  (P.trans ((cnotPadEquiv (Positions v)).trans P.symm)).trans
    ((useBasisPad v .x).prodCongr (useBasisPad v .z))

theorem useBellMeasuredPad_flips (v : ℕ) (p q : cvqcPrivate9_PhysicalPadComponents v) :
    let updated := cnotPadUpdate (padComponents (Positions v) p) (padComponents (Positions v) q)
    (useBellMeasuredPad v (p,q)).1.1 = updated.1.z ∧
      (useBellMeasuredPad v (p,q)).2.1 = updated.2.x := by
  exact ⟨rfl,rfl⟩

/-- The exact affine change from the original consumed pad table to the basis
coordinates needed by the twirl. The direct readouts are in X/Z/Z order. -/
def useConsumedMeasurementBasis (v : ℕ) : Equiv.Perm (UseConsumedPads (cvqcPrivate9_PhysicalPadComponents v)) :=
  (Equiv.piCongrRight fun _ : Fin 4 => useBellMeasuredPad v).prodCongr
    ((Equiv.piCongrRight fun _ : Fin 3 =>
      Equiv.piCongrRight fun _ : Fin 8 => useBellMeasuredPad v).prodCongr
      (Equiv.piCongrRight fun j : Fin 3 => useBasisPad v (if j = 0 then .x else .z)))

/-- A stage-by-stage change of basis on all consumed pads leaves the exact
global original pad sum unchanged. -/
theorem sum_useConsumedMeasurementBasis {v : ℕ} {T : Type*} [AddCommMonoid T]
    (F : (Fin 14 → UseConsumedPads (cvqcPrivate9_PhysicalPadComponents v)) → T) :
    (∑ p : Fin 14 → UseConsumedPads (cvqcPrivate9_PhysicalPadComponents v),
      F (fun i => useConsumedMeasurementBasis v (p i))) = ∑ p, F p :=
  Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin 14 => useConsumedMeasurementBasis v) F

/-- The original key sum also gives the joint product of consumed keys in their
measurement bases, with the live and discarded output keys held fixed. -/
theorem sum_originalUseLayerMeasuredPads {v : ℕ} {T : Type*} [AddCommMonoid T]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports)
    (F : (Fin 14 → Fin 3 → cvqcPrivate9_PhysicalPadComponents v) →
      (Fin 14 → UseConsumedPads (cvqcPrivate9_PhysicalPadComponents v)) →
      (Fin 14 → UseDiscardedPads (cvqcPrivate9_PhysicalPadComponents v)) → T) :
    (∑ p : Fin 14 → OriginalUsePads v,
      let a := originalUseLayerPadEquiv split tr π h c t p
      F a.1 (fun i => useConsumedMeasurementBasis v (a.2.1 i)) a.2.2) =
    ∑ live, ∑ consumed, ∑ discarded, F live consumed discarded := by
  let G live (consumed : Fin 14 → UseConsumedPads (cvqcPrivate9_PhysicalPadComponents v)) discarded :=
    F live (fun i => useConsumedMeasurementBasis v (consumed i)) discarded
  refine (sum_originalUseLayerPads split tr π h c t G).trans ?_
  apply Finset.sum_congr rfl
  intro live _
  exact sum_useConsumedMeasurementBasis (fun consumed => ∑ discarded, F live consumed discarded)

/-- The normalized average over original keys is exactly the product average
over the final live, chronological measured, and discarded key families. -/
theorem average_originalUseLayerPads {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports)
    (F : (Fin 14 → Fin 3 → cvqcPrivate9_PhysicalPadComponents v) →
      (Fin 14 → UseConsumedPads (cvqcPrivate9_PhysicalPadComponents v)) →
      (Fin 14 → UseDiscardedPads (cvqcPrivate9_PhysicalPadComponents v)) → ℂ) :
    (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ *
      (∑ p : Fin 14 → OriginalUsePads v,
        let a := originalUseLayerPadEquiv split tr π h c t p
        F a.1 a.2.1 a.2.2) =
    (Fintype.card (Fin 14 → Fin 3 → cvqcPrivate9_PhysicalPadComponents v) : ℂ)⁻¹ *
      (Fintype.card (Fin 14 → UseConsumedPads (cvqcPrivate9_PhysicalPadComponents v)) : ℂ)⁻¹ *
      (Fintype.card (Fin 14 → UseDiscardedPads (cvqcPrivate9_PhysicalPadComponents v)) : ℂ)⁻¹ *
      (∑ live, ∑ consumed, ∑ discarded, F live consumed discarded) := by
  rw [sum_originalUseLayerPads split tr π h c t F,
    Fintype.card_congr (originalUseLayerPadEquiv split tr π h c t)]
  simp only [Fintype.card_prod, Nat.cast_mul, mul_inv_rev]
  ring

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPhysicalHonestControlled


set_option autoImplicit false

namespace QSampVerif.GardenHose

open QAlgorithms TrapCode PauliBinary
open scoped Matrix Classical

private theorem cvqcPrivate10_controlledHonestBellAmplitude {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (p q : Fin N → Pad (Positions v))
    (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (f : BinaryWord (Fin m) × BinaryWord (Fin m) → BinaryWord (Fin m) × BinaryWord (Fin m))
    (θ : BinaryWord (Fin m) × BinaryWord (Fin m) → ℂ)
    (hc : ∀ (p : BinaryWord (Fin m) × BinaryWord (Fin m))
       (φ : BinaryWord (Fin m) → Ref → ℂ) a t,
      trackGate E (frame p φ) a t = θ p * frame (f p) (trackGate E φ) a t)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ)
    (raw : Fin N → BellRecord v) (b : Fin N → BellLabel)
    (hb : decodeBellPairs v N π p q raw = some b)
    (w : Fin n → Report v) (r : Ref) :
    measureRawPairs v N (encodeBellPairs v N π p q
      (controlledBellInput split tr π k c E ψ χ)) raw (w,r) =
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let α := gadgetOutputFrames f c i j
      let s := (∏ z, bellScale v (p z) (q z) (raw z)) *
        (plusTrapScale (Fin m) ^ 8 * gadgetFramePhase f θ c i j) *
        outputKeyPhase tr π k α.2
      s * encodeTracks tr v π (updateOutputKeys tr π k α)
        (idealControlledGadget c E ψ χ) w r := by
  rw [parallelEncryptedBell_branch v N π p q _ raw b hb]
  unfold controlledBellInput
  rw [logicalBellPairs_encodeTracks]
  have he : (fun z (t : Ref) => logicalBellPairs N
      (fun u s => gadgetInputs split tr c E (tensorTracks ψ χ) u (z,s)) b t) =
      measureGadget c E (layerReports tr (splitLayerLabels split b).1)
        (layerReports tr (splitLayerLabels split b).2) (tensorTracks ψ χ) := by
    funext z t
    exact logicalBellPairs_gadgetInputs split tr c E (tensorTracks ψ χ) b z t
  rw [he]
  dsimp only
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames f c i j
  let β := gadgetFramePhase f θ c i j
  let σ := plusTrapScale (Fin m) ^ 8
  let φ := idealControlledGadget c E ψ χ
  have hG : measureGadget c E i j (tensorTracks ψ χ) = fun z t =>
      (σ * β) * teleportFrame α φ z t := by
    funext z t
    exact measureGadget_outputFrames c E f θ hc i j ψ χ z t
  change _ * encodeTracks tr v π k (measureGadget c E i j (tensorTracks ψ χ)) w r = _
  rw [hG, encodeTracks_scale, encodeTracks_teleportFrame]
  simp only [mul_assoc]
  rfl

/-- The fixed-key amplitude of one raw controlled-CNOT branch, including the
basis word used for the discarded encrypted lower output. -/
noncomputable def controlledCNOTRawScalar {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (k : Fin 4 → Pad (Positions v)) (c : Bool) (raw : Fin 8 → BellRecord v)
    (b : Fin 8 → BellLabel) (down : Fin 2 → Report v) : ℂ :=
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames cnotFrameUpdate c i j
  (∏ z, bellScale v (p z) (q z) (raw z)) *
    (plusTrapScale (Fin 2) ^ 8 * gadgetFramePhase cnotFrameUpdate (fun _ => 1) c i j) *
    outputKeyPhase tr π k α.2 *
    encodeSingleTrack v π (trackKeys tr (updateOutputKeys tr π k α) true)
      (fun z (_ : Unit) => cnotLowerTrack z) down ()

/-- Either branch of the controlled gadget preserves its independent zero lower track. -/
theorem controlledCNOT_keepsLower {R : Type*} :
    trackGate bundleCNOT (fun z (_ : R) => cnotLowerTrack z) = fun z _ => cnotLowerTrack z := by
  funext z r
  have h : ∀ z : BinaryWord (Fin 2), bundleCNOTWord z = 0 ↔ z = 0 := by decide
  simp only [trackGate_bundleCNOT, cnotLowerTrack, h]

private theorem cvqcPrivate10_encodeConstantTrack_reference {R : Type*} {m v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : Fin m → Pad (Positions v))
    (χ : BinaryWord (Fin m) → ℂ) (down : Fin m → Report v) (r : R) :
    encodeSingleTrack v π k (fun z (_ : R) => χ z) down r =
      encodeSingleTrack v π k (fun z (_ : Unit) => χ z) down () := rfl

/-- For each accepted raw report and each fixed original incoming pad, the
physical controlled-CNOT output is the selected logical gate encrypted under
the actual upper key, times one input-independent amplitude. -/
theorem controlledCNOTHonestRawAmplitude {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (k : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : BinaryWord (Fin 2) → Ref → ℂ) (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel)
    (hb : decodeBellPairs v 8 π p q raw = some b)
    (up down : Fin 2 → Report v) (r : Ref) :
    measureRawPairs v 8 (encodeBellPairs v 8 π p q
      (controlledBellInput split tr π k c bundleCNOT ψ (fun z _ => cnotLowerTrack z)))
      raw (joinCipherTracks tr up down,r) =
    controlledCNOTRawScalar split tr π p q k c raw b down *
      (let i := layerReports tr (splitLayerLabels split b).1
       let j := layerReports tr (splitLayerLabels split b).2
       let α := gadgetOutputFrames cnotFrameUpdate c i j
       encodeSingleTrack v π (trackKeys tr (updateOutputKeys tr π k α) false)
         (if c then trackGate bundleCNOT ψ else ψ) up r) := by
  rw [cvqcPrivate10_controlledHonestBellAmplitude split tr π p q k c bundleCNOT cnotFrameUpdate (fun _ => 1)
    (fun p φ a t => by simpa only [one_mul] using bundleCNOT_frame p φ a t) _ _ raw b hb]
  simp only [controlledCNOTRawScalar, idealControlledGadget, controlledCNOT_keepsLower]
  cases c <;> simp only [if_true, Bool.false_eq_true, if_false, encodeTracks_tensor, cvqcPrivate10_encodeConstantTrack_reference] <;> ring

/-- At fixed original keys, a decoded controlled-CNOT Bell table has exactly
its logical report weight after summing the raw reports and the lower output. -/
theorem controlledCNOTRawScalar_label_weight {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (k : Fin 4 → Pad (Positions v)) (c : Bool) (b : Fin 8 → BellLabel) :
    (∑ raw ∈ Finset.univ.filter (fun raw => decodeBellPairs v 8 π p q raw = some b),
      ∑ down : Fin 2 → Report v, ‖controlledCNOTRawScalar split tr π p q k c raw b down‖ ^ 2) =
        ‖plusTrapScale (Fin 2) ^ 8‖ ^ 2 := by
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames cnotFrameUpdate c i j
  let β := gadgetFramePhase cnotFrameUpdate (fun _ => 1) c i j
  let η := outputKeyPhase tr π k α.2
  let σ := plusTrapScale (Fin 2) ^ 8
  let L (down : Fin 2 → Report v) :=
    encodeSingleTrack v π (trackKeys tr (updateOutputKeys tr π k α) true)
      (fun z (_ : Unit) => cnotLowerTrack z) down ()
  have unitNorm (a : ℂ) (ha : a * star a = 1) : ‖a‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_one, ← Complex.normSq_eq_norm_sq, Complex.star_def,
      Complex.mul_conj] using ha
  have hβ : ‖β‖ ^ 2 = 1 := unitNorm β
    (gadgetFramePhase_unit cnotFrameUpdate (fun _ => 1) (fun _ => by simp) c i j)
  have hη : ‖η‖ ^ 2 = 1 := unitNorm η (outputKeyPhase_unit tr π k α.2)
  have hL : (∑ down, ‖L down‖ ^ 2) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    change (∑ down, L down * star (L down)) = 1
    unfold L
    rw [encodeSingleTrack_weight]
    simp only [cnotLowerTrack, apply_ite (star : ℂ → ℂ), star_zero, star_one, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hInner (raw : Fin 8 → BellRecord v) :
      (∑ down, ‖controlledCNOTRawScalar split tr π p q k c raw b down‖ ^ 2) =
        ‖σ‖ ^ 2 * ‖∏ z, bellScale v (p z) (q z) (raw z)‖ ^ 2 := by
    change (∑ down, ‖(∏ z, bellScale v (p z) (q z) (raw z)) * (σ * β) * η * L down‖ ^ 2) = _
    simp only [norm_mul, mul_pow, hβ, hη, mul_one]
    rw [← Finset.mul_sum, hL, mul_one, mul_comm]
  simp only [hInner, ← Finset.mul_sum]
  rw [Finset.sum_filter, ← reportWeight_eq_sum_ite, reportWeight_parallelBellScale, mul_one]

/-- The accepted raw Bell records and the discarded lower output together
carry total Born weight one for every fixed incoming key. -/
theorem controlledCNOTRawScalar_total_weight {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (k : Fin 4 → Pad (Positions v)) (c : Bool) :
    (∑ raw : Fin 8 → BellRecord v, ∑ down : Fin 2 → Report v,
      ‖(decodeBellPairs v 8 π p q raw).elim 0
        (fun b => controlledCNOTRawScalar split tr π p q k c raw b down)‖ ^ 2) = 1 := by
  let D := decodeBellPairs v 8 π p q
  let S := controlledCNOTRawScalar split tr π p q k c
  have hDecode (raw : Fin 8 → BellRecord v) :
      (∑ down : Fin 2 → Report v, ‖(D raw).elim 0 (fun b => S raw b down)‖ ^ 2) =
        ∑ b : Fin 8 → BellLabel, if D raw = some b then ∑ down, ‖S raw b down‖ ^ 2 else 0 := by
    cases h : D raw with
    | none => simp
    | some b => simp
  change (∑ raw, ∑ down : Fin 2 → Report v, ‖(D raw).elim 0 (fun b => S raw b down)‖ ^ 2) = 1
  rw [Finset.sum_congr rfl (fun raw _ => hDecode raw), Finset.sum_comm]
  simp only [← Finset.sum_filter]
  change (∑ b : Fin 8 → BellLabel,
    ∑ raw ∈ Finset.univ.filter (fun raw => decodeBellPairs v 8 π p q raw = some b),
      ∑ down : Fin 2 → Report v, ‖controlledCNOTRawScalar split tr π p q k c raw b down‖ ^ 2) = 1
  simp only [controlledCNOTRawScalar_label_weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hσ : plusTrapScale (Fin 2) = (2 : ℂ)⁻¹ := by
    unfold plusTrapScale
    rw [Fintype.card_fin, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hσ]
  norm_num [BellLabel, Fintype.card_fun, Fintype.card_prod, norm_inv, norm_pow, Complex.norm_ofNat]

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseHonestVerifier


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode

abbrev NativeUseKeys (v : ℕ) := UsePadSlot → Pad (Positions v)

/-- The first and second packets in each of the two physical Bell layers.
The active upper input keys come from the current verifier state. The lower
input and the unused halves of the Bell pairs come from the selected resource. -/
def nativeControlledReadKeys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (aux : ControlledUseAuxiliaryPads (Pad (Positions v))) (k : NativeUseKeys v) (a b : Fin 6) :
    (Fin 8 → Pad (Positions v)) × (Fin 8 → Pad (Positions v)) :=
  ((fun i => match split i with
    | .inl j => if (tr j).1 then aux.lowerInput (tr j).2 else k (useWire (![a,b] (tr j).2))
    | .inr j => aux.firstRight j),
  (fun i => match split i with
    | .inl j => aux.firstLeft j
    | .inr j => aux.secondLeft j))

/-- Decode an original controlled-CNOT report using all sixteen actual packets
in measurement order. The internally discarded lower words do not enter. -/
noncomputable def decodeNativeControlledCNOT {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : ControlledUseAuxiliaryPads (Pad (Positions v))) (k : NativeUseKeys v) (a b : Fin 6)
    (raw : Fin 8 → BellRecord v) : Option (Fin 8 → BellLabel) :=
  let p := nativeControlledReadKeys split tr aux k a b
  decodeBellPairs v 8 π p.1 p.2 raw

/-- Follow the actual Figure 10 report order with fixed original input keys and
selected resource-key tables. Each read removes the pad it encounters, applies
both strict trap and code checks, then updates the keys used by later rounds. -/
noncomputable def decodeNativeUse {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v) (raw : UseRawRecord v) :
    Option UseDecodedRecord := do
  let k2 := useCNOTKeys 1 4 (by decide) (useCNOTKeys 0 3 (by decide) initial)
  let h0 ← decodeBell v π (k2 (useWire 5)) (aux.1 0) (raw.1 0)
  let k3 := useHKeys π 5 0 h0 k2
  let k4 := useCNOTKeys 5 2 (by decide) k3
  let u ← decodeRawX (strictDecX (Steane.checks v)) π (k4 (useWire 5)) (raw.2.2 0)
  let h1 ← decodeBell v π (k4 (useWire 1)) (aux.1 1) (raw.1 1)
  let k5 := useHKeys π 1 1 h1 k4
  let c0 ← decodeNativeControlledCNOT split tr π (aux.2 0) k5 0 1 (raw.2.1 0)
  let k6 := useControlledCNOTKeys split tr π 0 0 1 u c0 k5
  let h2 ← decodeBell v π (k6 (useWire 1)) (aux.1 2) (raw.1 2)
  let k7 := useHKeys π 1 2 h2 k6
  let k8 := usePauliKeys π 2 false u k7
  let wB ← decodeRawZ (strictDecZ (Steane.checks v)) π (k8 (useWire 4)) (raw.2.2 1)
  let c1 ← decodeNativeControlledCNOT split tr π (aux.2 1) k8 0 2 (raw.2.1 1)
  let k9 := useControlledCNOTKeys split tr π 1 0 2 wB c1 k8
  let k10 := usePauliKeys π 1 wB false k9
  let wA ← decodeRawZ (strictDecZ (Steane.checks v)) π (k10 (useWire 3)) (raw.2.2 2)
  let c2 ← decodeNativeControlledCNOT split tr π (aux.2 2) k10 1 2 (raw.2.1 2)
  let k11 := useControlledCNOTKeys split tr π 2 1 2 wA c2 k10
  let k12 := usePauliKeys π 0 wA false k11
  let h3 ← decodeBell v π (k12 (useWire 2)) (aux.1 3) (raw.1 3)
  return (![h0,h1,h2,h3], ![c0,c1,c2], (u,wB,wA))

/-- The exact survivor-key update after all original reads, in the original
logical data order. The returned three keys index only genuine output wires. -/
noncomputable def updateNativeUseKeys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v) (raw : UseRawRecord v) :
    Option (Fin 3 → Pad (Positions v)) :=
  (decodeNativeUse split tr π aux initial raw).map (fun b i =>
    useKeyTrajectory split tr π b.1 b.2.1 b.2.2 initial (useWire (Fin.castLE (by decide) i)))

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseHonestWeight


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose
open scoped Matrix

/-- A chronological branch includes one internal lower-track basis label for
each controlled CNOT. Deterministic instructions add no data. -/
abbrev UseInstructionBranch (v : ℕ) : NativeUseInstruction → Type
  | .cnot _ _ _ | .pauli _ _ _ _ => Unit
  | .hadamard _ _ => BellRecord v
  | .measure _ _ _ => Report v
  | .controlledCNOT _ _ _ _ _ => (Fin 8 → BellRecord v) × (Fin 2 → Report v)

noncomputable instance {v : ℕ} (op : NativeUseInstruction) : Fintype (UseInstructionBranch v op) := by
  cases op <;> infer_instance

/-- One exact report coefficient and current verifier key. Direct readouts
are filtered to one specified logical triple; each such application's raw
weight sums to one, while the logical CCZ branch itself supplies its weight. -/
noncomputable def NativeUseInstruction.branchFactor {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) :
    (op : NativeUseInstruction) → NativeUseKeys v → UseInstructionBranch v op →
      Option (NativeUseKeys v × ℂ)
  | .cnot i j h, key, _ => some (useCNOTKeys i j h key,1)
  | .hadamard i g, key, raw =>
    (decodeBell v π (key (useWire i)) (aux.1 g) raw).map fun b =>
      (useHKeys π i g b key, authenticatedHadamardCoeff v π (key (useWire i))
        (aux.1 g) (key (useHadamardEndpoint g)) raw b)
  | .measure i .x j, key, raw =>
    if decodeRawX (strictDecX (Steane.checks v)) π (key (useWire i)) raw = some (useDecodedBit reports j)
    then some (key, xBranchScale v (key (useWire i)) raw) else none
  | .measure i .z j, key, raw =>
    if decodeRawZ (strictDecZ (Steane.checks v)) π (key (useWire i)) raw = some (useDecodedBit reports j)
    then some (key, zBranchScale v (key (useWire i)) raw) else none
  | .controlledCNOT g i j _ label, key, raw =>
    let pq := nativeControlledReadKeys split tr (aux.2 g) key i j
    let out := fun a => key (useControlledEndpoint g a)
    let c := useDecodedBit reports label
    (decodeBellPairs v 8 π pq.1 pq.2 raw.1).map fun b =>
      (useControlledCNOTKeys split tr π g i j c b key,
        controlledCNOTRawScalar split tr π pq.1 pq.2 out c raw.1 b raw.2)
  | .pauli i x z label, key, _ =>
    let x' := x && useDecodedBit reports label
    let z' := z && useDecodedBit reports label
    some (usePauliKeys π i x' z' key, PauliBinary.sign ((key (useWire i)).z ⬝ᵥ logicalPhysicalMask π x'))

noncomputable def useFactorWeight {K : Type*} (trace : Option (K × ℂ)) : ℝ :=
  trace.elim 0 (fun t => ‖t.2‖ ^ 2)

private theorem cvqcPrivate12_useSign_norm (b : ZMod 2) : ‖PauliBinary.sign b‖ = 1 := by
  by_cases h : b = 0 <;> simp [PauliBinary.sign,h]

/-- Every physical subroutine has total raw weight one for its current keys.
For a prescribed direct X/Z label, the corresponding fixed-label physical
read coefficients also have total weight one. -/
theorem NativeUseInstruction.branchFactor_sum {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    (op : NativeUseInstruction) (key : NativeUseKeys v) :
    (∑ raw, useFactorWeight (op.branchFactor split tr π aux reports key raw)) = 1 := by
  classical
  cases op with
  | cnot i j h => simp [NativeUseInstruction.branchFactor,useFactorWeight]
  | pauli i x z q => simp [NativeUseInstruction.branchFactor,useFactorWeight,cvqcPrivate12_useSign_norm]
  | hadamard i g =>
    let hx := key (useWire i)
    let ha := aux.1 g
    let hb := key (useHadamardEndpoint g)
    have he (raw : BellRecord v) :
        useFactorWeight ((NativeUseInstruction.hadamard i g).branchFactor split tr π aux reports key raw) =
          ‖authenticatedHadamardScale v π hx ha hb raw‖ ^ 2 := by
      unfold NativeUseInstruction.branchFactor authenticatedHadamardScale useFactorWeight
      change ((decodeBell v π hx ha raw).map (fun b => (_,authenticatedHadamardCoeff v π hx ha hb raw b))).elim 0
        (fun t => ‖t.2‖ ^ 2) = _
      cases decodeBell v π hx ha raw <;> simp
    exact (Finset.sum_congr rfl fun raw _ => he raw).trans (authenticatedHadamardScale_weight v π hx ha hb)
  | measure i basis q =>
    let p := key (useWire i)
    let b := useDecodedBit reports q
    cases basis with
    | x =>
      let dec := decodeRawX (strictDecX (Steane.checks v)) π p
      let scale := xBranchScale v p
      have hh := xBranchScale_weight v π p b
      rw [reportWeight_eq_sum_ite] at hh
      refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans hh
      change useFactorWeight (if dec raw = some b then some (key, scale raw) else none) =
        if dec raw = some b then ‖scale raw‖ ^ 2 else 0
      by_cases he : dec raw = some b <;> simp [he, useFactorWeight]
    | z =>
      let dec := decodeRawZ (strictDecZ (Steane.checks v)) π p
      let scale := zBranchScale v p
      have hh := zBranchScale_weight v π p b
      rw [reportWeight_eq_sum_ite] at hh
      refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans hh
      change useFactorWeight (if dec raw = some b then some (key, scale raw) else none) =
        if dec raw = some b then ‖scale raw‖ ^ 2 else 0
      by_cases he : dec raw = some b <;> simp [he, useFactorWeight]
  | controlledCNOT g i j h q =>
    let pq := nativeControlledReadKeys split tr (aux.2 g) key i j
    let out := fun a => key (useControlledEndpoint g a)
    let c := useDecodedBit reports q
    rw [show (∑ raw, useFactorWeight ((NativeUseInstruction.controlledCNOT g i j h q).branchFactor
      split tr π aux reports key raw)) =
        ∑ raw : (Fin 8 → BellRecord v) × (Fin 2 → Report v),
          ‖(decodeBellPairs v 8 π pq.1 pq.2 raw.1).elim 0
            (fun b => controlledCNOTRawScalar split tr π pq.1 pq.2 out c raw.1 b raw.2)‖ ^ 2 from
      Finset.sum_congr rfl (fun raw _ => by
        unfold NativeUseInstruction.branchFactor useFactorWeight
        dsimp only
        change ((decodeBellPairs v 8 π pq.1 pq.2 raw.1).map
          (fun b => (_,controlledCNOTRawScalar split tr π pq.1 pq.2 out c raw.1 b raw.2))).elim 0
            (fun t => ‖t.2‖ ^ 2) = _
        cases decodeBellPairs v 8 π pq.1 pq.2 raw.1 <;> simp)]
    rw [Fintype.sum_prod_type]
    exact controlledCNOTRawScalar_total_weight split tr π pq.1 pq.2 out c

/-- The complete internal branch index in actual instruction order. -/
abbrev UseInstructionBranches (v : ℕ) : List NativeUseInstruction → Type
  | [] => Unit
  | op :: ops => UseInstructionBranch v op × UseInstructionBranches v ops

noncomputable instance {v : ℕ} (ops : List NativeUseInstruction) : Fintype (UseInstructionBranches v ops) := by
  induction ops with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons op ops ih =>
    letI := ih
    exact inferInstanceAs (Fintype (UseInstructionBranch v op × UseInstructionBranches v ops))

/-- The original physical record and its three internal lower-track indices
give exactly one complete chronological branch. Deterministic gates contribute
no extra indices. -/
def nativeUseBranchEquiv (v : ℕ) :
    (UseRawRecord v × (Fin 3 → Fin 2 → Report v)) ≃ UseInstructionBranches v nativeUseInstructions where
  toFun p :=
    let h := p.1.1
    let c := p.1.2.1
    let r := p.1.2.2
    let d := p.2
    ((),(),h 0,(),r 0,h 1,(c 0,d 0),h 2,(),r 1,(c 1,d 1),(),r 2,(c 2,d 2),(),h 3,())
  invFun q :=
    let ⟨_,_,h0,_,r0,h1,⟨c0,d0⟩,h2,_,r1,⟨c1,d1⟩,_,r2,⟨c2,d2⟩,_,h3,_⟩ := q
    ((![h0,h1,h2,h3],![c0,c1,c2],![r0,r1,r2]),![d0,d1,d2])
  left_inv p := by
    rcases p with ⟨⟨h, c, r⟩, d⟩
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> funext j <;> fin_cases j <;> rfl
  right_inv q := by
    rcases q with ⟨⟨⟩,⟨⟩,h0,⟨⟩,r0,h1,⟨c0,d0⟩,h2,⟨⟩,r1,⟨c1,d1⟩,⟨⟩,r2,⟨c2,d2⟩,⟨⟩,h3,⟨⟩⟩
    rfl

noncomputable def nativeUseFactors {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) :
    (ops : List NativeUseInstruction) → UseInstructionBranches v ops → NativeUseKeys v →
      Option (NativeUseKeys v × ℂ)
  | [], _, key => some (key,1)
  | op :: ops, raw, key =>
    (op.branchFactor split tr π aux reports key raw.1).bind fun next =>
      (nativeUseFactors split tr π aux reports ops raw.2 next.1).map fun final =>
        (final.1,next.2 * final.2)

/-- The exact chronological product of fixed-key subroutine factors sums to
one for every prescribed direct logical report and every original input key. -/
theorem nativeUseFactors_sum {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    (ops : List NativeUseInstruction) (key : NativeUseKeys v) :
    (∑ raw, useFactorWeight (nativeUseFactors split tr π aux reports ops raw key)) = 1 := by
  induction ops generalizing key with
  | nil =>
    change (∑ _ : Unit, ‖(1 : ℂ)‖ ^ 2) = 1
    simp
  | cons op ops ih =>
    rw [Fintype.sum_prod_type]
    have he (raw : UseInstructionBranch v op) :
        (∑ tail : UseInstructionBranches v ops,
          useFactorWeight (nativeUseFactors split tr π aux reports (op :: ops) (raw,tail) key)) =
          useFactorWeight (op.branchFactor split tr π aux reports key raw) := by
      cases h : op.branchFactor split tr π aux reports key raw with
      | none => simp [nativeUseFactors, h, useFactorWeight]
      | some next =>
        have hf (tail : UseInstructionBranches v ops) :
            useFactorWeight (nativeUseFactors split tr π aux reports (op :: ops) (raw,tail) key) =
              ‖next.2‖ ^ 2 * useFactorWeight (nativeUseFactors split tr π aux reports ops tail next.1) := by
          change useFactorWeight ((op.branchFactor split tr π aux reports key raw).bind fun t =>
            (nativeUseFactors split tr π aux reports ops tail t.1).map fun final =>
              (final.1,t.2 * final.2)) = _
          rw [h]
          let t := nativeUseFactors split tr π aux reports ops tail next.1
          change useFactorWeight (t.map (fun final => (final.1,next.2 * final.2))) = ‖next.2‖ ^ 2 * useFactorWeight t
          cases t <;> simp [useFactorWeight, mul_pow]
        rw [Finset.sum_congr rfl (fun tail _ => hf tail), ← Finset.mul_sum, ih next.1, mul_one]
        rfl
    rw [Finset.sum_congr rfl (fun raw _ => he raw)]
    exact op.branchFactor_sum split tr π aux reports key

/-- The eight ideal decoded CCZ branches have squared scale 1/8. Adding
those weights to the exact physical chronological branches yields total one. -/
theorem nativeUse_withIdealBranch_sum {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (key : NativeUseKeys v) :
    (∑ reports : Reports, (1/8 : ℝ) * ∑ raw,
      useFactorWeight (nativeUseFactors split tr π aux reports nativeUseInstructions raw key)) = 1 := by
  simp only [nativeUseFactors_sum, mul_one]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

theorem nativeUse_originalBranch_sum {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (key : NativeUseKeys v) :
    (∑ reports : Reports, (1/8 : ℝ) * ∑ raw : UseRawRecord v × (Fin 3 → Fin 2 → Report v),
      useFactorWeight (nativeUseFactors split tr π aux reports nativeUseInstructions (nativeUseBranchEquiv v raw) key)) = 1 := by
  refine (Finset.sum_congr rfl (fun reports _ => ?_)).trans (nativeUse_withIdealBranch_sum split tr π aux key)
  exact congrArg ((1/8 : ℝ) * ·) (Equiv.sum_comp (nativeUseBranchEquiv v) (fun raw =>
    useFactorWeight (nativeUseFactors split tr π aux reports nativeUseInstructions raw key)))

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseHonestNormalization


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option pp.maxSteps 4000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose

universe u

private theorem cvqcPrivate13_packetBranch_apply {v : ℕ} (raw : UseRawRecord v) (d : Fin 3 → Fin 2 → Report v) :
    nativeUseBranchEquiv v (raw,d) =
      ((),(),raw.1 0,(),raw.2.2 0,raw.1 1,(raw.2.1 0,d 0),raw.1 2,(),raw.2.2 1,
        (raw.2.1 1,d 1),(),raw.2.2 2,(raw.2.1 2,d 2),(),raw.1 3,()) := rfl

private def cvqcPrivate13_requiredLabel {A : Type*} (o : Option Bool) (b : Bool) (a : A) : Option A :=
  if o = some b then some a else none

private noncomputable def NativeUseInstruction.cvqcPrivate13_branchKey {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) :
    (op : NativeUseInstruction) → NativeUseKeys v → UseInstructionBranch v op → Option (NativeUseKeys v)
  | .cnot i j h, key, _ => some (useCNOTKeys i j h key)
  | .hadamard i g, key, raw =>
    (decodeBell v π (key (useWire i)) (aux.1 g) raw).map fun b => useHKeys π i g b key
  | .measure i .x j, key, raw =>
    cvqcPrivate13_requiredLabel (decodeRawX (strictDecX (Steane.checks v)) π (key (useWire i)) raw) (useDecodedBit reports j) key
  | .measure i .z j, key, raw =>
    cvqcPrivate13_requiredLabel (decodeRawZ (strictDecZ (Steane.checks v)) π (key (useWire i)) raw) (useDecodedBit reports j) key
  | .controlledCNOT g i j _ label, key, raw =>
    (decodeNativeControlledCNOT split tr π (aux.2 g) key i j raw.1).map fun b =>
      useControlledCNOTKeys split tr π g i j (useDecodedBit reports label) b key
  | .pauli i x z label, key, _ =>
    some (usePauliKeys π i (x && useDecodedBit reports label) (z && useDecodedBit reports label) key)

private theorem cvqcPrivate13_branchFactor_map_key {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) (op : NativeUseInstruction)
    (key : NativeUseKeys v) (raw : UseInstructionBranch v op) :
    (op.branchFactor split tr π aux reports key raw).map Prod.fst = op.cvqcPrivate13_branchKey split tr π aux reports key raw := by
  cases op with
  | measure i basis j => cases basis <;> simp [NativeUseInstruction.branchFactor, NativeUseInstruction.cvqcPrivate13_branchKey, cvqcPrivate13_requiredLabel]
  | hadamard i g => simp [NativeUseInstruction.branchFactor, NativeUseInstruction.cvqcPrivate13_branchKey, Option.map_map, Function.comp_def]
  | controlledCNOT g i j h label =>
    simp [NativeUseInstruction.branchFactor, NativeUseInstruction.cvqcPrivate13_branchKey, decodeNativeControlledCNOT,
      Option.map_map, Function.comp_def]
  | cnot _ _ _ | pauli _ _ _ _ => rfl

private noncomputable def cvqcPrivate13_nativeUseKeyRun {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) :
    (ops : List NativeUseInstruction) → UseInstructionBranches v ops → NativeUseKeys v → Option (NativeUseKeys v)
  | [], _, k => some k
  | op :: ops, raw, k =>
    (op.cvqcPrivate13_branchKey split tr π aux reports k raw.1).bind fun k' =>
      cvqcPrivate13_nativeUseKeyRun split tr π aux reports ops raw.2 k'

private theorem cvqcPrivate13_nativeUseFactors_map_key {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    (ops : List NativeUseInstruction) (raw : UseInstructionBranches v ops) (key : NativeUseKeys v) :
    (nativeUseFactors split tr π aux reports ops raw key).map Prod.fst =
      cvqcPrivate13_nativeUseKeyRun split tr π aux reports ops raw key := by
  induction ops generalizing key with
  | nil => rfl
  | cons op ops ih =>
    rw [nativeUseFactors, cvqcPrivate13_nativeUseKeyRun, ← cvqcPrivate13_branchFactor_map_key, Option.bind_map, Option.map_bind]
    apply Option.bind_congr
    intro c hc
    rw [Function.comp_apply, Function.comp_apply, Option.map_map]
    exact ih raw.2 c.1

private theorem cvqcPrivate13_bind_requiredLabel {A B : Type*} (o : Option Bool) (b : Bool) (a : A) (f : A → Option B) :
    (cvqcPrivate13_requiredLabel o b a).bind f = if o = some b then f a else none := by
  unfold cvqcPrivate13_requiredLabel
  split <;> rfl

private theorem cvqcPrivate13_bind_keep {A B : Type*} (o : Option A) (p : Prop) [Decidable p] (f : A → Option B) :
    (o.bind fun a => if p then f a else none) = if p then o.bind f else none := by
  cases o <;> split <;> rfl

private theorem cvqcPrivate13_bind_restricted {A B : Type*} [DecidableEq A] (o : Option A) (a : A) (f : A → Option B) :
    (o.bind fun x => if x = a then f x else none) = if o = some a then f a else none := by
  cases o with
  | none => simp
  | some x => by_cases h : x = a <;> simp [h]

private theorem cvqcPrivate13_flatten_bind {A B C : Type u} (x : Option A) (f : A → Option B) (g : B → Option C) :
    (x >>= f).bind g = x.bind (fun a => (f a).bind g) := Option.bind_assoc _ _ _

private theorem cvqcPrivate13_pure_bind_option {A B : Type u} (x : A) (f : A → Option B) :
    (pure x : Option A).bind f = f x := rfl

/-- The keys produced by the chronological scalar factors are exactly the
verified key trajectory on the same original raw record. -/
theorem nativeUseFactors_finalKey {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v)
    (raw : UseRawRecord v) (down : Fin 3 → Fin 2 → Report v) (reports : Reports) :
    (nativeUseFactors split tr π aux reports nativeUseInstructions
      (nativeUseBranchEquiv v (raw,down)) initial).map Prod.fst =
      (decodeNativeUse split tr π aux initial raw).bind fun b =>
        if b.2.2 = reports then some (useKeyTrajectory split tr π b.1 b.2.1 b.2.2 initial) else none := by
  classical
  rcases reports with ⟨u,wB,wA⟩
  rw [cvqcPrivate13_nativeUseFactors_map_key, cvqcPrivate13_packetBranch_apply]
  simp (config := {maxSteps := 100000}) only [nativeUseInstructions, cvqcPrivate13_nativeUseKeyRun,
    NativeUseInstruction.cvqcPrivate13_branchKey, decodeNativeUse, decodeNativeControlledCNOT, Option.bind_some,
    Option.bind_map, Function.comp_apply, cvqcPrivate13_bind_requiredLabel, cvqcPrivate13_flatten_bind, cvqcPrivate13_pure_bind_option,
    useDecodedBit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Bool.false_and, Bool.true_and, Prod.mk.injEq,
    ite_and, cvqcPrivate13_bind_keep, cvqcPrivate13_bind_restricted, useKeyTrajectory, useKeyStages, List.foldl_cons, List.foldl_nil,
    Equiv.coe_trans, Equiv.refl_apply]
  rfl

private theorem cvqcPrivate13_nativeUseFactors_isSome_iff {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v)
    (raw : UseRawRecord v) (down : Fin 3 → Fin 2 → Report v) (reports : Reports) :
    (nativeUseFactors split tr π aux reports nativeUseInstructions
      (nativeUseBranchEquiv v (raw,down)) initial).isSome =
      (decodeNativeUse split tr π aux initial raw).any (fun b => decide (b.2.2 = reports)) := by
  classical
  rw [← Option.isSome_map (f := Prod.fst), nativeUseFactors_finalKey]
  cases h : decodeNativeUse split tr π aux initial raw with
  | none => rfl
  | some b =>
    by_cases hEq : b.2.2 = reports <;> simp [hEq]

/-- The exact scalar of a native physical branch after strict chronological
decoding, including the ideal CCZ branch scale. Only the discarded lower
basis words remain as internal measurement indices. -/
noncomputable def nativeAcceptedCoeff {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v)
    (raw : UseRawRecord v) (down : Fin 3 → Fin 2 → Report v) : ℂ :=
  (decodeNativeUse split tr π aux initial raw).elim 0 fun b =>
    (branchScale : ℂ) *
      (nativeUseFactors split tr π aux b.2.2 nativeUseInstructions
        (nativeUseBranchEquiv v (raw,down)) initial).elim 0 Prod.snd

private theorem cvqcPrivate13_branchScale_norm_sq : ‖(branchScale : ℂ)‖ ^ 2 = (1/8 : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, branchScale, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), one_div]

/-- Every prescribed decoded control triple has the same normalized
weight on the original accepted raw fibers. Its selected resource bank
and original working pads may be fixed independently of other triples. -/
theorem nativeAcceptedCoeff_fiber_weight {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v) (reports : Reports) :
    (∑ raw : UseRawRecord v × (Fin 3 → Fin 2 → Report v),
      if (decodeNativeUse split tr π aux initial raw.1).any (fun b => decide (b.2.2 = reports))
      then ‖nativeAcceptedCoeff split tr π aux initial raw.1 raw.2‖ ^ 2 else 0) = (1/8 : ℝ) := by
  classical
  let F (r : UseRawRecord v × (Fin 3 → Fin 2 → Report v)) :=
    nativeUseFactors split tr π aux reports nativeUseInstructions (nativeUseBranchEquiv v r) initial
  have hSum : (∑ r, useFactorWeight (F r)) = 1 := by
    have h := Equiv.sum_comp (nativeUseBranchEquiv v) (fun raw =>
      useFactorWeight (nativeUseFactors split tr π aux reports nativeUseInstructions raw initial))
    exact h.trans (nativeUseFactors_sum split tr π aux reports nativeUseInstructions initial)
  trans (∑ r, (1/8 : ℝ) * useFactorWeight (F r))
  swap
  · rw [← Finset.mul_sum,hSum,mul_one]
  apply Finset.sum_congr rfl
  intro r _
  let dec := decodeNativeUse split tr π aux initial r.1
  let factor (t : Reports) := nativeUseFactors split tr π aux t nativeUseInstructions (nativeUseBranchEquiv v r) initial
  have h := cvqcPrivate13_nativeUseFactors_isSome_iff split tr π aux initial r.1 r.2 reports
  change (factor reports).isSome = dec.any (fun b => decide (b.2.2 = reports)) at h
  change (if dec.any (fun b => decide (b.2.2 = reports)) then
    ‖dec.elim 0 (fun b => (branchScale : ℂ) * (factor b.2.2).elim 0 Prod.snd)‖ ^ 2 else 0) =
      (1/8 : ℝ) * useFactorWeight (factor reports)
  by_cases hOk : dec.any (fun b => decide (b.2.2 = reports))
  · rw [if_pos hOk]
    cases hD : dec with
    | none => simp [hD] at hOk
    | some b =>
      have he : b.2.2 = reports := by simpa only [hD,Option.any_some,decide_eq_true_eq] using hOk
      rw [Option.elim_some,he]
      cases hF : factor reports with
      | none => simp [useFactorWeight]
      | some f => simp only [Option.elim_some,useFactorWeight,norm_mul,mul_pow,cvqcPrivate13_branchScale_norm_sq]
  · rw [if_neg hOk]
    have hf : factor reports = none := by
      cases hF : factor reports with
      | none => rfl
      | some f =>
        rw [hF,Option.isSome_some] at h
        exact (hOk h.symm).elim
    simp [hf,useFactorWeight]

/-- Choosing a separate original resource-key table on each logical
control triple preserves the total normalized strict coefficient mass. -/
theorem nativeAcceptedCoeff_fiber_selected_weight {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : Reports → UseAuxiliaryPads (Pad (Positions v))) (initial : Reports → NativeUseKeys v) :
    (∑ reports : Reports, ∑ raw : UseRawRecord v × (Fin 3 → Fin 2 → Report v),
      if (decodeNativeUse split tr π (aux reports) (initial reports) raw.1).any (fun b => decide (b.2.2 = reports))
      then ‖nativeAcceptedCoeff split tr π (aux reports) (initial reports) raw.1 raw.2‖ ^ 2 else 0) = 1 := by
  simp only [nativeAcceptedCoeff_fiber_weight]
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool]

/-- Summing over original reports and internal lower words already sums
exactly once over the accepted logical triples found by the verifier. -/
theorem nativeAcceptedCoeff_total {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v) :
    (∑ raw : UseRawRecord v × (Fin 3 → Fin 2 → Report v),
      ‖nativeAcceptedCoeff split tr π aux initial raw.1 raw.2‖ ^ 2) = 1 := by
  classical
  have h := nativeUse_originalBranch_sum split tr π aux initial
  simp only [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans h
  let dec := decodeNativeUse split tr π aux initial raw.1
  let F := fun reports => nativeUseFactors split tr π aux reports nativeUseInstructions
    (nativeUseBranchEquiv v raw) initial
  have hSupport (reports : Reports) :
      (F reports).isSome = dec.any (fun b => decide (b.2.2 = reports)) :=
    cvqcPrivate13_nativeUseFactors_isSome_iff split tr π aux initial raw.1 raw.2 reports
  change ‖dec.elim 0 (fun b => (branchScale : ℂ) * (F b.2.2).elim 0 Prod.snd)‖ ^ 2 =
    ∑ reports, (1/8 : ℝ) * useFactorWeight (F reports)
  cases hD : dec with
  | none =>
    have hz (reports : Reports) : F reports = none := by
      have hF := hSupport reports
      rw [hD] at hF
      cases h : F reports <;> simp_all
    simp [hz,useFactorWeight]
  | some b =>
    have hz (reports : Reports) (hn : reports ≠ b.2.2) : F reports = none := by
      have hF := hSupport reports
      rw [hD] at hF
      cases h : F reports <;> simp_all [Ne.symm hn]
    rw [Finset.sum_eq_single b.2.2]
    · cases h : F b.2.2 with
      | none => simp [h,useFactorWeight]
      | some x => simp only [h, Option.elim_some, useFactorWeight, norm_mul, mul_pow, cvqcPrivate13_branchScale_norm_sq]
    · intro reports _ hn
      simp [hz reports hn,useFactorWeight]
    · simp

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseTensorFactor


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open scoped Matrix Classical

/-- A fixed local measurement branch after feeding its magic state and fresh registers.
All consumed quantum inputs are in the finite register M, and the data remains in D. -/
noncomputable def contractUseBranch {M D : Type*} [Fintype M] [Fintype D]
    (K : Matrix D (M × D) ℂ) (φ : M → ℂ) : Matrix D D ℂ :=
  K * terminalWorkspaceInclusion φ

theorem contractUseBranch_apply {M D : Type*} [Fintype M] [Fintype D]
    (K : Matrix D (M × D) ℂ) (φ : M → ℂ) (y x : D) :
    contractUseBranch K φ y x = ∑ m, K y (m,x) * φ m := by
  change (∑ u : M × D, K y u * terminalWorkspaceInclusion φ u x) = _
  simp only [terminalWorkspaceInclusion,
    Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

private theorem cvqcPrivate14_preparedUse_isometry {M D : Type*} [Fintype M] [Fintype D]
    (φ : M → ℂ) (hφ : (∑ m, star (φ m) * φ m) = 1) :
    (terminalWorkspaceInclusion (R := D) φ)ᴴ * terminalWorkspaceInclusion (R := D) φ = (1 : Matrix D D ℂ) := by
  ext x y
  change (∑ u : M × D, star (terminalWorkspaceInclusion φ u x) *
    terminalWorkspaceInclusion φ u y) = _
  by_cases h : x = y
  · subst y
    simp only [terminalWorkspaceInclusion, Matrix.of_apply, Fintype.sum_prod_type,
      apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hφ, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne h]
    apply Finset.sum_eq_zero
    rintro ⟨m,d⟩ _
    by_cases hx : d = x
    · have hy : d ≠ y := by simpa only [hx] using h
      simp [terminalWorkspaceInclusion, hy]
    · simp [terminalWorkspaceInclusion, hx]

open scoped MatrixOrder ComplexOrder in
/-- Preparing independent normalized magic and gadget resources preserves the local
accepted Kraus budget. Rejected physical records can be excluded from the family. -/
theorem contractUseBranch_budget {M D R : Type*} [Fintype M] [Fintype D] [Fintype R]
    (K : R → Matrix D (M × D) ℂ) (φ : M → ℂ)
    (hφ : (∑ m, star (φ m) * φ m) = 1)
    (hK : (∑ j, (K j)ᴴ * K j) ≤ 1) :
    (∑ j, (contractUseBranch (K j) φ)ᴴ * contractUseBranch (K j) φ) ≤ 1 := by
  let J : Matrix (M × D) D ℂ := terminalWorkspaceInclusion φ
  have h := (Matrix.le_iff.mp hK).conjTranspose_mul_mul_same J
  have hIso : Jᴴ * J = 1 := cvqcPrivate14_preparedUse_isometry φ hφ
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hIso] at h
  have hEff : (∑ j, (contractUseBranch (K j) φ)ᴴ * contractUseBranch (K j) φ) =
      Jᴴ * (∑ j, (K j)ᴴ * K j) * J := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change ((K j * J)ᴴ * (K j * J) : Matrix D D ℂ) = _
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [← hEff] at h
  exact Matrix.le_iff.mpr h

/-- Contracting independent local resources against disjoint physical branches
produces the tensor of the local effective operators on the data, with arbitrary
entanglement across all input data and an external reference. -/
theorem contractUseBranches_tensor {I M D Ref R : Type*}
    [Fintype I] [Fintype M] [Fintype D]
    (K : I → R → Matrix D (M × D) ℂ) (j : I → R) (φ : I → M → ℂ)
    (ψ : (I → D) → Ref → ℂ) (y : I → D) (r : Ref) :
    (∑ x : I → D, ∑ m : I → M,
      tensorCopyKraus K j y (fun i => (m i,x i)) * (∏ i, φ i (m i)) * ψ x r) =
      (tensorCopyKraus (fun i a => contractUseBranch (K i a) (φ i)) j *ᵥ (ψ · r)) y := by
  simp only [Matrix.mulVec, dotProduct, tensorCopyKraus, Matrix.of_apply, contractUseBranch_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul]
  simp only [← Finset.prod_mul_distrib]
  exact congrArg (· * ψ x r)
    (Fintype.prod_sum (fun i m => K i (j i) (y i) (m, x i) * φ i m)).symm

/-- The product of independent accepted coordinate branches is a product
of post-CCZ plaintext faults, even on input data entangled across the use layer. -/
theorem tensorUse_afterHonestCCZ {I Ref R : Type*} [Fintype I]
    (K : I → R → Matrix Bits Bits ℂ) (j : I → R)
    (ψ : (I → Bits) → Ref → ℂ) (y : I → Bits) (r : Ref) :
    let s (b : Bits) : ℂ := sign (b.1 && b.2.1 && b.2.2)
    let post (i : I) (h : R) := Matrix.of fun a b => K i h a b * s b
    (tensorCopyKraus K j *ᵥ (ψ · r)) y =
      (tensorCopyKraus post j *ᵥ (fun x => (∏ i, s (x i)) * ψ x r)) y := by
  dsimp only
  simp only [Matrix.mulVec, dotProduct, tensorCopyKraus, Matrix.of_apply, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have h (b : Bits) : (sign (b.1 && b.2.1 && b.2.2) : ℂ) *
      (sign (b.1 && b.2.1 && b.2.2) : ℂ) = 1 := by
    unfold sign
    split <;> norm_num
  rw [show ∀ a b c : ℂ, (a * b) * (b * c) = a * (b * b) * c by intro a b c; ring,
    ← Finset.prod_mul_distrib]
  simp only [h, Finset.prod_const_one, mul_one]

/-- If a local branch agrees with its honest scalar times CCZ, then its post-CCZ
fault is precisely the same scalar times identity. -/
theorem postCCZ_of_honest (K : Matrix Bits Bits ℂ) (w : ℂ)
    (hK : ∀ a b, K a b = if a = b then w * (sign (b.1 && b.2.1 && b.2.2) : ℂ) else 0) :
    (Matrix.of fun a b => K a b * (sign (b.1 && b.2.1 && b.2.2) : ℂ)) = w • 1 := by
  ext a b
  rw [Matrix.of_apply, hK, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : a = b
  · simp only [h, if_true, mul_one, mul_assoc]
    unfold sign
    split <;> norm_num
  · simp [h]

/-- For a single faulty coordinate, every other coordinate of the retained branch
acts only by its honest report scalar. Off-diagonal entries outside that coordinate
are zero, including for states entangled across the entire use layer. -/
theorem tensorUse_oneBad {I D R : Type*} [Fintype I] [DecidableEq I] [DecidableEq D]
    (K : I → R → Matrix D D ℂ) (j : I → R) (bad : I) (w : I → ℂ)
    (hK : ∀ i, i ≠ bad → K i (j i) = w i • 1) (x y : I → D) :
    tensorCopyKraus K j y x =
      (∏ i ∈ (Finset.univ : Finset I).erase bad, w i) *
        (if ∀ i, i ≠ bad → y i = x i then K bad (j bad) (y bad) (x bad) else 0) := by
  rw [tensorCopyKraus, Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ bad)]
  by_cases hy : ∀ i, i ≠ bad → y i = x i
  · rw [if_pos hy, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hb := (Finset.mem_erase.mp hi).1
    rw [hK i hb, Matrix.smul_apply, Matrix.one_apply, if_pos (hy i hb)]
    simp
  · push Not at hy
    obtain ⟨i, hb, hi⟩ := hy
    rw [if_neg (fun h => hi (h i hb)), mul_zero]
    have hz : K i (j i) (y i) (x i) = 0 := by
      rw [hK i hb, Matrix.smul_apply, Matrix.one_apply_ne hi, smul_zero]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ i⟩) hz, mul_zero]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseRetainedLayer


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open scoped Matrix Classical Kronecker

/-- Entry of a local retained instrument. The index enumerates hidden consumed
keys or local Kraus labels, after fixing the physical and decoded records. -/
def localUseKernel {I H A B : Type*} [Fintype H] (K : I → H → Matrix B A ℂ)
    (i : I) (u v : B) (x y : A) : ℂ :=
  ∑ z, K i z u x * star (K i z v y)

/-- The disjoint injections' accepted maps at one complete transcript.
The full input may include cross-coordinate entanglement. -/
noncomputable def retainedUseDensity {I H A B : Type*} [Fintype I] [Fintype H] [Fintype A]
    (K : I → H → Matrix B A ℂ) (ρ : Matrix (I → A) (I → A) ℂ) :
    Matrix (I → B) (I → B) ℂ :=
  ∑ z : I → H, tensorCopyKraus K z * ρ * (tensorCopyKraus K z)ᴴ

/-- Independent consumed-key sums factor entrywise, even on an arbitrary entangled
input density. This permits local raw-record identities to replace an entire layer. -/
theorem retainedUseDensity_entries {I H A B : Type*} [Fintype I] [Fintype H] [Fintype A]
    (K : I → H → Matrix B A ℂ) (ρ : Matrix (I → A) (I → A) ℂ) (u v : I → B) :
    retainedUseDensity K ρ u v = ∑ x : I → A, ∑ y : I → A,
      (∏ i, localUseKernel K i (u i) (v i) (x i) (y i)) * ρ x y := by
  classical
  unfold retainedUseDensity
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    tensorCopyKraus, Matrix.of_apply, star_prod, Finset.sum_mul, localUseKernel]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  have h (x : I → A) :
      (∑ z : I → H, ((∏ i, K i (z i) (u i) (x i)) * ρ x y) *
        ∏ i, star (K i (z i) (v i) (y i))) =
        (∏ i, ∑ z : H, K i z (u i) (x i) * star (K i z (v i) (y i))) * ρ x y := by
    rw [Fintype.prod_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.prod_mul_distrib]
    ring
  simp only [h]

/-- The product instrument while retaining untouched prover memory or quantum reference. -/
noncomputable def retainedUseDensityReference {I H A B R : Type*}
    [Fintype I] [Fintype H] [Fintype A] [Fintype R] [DecidableEq R]
    (K : I → H → Matrix B A ℂ) (ρ : Matrix ((I → A) × R) ((I → A) × R) ℂ) :
    Matrix ((I → B) × R) ((I → B) × R) ℂ :=
  ∑ z : I → H, let M := tensorCopyKraus K z ⊗ₖ (1 : Matrix R R ℂ)
    M * ρ * Mᴴ

theorem retainedUseDensityReference_entry {I H A B R : Type*}
    [Fintype I] [Fintype H] [Fintype A] [Fintype R] [DecidableEq R]
    (K : I → H → Matrix B A ℂ) (ρ : Matrix ((I → A) × R) ((I → A) × R) ℂ)
    (u v : I → B) (r s : R) :
    retainedUseDensityReference K ρ (u,r) (v,s) =
      retainedUseDensity K (Matrix.of fun x y => ρ (x,r) (y,s)) u v := by
  simp only [retainedUseDensityReference, retainedUseDensity, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro z _
  let M := tensorCopyKraus K z
  change (((M ⊗ₖ (1 : Matrix R R ℂ)) * ρ) * (M ⊗ₖ (1 : Matrix R R ℂ))ᴴ) (u,r) (v,s) =
    (M * (Matrix.of fun x y => ρ (x,r) (y,s)) * Mᴴ) u v
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ite_mul, zero_mul]

/-- The same single residual, with arbitrary access to the untouched reference, can
consume the complete ciphertext and every raw record after the local comparisons. -/
theorem retainedUseDensityReference_keepReports {Report Label I H J A B R C : Type*}
    [Fintype Label] [Fintype I] [DecidableEq I] [Fintype H] [Fintype J] [Fintype A] [Fintype B] [Fintype R] [DecidableEq R]
    (actual : Report → Label → I → H → Matrix B A ℂ)
    (ideal : Report → Label → I → J → Matrix B A ℂ)
    (w : Report → Label → I → ℂ) (residual : Report → Matrix C ((I → B) × R) ℂ)
    (h : ∀ a b i u v x y,
      localUseKernel (actual a b) i u v x y = w a b i * localUseKernel (ideal a b) i u v x y)
    (ρ : Matrix ((I → A) × R) ((I → A) × R) ℂ) (a : Report) :
    (∑ b, residual a * retainedUseDensityReference (actual a b) ρ * (residual a)ᴴ) =
      ∑ b, (∏ i, w a b i) • (residual a * retainedUseDensityReference (ideal a b) ρ * (residual a)ᴴ) := by
  apply Finset.sum_congr rfl
  intro b _
  have hDensity : retainedUseDensityReference (actual a b) ρ =
      (∏ i, w a b i) • retainedUseDensityReference (ideal a b) ρ := by
    ext ⟨u,r⟩ ⟨v,s⟩
    simp only [retainedUseDensityReference_entry, retainedUseDensity_entries,
      Matrix.smul_apply, smul_eq_mul, h, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
  rw [hDensity, Matrix.mul_smul, Matrix.smul_mul]

/-- Retain the actual local family at the distinguished coordinate. -/
def keepBadUse {I K : Type*} [DecidableEq I] (bad : I) (actual honest : I → K) (i : I) : K :=
  if i = bad then actual i else honest i

/-- The clean coordinates supply scalar weights; the faulty coordinate is retained as an operator. -/
noncomputable def oneBadUseWeight {I : Type*} [DecidableEq I]
    (bad : I) (passes : I → Prop) (w : I → ℂ) (i : I) : ℂ :=
  if i = bad then 1 else if passes i then w i else 0

/-- The single distinguished coordinate contributes unit weight before its fault is analyzed. -/
theorem oneBad_use_weight {I : Type*} [Fintype I] [DecidableEq I]
    (bad : I) (passes : I → Prop) (w : I → ℂ) :
    (∏ i, oneBadUseWeight bad passes w i) =
      if ∀ i, i ≠ bad → passes i then ∏ i ∈ (Finset.univ : Finset I).erase bad, w i else 0 := by
  unfold oneBadUseWeight
  by_cases hb : ∀ i, i ≠ bad → passes i
  · rw [if_pos hb, ← Finset.mul_prod_erase _ _ (Finset.mem_univ bad)]
    simp only [if_true, one_mul]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := (Finset.mem_erase.mp hi).1
    simp only [hi', if_false, hb i hi', if_true]
  · rw [if_neg hb]
    push Not at hb
    obtain ⟨i, hi, hf⟩ := hb
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hf])

/-- At each raw record, replace all clean local accepted maps while preserving the
faulty map and the original global ciphertext residual. Use `I := Fin 14` for the CCZ layer. -/
theorem retainedUseDensityReference_keepBad {Report Label I H A B R C : Type*}
    [Fintype Label] [Fintype I] [DecidableEq I] [Fintype H] [Fintype A] [Fintype B]
    [Fintype R] [DecidableEq R]
    (actual honest : Report → Label → I → H → Matrix B A ℂ)
    (bad : I) (passes : Report → Label → I → Prop) (w : Report → Label → I → ℂ)
    (residual : Report → Matrix C ((I → B) × R) ℂ)
    (h : ∀ a b i, i ≠ bad → ∀ u v x y,
      localUseKernel (actual a b) i u v x y =
        if passes a b i then w a b i * localUseKernel (honest a b) i u v x y else 0)
    (ρ : Matrix ((I → A) × R) ((I → A) × R) ℂ) (a : Report) :
    (∑ b, residual a * retainedUseDensityReference (actual a b) ρ * (residual a)ᴴ) =
      ∑ b, (∏ i, oneBadUseWeight bad (passes a b) (w a b) i) •
        (residual a * retainedUseDensityReference (keepBadUse bad (actual a b) (honest a b)) ρ *
          (residual a)ᴴ) := by
  apply retainedUseDensityReference_keepReports actual
    (fun a b => keepBadUse bad (actual a b) (honest a b))
    (fun a b => oneBadUseWeight bad (passes a b) (w a b)) residual _ ρ a
  intro a b i u v x y
  by_cases hi : i = bad
  · simp only [localUseKernel, keepBadUse, oneBadUseWeight, hi, if_true, one_mul]
  · rw [h a b i hi]
    by_cases hp : passes a b i <;>
      simp only [localUseKernel, keepBadUse, oneBadUseWeight, hi, hp, if_false, if_true, zero_mul]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseComplexChronology


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode
open scoped Matrix

private noncomputable def cvqcPrivate16_useGateLinear (i : Instr 6) : QState 6 →ₗ[ℂ] QState 6 where
  toFun := i.apply
  map_add' f g := by
    funext x
    cases i <;> simp [Instr.apply, apply1, cnotState, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext x
    cases i <;> simp [Instr.apply, apply1, cnotState, Pi.smul_apply, smul_eq_mul] <;> ring

private def cvqcPrivate16_useProjectLinear (i : Fin 6) (b : Bool) : QState 6 →ₗ[ℂ] QState 6 where
  toFun f := fun x => if x i = b then f x else 0
  map_add' f g := by funext x; by_cases h : x i = b <;> simp [h]
  map_smul' c f := by funext x; by_cases h : x i = b <;> simp [h]

private noncomputable def cvqcPrivate16_nativeInstructionLinear (t : Reports) : NativeUseInstruction → QState 6 →ₗ[ℂ] QState 6
  | .cnot i j h => cvqcPrivate16_useGateLinear (.cnot i j h)
  | .hadamard i _ => cvqcPrivate16_useGateLinear (.h i)
  | .measure i .x j => (cvqcPrivate16_useProjectLinear i (useDecodedBit t j)).comp (cvqcPrivate16_useGateLinear (.h i))
  | .measure i .z j => cvqcPrivate16_useProjectLinear i (useDecodedBit t j)
  | .controlledCNOT _ i j h r =>
    if useDecodedBit t r then cvqcPrivate16_useGateLinear (.cnot i j h) else LinearMap.id
  | .pauli i x z r =>
    let X := if x && useDecodedBit t r then cvqcPrivate16_useGateLinear (.x i) else LinearMap.id
    let Z := if z && useDecodedBit t r then (cvqcPrivate16_useGateLinear (.s i)).comp (cvqcPrivate16_useGateLinear (.s i)) else LinearMap.id
    Z.comp X

private theorem cvqcPrivate16_nativeInstructionLinear_apply (t : Reports) (op : NativeUseInstruction) (f : QState 6) :
    cvqcPrivate16_nativeInstructionLinear t op f = op.apply t f := by
  cases op with
  | cnot i j h => rfl
  | hadamard i g => rfl
  | measure i basis r => cases basis <;> rfl
  | controlledCNOT g i j h r =>
    cases hr : useDecodedBit t r <;> simp [cvqcPrivate16_nativeInstructionLinear, NativeUseInstruction.apply, hr, cvqcPrivate16_useGateLinear]
  | pauli i x z r =>
    by_cases hx : x && useDecodedBit t r <;> by_cases hz : z && useDecodedBit t r <;>
      simp [cvqcPrivate16_nativeInstructionLinear, NativeUseInstruction.apply, hx, hz, cvqcPrivate16_useGateLinear]

private noncomputable def cvqcPrivate16_nativeUseLinear (t : Reports) : QState 6 →ₗ[ℂ] QState 6 :=
  nativeUseInstructions.foldl (fun g op => (cvqcPrivate16_nativeInstructionLinear t op).comp g) LinearMap.id

private theorem cvqcPrivate16_foldNativeLinear_apply (t : Reports) (ops : List NativeUseInstruction)
    (g : QState 6 →ₗ[ℂ] QState 6) (f : QState 6) :
    (ops.foldl (fun g op => (cvqcPrivate16_nativeInstructionLinear t op).comp g) g) f =
      ops.foldl (fun g op => op.apply t g) (g f) := by
  induction ops generalizing g with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.foldl_cons, ih, LinearMap.comp_apply, cvqcPrivate16_nativeInstructionLinear_apply]

private theorem cvqcPrivate16_nativeUseLinear_apply (t : Reports) (f : QState 6) :
    cvqcPrivate16_nativeUseLinear t f = nativeUseInstructions.foldl (fun g op => op.apply t g) f :=
  cvqcPrivate16_foldNativeLinear_apply t nativeUseInstructions LinearMap.id f

private theorem cvqcPrivate16_nativeUseLinear_onReal {Ref : Type*} (t : Reports) (ψ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    cvqcPrivate16_nativeUseLinear t (fun y => ((magicState (y 0,y 1,y 2) * ψ (y 3,y 4,y 5) r : ℝ) : ℂ))
      ![x 0,x 1,x 2,t.2.2,t.2.1,t.1] =
        ((branchScale * sign (x 0 && x 1 && x 2) * ψ (x 0,x 1,x 2) r : ℝ) : ℂ) := by
  rw [cvqcPrivate16_nativeUseLinear_apply]
  exact (nativeUseInstructions_apply t ψ x r).trans (nativeChronologicalUse_eq t ψ x r)

/-- The literal compiled injection also performs exact CCZ on arbitrary
complex logical amplitudes and an arbitrary coherent reference. -/
theorem nativeUseInstructions_apply_complex {Ref : Type*} (t : Reports) (ψ : Bits → Ref → ℂ)
    (x : Qubits 3) (r : Ref) :
    (nativeUseInstructions.foldl (fun g op => op.apply t g)
      (fun y => (magicState (y 0,y 1,y 2) : ℂ) * ψ (y 3,y 4,y 5) r))
      ![x 0,x 1,x 2,t.2.2,t.2.1,t.1] =
        ((branchScale * sign (x 0 && x 1 && x 2) : ℝ) : ℂ) * ψ (x 0,x 1,x 2) r := by
  rw [← cvqcPrivate16_nativeUseLinear_apply]
  let ψR := fun b r => (ψ b r).re
  let ψI := fun b r => (ψ b r).im
  let fR : QState 6 := fun y => ((magicState (y 0,y 1,y 2) * ψR (y 3,y 4,y 5) r : ℝ) : ℂ)
  let fI : QState 6 := fun y => ((magicState (y 0,y 1,y 2) * ψI (y 3,y 4,y 5) r : ℝ) : ℂ)
  have h : (fun y : Qubits 6 => (magicState (y 0,y 1,y 2) : ℂ) * ψ (y 3,y 4,y 5) r) =
      fR + Complex.I • fI := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fR, fI, ψR, ψI, Complex.ofReal_mul]
    nth_rw 1 [← Complex.re_add_im (ψ (y 3,y 4,y 5) r)]
    ring
  have hR := cvqcPrivate16_nativeUseLinear_onReal t ψR x r
  have hI := cvqcPrivate16_nativeUseLinear_onReal t ψI x r
  change cvqcPrivate16_nativeUseLinear t fR ![x 0,x 1,x 2,t.2.2,t.2.1,t.1] = _ at hR
  change cvqcPrivate16_nativeUseLinear t fI ![x 0,x 1,x 2,t.2.2,t.2.1,t.1] = _ at hI
  rw [h, map_add, map_smul, Pi.add_apply, Pi.smul_apply, hR, hI]
  simp only [smul_eq_mul, Complex.ofReal_mul, ψR, ψI]
  let a := ψ (x 0,x 1,x 2) r
  calc
    _ = (branchScale : ℂ) * (sign (x 0 && x 1 && x 2) : ℂ) * ((a.re : ℂ) + a.im * Complex.I) := by
      dsimp only [a]
      ring
    _ = _ := by rw [Complex.re_add_im]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseReferenceKernel


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open scoped Matrix Classical

/-- Pure amplitude equations with a retained two-dimensional reference determine
every local instrument entry, including coherences. The basis used for the input
may be the logical basis of an encoded block. -/
theorem localUseKernel_of_reference {I H J A B : Type*}
    [Fintype H] [Fintype J] [Fintype A] [DecidableEq A]
    (actual : I → H → Matrix B A ℂ) (ideal : I → J → Matrix B A ℂ)
    (w : I → ℂ)
    (h : ∀ i (ψ : A → Bool → ℂ) u v,
      (∑ z, ((actual i z) *ᵥ (ψ · false)) u * star (((actual i z) *ᵥ (ψ · true)) v)) =
        w i * ∑ z, ((ideal i z) *ᵥ (ψ · false)) u * star (((ideal i z) *ᵥ (ψ · true)) v))
    (i : I) (u v : B) (x y : A) :
    localUseKernel actual i u v x y = w i * localUseKernel ideal i u v x y := by
  let ψ (a : A) (r : Bool) : ℂ := if a = (if r then y else x) then 1 else 0
  simpa only [localUseKernel, ψ, Bool.false_eq_true, if_false, if_true, Matrix.mulVec, dotProduct,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ]
    using h i ψ u v

/-- Run a fixed report path whose ciphertext or logical registers can change at each cut. -/
def followUsePath {V : ℕ → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
    (step : ∀ i, V i →ₗ[ℂ] V (i + 1)) : (n : ℕ) → V 0 →ₗ[ℂ] V n
  | 0 => LinearMap.id
  | n + 1 => (step n).comp (followUsePath step n)

/-- Compose the local accepted-branch equations while changing the live encryption map
at every cut. The exact physical path weight is the product of its own raw-report factors. -/
theorem followUsePath_encode {P L : ℕ → Type*}
    [∀ i, AddCommMonoid (P i)] [∀ i, Module ℂ (P i)]
    [∀ i, AddCommMonoid (L i)] [∀ i, Module ℂ (L i)]
    (actual : ∀ i, P i →ₗ[ℂ] P (i + 1)) (ideal : ∀ i, L i →ₗ[ℂ] L (i + 1))
    (encode : ∀ i, L i →ₗ[ℂ] P i) (w : ℕ → ℂ)
    (h : ∀ i ρ, actual i (encode i ρ) = w i • encode (i + 1) (ideal i ρ))
    (n : ℕ) (ρ : L 0) :
    followUsePath actual n (encode 0 ρ) =
      (∏ i ∈ Finset.range n, w i) • encode n (followUsePath ideal n ρ) := by
  induction n with
  | zero => simp [followUsePath]
  | succ n ih =>
    simp only [followUsePath, LinearMap.comp_apply, ih, LinearMap.map_smul, h,
      smul_smul, Finset.prod_range_succ]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPhysicalBellMatrices


set_option autoImplicit false

namespace QSampVerif.TrapCode

open PauliBinary
open scoped Matrix Kronecker Classical

private def cvqcPrivate18_xFaultInput {v : ℕ} (e f : Pad (Positions v)) (a z : Report v) : BellRecord v :=
  (a + e.x, (z + f.x) + (a + e.x))

private theorem cvqcPrivate18_packet_xor_self {ι : Type*} (a : BinaryWord ι) : a + a = 0 := by
  funext i
  exact (by decide : ∀ b : ZMod 2, b + b = 0) (a i)

private def cvqcPrivate18_bellInputCoordinates (v n : ℕ) (e f : Fin n → Pad (Positions v)) :
    ((Fin n → Report v) × (Fin n → Report v)) ≃ (Fin n → BellRecord v) where
  toFun p i := cvqcPrivate18_xFaultInput (e i) (f i) (p.1 i) (p.2 i)
  invFun p := (fun i => (p i).1 + (e i).x, fun i => ((p i).2 + (p i).1) + (f i).x)
  left_inv p := by
    apply Prod.ext <;> funext i
    · change p.1 i + (e i).x + (e i).x = p.1 i
      rw [add_assoc, cvqcPrivate18_packet_xor_self, add_zero]
    · change ((p.2 i + (f i).x) + (p.1 i + (e i).x)) + (p.1 i + (e i).x) + (f i).x = p.2 i
      calc
        _ = p.2 i + ((f i).x + (f i).x) + ((p.1 i + (e i).x) + (p.1 i + (e i).x)) := by abel
        _ = _ := by rw [cvqcPrivate18_packet_xor_self, cvqcPrivate18_packet_xor_self, add_zero, add_zero]
  right_inv p := by
    funext i
    apply Prod.ext
    · change (p i).1 + (e i).x + (e i).x = (p i).1
      rw [add_assoc, cvqcPrivate18_packet_xor_self, add_zero]
    · change (((p i).2 + (p i).1) + (f i).x + (f i).x) +
        (((p i).1 + (e i).x) + (e i).x) = (p i).2
      rw [add_assoc ((p i).2 + (p i).1), cvqcPrivate18_packet_xor_self, add_zero,
        add_assoc (p i).1, cvqcPrivate18_packet_xor_self, add_zero, add_assoc, cvqcPrivate18_packet_xor_self, add_zero]

private noncomputable def cvqcPrivate18_rawFaultWeight {v : ℕ} (e f : Pad (Positions v))
    (raw : BellRecord v) (a : Report v) : ℂ :=
  plusTrapScale (Positions v) * sign (raw.1 ⬝ᵥ a) *
    sign ((e.z ⬝ᵥ (a + e.x)) + (f.z ⬝ᵥ (raw.2 + f.x)))

/-- Physical row matrix of any number of disjoint Bell reads. It applies the
transversal CNOTs, then the fixed Paulis, then the X/Z basis rotations. Rows
are indexed by the original physical reports. -/
noncomputable def bellReadMatrix (v n : ℕ) (e f : Fin n → Pad (Positions v)) :
    Matrix (Fin n → BellRecord v) (Fin n → BellRecord v) ℂ :=
  Matrix.of fun raw input =>
    let ab := (cvqcPrivate18_bellInputCoordinates v n e f).symm input
    if ab.2 = (fun i => (raw i).2) then ∏ i, cvqcPrivate18_rawFaultWeight (e i) (f i) (raw i) (ab.1 i) else 0

theorem bellReadMatrix_apply {Ref : Type*} (v n : ℕ) (e f : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    (bellReadMatrix v n e f *ᵥ (ψ · r)) raw =
      ∑ a : Fin n → Report v, (∏ i, cvqcPrivate18_rawFaultWeight (e i) (f i) (raw i) (a i)) *
        ψ (fun i => cvqcPrivate18_xFaultInput (e i) (f i) (a i) (raw i).2) r := by
  let E := cvqcPrivate18_bellInputCoordinates v n e f
  simp only [Matrix.mulVec, dotProduct, bellReadMatrix, Matrix.of_apply]
  rw [← Equiv.sum_comp E]
  simp only [E, Equiv.symm_apply_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- The independently encrypted Bell input packets, as a matrix from the
logical data and first-endpoint bits to their joint physical basis. -/
noncomputable def bellPacketMatrix (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) :
    Matrix (Fin n → BellRecord v) (Fin n → BellLabel) ℂ :=
  Matrix.of fun words labels =>
    ∏ i, encodedPairKernel v π (p i) (q i) (words i).1 (words i).2 (labels i)

theorem bellPacketMatrix_apply {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (words : Fin n → BellRecord v) (r : Ref) :
    (bellPacketMatrix v n π p q *ᵥ (ψ · r)) words = encodeBellPairs v n π p q ψ words r := rfl

/-- The actual Kraus row after encoding, keeping every physical report and
acting on the original jointly entangled input for the selected invocation. -/
theorem bellReadMatrix_mul_bellPacketMatrix {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q e f : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    ((bellReadMatrix v n e f * bellPacketMatrix v n π p q) *ᵥ (ψ · r)) raw =
      attackedBellPairs v n π p q e f ψ raw r := by
  rw [← Matrix.mulVec_mulVec]
  exact bellReadMatrix_apply v n e f (encodeBellPairs v n π p q ψ) raw r

/-- The same physical matrix without faults gives the literal raw Bell readout
on arbitrary physical packets and untouched reference, including malformed inputs. -/
theorem bellReadMatrix_clean {Ref : Type*} (v n : ℕ)
    (φ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    (bellReadMatrix v n (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) *ᵥ (φ · r)) raw =
      measureRawPairs v n φ raw r := by
  rw [bellReadMatrix_apply]
  simp only [cvqcPrivate18_rawFaultWeight, cvqcPrivate18_xFaultInput, add_zero, zero_dotProduct, sign_zero, mul_one]
  rfl

private noncomputable def cvqcPrivate18_bellColumnPhase {v n : ℕ} (e f : Fin n → Pad (Positions v))
    (p : (Fin n → Report v) × (Fin n → Report v)) : ℂ :=
  ∏ i, PauliBinary.sign ((e i).z ⬝ᵥ (p.1 i + (e i).x) + (f i).z ⬝ᵥ (p.2 i + (f i).x))

private theorem cvqcPrivate18_bellColumnPhase_unit {v n : ℕ} (e f : Fin n → Pad (Positions v))
    (p : (Fin n → Report v) × (Fin n → Report v)) :
    star (cvqcPrivate18_bellColumnPhase e f p) * cvqcPrivate18_bellColumnPhase e f p = 1 := by
  unfold cvqcPrivate18_bellColumnPhase
  rw [star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  have hs : ∀ z : ZMod 2, star (PauliBinary.sign z) * PauliBinary.sign z = 1 := by
    intro z
    have h : z = 0 ∨ z = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) z
    rcases h with rfl | rfl <;> simp
  exact hs _

/-- The actual parallel transversal Bell operator, including any fixed
physical Pauli before readout, is an isometry on all input packets. -/
theorem bellReadMatrix_isometry (v n : ℕ) (e f : Fin n → Pad (Positions v)) :
    (bellReadMatrix v n e f)ᴴ * bellReadMatrix v n e f = 1 := by
  let W := Fin n → Report v
  let C := Fin n → BellRecord v
  let E : W × W ≃ C := cvqcPrivate18_bellInputCoordinates v n e f
  let F : C ≃ W × W := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Report v) (fun _ => Report v)
  let T (_ : Fin n) (_ : Unit) : Matrix (Report v) (Report v) ℂ :=
    fun a b => plusTrapScale (Positions v) * PauliBinary.sign (a ⬝ᵥ b)
  let A : Matrix W W ℂ := tensorCopyKraus T (fun _ => ())
  have hA : Aᴴ * A = 1 := by
    have hT (i : Fin n) : QAlgorithms.IsKrausFamily (T i) := by
      unfold QAlgorithms.IsKrausFamily
      simp only [Fintype.sum_unique]
      exact physicalFourierMatrix_isometry
    have h := tensorCopyKraus_normalized T hT
    unfold QAlgorithms.IsKrausFamily at h
    have hOne (s : Fin n → Unit) : s = fun _ => () := funext fun _ => Subsingleton.elim _ _
    simpa only [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_unit,
      one_pow, one_nsmul] using h
  let P : Matrix (W × W) C ℂ := Matrix.of fun z x =>
    if z = E.symm x then cvqcPrivate18_bellColumnPhase e f z else 0
  have hP : Pᴴ * P = 1 := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, apply_ite (star : ℂ → ℂ), star_zero,
      ite_mul, zero_mul]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    by_cases h : x = y
    · subst y
      rw [if_pos rfl, cvqcPrivate18_bellColumnPhase_unit, Matrix.one_apply_eq]
    · have hs : E.symm x ≠ E.symm y := fun h' => h (E.symm.injective h')
      rw [if_neg hs, mul_zero, Matrix.one_apply_ne h]
  let B : Matrix (W × W) (W × W) ℂ := A ⊗ₖ (1 : Matrix W W ℂ)
  have hB : Bᴴ * B = 1 := by
    unfold B
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hRead : bellReadMatrix v n e f = (B * P).submatrix F id := by
    ext raw x
    rw [Matrix.submatrix_apply, Matrix.mul_apply]
    simp only [P, Matrix.of_apply, mul_ite, mul_zero, id_eq]
    let z := E.symm x
    change (if z.2 = fun i => (raw i).2 then ∏ i, cvqcPrivate18_rawFaultWeight (e i) (f i) (raw i) (z.1 i) else 0) =
      ∑ q : W × W, if q = z then B (F raw) q * cvqcPrivate18_bellColumnPhase e f q else 0
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    change (if z.2 = fun i => (raw i).2 then ∏ i, cvqcPrivate18_rawFaultWeight (e i) (f i) (raw i) (z.1 i) else 0) =
      (A (F raw).1 z.1 * (1 : Matrix W W ℂ) (F raw).2 z.2) * cvqcPrivate18_bellColumnPhase e f z
    rw [Matrix.one_apply]
    have hz : (F raw).2 = (fun i => (raw i).2) := rfl
    rw [hz]
    by_cases h : z.2 = fun i => (raw i).2
    · rw [if_pos h, if_pos h.symm, mul_one]
      unfold A cvqcPrivate18_bellColumnPhase
      simp only [tensorCopyKraus, Matrix.of_apply, T, cvqcPrivate18_rawFaultWeight, ← Finset.prod_mul_distrib]
      rw [h]
      rfl
    · rw [if_neg h, if_neg (fun e => h e.symm), mul_zero, zero_mul]
  rw [hRead, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    Matrix.conjTranspose_mul, Matrix.mul_assoc Pᴴ, ← Matrix.mul_assoc Bᴴ, hB, Matrix.one_mul, hP]

/-- Both operator products required by ciphertext-reference transport. -/
theorem bellReadMatrix_unitary (v n : ℕ) (e f : Fin n → Pad (Positions v)) :
    (bellReadMatrix v n e f)ᴴ * bellReadMatrix v n e f = 1 ∧
      bellReadMatrix v n e f * (bellReadMatrix v n e f)ᴴ = 1 :=
  ⟨bellReadMatrix_isometry v n e f, mul_eq_one_comm.mp (bellReadMatrix_isometry v n e f)⟩

end QSampVerif.TrapCode

end


