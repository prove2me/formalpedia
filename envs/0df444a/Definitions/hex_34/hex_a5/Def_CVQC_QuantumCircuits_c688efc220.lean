-- Prove2me | Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
-- name    : CVQC_QuantumCircuits_c688efc220
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T21:30:50.655486+00:00
-- url     : https://prove2.me/theorems/34a5dcff-5221-56ba-b02a-363d05921100
-- title:
--   Physical outer distillation step and retained-state selection
-- statement:
--   - **Distillation Physical Outer Step.** The fresh consumed pad expressed in the actual measurement basis.
--   - **Head Phase.** The two leading selector wires, even when more selector and data wires are carried in the spectator register.
--   - **Retained Selector.** Pack a coherent selector bit with arbitrary data and a fresh control scratch wire at the end.
--   - **Selector Circuit.** A native gate word on the selector register acts on each amplitude fiber with the data and all selector scratch wires held fixed.
--
--   The corresponding formal source files are [Lem_QSampVerif_DistillationPhysicalOuterStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationPhysicalOuterStep.lean), [Lem_QSampVerif_NativeHeadPhase](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeHeadPhase.lean), [Lem_QSampVerif_NativeRetainedSelector](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeRetainedSelector.lean), [Lem_QSampVerif_NativeSelectorCircuit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSelectorCircuit.lean), [Lem_QSampVerif_NativeEvalRoutingMeasure](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeEvalRoutingMeasure.lean), [Lem_QSampVerif_NativeMarkedOutcome](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedOutcome.lean), [Lem_QSampVerif_NativePhysicalTranscript](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePhysicalTranscript.lean), [Lem_QSampVerif_NativeFairTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFairTape.lean), [Lem_QSampVerif_NativePreparedFlag](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePreparedFlag.lean), [Lem_QSampVerif_FiniteMarkedCounterMoment](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FiniteMarkedCounterMoment.lean), [Lem_QSampVerif_NativeSpectatorAmplitude](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSpectatorAmplitude.lean), [Lem_QSampVerif_NativePreparedFlagPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePreparedFlagPlacement.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationPhysicalOuterStep.lean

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

import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_c7.hex_2a.Def_CVQC_Authentication_61dbfc4990
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_0b.hex_55.Def_CVQC_StatePreparation_c38c26c3f8
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationPhysicalOuterStep


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev cvqcPrivate1_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate1_Key (m : ℕ) := cvqcPrivate1_Word m × cvqcPrivate1_Word m
private abbrev cvqcPrivate1_Copies (n : ℕ) := Fin 4 → cvqcPrivate1_Word n
private abbrev cvqcPrivate1_Reports (n : ℕ) := Fin 3 → cvqcPrivate1_Word n

/-- The fresh consumed pad expressed in the actual measurement basis. -/
def measuredBasisPad {m : ℕ} {A : Type*} (p : cvqcPrivate1_Key m) (ψ : cvqcPrivate1_Word m × A → ℂ) :
    cvqcPrivate1_Word m × A → ℂ :=
  fun x => PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1)) * ψ (x.1 + p.1, x.2)

private theorem cvqcPrivate1_word_double_add {m : ℕ} (x : cvqcPrivate1_Word m) : x + x = 0 := by
  funext j
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x j)

private theorem cvqcPrivate1_rawReport_eq_paddedBranch {m : ℕ} {A R B : Type*} [Fintype A]
    (M : Matrix (cvqcPrivate1_Word m × (R × B)) (cvqcPrivate1_Word m × A) ℂ) (p : cvqcPrivate1_Key m) (y : cvqcPrivate1_Word m)
    (report : R) (ψ : cvqcPrivate1_Word m × A → ℂ) :
    (fun b => (M *ᵥ measuredBasisPad p ψ) (y + p.1, (report, b))) =
      (retainedPaddedBranch M y p).submatrix (fun b => (report, b)) id *ᵥ ψ := by
  funext b
  let e := (Equiv.addRight p.1).prodCongr (Equiv.refl A)
  let f := fun x => M (y + p.1, (report, b)) x * measuredBasisPad p ψ x
  change (∑ x, f x) = _
  rw [← Equiv.sum_comp e f]
  apply Finset.sum_congr rfl
  intro x _
  change M (y + p.1, (report, b)) (x.1 + p.1, x.2) *
      (PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1 + p.1)) * ψ (x.1 + p.1 + p.1, x.2)) =
      M (y + p.1, (report, b)) (x.1 + p.1, x.2) * PauliBinary.sign (p.2 ⬝ᵥ x.1) * ψ x
  simp only [add_assoc, cvqcPrivate1_word_double_add, add_zero]
  rw [mul_assoc]

/-- The honest transport, prior carried operator, complete current attack, and
original raw report give the actual unaveraged physical branch. -/
noncomputable def physicalNodeRead {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A]
    (W : Matrix (cvqcPrivate1_Word m × A) C ℂ) (G : Matrix C C ℂ)
    (M : Matrix (cvqcPrivate1_Word m × (R × B)) (cvqcPrivate1_Word m × A) ℂ) (y : cvqcPrivate1_Word m) (p : cvqcPrivate1_Key m)
    (report : R) (seed : C → ℂ) : B → ℂ :=
  fun b => (M *ᵥ (W *ᵥ (G *ᵥ seed))) (y + p.1, (report, b))

/-- Exposing the actual unaveraged branch requires exactly one pad-transport
identity on the chosen honest live-wire splitting. -/
theorem physicalNodeRead_factor {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A] [DecidableEq C]
    (W : Matrix (cvqcPrivate1_Word m × A) C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ)
    (M : Matrix (cvqcPrivate1_Word m × (R × B)) (cvqcPrivate1_Word m × A) ℂ) (y : cvqcPrivate1_Word m) (p : cvqcPrivate1_Key m)
    (report : R) (seed : C → ℂ) (prepared : cvqcPrivate1_Word m × A → ℂ)
    (hPrep : W *ᵥ seed = measuredBasisPad p prepared) :
    physicalNodeRead W G M y p report seed =
      (retainedPaddedBranch (M * (W * G * Wᴴ)) y p).submatrix (fun b => (report, b)) id *ᵥ prepared := by
  unfold physicalNodeRead
  rw [← carriedOperator_transport W hW G M seed, hPrep]
  exact cvqcPrivate1_rawReport_eq_paddedBranch _ p y report prepared

private theorem cvqcPrivate1_amplitudeDensity_mulVec {A B : Type*} [Fintype A] (K : Matrix B A ℂ) (x : A → ℂ) :
    amplitudeDensity (K *ᵥ x) = K * amplitudeDensity x * Kᴴ := by
  unfold amplitudeDensity
  rw [Matrix.vecMulVec_eq Unit, Matrix.vecMulVec_eq Unit, ← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol, Matrix.replicateCol_mulVec, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem cvqcPrivate1_select_density_at_report {A R B : Type*} [Fintype A]
    (K : Matrix (R × B) A ℂ) (ψ : A → ℂ) (r : R) :
    (K * amplitudeDensity ψ * Kᴴ).submatrix (fun b => (r, b)) (fun b => (r, b)) =
      amplitudeDensity (K.submatrix (fun b => (r, b)) id *ᵥ ψ) := by
  rw [← cvqcPrivate1_amplitudeDensity_mulVec]
  rfl

/-- Average the actual retained raw report in one joint round. The incoming
carried operator is included before the Pauli coefficient is taken. -/
theorem physicalNodeRead_partial_twirl {m : ℕ} {C A R B : Type*} [Fintype C] [Fintype A] [DecidableEq C]
    (W : Matrix (cvqcPrivate1_Word m × A) C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ)
    (M : Matrix (cvqcPrivate1_Word m × (R × B)) (cvqcPrivate1_Word m × A) ℂ) (y : cvqcPrivate1_Word m) (report : R)
    (seed : cvqcPrivate1_Key m → C → ℂ) (prepared : cvqcPrivate1_Word m × A → ℂ)
    (hPrep : ∀ p, W *ᵥ seed p = measuredBasisPad p prepared) :
    let J := M * (W * G * Wᴴ)
    (Fintype.card (cvqcPrivate1_Key m) : ℂ)⁻¹ •
      (∑ p : cvqcPrivate1_Key m, amplitudeDensity (physicalNodeRead W G M y p report (seed p))) =
      ∑ q : cvqcPrivate1_Key m, amplitudeDensity
        ((retainedDecodedPauliBranch (measuredPauliCoeff J) y q).submatrix
          (fun b => (report, b)) id *ᵥ prepared) := by
  dsimp only
  simp_rw [physicalNodeRead_factor W hW G M y _ report _ prepared (hPrep _)]
  have h := retainedReport_partial_twirl_actual (M * (W * G * Wᴴ)) (amplitudeDensity prepared) y
  let proj : Matrix (R × B) (R × B) ℂ →ₗ[ℂ] Matrix B B ℂ :=
    { toFun := fun D => D.submatrix (fun b => (report, b)) (fun b => (report, b))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs := congrArg proj h
  simp only [map_smul, map_sum] at hs
  have hp (D : Matrix (R × B) (R × B) ℂ) :
      proj D = D.submatrix (fun b => (report, b)) (fun b => (report, b)) := rfl
  simpa only [hp, cvqcPrivate1_select_density_at_report] using hs

/-- The prepared ideal-data part of the actual four-child projection, with its
retained pad and spectator amplitudes. The consumed pad is supplied separately. -/
noncomputable def preparedPaddedCSSNode {n : ℕ} {S : Type*} (children : Fin 4 → cvqcPrivate1_Word n → ℂ)
    (aux : S → ℂ) (p : cvqcPrivate1_Key n) : cvqcPrivate1_Word (3 * n) × (cvqcPrivate1_Word n × S) → ℂ :=
  let ψ := (fun x : cvqcPrivate1_Copies n => ∏ j : Fin 4, children j (x j)) ∘ transversalBackward
  fun x => rootPad p (fun a : cvqcPrivate1_Word n × S => rawCSSBasis ψ a.1 (trapBlock x.1) * aux a.2) x.2

open Classical in
/-- An accepted chronological round equals the expansion by the recursively
carried, key-independent operator and the concrete CSS plaintext update.
The independent measured pad can be averaged while retaining the live pad and
all earlier ciphertext reports encoded in the incoming operator and attack. -/
theorem physicalCSSNodeRead_framed_twirl {n : ℕ} {C R S B : Type*}
    [Fintype C] [Fintype S] [DecidableEq C]
    (W : Matrix (cvqcPrivate1_Word (3 * n) × (cvqcPrivate1_Word n × S)) C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ)
    (M : Matrix (cvqcPrivate1_Word (3 * n) × (R × B)) (cvqcPrivate1_Word (3 * n) × (cvqcPrivate1_Word n × S)) ℂ)
    (V : AddSubgroup (cvqcPrivate1_Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → cvqcPrivate1_Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S → ℂ) (p : cvqcPrivate1_Key n) (report : R) (r : cvqcPrivate1_Reports n)
    (seed : cvqcPrivate1_Key (3 * n) → C → ℂ)
    (hPrep : ∀ pad, W *ᵥ seed pad = measuredBasisPad pad (preparedPaddedCSSNode children aux p))
    (hAccept : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) :
    let J := M * (W * G * Wᴴ)
    (Fintype.card (cvqcPrivate1_Key (3 * n)) : ℂ)⁻¹ •
      (∑ pad : cvqcPrivate1_Key (3 * n), amplitudeDensity (physicalNodeRead W G M (trapJoin r) pad report (seed pad))) =
      ∑ q : cvqcPrivate1_Key (3 * n), amplitudeDensity
        (framedNodeResidual bad J q report *ᵥ rootPad p (fun x : cvqcPrivate1_Word n × S =>
          framedNode V s (measuredPaulisOfReport q) bad children r x.1 * aux x.2)) := by
  dsimp only
  rw [physicalNodeRead_partial_twirl W hW G M (trapJoin r) report seed _ hPrep]
  apply Finset.sum_congr rfl
  intro q _
  have he := acceptedPaddedCSSNode_framed V s hs bad children hClean aux p
    (M * (W * G * Wᴴ)) q report r
  unfold acceptedPaddedCSSNodeBranch at he
  dsimp only at he
  rw [if_pos hAccept] at he
  exact he

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeHeadPhase


set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity NativePacket ExtendedPauli

/-- The two leading selector wires, even when more selector and data
wires are carried in the spectator register. -/
def headPhaseWires (n : ℕ) : Fin 2 ↪ Fin (width n 2) :=
  Fin.castLEEmb (by change 2 ≤ n + 1 + 1 + 1 + 1; omega)

private def cvqcPrivate2_headPhaseData {n : ℕ} (x : Qubits (width n 2)) : Qubits n :=
  fun i => x ⟨i.val + 2, by change _ < n + 1 + 1 + 1 + 1; omega⟩

private abbrev cvqcPrivate2_headPhaseClean {n : ℕ} (x : Qubits (width n 2)) : Prop :=
  x ⟨n + 3, by change _ < n + 1 + 1 + 1 + 1; omega⟩ = false ∧
    x ⟨n + 2, by change _ < n + 1 + 1 + 1 + 1; omega⟩ = false

private theorem cvqcPrivate2_state_two_apply {n : ℕ} (v : Qubits 2 → QState n)
    (x : Qubits (width n 2)) :
    state 2 v x = if cvqcPrivate2_headPhaseClean x then v (x ∘ headPhaseWires n) (cvqcPrivate2_headPhaseData x) else 0 := by
  classical
  have hLabel : controlCons (x (headPhaseWires n 0))
      (controlCons (x (headPhaseWires n 1)) (fun i : Fin 0 => i.elim0)) = x ∘ headPhaseWires n := by
    funext i
    fin_cases i <;> rfl
  have hOut : x ∘ packetWire (width n 1 + 1) 1 = (fun _ => false) ↔
      x ⟨n+3, by change _ < n+1+1+1+1; omega⟩ = false := by
    rw [funext_iff, Fin.forall_fin_one]
    rfl
  have hIn : Fin.tail (x ∘ coreWire (width n 1 + 1) 1) ∘ packetWire (width n 0 + 1) 1 =
      (fun _ => false) ↔ x ⟨n+2, by change _ < n+1+1+1+1; omega⟩ = false := by
    rw [funext_iff, Fin.forall_fin_one]
    rfl
  have hData : Fin.tail (Fin.tail (x ∘ coreWire (width n 1 + 1) 1) ∘ coreWire (width n 0 + 1) 1)
      = cvqcPrivate2_headPhaseData x := by
    funext i
    apply congrArg x
    apply Fin.ext
    change i.val + 1 + 1 = i.val + 2
    omega
  simp only [state, choiceFresh, withPacket]
  by_cases hO : x ∘ packetWire (width n 1 + 1) 1 = (fun _ => false)
  · by_cases hI : Fin.tail (x ∘ coreWire (width n 1 + 1) 1) ∘
        packetWire (width n 0 + 1) 1 = (fun _ => false)
    · have hClean : cvqcPrivate2_headPhaseClean x := ⟨hOut.mp hO, hIn.mp hI⟩
      refine (if_pos hO).trans ((if_pos hI).trans (?_ : _ = _))
      refine Eq.trans ?_ (if_pos hClean).symm
      have hAtShape := congrArg (fun label => v label
        (Fin.tail (Fin.tail (x ∘ coreWire (width n 1 + 1) 1) ∘ coreWire (width n 0 + 1) 1))) hLabel
      exact hAtShape.trans (congrArg (v (x ∘ headPhaseWires n)) hData)
    · exact (if_pos hO).trans ((if_neg hI).trans
        (if_neg (fun h : cvqcPrivate2_headPhaseClean x => hI (hIn.mpr h.2))).symm)
  · exact (if_neg hO).trans (if_neg (fun h : cvqcPrivate2_headPhaseClean x => hO (hOut.mpr h.1))).symm

private theorem cvqcPrivate2_headPhaseFiber {n : ℕ} (v : Qubits 2 → QState n)
    (x : Qubits (width n 2)) (b : Qubits 2) :
    state 2 v (Steane.replaceBits (headPhaseWires n) x b) =
      if cvqcPrivate2_headPhaseClean x then v b (cvqcPrivate2_headPhaseData x) else 0 := by
  classical
  have houtside (j : Fin (width n 2)) (hj : 2 ≤ j.val) :
      Steane.replaceBits (headPhaseWires n) x b j = x j := by
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change i.val = j.val at he
    omega
  have hLabel : Steane.replaceBits (headPhaseWires n) x b ∘ headPhaseWires n = b :=
    funext (Steane.replaceBits_inside _ _ _)
  have hData : cvqcPrivate2_headPhaseData (Steane.replaceBits (headPhaseWires n) x b) = cvqcPrivate2_headPhaseData x := by
    funext i
    exact houtside _ (by change 2 ≤ i.val + 2; omega)
  have hClean : cvqcPrivate2_headPhaseClean (Steane.replaceBits (headPhaseWires n) x b) = cvqcPrivate2_headPhaseClean x := by
    unfold cvqcPrivate2_headPhaseClean
    rw [houtside _ (by change 2 ≤ n + 3; omega), houtside _ (by change 2 ≤ n + 2; omega)]
  simp only [cvqcPrivate2_state_two_apply, hClean, hLabel, hData]

/-- A native gate word on the central bits acts on each coherent spectator
slice and leaves both selector scratch wires fresh. -/
theorem run_headPhaseWires {n : ℕ} (c : Layered 2) (v : Qubits 2 → QState n) :
    runLayered (Steane.embedCircuit (headPhaseWires n) c) (state 2 v) =
      state 2 (fun b x => runLayered c (fun b' => v b' x) b) := by
  classical
  funext x
  rw [Steane.runEmbedded_apply, cvqcPrivate2_state_two_apply]
  simp only [cvqcPrivate2_headPhaseFiber]
  by_cases h : cvqcPrivate2_headPhaseClean x
  · simp only [if_pos h]
  · simp only [if_neg h, Steane.runLayered_zero]

/-- Isolate the leading two labels in a longer coherent selector. -/
theorem state_headPhase {n : ℕ} (k : ℕ) (v : Qubits (k + 2) → QState n) :
    state (k + 2) v = state 2 (fun b =>
      state k (fun rest => v (controlCons (b 0) (controlCons (b 1) rest)))) := rfl

/-- Convert the central order-four phase into its measurable flag. -/
def headPhaseBasis : Layered 2 := [[.h 1], [.s 0], [.h 0]]

private theorem cvqcPrivate2_hScale_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  have hr : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hr
  rw [inv_pow, hc, one_div]

/-- In the physical Pauli sector the high bit is fixed to one, and the low
bit labels the +i and -i eigenvalues of the native central translation. -/
theorem run_headPhaseBasis (u : QState 2)
    (hu : ∀ b : Bool, u ![b, true] = -u ![b, false]) (lo hi : Bool) :
    runLayered headPhaseBasis u ![lo, hi] =
      if hi then u ![false, false] + (if lo then -Complex.I else Complex.I) * u ![true, false] else 0 := by
  have hUpdateLow (a b c : Bool) : Function.update (![a, b] : Qubits 2) 0 c = ![c, b] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hUpdateHigh (a b c : Bool) : Function.update (![a, b] : Qubits 2) 1 c = ![a, c] := by
    funext i
    fin_cases i <;> simp [Function.update]
  cases lo <;> cases hi
  all_goals
    simp only [headPhaseBasis, runLayered, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply,
      apply1, Fintype.sum_bool, Matrix.of_apply, hMat, sMat, hUpdateLow, hUpdateHigh,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, zero_mul, one_mul,
      hu, Complex.ofReal_inv]
  all_goals
    ring_nf
  all_goals (rw [cvqcPrivate2_hScale_sq]; ring)

/-- Rotate the amplitudes by native left translation of the central generator. -/
def phaseRotation (u : QState 2) : QState 2 :=
  fun b => u ![!(b 0), xor (b 1) (!(b 0))]

theorem phaseRotation_preserves_minus (u : QState 2)
    (hu : ∀ b : Bool, u ![b, true] = -u ![b, false]) :
    ∀ b : Bool, phaseRotation u ![b, true] = -phaseRotation u ![b, false] := by
  intro b
  cases b <;> simp [phaseRotation, hu]

/-- The equivariant basis change packs the normalized central generator as
the Pauli Z on the first physical selector bit. -/
theorem run_headPhaseBasis_rotation (u : QState 2)
    (hu : ∀ b : Bool, u ![b, true] = -u ![b, false]) (lo hi : Bool) :
    runLayered headPhaseBasis (phaseRotation u) ![lo, hi] =
      (if lo then -Complex.I else Complex.I) * runLayered headPhaseBasis u ![lo, hi] := by
  rw [run_headPhaseBasis _ (phaseRotation_preserves_minus u hu), run_headPhaseBasis _ hu]
  cases hi <;> cases lo <;> simp [phaseRotation, hu]
  · linear_combination -(u ![true, false]) * Complex.I_sq
  · linear_combination -(u ![true, false]) * Complex.I_sq

/-- The conjugation flag phase requires two physical S gates. -/
def headPhaseZ : Layered 2 := [[.s 0], [.s 0]]

theorem run_headPhaseZ (u : QState 2) (b : Qubits 2) :
    runLayered headPhaseZ u b = (if b 0 then (-1 : ℂ) else 1) * u b := by
  have hh : Function.update b 0 (b 0) = b := Function.update_eq_self _ _
  cases hb : b 0
  all_goals
    rw [hb] at hh
    simp [headPhaseZ, runLayered, runLayer, Instr.apply, apply1, sMat, hb, hh,
      ← mul_assoc]

end QSampVerif.NativeFiniteChoice

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeRetainedSelector


set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity NativePacket

/-- Pack a coherent selector bit with arbitrary data and a fresh control
scratch wire at the end. -/
noncomputable def retainedSelector {n : ℕ} (v : Bool → QState n) : QState (n + 1 + 1) :=
  choiceFresh (fun x => v (x 0) (Fin.tail x))

/-- Carry a native circuit on the data underneath a retained selector. -/
def underSelector {n : ℕ} (c : Layered n) : Layered (n + 1 + 1) :=
  Steane.embedCircuit (coreWire (n + 1) 1) (Steane.embedCircuit (afterControl n) c)

theorem run_underSelector {n : ℕ} (c : Layered n) (v : Bool → QState n) :
    runLayered (underSelector c) (retainedSelector v) =
      retainedSelector (fun b => runLayered c (v b)) := by
  unfold underSelector retainedSelector
  unfold choiceFresh
  rw [withPacket_embed]
  apply congrArg (fun w => withPacket w (fun _ => false))
  funext x
  let b := x 0
  let y := Fin.tail x
  have hx : controlCons b y = x := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  have h := congrFun (embedAfterControl_fiber c
    (fun z => v (z 0) (Fin.tail z)) b) y
  rw [hx] at h
  exact h

theorem run_underSelector_pair {n : ℕ} (c : Layered n) (v : Qubits 2 → QState n) :
    runLayered (underSelector (underSelector c)) (state 2 v) =
      state 2 (fun b => runLayered c (v b)) := by
  change runLayered (underSelector (underSelector c))
    (retainedSelector (fun b => retainedSelector (fun d =>
      v (controlCons b (controlCons d (fun i : Fin 0 => i.elim0)))))) =
    retainedSelector (fun b => retainedSelector (fun d =>
      runLayered c (v (controlCons b (controlCons d (fun i : Fin 0 => i.elim0))))))
  rw [run_underSelector]
  apply congrArg retainedSelector
  funext b
  rw [run_underSelector]

@[simp] theorem underSelector_numInstr {n : ℕ} (c : Layered n) :
    numInstr (underSelector c) = numInstr c := by
  rw [underSelector, NativeRoutedLookup.embedCircuit_numInstr, NativeRoutedLookup.embedCircuit_numInstr]

/-- Flip the leading selector bit with one physical X gate. -/
def flipSelector (n : ℕ) : Layered (n + 1 + 1) :=
  Steane.embedCircuit (coreWire (n + 1) 1) [[.x 0]]

theorem run_flipSelector {n : ℕ} (v : Bool → QState n) :
    runLayered (flipSelector n) (retainedSelector v) = retainedSelector (fun b => v (!b)) := by
  change runLayered (Steane.embedCircuit (coreWire (n + 1) 1) [[.x 0]]) (withPacket _ _) = _
  rw [withPacket_embed]
  apply congrArg choiceFresh
  funext x
  have hUpdate (d : Bool) : Function.update x 0 d = controlCons d (Fin.tail x) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
  change (Instr.x (0 : Fin (n + 1))).apply (fun y => v (y 0) (Fin.tail y)) x = v (!(x 0)) (Fin.tail x)
  cases h : x 0 <;> simp [Instr.apply, apply1, xMat, hUpdate, controlCons, h]

@[simp] theorem flipSelector_numInstr (n : ℕ) : numInstr (flipSelector n) = 1 := by
  exact NativeRoutedLookup.embedCircuit_numInstr _ _

/-- Adding a fixed clean packet preserves the sum of squared amplitudes. -/
theorem withPacket_bornWeight {n p : ℕ} (ψ : QState n) (a : Qubits p) :
    bornWeight (withPacket ψ a) = bornWeight ψ := by
  simpa only [bornWeight, if_true] using withPacket_event ψ a (fun _ => true)

private theorem cvqcPrivate3_retainedSelector_bornWeight {n : ℕ} (v : Bool → QState n) :
    bornWeight (retainedSelector v) = ∑ b : Bool, bornWeight (v b) := by
  unfold retainedSelector choiceFresh
  rw [withPacket_bornWeight]
  unfold bornWeight
  let f (p : Bool × Qubits n) : ℝ := ‖v p.1 p.2‖ ^ 2
  calc
    _ = ∑ p, f p := Fintype.sum_equiv (controlSplit n) _ f (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type f

/-- All coherent selector branches have their original norm and each
selector scratch wire remains in a fixed basis state. -/
theorem state_bornWeight {n : ℕ} (k : ℕ) (v : Qubits k → QState n) :
    bornWeight (state k v) = ∑ t, bornWeight (v t) := by
  induction k with
  | zero =>
    let t : Qubits 0 := fun i => i.elim0
    change bornWeight (v t) = ∑ u, bornWeight (v u)
    have h : (Finset.univ : Finset (Qubits 0)) = {t} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim i t
    rw [h, Finset.sum_singleton]
  | succ k ih =>
    change bornWeight (retainedSelector (fun b => state k (fun t => v (controlCons b t)))) = _
    rw [cvqcPrivate3_retainedSelector_bornWeight]
    simp only [ih]
    let f (p : Bool × Qubits k) : ℝ := bornWeight (v (controlCons p.1 p.2))
    calc
      _ = ∑ p, f p := (Fintype.sum_prod_type f).symm
      _ = _ := Fintype.sum_equiv (controlSplit k).symm f _ (fun _ => rfl)

end QSampVerif.NativeFiniteChoice

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSelectorCircuit


set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity

private theorem cvqcPrivate4_selector_replacement_preserves_body {n k : ℕ} (x : Qubits (width n k)) (b : Qubits k) :
    Steane.replaceBits (selectorWire n k) x b ∘ bodyWire n k = x ∘ bodyWire n k := by
  funext i
  apply Steane.replaceBits_outside
  rintro ⟨j, h⟩
  have hVal := congrArg Fin.val h
  change j.val = k + i.val at hVal
  omega

private theorem cvqcPrivate4_selector_replacement_preserves_clean {n k : ℕ} (x : Qubits (width n k)) (b : Qubits k) :
    Steane.replaceBits (selectorWire n k) x b ∘ cleanWire n k = x ∘ cleanWire n k := by
  funext i
  apply Steane.replaceBits_outside
  rintro ⟨j, h⟩
  have hVal := congrArg Fin.val h
  change j.val = k + n + i.val at hVal
  omega

/-- A native gate word on the selector register acts on each amplitude
fiber with the data and all selector scratch wires held fixed. -/
theorem run_onSelector {n k : ℕ} (c : Layered k) (v : Qubits k → QState n) :
    runLayered (Steane.embedCircuit (selectorWire n k) c) (state k v) =
      state k (fun b x => runLayered c (fun b' => v b' x) b) := by
  classical
  funext x
  rw [Steane.runEmbedded_apply, state_apply]
  have hFiber (b : Qubits k) :
      state k v (Steane.replaceBits (selectorWire n k) x b) =
        if ∀ j : Fin k, x (cleanWire n k j) = false then v b (x ∘ bodyWire n k) else 0 := by
    rw [state_apply]
    have hSel : Steane.replaceBits (selectorWire n k) x b ∘ selectorWire n k = b :=
      funext (Steane.replaceBits_inside _ _ _)
    have hClean (j : Fin k) : Steane.replaceBits (selectorWire n k) x b (cleanWire n k j) =
        x (cleanWire n k j) := congrFun (cvqcPrivate4_selector_replacement_preserves_clean x b) j
    simp only [hSel, cvqcPrivate4_selector_replacement_preserves_body, hClean]
  simp only [hFiber]
  by_cases h : ∀ j : Fin k, x (cleanWire n k j) = false
  · simp only [if_pos h]
  · simp only [if_neg h, Steane.runLayered_zero]

end QSampVerif.NativeFiniteChoice

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeEvalRoutingMeasure


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

variable {m n gates reports : ℕ}

abbrev fullEval (c : Layered n) (report : List (Fin n)) : EvalCircuit := ⟨n, c, report⟩

private theorem cvqcPrivate5_data_off_report (L : Layout m n gates reports) (i : Fin n) (j : Fin reports) :
    dataWire L i ≠ reportWire L j := by
  intro h
  have hi := congrArg Fin.val (L.readout.injective ((L.dataAgreement i).symm.trans h))
  change i.val = n + j.val at hi
  have hlt := i.isLt
  omega

private theorem cvqcPrivate5_report_off_program (L : Layout m n gates reports) (j : Fin reports)
    (i : Fin (NativeProgramCode.width n gates)) : reportWire L j ≠ L.program i := by
  intro h
  obtain ⟨k, _, hk⟩ := L.disjointBanks _ _ h.symm
  have hV := congrArg Fin.val hk
  change n + j.val = k.val at hV
  have hl := k.isLt
  omega

private theorem cvqcPrivate5_installed_report_replace (L : Layout m n gates reports) (word : List (Instr n))
    (route : Fin reports → Option (Fin n)) (x : Qubits m) (u : Qubits reports) :
    installed L word route (Steane.replaceBits (reportWire L) x u) ↔ installed L word route x := by
  apply installed_static
  · intro j _
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, he⟩ => cvqcPrivate5_report_off_program L i j he)
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, he⟩
    have hv := congrArg Fin.val (L.readout.injective he)
    change n + i.val = j.val at hv
    have hl := i.isLt
    omega

private theorem cvqcPrivate5_installed_data_replace (L : Layout m n gates reports) (word : List (Instr n))
    (route : Fin reports → Option (Fin n)) (x : Qubits m) (u : Qubits n) :
    installed L word route (Steane.replaceBits (dataWire L) x u) ↔ installed L word route x := by
  apply installed_static
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, he⟩
    have hv := congrArg Fin.val (L.program.injective he)
    change i.val = j.val at hv
    have hl := i.isLt
    omega
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, he⟩
    have hv := congrArg Fin.val (L.readout.injective ((L.dataAgreement i).symm.trans he))
    change i.val = j.val at hv
    have hl := i.isLt
    omega

def desiredReport (report : List (Fin n)) (b : Qubits n) : Qubits reports :=
  fun i => ((report[i.val]?).map b).getD false

/-- The public interpreter word consists of the ordered native report and
one zero bit for each unused slot. -/
theorem desiredReport_word (report : List (Fin n)) (b : Qubits n) (hLen : report.length ≤ reports) :
    List.ofFn (desiredReport (reports := reports) report b) =
      report.map b ++ List.replicate (reports-report.length) false := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_map,List.length_replicate]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn,desiredReport]
    by_cases h : i < report.length
    · rw [List.getElem?_eq_getElem h,List.getElem_append_left (by simpa only [List.length_map] using h),List.getElem_map]
      rfl
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt h),List.getElem_append_right (by simpa only [List.length_map] using Nat.le_of_not_gt h),
        List.getElem_replicate]
      rfl

/-- Copy the simulated data's ordered reply into its report bank by XOR. -/
def routeBasis (L : Layout m n gates reports) (report : List (Fin n)) (x : Qubits m) : Qubits m :=
  Steane.replaceBits (reportWire L) x (fun i => xor (x (reportWire L i)) (desiredReport report (x ∘ dataWire L) i))

theorem routeBasis_data (L : Layout m n gates reports) (report : List (Fin n)) (x : Qubits m) :
    routeBasis L report x ∘ dataWire L = x ∘ dataWire L := by
  funext i
  simp only [Function.comp_apply, routeBasis]
  exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => cvqcPrivate5_data_off_report L i j h.symm)

private theorem cvqcPrivate5_routeBasis_report (L : Layout m n gates reports) (report : List (Fin n)) (x : Qubits m) (i : Fin reports) :
    routeBasis L report x (reportWire L i) = xor (x (reportWire L i)) (desiredReport report (x ∘ dataWire L) i) :=
  Steane.replaceBits_inside _ _ _ _

private theorem cvqcPrivate5_routeBasis_involutive (L : Layout m n gates reports) (report : List (Fin n)) :
    Function.Involutive (routeBasis L report) := by
  intro x
  funext j
  by_cases hj : ∃ i, reportWire L i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [cvqcPrivate5_routeBasis_report, routeBasis_data, cvqcPrivate5_routeBasis_report]
    cases x (reportWire L i) <;> cases desiredReport (reports := reports) report (x ∘ dataWire L) i <;> rfl
  · unfold routeBasis
    rw [Steane.replaceBits_outside _ _ _ _ hj, Steane.replaceBits_outside _ _ _ _ hj]

/-- On an installed program, the fixed interpreter is exactly the direct
circuit on the same data, followed by copying its resolved report. -/
theorem circuit_eq_routed_native (L : Layout m n gates reports) (c : Layered n) (report : List (Fin n))
    (hG : c.flatten.length ≤ gates) (ζ : QState m)
    (hζ : ∀ x, ζ x ≠ 0 → ¬reportDirty L x ∧
      installed L (evalWord (fullEval c report) (le_refl n)) (evalRoute reports (fullEval c report) (le_refl n)) x) :
    runLayered (circuit L) ζ = fun x => runLayered (Steane.embedCircuit (dataWire L) c) ζ (routeBasis L report x) := by
  let E := fullEval c report
  let word := evalWord E (le_refl n)
  let route := evalRoute reports E (le_refl n)
  let ready := installed L word route
  have hInstalled (x : Qubits m) (hx : ζ x ≠ 0) : ready x := (hζ x hx).2
  have hGate : ∀ x, gateDirty L x → ζ x = 0 := fun x hd => by by_contra hx; exact (hInstalled x hx).1 hd
  have hRead : ∀ x, readoutDirty L x → ζ x = 0 := fun x hd => by by_contra hx; exact (hInstalled x hx).2.1 hd
  have hReport : ∀ x, reportDirty L x → ζ x = 0 := fun x hd => by by_contra hx; exact (hζ x hx).1 hd
  funext x
  let y := routeBasis L report x
  let hReportWord := x ∘ reportWire L = desiredReport report (x ∘ dataWire L)
  let clear := Steane.replaceBits (reportWire L) x (fun _ => false)
  change runLayered (circuit L) ζ x = runLayered (Steane.embedCircuit (dataWire L) c) ζ y
  rw [Steane.runEmbedded_apply, show y ∘ dataWire L = x ∘ dataWire L from routeBasis_data L report x]
  have hReadoutStable (u : Qubits n) (i : Fin reports) :
      Steane.replaceBits (dataWire L) y u (reportWire L i) = y (reportWire L i) :=
    Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => cvqcPrivate5_data_off_report L j i hj)
  have h0 : runLayered c (0 : QState n) (x ∘ dataWire L) = 0 :=
    congrFun (Steane.runLayered_zero c) (x ∘ dataWire L)
  by_cases hCode : ready x
  · obtain ⟨hCleanG, hCleanR, hg, hr⟩ := hCode
    have hRun := run_eval L E (le_refl n) hG ζ hGate hRead hReport x hCleanG hCleanR hg hr
    let e : Fin n ↪ Fin m := (Fin.castLEEmb (le_refl n)).trans (dataWire L)
    have he : e = dataWire L := by ext i; rfl
    change runLayered (circuit L) ζ x =
      (if x ∘ reportWire L = desiredReport report (x ∘ e) then
        runLayered c (fun u => ζ (Steane.replaceBits e clear u)) (x ∘ e) else 0) at hRun
    rw [he] at hRun
    rw [hRun]
    by_cases h : hReportWord
    · have hY : y = clear := by
        funext j
        by_cases hj : ∃ i, reportWire L i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [show y (reportWire L i) = _ from cvqcPrivate5_routeBasis_report L report x i, show clear (reportWire L i) = false from
            Steane.replaceBits_inside _ _ _ _, show x (reportWire L i) = _ from congrFun h i]
          exact Bool.xor_self _
        · exact (Steane.replaceBits_outside _ _ _ _ hj).trans (Steane.replaceBits_outside _ _ _ _ hj).symm
      rw [if_pos h, hY]
    · have hSome : ∃ i : Fin reports, y (reportWire L i) = true := by
        by_contra hZero
        apply h
        funext j
        have hj : y (reportWire L j) = false := Bool.eq_false_of_not_eq_true (fun he => hZero ⟨j, he⟩)
        rw [show y (reportWire L j) = _ from cvqcPrivate5_routeBasis_report L report x j] at hj
        change x (reportWire L j) = desiredReport report (x ∘ dataWire L) j
        revert hj
        cases x (reportWire L j) <;> cases desiredReport (reports := reports) report (x ∘ dataWire L) j <;> decide
      obtain ⟨i, hi⟩ := hSome
      have hZero : (fun u => ζ (Steane.replaceBits (dataWire L) y u)) = 0 := by
        funext u
        exact hReport _ ⟨i, (hReadoutStable u i).trans hi⟩
      rw [if_neg h, hZero, h0]
  · have hZero : (fun u => ζ (Steane.replaceBits (dataWire L) y u)) = 0 := by
      funext u
      by_contra hu
      apply hCode
      exact (cvqcPrivate5_installed_report_replace L word route x _).mp ((cvqcPrivate5_installed_data_replace L word route y u).mp (hInstalled _ hu))
    rw [hZero, h0]
    by_contra hx
    exact hCode (circuit_installed ζ hInstalled x hx)

/-- Write the already selected classical report into the physical report
register. The rest of the basis vector, including all data, is preserved. -/
def reportXorBasis (L : Layout m n gates reports) (a : Qubits reports) (x : Qubits m) : Qubits m :=
  Steane.replaceBits (reportWire L) x (fun i => xor (x (reportWire L i)) (a i))

theorem reportXorBasis_data (L : Layout m n gates reports) (a : Qubits reports) (x : Qubits m) :
    reportXorBasis L a x ∘ dataWire L = x ∘ dataWire L := by
  funext i
  change reportXorBasis L a x (dataWire L i) = x (dataWire L i)
  exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => cvqcPrivate5_data_off_report L i j h.symm)

/-- On a projected report branch, coherent copying is the fixed XOR of
that observed word and a projection on the original data addresses. -/
theorem routeBasis_select_padded_report (L : Layout m n gates reports) (report : List (Fin n))
    (ρ : QState m)
    (hClean : ∀ x, ρ x ≠ 0 → x ∘ reportWire L = fun _ => false)
    (a : Qubits reports) (x : Qubits m) :
    (if x ∘ reportWire L = a then ρ (routeBasis L report x) else 0) =
      if desiredReport report (x ∘ dataWire L) = a then ρ (reportXorBasis L a x) else 0 := by
  let dataReport : Qubits reports := desiredReport report (x ∘ dataWire L)
  change (if _ then _ else _) = if dataReport = a then _ else _
  have hXor (u v : Qubits reports) (h : ∀ i, xor (u i) (v i) = false) : u = v := by
    funext i
    have hi := h i
    cases hu : u i <;> cases hv : v i <;> simp_all
  have hFlip (i : Fin reports) : reportXorBasis L a x (reportWire L i) = xor (x (reportWire L i)) (a i) :=
    Steane.replaceBits_inside _ _ _ _
  by_cases hx : x ∘ reportWire L = a
  · by_cases hData : dataReport = a
    · have hw : routeBasis L report x = reportXorBasis L a x := by
        unfold routeBasis reportXorBasis
        congr 1
        funext i
        rw [← hData]
      simp only [hx, if_true, hData, hw]
    · rw [if_pos hx, if_neg hData]
      by_contra h
      have hZero := hClean _ h
      have hh : x ∘ reportWire L = dataReport := hXor _ _ fun i => by
        have hBit := congrFun hZero i
        change routeBasis L report x (reportWire L i) = false at hBit
        simpa only [cvqcPrivate5_routeBasis_report, Function.comp_apply, dataReport] using hBit
      exact hData (hh.symm.trans hx)
  · rw [if_neg hx]
    have hZero : ρ (reportXorBasis L a x) = 0 := by
      by_contra h
      have hZero := hClean _ h
      apply hx
      exact hXor _ _ fun i => by
        have hBit := congrFun hZero i
        change reportXorBasis L a x (reportWire L i) = false at hBit
        simpa only [hFlip, Function.comp_apply] using hBit
    simp only [hZero, ite_self]

/-- On a projected report branch, coherent copying is the fixed XOR of
that observed word and a projection on the original data addresses. -/
theorem routeBasis_select_report (L : Layout m n gates reports) (report : List (Fin n))
    (hR : report.length = reports) (ρ : QState m)
    (hClean : ∀ x, ρ x ≠ 0 → x ∘ reportWire L = fun _ => false)
    (a : Qubits reports) (x : Qubits m) :
    (if x ∘ reportWire L = a then ρ (routeBasis L report x) else 0) =
      if report.map (x ∘ dataWire L) = List.ofFn a then ρ (reportXorBasis L a x) else 0 := by
  let dataReport : Qubits reports := desiredReport report (x ∘ dataWire L)
  have hList := HonestSourceEval.take_report (fullEval ([] : Layered n) report)
    reports hR.le (x ∘ dataWire L)
  rw [List.take_of_length_le (by simpa only [List.length_ofFn] using hR.symm.le)] at hList
  change List.ofFn dataReport = report.map (x ∘ dataWire L) at hList
  have hWord : report.map (x ∘ dataWire L) = List.ofFn a ↔ dataReport = a := by
    rw [← hList]
    exact List.ofFn_injective.eq_iff
  rw [routeBasis_select_padded_report L report ρ hClean a x]
  exact if_congr hWord.symm rfl rfl

/-- Native execution on the data register preserves the clean report bank
until the explicit report copy is applied. -/
theorem embedded_report_clean (L : Layout m n gates reports) (c : Layered n) (ζ : QState m)
    (hζ : ∀ x, ζ x ≠ 0 → ¬reportDirty L x)
    (x : Qubits m) (hx : runLayered (Steane.embedCircuit (dataWire L) c) ζ x ≠ 0) :
    x ∘ reportWire L = fun _ => false := by
  funext i
  change x (reportWire L i) = false
  by_contra hi
  have hBit := Bool.eq_true_of_not_eq_false hi
  have hZero (u : Qubits n) : ζ (Steane.replaceBits (dataWire L) x u) = 0 := by
    by_contra hu
    apply hζ _ hu
    exact ⟨i, (Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => cvqcPrivate5_data_off_report L j i hj)).trans hBit⟩
  apply hx
  rw [Steane.runEmbedded_apply, show (fun u => ζ (Steane.replaceBits (dataWire L) x u)) = 0 from funext hZero]
  exact congrFun (Steane.runLayered_zero c) (x ∘ dataWire L)

/-- With fresh report bits, the report predicate of the interpreter has the
same probability as the corresponding measurement on the direct circuit. -/
theorem circuit_report_mass (L : Layout m n gates reports) (c : Layered n) (report : List (Fin n))
    (hG : c.flatten.length ≤ gates) (hR : report.length = reports) (ζ : QState m)
    (hζ : ∀ x, ζ x ≠ 0 → ¬reportDirty L x ∧
      installed L (evalWord (fullEval c report) (le_refl n)) (evalRoute reports (fullEval c report) (le_refl n)) x)
    (accept : Str → Bool) :
    (∑ x : Qubits m, if accept (List.ofFn (x ∘ reportWire L)) then ‖runLayered (circuit L) ζ x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if accept (report.map (x ∘ dataWire L)) then
        ‖runLayered (Steane.embedCircuit (dataWire L) c) ζ x‖ ^ 2 else 0 := by
  let ρ := runLayered (Steane.embedCircuit (dataWire L) c) ζ
  let toggle : Qubits m ≃ Qubits m := (cvqcPrivate5_routeBasis_involutive L report).toPerm
  have hReady (x : Qubits m) (hx : ρ x ≠ 0) (i : Fin reports) : x (reportWire L i) = false :=
    congrFun (embedded_report_clean L c ζ (fun y h => (hζ y h).1) x hx) i
  rw [circuit_eq_routed_native L c report hG ζ hζ]
  rw [← toggle.sum_comp (fun x : Qubits m => if accept (List.ofFn (x ∘ reportWire L)) then
    ‖ρ (routeBasis L report x)‖ ^ 2 else 0)]
  apply Finset.sum_congr rfl
  intro x _
  have hInv : routeBasis L report (toggle x) = x := cvqcPrivate5_routeBasis_involutive L report x
  rw [hInv]
  change (if accept (List.ofFn (toggle x ∘ reportWire L)) then ‖ρ x‖ ^ 2 else 0) =
    (if accept (report.map (x ∘ dataWire L)) then ‖ρ x‖ ^ 2 else 0)
  by_cases hx : ρ x = 0
  · simp [hx]
  · have hTarget : toggle x ∘ reportWire L = desiredReport report (x ∘ dataWire L) := by
      funext i
      change routeBasis L report x (reportWire L i) = _
      rw [cvqcPrivate5_routeBasis_report, hReady x hx i, Bool.false_xor]
    have hList := HonestSourceEval.take_report (fullEval c report) reports hR.le (x ∘ dataWire L)
    rw [List.take_of_length_le (by simpa only [List.length_ofFn] using hR.symm.le)] at hList
    change List.ofFn (desiredReport report (x ∘ dataWire L) : Qubits reports) = report.map (x ∘ dataWire L) at hList
    rw [hTarget, hList]

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedOutcome


set_option autoImplicit false

namespace QSampVerif.NativeMarkedOutcome

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

/-- Immutable input bits and the four fresh outputs of the marked-call
counter update. The missing bit denotes an active empty family. -/
inductive Wire where
  | active | good | expectedBad | missing | priorAbort | failure | wrong | abortNow | abortNext
  deriving DecidableEq

abbrev Layout (n : ℕ) := Wire ↪ Fin n

private theorem cvqcPrivate6_separate {n : ℕ} (L : Layout n) {a b : Wire} (h : a ≠ b) : L a ≠ L b :=
  fun e => h (L.injective e)

private theorem cvqcPrivate6_append_run {n : ℕ} (u v : List (Instr n)) (ψ : QState n) :
    runLayer (u ++ v) ψ = runLayer v (runLayer u ψ) := List.foldl_append ..

private def cvqcPrivate6_toggle {n : ℕ} (target : Fin n) (enabled : Qubits n → Bool) (x : Qubits n) : Qubits n :=
  Function.update x target (xor (x target) (enabled x))

private theorem cvqcPrivate6_toggle_inv {n : ℕ} (target : Fin n) (enabled : Qubits n → Bool)
    (hEnabled : ∀ x b, enabled (Function.update x target b) = enabled x) : Function.Involutive (cvqcPrivate6_toggle target enabled) := by
  intro x
  unfold cvqcPrivate6_toggle
  rw [Function.update_self, hEnabled, Function.update_idem, Bool.xor_assoc, Bool.xor_self,
    Bool.xor_false, Function.update_eq_self]

private theorem cvqcPrivate6_basis_of_toggle {n : ℕ} (word : List (Instr n)) (target : Fin n) (enabled : Qubits n → Bool)
    (hEnabled : ∀ x b, enabled (Function.update x target b) = enabled x)
    (hRun : ∀ ψ x, runLayer word ψ x = ψ (cvqcPrivate6_toggle target enabled x))
    (x : Qubits n) : runLayer word (basisAmplitudes x) = basisAmplitudes (cvqcPrivate6_toggle target enabled x) := by
  let T := cvqcPrivate6_toggle target enabled
  have hInv := cvqcPrivate6_toggle_inv target enabled hEnabled
  funext y
  have hEq : T y = x ↔ y = T x :=
    ⟨fun h => (hInv y).symm.trans (congrArg T h), fun h => (congrArg T h).trans (hInv x)⟩
  rw [hRun]
  change (if T y = x then (1 : ℂ) else 0) = (if y = T x then 1 else 0)
  simp only [hEq]

private def cvqcPrivate6_negativeAnd {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : List (Instr n) :=
  [.x b] ++ toffoli a b t hab hat hbt ++ [.x b]

private theorem cvqcPrivate6_negativeAnd_run {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ψ : QState n) (x : Qubits n) :
    runLayer (cvqcPrivate6_negativeAnd a b t hab hat hbt) ψ x = ψ (cvqcPrivate6_toggle t (fun y => y a && !(y b)) x) := by
  have xRun (φ : QState n) (y : Qubits n) :
      runLayer [.x b] φ y = φ (Function.update y b (!y b)) := by
    change (Instr.x b).apply φ y = _
    cases h : y b <;> simp [Instr.apply, apply1, xMat, h]
  simp only [cvqcPrivate6_negativeAnd, cvqcPrivate6_append_run, xRun, run_toffoli, Function.update_of_ne hab,
    Function.update_of_ne hbt.symm, Function.update_of_ne hbt, Function.update_self, Bool.not_not]
  apply congrArg ψ
  funext j
  by_cases hb : j = b
  · subst j
    simp [cvqcPrivate6_toggle, Function.update_of_ne hbt]
  · by_cases ht : j = t
    · subst j
      simp [cvqcPrivate6_toggle, Function.update_of_ne hbt.symm]
    · simp [cvqcPrivate6_toggle, Function.update_of_ne hb, Function.update_of_ne ht]

private def cvqcPrivate6_xorOr {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : List (Instr n) :=
  [.cnot a t hat] ++ [.cnot b t hbt] ++ toffoli a b t hab hat hbt

private theorem cvqcPrivate6_xorOr_run {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ψ : QState n) (x : Qubits n) :
    runLayer (cvqcPrivate6_xorOr a b t hab hat hbt) ψ x = ψ (cvqcPrivate6_toggle t (fun y => y a || y b) x) := by
  have hCnot (u : Fin n) (h : u ≠ t) (φ : QState n) (y : Qubits n) :
      runLayer [.cnot u t h] φ y = φ (Function.update y t (xor (y t) (y u))) := rfl
  simp only [cvqcPrivate6_xorOr, cvqcPrivate6_append_run, hCnot, run_toffoli, Function.update_of_ne hat,
    Function.update_of_ne hbt, Function.update_self, Function.update_idem, cvqcPrivate6_toggle]
  congr 1
  cases x a <;> cases x b <;> cases x t <;> rfl

private theorem cvqcPrivate6_negativeAnd_basis {n : ℕ} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Qubits n) :
    runLayer (cvqcPrivate6_negativeAnd a b t hab hat hbt) (basisAmplitudes x) =
      basisAmplitudes (cvqcPrivate6_toggle t (fun y => y a && !(y b)) x) := by
  apply cvqcPrivate6_basis_of_toggle
  · intro y d
    simp only [Function.update_of_ne hat, Function.update_of_ne hbt]
  · exact cvqcPrivate6_negativeAnd_run a b t hab hat hbt

private def cvqcPrivate6_compareAnd {n : ℕ} (a b c t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (hcb : c ≠ b) : List (Instr n) :=
  [.cnot c b hcb] ++ cvqcPrivate6_negativeAnd a b t hab hat hbt ++ [.cnot c b hcb]

private theorem cvqcPrivate6_compareAnd_run {n : ℕ} (a b c t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (hcb : c ≠ b) (hct : c ≠ t)
    (ψ : QState n) (x : Qubits n) :
    runLayer (cvqcPrivate6_compareAnd a b c t hab hat hbt hcb) ψ x =
      ψ (cvqcPrivate6_toggle t (fun y => y a && (y b == y c)) x) := by
  let T := cvqcPrivate6_toggle b (fun y : Qubits n => y c)
  let R := cvqcPrivate6_toggle t (fun y : Qubits n => y a && !(y b))
  have hCnot (η : QState n) (y : Qubits n) : runLayer [.cnot c b hcb] η y = η (T y) := rfl
  rw [cvqcPrivate6_compareAnd, cvqcPrivate6_append_run, cvqcPrivate6_append_run, hCnot, cvqcPrivate6_negativeAnd_run, hCnot]
  change ψ (T (R (T x))) = ψ (cvqcPrivate6_toggle t (fun y => y a && (y b == y c)) x)
  apply congrArg ψ
  funext j
  by_cases hb : j = b
  · subst j
    simp only [T, R, cvqcPrivate6_toggle, Function.update_self, Function.update_of_ne hbt,
      Function.update_of_ne hct, Function.update_of_ne hcb]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · by_cases ht : j = t
    · subst j
      simp only [T, R, cvqcPrivate6_toggle, Function.update_self, Function.update_of_ne hbt.symm, Function.update_of_ne hab]
      cases x b <;> cases x c <;> rfl
    · simp only [T, R, cvqcPrivate6_toggle, Function.update_of_ne hb, Function.update_of_ne ht]

private theorem cvqcPrivate6_compareAnd_basis {n : ℕ} (a b c t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (hcb : c ≠ b) (hct : c ≠ t) (x : Qubits n) :
    runLayer (cvqcPrivate6_compareAnd a b c t hab hat hbt hcb) (basisAmplitudes x) =
      basisAmplitudes (cvqcPrivate6_toggle t (fun y => y a && (y b == y c)) x) := by
  apply cvqcPrivate6_basis_of_toggle
  · intro y d
    simp only [Function.update_of_ne hat, Function.update_of_ne hbt, Function.update_of_ne hct]
  · exact cvqcPrivate6_compareAnd_run a b c t hab hat hbt hcb hct

private theorem cvqcPrivate6_or_basis {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Qubits n) :
    runLayer (cvqcPrivate6_xorOr a b t hab hat hbt) (basisAmplitudes x) =
      basisAmplitudes (cvqcPrivate6_toggle t (fun y => y a || y b) x) := by
  apply cvqcPrivate6_basis_of_toggle
  · intro y d
    simp only [Function.update_of_ne hat, Function.update_of_ne hbt]
  · exact cvqcPrivate6_xorOr_run a b t hab hat hbt

private def cvqcPrivate6_outcomeWord {n : ℕ} (L : Layout n) : List (Instr n) :=
  cvqcPrivate6_negativeAnd (L .active) (L .good) (L .failure)
    (cvqcPrivate6_separate L (by decide)) (cvqcPrivate6_separate L (by decide)) (cvqcPrivate6_separate L (by decide)) ++
  cvqcPrivate6_compareAnd (L .active) (L .good) (L .expectedBad) (L .wrong)
    (cvqcPrivate6_separate L (by decide)) (cvqcPrivate6_separate L (by decide)) (cvqcPrivate6_separate L (by decide)) (cvqcPrivate6_separate L (by decide)) ++
  cvqcPrivate6_xorOr (L .wrong) (L .missing) (L .abortNow)
    (cvqcPrivate6_separate L (by decide)) (cvqcPrivate6_separate L (by decide)) (cvqcPrivate6_separate L (by decide)) ++
  cvqcPrivate6_xorOr (L .priorAbort) (L .abortNow) (L .abortNext)
    (cvqcPrivate6_separate L (by decide)) (cvqcPrivate6_separate L (by decide)) (cvqcPrivate6_separate L (by decide))

/-- Record a counted failure and the next absorbing abort bit. -/
def circuit {n : ℕ} (L : Layout n) : Layered n := singletonLayers [cvqcPrivate6_outcomeWord L]

def resultBasis {n : ℕ} (L : Layout n) (x : Qubits n) : Qubits n :=
  let y := cvqcPrivate6_toggle (L .failure) (fun z => z (L .active) && !(z (L .good))) x
  let z := cvqcPrivate6_toggle (L .wrong) (fun q => q (L .active) && (q (L .good) == q (L .expectedBad))) y
  let w := cvqcPrivate6_toggle (L .abortNow) (fun q => q (L .wrong) || q (L .missing)) z
  cvqcPrivate6_toggle (L .abortNext) (fun q => q (L .priorAbort) || q (L .abortNow)) w

theorem circuit_basis {n : ℕ} (L : Layout n) (x : Qubits n) :
    runLayered (circuit L) (basisAmplitudes x) = basisAmplitudes (resultBasis L x) := by
  have hFlat : runLayered [cvqcPrivate6_outcomeWord L] (basisAmplitudes x) =
      runLayer (cvqcPrivate6_outcomeWord L) (basisAmplitudes x) := by simp only [runLayered, List.foldl_cons, List.foldl_nil]
  rw [circuit, singletonLayers_run, hFlat]
  simp only [cvqcPrivate6_outcomeWord, cvqcPrivate6_append_run]
  rw [cvqcPrivate6_negativeAnd_basis, cvqcPrivate6_compareAnd_basis _ _ _ _ _ _ _ _
    (cvqcPrivate6_separate L (show Wire.expectedBad ≠ Wire.wrong by decide)), cvqcPrivate6_or_basis, cvqcPrivate6_or_basis]
  rfl

/-- Appending the reversible report computation to an arbitrary coherent
branch records the derived bits without changing its amplitude. -/
theorem circuit_apply {n : ℕ} (L : Layout n) (ψ : QState n) (x : Qubits n) :
    runLayered (circuit L) ψ (resultBasis L x) = ψ x := by
  let f := cvqcPrivate6_toggle (L .failure) (fun y => y (L .active) && !(y (L .good)))
  let g := cvqcPrivate6_toggle (L .wrong) (fun y => y (L .active) && (y (L .good) == y (L .expectedBad)))
  let h := cvqcPrivate6_toggle (L .abortNow) (fun y => y (L .wrong) || y (L .missing))
  let k := cvqcPrivate6_toggle (L .abortNext) (fun y => y (L .priorAbort) || y (L .abortNow))
  have hNone (a b : Wire) (h : a ≠ b) (y : Qubits n) (bit : Bool) :
      Function.update y (L b) bit (L a) = y (L a) :=
    Function.update_of_ne (cvqcPrivate6_separate L h) bit y
  have hF : Function.Involutive f := cvqcPrivate6_toggle_inv _ _ (fun y b => by
    rw [hNone .active .failure (by decide), hNone .good .failure (by decide)])
  have hG : Function.Involutive g := cvqcPrivate6_toggle_inv _ _ (fun y b => by
    rw [hNone .active .wrong (by decide), hNone .good .wrong (by decide), hNone .expectedBad .wrong (by decide)])
  have hH : Function.Involutive h := cvqcPrivate6_toggle_inv _ _ (fun y b => by
    rw [hNone .wrong .abortNow (by decide), hNone .missing .abortNow (by decide)])
  have hK : Function.Involutive k := cvqcPrivate6_toggle_inv _ _ (fun y b => by
    rw [hNone .priorAbort .abortNext (by decide), hNone .abortNow .abortNext (by decide)])
  have hFlat : runLayered [cvqcPrivate6_outcomeWord L] ψ = runLayer (cvqcPrivate6_outcomeWord L) ψ := by
    simp only [runLayered, List.foldl_cons, List.foldl_nil]
  rw [circuit, singletonLayers_run, hFlat]
  simp only [cvqcPrivate6_outcomeWord, cvqcPrivate6_append_run]
  rw [cvqcPrivate6_xorOr_run, cvqcPrivate6_xorOr_run, cvqcPrivate6_compareAnd_run _ _ _ _ _ _ _ _
    (cvqcPrivate6_separate L (show Wire.expectedBad ≠ Wire.wrong by decide)), cvqcPrivate6_negativeAnd_run]
  change ψ (f (g (h (k (k (h (g (f x)))))))) = ψ x
  rw [hK, hH, hG, hF]

theorem circuit_valid {n : ℕ} (L : Layout n) : ∀ l ∈ circuit L, LayerOk l :=
  singletonLayers_layerOk _

theorem resultBasis_read {n : ℕ} (L : Layout n) (x : Qubits n)
    (hFailure : x (L .failure) = false) (hWrong : x (L .wrong) = false)
    (hNow : x (L .abortNow) = false) (hNext : x (L .abortNext) = false) :
    let z := resultBasis L x
    z (L .failure) = (x (L .active) && !(x (L .good))) ∧
      z (L .abortNext) = (x (L .priorAbort) || ((x (L .active) && (x (L .good) == x (L .expectedBad))) || x (L .missing))) := by
  have hSep (a b : Wire) (h : a ≠ b) : L a ≠ L b := cvqcPrivate6_separate L h
  simp only [resultBasis, cvqcPrivate6_toggle]
  constructor
  · rw [Function.update_of_ne (hSep .failure .abortNext (by decide)),
      Function.update_of_ne (hSep .failure .abortNow (by decide)),
      Function.update_of_ne (hSep .failure .wrong (by decide)), Function.update_self, hFailure, Bool.false_xor]
  · rw [Function.update_self]
    have hErase (a b : Wire) (h : a ≠ b) (w : Qubits n) (d : Bool) :
        Function.update w (L b) d (L a) = w (L a) := Function.update_of_ne (hSep a b h) d w
    simp only [hErase .abortNext .abortNow (by decide), hErase .abortNext .wrong (by decide),
      hErase .abortNext .failure (by decide), hErase .priorAbort .abortNow (by decide),
      hErase .priorAbort .wrong (by decide), hErase .priorAbort .failure (by decide),
      hErase .abortNow .wrong (by decide), hErase .abortNow .failure (by decide),
      hErase .wrong .failure (by decide), hErase .active .failure (by decide),
      hErase .good .failure (by decide), hErase .expectedBad .failure (by decide), hErase .missing .wrong (by decide),
      hErase .missing .failure (by decide), Function.update_self, hNext, hNow, hWrong, Bool.false_xor]


theorem circuit_numInstr {n : ℕ} (L : Layout n) : numInstr (circuit L) = 158 := by
  rw [circuit, singletonLayers_numInstr]
  simp [numInstr, cvqcPrivate6_outcomeWord, cvqcPrivate6_negativeAnd, cvqcPrivate6_compareAnd, cvqcPrivate6_xorOr, toffoli_length]

theorem resultBasis_off_record {n : ℕ} (L : Layout n) (x : Qubits n) (j : Fin n)
    (hFailure : j ≠ L .failure) (hWrong : j ≠ L .wrong)
    (hNow : j ≠ L .abortNow) (hNext : j ≠ L .abortNext) :
    resultBasis L x j = x j := by
  simp only [resultBasis, cvqcPrivate6_toggle, Function.update_of_ne hFailure, Function.update_of_ne hWrong,
    Function.update_of_ne hNow, Function.update_of_ne hNext]

theorem resultBasis_agree {n : ℕ} (L : Layout n) (x y : Qubits n)
    (h : ∀ w, x (L w) = y (L w)) : ∀ w, resultBasis L x (L w) = resultBasis L y (L w) := by
  have preserve {u v : Qubits n} (huv : ∀ w, u (L w) = v (L w))
      (w : Wire) (f : Qubits n → Bool) (hf : f u = f v) :
      ∀ j, cvqcPrivate6_toggle (L w) f u (L j) = cvqcPrivate6_toggle (L w) f v (L j) := by
    intro j
    by_cases hej : L j = L w
    · rw [hej]
      simp only [cvqcPrivate6_toggle, Function.update_self, huv w, hf]
    · simp only [cvqcPrivate6_toggle, Function.update_of_ne hej, huv j]
  have hFailure := preserve h .failure (fun z => z (L .active) && !(z (L .good)))
    (by rw [h .active, h .good])
  have hWrong := preserve hFailure .wrong (fun z => z (L .active) && (z (L .good) == z (L .expectedBad)))
    (by rw [hFailure .active, hFailure .good, hFailure .expectedBad])
  have hNow := preserve hWrong .abortNow (fun z => z (L .wrong) || z (L .missing))
    (by rw [hWrong .wrong, hWrong .missing])
  exact preserve hNow .abortNext (fun z => z (L .priorAbort) || z (L .abortNow))
    (by rw [hNow .priorAbort, hNow .abortNow])

theorem resultBasis_surjective {n : ℕ} (L : Layout n) : Function.Surjective (resultBasis L) := by
  have hRead (x : Qubits n) (a b : Wire) (h : a ≠ b) (z : Bool) :
      Function.update x (L b) z (L a) = x (L a) :=
    Function.update_of_ne (cvqcPrivate6_separate L h) z x
  exact (cvqcPrivate6_toggle_inv (L .abortNext) (fun x => x (L .priorAbort) || x (L .abortNow)) (by
    intro x z
    rw [hRead x .priorAbort .abortNext (by decide), hRead x .abortNow .abortNext (by decide)])).surjective.comp
    ((cvqcPrivate6_toggle_inv (L .abortNow) (fun x => x (L .wrong) || x (L .missing)) (by
      intro x z
      rw [hRead x .wrong .abortNow (by decide), hRead x .missing .abortNow (by decide)])).surjective.comp
      ((cvqcPrivate6_toggle_inv (L .wrong) (fun x => x (L .active) && (x (L .good) == x (L .expectedBad))) (by
        intro x z
        rw [hRead x .active .wrong (by decide), hRead x .good .wrong (by decide),
          hRead x .expectedBad .wrong (by decide)])).surjective.comp
        (cvqcPrivate6_toggle_inv (L .failure) (fun x => x (L .active) && !(x (L .good))) (by
          intro x z
          rw [hRead x .active .failure (by decide), hRead x .good .failure (by decide)])).surjective))

/-- The two relevant native output bits implement exactly the mathematical
counter update on a kept report from the stopped source instrument. -/
theorem resultBasis_counter {n K d m : ℕ} {F : Type*} (L : Layout m) (x : Qubits m)
    (old : SourceCounters n K d) (marked bad expectedBad : Bool) (family : Option F)
    (hGood : x (L .good) = !bad) (hChosen : x (L .expectedBad) = expectedBad)
    (hAbort : x (L .priorAbort) = old.aborted)
    (hActive : x (L .active) = (match sourceSubstitution old.marks.val d marked family with
      | .paired _ => true
      | _ => false))
    (hMissing : x (L .missing) = (match sourceSubstitution old.marks.val d marked family with
      | .abort => true
      | _ => false))
    (hFailure : x (L .failure) = false) (hWrong : x (L .wrong) = false)
    (hNow : x (L .abortNow) = false) (hNext : x (L .abortNext) = false) :
    let report : SourceMarkedReport F := .keep marked family bad expectedBad
    (resultBasis L x) (L .failure) = report.countedFailure old ∧
      (resultBasis L x) (L .abortNext) = (report.advance old).aborted := by
  obtain ⟨hF, hA⟩ := resultBasis_read L x hFailure hWrong hNow hNext
  rw [hGood, hActive, Bool.not_not] at hF
  rw [hGood, hChosen, hAbort, hActive, hMissing] at hA
  dsimp only
  rw [hF, hA]
  have hWrongSide : ((!bad) == expectedBad) = (bad != expectedBad) := by
    cases bad <;> cases expectedBad <;> rfl
  cases hCase : sourceSubstitution old.marks.val d marked family <;>
    simp [SourceMarkedReport.countedFailure, SourceMarkedReport.advance, SourceMarkedReport.newAbort, hCase, hWrongSide]

end QSampVerif.NativeMarkedOutcome

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePhysicalTranscript


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix
open NativePacket (coreWire packetWire withPacket)

private theorem cvqcPrivate7_packet_ne_core (n r : ℕ) (i : Fin r) (j : Fin n) :
    packetWire n r i ≠ coreWire n r j := by
  intro he
  have hv := congrArg Fin.val he
  change n + i.val = j.val at hv
  have hj := j.isLt
  omega

private def cvqcPrivate7_reportLayout {n m : ℕ} (data : Fin n ↪ Fin m) (out : List (Fin n)) :
    NativeWireGather.Layout (m + out.length) n out.length where
  input := data.trans (coreWire m out.length)
  output := packetWire m out.length
  disjoint := fun i j => (cvqcPrivate7_packet_ne_core m out.length j (data i)).symm
  route := fun j => some (out.get j)

/-- Copy the original measured wires into a separate raw-report bank.
Repeated measured wires are copied to separate report positions. -/
def copyReport {n m : ℕ} (data : Fin n ↪ Fin m) (out : List (Fin n)) : Layered (m + out.length) :=
  NativeWireGather.circuit (cvqcPrivate7_reportLayout data out)

theorem copyReport_numInstr_le {n m : ℕ} (data : Fin n ↪ Fin m) (out : List (Fin n)) :
    numInstr (copyReport data out) ≤ out.length := NativeWireGather.circuit_numInstr_le _

/-- The copy operation acts as the original computational-basis projection
on each report fiber, with arbitrary amplitudes on every spectator wire. -/
theorem copyReport_withPacket {n m : ℕ} (data : Fin n ↪ Fin m) (out : List (Fin n))
    (ψ : QState m) (x : Qubits (m + out.length)) :
    runLayered (copyReport data out) (withPacket ψ (fun _ => false)) x =
      if ∀ j : Fin out.length,
        (x ∘ coreWire m out.length) (data (out.get j)) = (x ∘ packetWire m out.length) j
      then ψ (x ∘ coreWire m out.length) else 0 := by
  let L := cvqcPrivate7_reportLayout data out
  let y := NativeWireGather.gatherBasis L x
  rw [copyReport, NativeWireGather.run_circuit]
  change withPacket ψ (fun _ => false) y = _
  have hCore : y ∘ coreWire m out.length = x ∘ coreWire m out.length := by
    funext j
    exact NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨a, h⟩ => cvqcPrivate7_packet_ne_core m out.length a j h)
  have hReport : y ∘ packetWire m out.length = (fun _ => false) ↔
      ∀ j : Fin out.length,
        (x ∘ coreWire m out.length) (data (out.get j)) = (x ∘ packetWire m out.length) j := by
    have hBit (j : Fin out.length) :
        y (packetWire m out.length j) =
          xor (x (packetWire m out.length j)) ((x ∘ coreWire m out.length) (data (out.get j))) :=
      NativeWireGather.gatherBasis_output L x j
    have hXor (a b : Bool) : xor a b = false ↔ b = a := by cases a <;> cases b <;> decide
    constructor
    · intro h j
      exact (hXor _ _).mp ((hBit j).symm.trans (congrFun h j))
    · intro h
      funext j
      exact (hBit j).trans ((hXor _ _).mpr (h j))
  simp only [NativePacket.withPacket, hCore, hReport]

/-- Each raw-report fiber is the original projected quantum amplitude,
with all other scratch still in its zero-initialized embedding. -/
theorem copyReport_fiber {n m : ℕ} (data : Fin n ↪ Fin m) (out : List (Fin n))
    (ψ : QState n) (x : Qubits (m + out.length)) :
    runLayered (copyReport data out) (Steane.onRegister (data.trans (coreWire m out.length)) ψ) x =
      Steane.onRegister data (project out (x ∘ packetWire m out.length) ψ) (x ∘ coreWire m out.length) := by
  rw [← Steane.onRegister_comp, ← Steane.withPacket_zero_onRegister, copyReport_withPacket]
  by_cases h : ∀ j : Fin out.length,
      (x ∘ coreWire m out.length) (data (out.get j)) = (x ∘ packetWire m out.length) j
  · have h' : ∀ j : Fin out.length,
        ((x ∘ coreWire m out.length) ∘ data) (out.get j) = (x ∘ packetWire m out.length) j := h
    simp only [Steane.onRegister, project, if_pos h, if_pos h']
  · have h' : ¬ ∀ j : Fin out.length,
        ((x ∘ coreWire m out.length) ∘ data) (out.get j) = (x ∘ packetWire m out.length) j := h
    simp only [Steane.onRegister, project, if_neg h, if_neg h', ite_self]


private def cvqcPrivate7_reportList {n : ℕ} : Option (RoundStep n) → List (Fin n)
  | none => []
  | some s => s.outW

private def cvqcPrivate7_responseWord {n : ℕ} (m : Str) : Option (RoundStep n) → Layered n
  | none => []
  | some s => s.nativeResponse m

private def cvqcPrivate7_replyEquiv {n : ℕ} (s : Option (RoundStep n)) : Qubits (cvqcPrivate7_reportList s).length ≃ Outcome s := by
  cases s with
  | none =>
    exact ⟨fun _ => (), fun _ i => i.elim0, fun x => funext fun i => i.elim0, fun u => by cases u; rfl⟩
  | some s => exact Equiv.refl _

private theorem cvqcPrivate7_responseWord_project {n : ℕ} (s : Option (RoundStep n)) (m : Str) (ψ : QState n)
    (a : Qubits (cvqcPrivate7_reportList s).length) :
    project (cvqcPrivate7_reportList s) a (runLayered (cvqcPrivate7_responseWord m s) ψ) = response s m ψ (cvqcPrivate7_replyEquiv s a) := by
  cases s with
  | none => funext x; simp [cvqcPrivate7_responseWord, cvqcPrivate7_reportList, project, response, runLayered]
  | some s =>
    change project s.outW a (runLayered (s.nativeResponse m) ψ) =
      project s.outW a (runLayered s.circ (loadX s.inW (padEnc m) ψ))
    rw [s.nativeResponse_run, s.responseMatrix_mulVec]

private theorem cvqcPrivate7_append_run {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

private def cvqcPrivate7_recordRound {n m : ℕ} (s : Option (RoundStep n)) (msg : Str)
    (data : Fin n ↪ Fin m) (tail : Layered m) : Layered (m + (cvqcPrivate7_reportList s).length) :=
  let r := (cvqcPrivate7_reportList s).length
  Steane.embedCircuit (data.trans (coreWire m r)) (cvqcPrivate7_responseWord msg s) ++
    copyReport data (cvqcPrivate7_reportList s) ++
    Steane.embedCircuit (coreWire m r) tail

private theorem cvqcPrivate7_recordRound_fiber {n m : ℕ} (s : Option (RoundStep n)) (msg : Str)
    (data : Fin n ↪ Fin m) (tail : Layered m) (ψ : QState n) (x : Qubits (m + (cvqcPrivate7_reportList s).length)) :
    let r := (cvqcPrivate7_reportList s).length
    runLayered (cvqcPrivate7_recordRound s msg data tail)
      (Steane.onRegister (data.trans (coreWire m r)) ψ) x =
    runLayered tail
      (Steane.onRegister data (response s msg ψ (cvqcPrivate7_replyEquiv s (x ∘ packetWire m r))))
        (x ∘ coreWire m r) := by
  let r := (cvqcPrivate7_reportList s).length
  let core := coreWire m r
  let record := packetWire m r
  let φ := runLayered (cvqcPrivate7_responseWord msg s) ψ
  dsimp only [cvqcPrivate7_recordRound]
  rw [cvqcPrivate7_append_run, cvqcPrivate7_append_run, Steane.run_onRegister, Steane.runEmbedded_apply]
  have hFiber :
      (fun y => runLayered (copyReport data (cvqcPrivate7_reportList s)) (Steane.onRegister (data.trans core) φ)
        (Steane.replaceBits core x y)) =
        Steane.onRegister data (response s msg ψ (cvqcPrivate7_replyEquiv s (x ∘ record))) := by
    funext y
    rw [copyReport_fiber]
    have hCore : Steane.replaceBits core x y ∘ core = y := funext (Steane.replaceBits_inside _ _ _)
    have hPacket : Steane.replaceBits core x y ∘ record = x ∘ record := by
      funext j
      exact Steane.replaceBits_outside _ _ _ _
        (fun ⟨i, hi⟩ => cvqcPrivate7_packet_ne_core m r j i hi.symm)
    change Steane.onRegister data
        (project (cvqcPrivate7_reportList s) (Steane.replaceBits core x y ∘ record) φ) (Steane.replaceBits core x y ∘ core) = _
    rw [hCore, hPacket, cvqcPrivate7_responseWord_project s msg ψ]
  exact congrArg (fun input => runLayered tail input (x ∘ core)) hFiber

/-- The quantum transcript recorder keeps only the original data and the
exact number of raw report bits in the requested round prefix. -/
def coherentWidth (P : Prover) : ℕ → ℕ → ℕ
  | _, 0 => P.n
  | i, k + 1 => coherentWidth P (i + 1) k + (cvqcPrivate7_reportList P.steps[i]?).length

def coherentDataWire (P : Prover) : (i k : ℕ) → Fin P.n ↪ Fin (coherentWidth P i k)
  | _, 0 => Function.Embedding.refl _
  | i, k + 1 => (coherentDataWire P (i + 1) k).trans
      (coreWire (coherentWidth P (i + 1) k) (cvqcPrivate7_reportList P.steps[i]?).length)

/-- An exact ordered transcript recording circuit for a fixed message tape. -/
def coherentCircuit (P : Prover) (message : ℕ → Str) : (i k : ℕ) → Layered (coherentWidth P i k)
  | _, 0 => []
  | i, k + 1 => cvqcPrivate7_recordRound P.steps[i]? (message i) (coherentDataWire P (i + 1) k)
      (coherentCircuit P message (i + 1) k)

def coherentPath (P : Prover) : (i k : ℕ) → Qubits (coherentWidth P i k) → Path P i k
  | _, 0, _ => ()
  | i, k + 1, x =>
    let m := coherentWidth P (i + 1) k
    let r := (cvqcPrivate7_reportList P.steps[i]?).length
    (cvqcPrivate7_replyEquiv P.steps[i]? (x ∘ packetWire m r),
      coherentPath P (i + 1) k (x ∘ coreWire m r))

/-- Each coherent native report fiber is exactly the corresponding
unnormalized branch of the quantum interaction. -/
theorem coherentCircuit_fiber (P : Prover) (message : ℕ → Str) (i k : ℕ) (ψ : QState P.n)
    (x : Qubits (coherentWidth P i k)) :
    runLayered (coherentCircuit P message i k) (Steane.onRegister (coherentDataWire P i k) ψ) x =
      pathState P message i k (coherentPath P i k x) ψ (x ∘ coherentDataWire P i k) := by
  induction k generalizing i ψ with
  | zero =>
    change Steane.onRegister (Function.Embedding.refl _) ψ x = ψ x
    have h : Steane.outsideZero (Function.Embedding.refl (Fin P.n)) x :=
      fun a ha => (ha ⟨a, rfl⟩).elim
    simp only [Steane.onRegister, if_pos h]
    rfl
  | succ k ih =>
    let m := coherentWidth P (i + 1) k
    let r := (cvqcPrivate7_reportList P.steps[i]?).length
    let core := coreWire m r
    let packet := packetWire m r
    let data := coherentDataWire P (i + 1) k
    let tail := coherentCircuit P message (i + 1) k
    let φ := response P.steps[i]? (message i) ψ (cvqcPrivate7_replyEquiv P.steps[i]? (x ∘ packet))
    change runLayered (cvqcPrivate7_recordRound P.steps[i]? (message i) data tail)
      (Steane.onRegister (data.trans core) ψ) x =
      pathState P message (i + 1) k (coherentPath P (i + 1) k (x ∘ core)) φ ((x ∘ core) ∘ data)
    exact (cvqcPrivate7_recordRound_fiber P.steps[i]? (message i) data tail ψ x).trans (ih _ _ _)

private def cvqcPrivate7_splitPacket (m r : ℕ) : Qubits (m + r) ≃ Qubits m × Qubits r :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)

private def cvqcPrivate7_unitPrefix (α : Type) : α ≃ Unit × α where
  toFun := fun x => ((), x)
  invFun := Prod.snd
  left_inv := fun _ => rfl
  right_inv := fun ⟨(), _⟩ => rfl

private def cvqcPrivate7_rotatePrefix (α β γ : Type) : (α × β) × γ ≃ (γ × α) × β where
  toFun := fun x => ((x.2, x.1.1), x.1.2)
  invFun := fun x => ((x.1.2, x.2), x.1.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The ambient recorder basis splits into the original ordered report path
and the prover's remaining data. -/
def coherentBasisEquiv (P : Prover) : (i k : ℕ) → Qubits (coherentWidth P i k) ≃ Path P i k × Qubits P.n
  | _, 0 => cvqcPrivate7_unitPrefix _
  | i, k + 1 =>
    (cvqcPrivate7_splitPacket _ _).trans
      ((Equiv.prodCongr (coherentBasisEquiv P (i + 1) k) (cvqcPrivate7_replyEquiv P.steps[i]?)).trans (cvqcPrivate7_rotatePrefix _ _ _))

theorem coherentBasisEquiv_apply (P : Prover) (i k : ℕ) (x : Qubits (coherentWidth P i k)) :
    coherentBasisEquiv P i k x = (coherentPath P i k x, x ∘ coherentDataWire P i k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    let m := coherentWidth P (i + 1) k
    let r := (cvqcPrivate7_reportList P.steps[i]?).length
    let core := coreWire m r
    let packet := packetWire m r
    let a := cvqcPrivate7_replyEquiv P.steps[i]? (x ∘ packet)
    change ((a, (coherentBasisEquiv P (i + 1) k (x ∘ core)).1),
      (coherentBasisEquiv P (i + 1) k (x ∘ core)).2) =
      ((a, coherentPath P (i + 1) k (x ∘ core)), (x ∘ core) ∘ coherentDataWire P (i + 1) k)
    rw [ih]

/-- A predicate of the coherently recorded reports has exactly the original
projected-path Born probability. -/
theorem coherentCircuit_event (P : Prover) (message : ℕ → Str) (i k : ℕ) (ψ : QState P.n)
    (event : Transcript → Bool) :
    (∑ x : Qubits (coherentWidth P i k), if event (pathTranscript P message i k (coherentPath P i k x)) then
      ‖runLayered (coherentCircuit P message i k) (Steane.onRegister (coherentDataWire P i k) ψ) x‖ ^ 2 else 0) =
    ∑ path : Path P i k, if event (pathTranscript P message i k path) then
      bornWeight (pathState P message i k path ψ) else 0 := by
  simp only [coherentCircuit_fiber]
  rw [Fintype.sum_equiv (coherentBasisEquiv P i k) _
    (fun z => if event (pathTranscript P message i k z.1) then
      ‖pathState P message i k z.1 ψ z.2‖ ^ 2 else 0)
    (by intro x; rw [coherentBasisEquiv_apply]), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro path _
  by_cases h : event (pathTranscript P message i k path) <;> simp [bornWeight, h]

private def cvqcPrivate7_responseCost {n : ℕ} : Option (RoundStep n) → ℕ
  | none => 0
  | some s => n + numInstr s.circ + s.outW.length

/-- A cost bound for compiling fixed-round messages, including the native
mask for the original possibly repeated input wires. -/
def coherentCost (P : Prover) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, k + 1 => cvqcPrivate7_responseCost P.steps[i]? + coherentCost P (i + 1) k

private theorem cvqcPrivate7_responseWord_cost {n : ℕ} (s : Option (RoundStep n)) (message : Str) :
    numInstr (cvqcPrivate7_responseWord message s) + (cvqcPrivate7_reportList s).length ≤ cvqcPrivate7_responseCost s := by
  cases s with
  | none => simp [cvqcPrivate7_responseWord, cvqcPrivate7_reportList, cvqcPrivate7_responseCost, numInstr]
  | some s => exact Nat.add_le_add_right (s.nativeResponse_numInstr_le message) _

private theorem cvqcPrivate7_numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

theorem coherentCircuit_numInstr_le (P : Prover) (message : ℕ → Str) (i k : ℕ) :
    numInstr (coherentCircuit P message i k) ≤ coherentCost P i k := by
  induction k generalizing i with
  | zero => simp [coherentCircuit, coherentCost, numInstr]
  | succ k ih =>
    let s := P.steps[i]?
    let data := coherentDataWire P (i + 1) k
    let tail := coherentCircuit P message (i + 1) k
    change numInstr (cvqcPrivate7_recordRound s (message i) data tail) ≤ _
    simp only [cvqcPrivate7_recordRound, cvqcPrivate7_numInstr_append, NativeRoutedLookup.embedCircuit_numInstr, coherentCost]
    have h := (Nat.add_le_add_left (copyReport_numInstr_le data (cvqcPrivate7_reportList s)) (numInstr (cvqcPrivate7_responseWord (message i) s))).trans
      (cvqcPrivate7_responseWord_cost s (message i))
    exact Nat.add_le_add h (ih (i + 1))

private theorem cvqcPrivate7_responseWord_valid {n : ℕ} (s : Option (RoundStep n)) (message : Str) :
    ∀ l ∈ cvqcPrivate7_responseWord message s, LayerOk l := by
  cases s with
  | none => simp [cvqcPrivate7_responseWord]
  | some s => exact s.nativeResponse_layerOk message

theorem coherentCircuit_valid (P : Prover) (message : ℕ → Str) (i k : ℕ) :
    ∀ l ∈ coherentCircuit P message i k, LayerOk l := by
  induction k generalizing i with
  | zero => simp [coherentCircuit]
  | succ k ih =>
    let s := P.steps[i]?
    let data := coherentDataWire P (i + 1) k
    let tail := coherentCircuit P message (i + 1) k
    change ∀ l ∈ cvqcPrivate7_recordRound s (message i) data tail, LayerOk l
    intro l hl
    simp only [cvqcPrivate7_recordRound, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact NativeRoutedLookup.embedCircuit_valid _ _ (cvqcPrivate7_responseWord_valid s (message i)) _ hl
    · exact NativeWireGather.circuit_valid (cvqcPrivate7_reportLayout data (cvqcPrivate7_reportList s)) _ hl
    · exact NativeRoutedLookup.embedCircuit_valid _ _ (ih (i + 1)) _ hl

private theorem cvqcPrivate7_stepCost_le_size (P : Prover) (s : RoundStep P.n) (h : s ∈ P.steps) :
    numInstr s.circ + s.outW.length ≤ P.size := by
  let cost : RoundStep P.n → ℕ := fun t => t.inW.length + numInstr t.circ + t.outW.length
  have hs : cost s ≤ (P.steps.map cost).sum := List.le_sum_of_mem (List.mem_map_of_mem h)
  change numInstr s.circ + s.outW.length ≤ P.n + (P.steps.map cost).sum
  dsimp only [cost] at hs ⊢
  omega

private theorem cvqcPrivate7_reportList_length_le_size (P : Prover) (i : ℕ) :
    (cvqcPrivate7_reportList P.steps[i]?).length ≤ P.size := by
  cases h : P.steps[i]? with
  | none => simp [cvqcPrivate7_reportList]
  | some s =>
    have hStep := cvqcPrivate7_stepCost_le_size P s (List.mem_of_getElem? h)
    simpa only [cvqcPrivate7_reportList] using (Nat.le_add_left s.outW.length (numInstr s.circ)).trans hStep

theorem coherentWidth_le (P : Prover) (i k : ℕ) :
    coherentWidth P i k ≤ P.n + k * P.size := by
  induction k generalizing i with
  | zero => simp [coherentWidth]
  | succ k ih =>
    rw [coherentWidth, Nat.succ_mul]
    exact (Nat.add_le_add (ih (i + 1)) (cvqcPrivate7_reportList_length_le_size P i)).trans_eq (by omega)

private theorem cvqcPrivate7_responseCost_le (P : Prover) (i : ℕ) :
    cvqcPrivate7_responseCost P.steps[i]? ≤ P.n + P.size := by
  cases h : P.steps[i]? with
  | none => simp [cvqcPrivate7_responseCost]
  | some s =>
    have hStep := cvqcPrivate7_stepCost_le_size P s (List.mem_of_getElem? h)
    change P.n + numInstr s.circ + s.outW.length ≤ P.n + P.size
    omega

theorem coherentCost_le (P : Prover) (i k : ℕ) :
    coherentCost P i k ≤ k * (P.n + P.size) := by
  induction k generalizing i with
  | zero => simp [coherentCost]
  | succ k ih =>
    rw [coherentCost, Nat.succ_mul]
    exact (Nat.add_le_add (cvqcPrivate7_responseCost_le P i) (ih (i + 1))).trans_eq (Nat.add_comm _ _)

private theorem cvqcPrivate7_replaceBits_trans_restrict {n m l : ℕ} (e : Fin n ↪ Fin m) (f : Fin m ↪ Fin l)
    (x : Qubits l) (v : Qubits n) :
    Steane.replaceBits (e.trans f) x v ∘ f = Steane.replaceBits e (x ∘ f) v := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    exact (Steane.replaceBits_inside (e.trans f) x v i).trans
      (Steane.replaceBits_inside e (x ∘ f) v i).symm
  · have h' : f j ∉ Set.range (e.trans f) := by
      rintro ⟨i, hi⟩
      exact h ⟨i, f.injective hi⟩
    exact (Steane.replaceBits_outside (e.trans f) x v (f j) h').trans
      (Steane.replaceBits_outside e (x ∘ f) v j h).symm

theorem coherentPath_replaceData (P : Prover) (i k : ℕ)
    (x : Qubits (coherentWidth P i k)) (v : Qubits P.n) :
    coherentPath P i k (Steane.replaceBits (coherentDataWire P i k) x v) = coherentPath P i k x := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    let m := coherentWidth P (i + 1) k
    let r := (cvqcPrivate7_reportList P.steps[i]?).length
    let data := coherentDataWire P (i + 1) k
    let core := coreWire m r
    let packet := packetWire m r
    let y := Steane.replaceBits (data.trans core) x v
    have hPacket : y ∘ packet = x ∘ packet := by
      funext j
      exact Steane.replaceBits_outside (data.trans core) x v (packet j)
        (fun ⟨a, ha⟩ => cvqcPrivate7_packet_ne_core m r j (data a) ha.symm)
    have hCore : y ∘ core = Steane.replaceBits data (x ∘ core) v :=
      cvqcPrivate7_replaceBits_trans_restrict data core x v
    change (cvqcPrivate7_replyEquiv P.steps[i]? (y ∘ packet), coherentPath P (i + 1) k (y ∘ core)) =
      (cvqcPrivate7_replyEquiv P.steps[i]? (x ∘ packet), coherentPath P (i + 1) k (x ∘ core))
    rw [hPacket, hCore, ih]

/-- The unnormalized payload selected by any transcript event agrees on
every operator expectation with the corresponding projected interaction.
The report registers persist when the embedded operator acts on the payload. -/
theorem coherentCircuit_effect (P : Prover) (message : ℕ → Str) (i k : ℕ) (ψ : QState P.n)
    (event : Transcript → Bool) (M : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let out := runLayered (coherentCircuit P message i k) (Steane.onRegister (coherentDataWire P i k) ψ)
    (∑ x : Qubits (coherentWidth P i k), if event (pathTranscript P message i k (coherentPath P i k x)) then
      star (out x) * (embedOp M (coherentDataWire P i k) *ᵥ out) x else 0) =
    ∑ path : Path P i k, if event (pathTranscript P message i k path) then
      ∑ y : Qubits P.n, star (pathState P message i k path ψ y) *
        (M *ᵥ pathState P message i k path ψ) y else 0 := by
  let out := runLayered (coherentCircuit P message i k) (Steane.onRegister (coherentDataWire P i k) ψ)
  let data := coherentDataWire P i k
  let branch := fun p => pathState P message i k p ψ
  let value := fun z : Path P i k × Qubits P.n =>
    if event (pathTranscript P message i k z.1) then star (branch z.1 z.2) * (M *ᵥ branch z.1) z.2 else 0
  have hFiber (x : Qubits (coherentWidth P i k)) : out x = branch (coherentPath P i k x) (x ∘ data) :=
    coherentCircuit_fiber P message i k ψ x
  dsimp only
  trans ∑ z : Path P i k × Qubits P.n, value z
  · refine Fintype.sum_equiv (coherentBasisEquiv P i k) _ _ (fun x => ?_)
    rw [coherentBasisEquiv_apply]
    change (if event (pathTranscript P message i k (coherentPath P i k x)) then
      star (out x) * (embedOp M data *ᵥ out) x else 0) = _
    simp only [value, hFiber, NativeFirstSuccess.embedOp_mulVec_fiber]
    congr 3
    funext v
    rw [coherentPath_replaceData]
    rw [show Steane.replaceBits data x v ∘ data = v from funext (Steane.replaceBits_inside data x v)]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : event (pathTranscript P message i k p) <;> simp [value, branch, h]


/-- The physical report wires in chronological order. Their order and lengths
are exactly the original prover's report list, also for missing rounds. -/
def coherentReportWires (P : Prover) : (i k : ℕ) → List (List (Fin (coherentWidth P i k)))
  | _, 0 => []
  | i, k + 1 =>
    let m := coherentWidth P (i + 1) k
    let r := (cvqcPrivate7_reportList P.steps[i]?).length
    List.ofFn (packetWire m r : Fin r → Fin (m + r)) ::
      (coherentReportWires P (i + 1) k).map (fun row => row.map (coreWire m r))

private theorem cvqcPrivate7_replyEquiv_raw {n : ℕ} (s : Option (RoundStep n)) (a : Qubits (cvqcPrivate7_reportList s).length) :
    reply s (cvqcPrivate7_replyEquiv s a) = List.ofFn a := by cases s <;> rfl

theorem coherentReportWires_read (P : Prover) (message : ℕ → Str) (i k : ℕ) (x : Qubits (coherentWidth P i k)) :
    (coherentReportWires P i k).map (fun row => row.map x) =
      (pathTranscript P message i k (coherentPath P i k x)).map Prod.snd := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    let m := coherentWidth P (i + 1) k
    let r := (cvqcPrivate7_reportList P.steps[i]?).length
    let core := coreWire m r
    let report := packetWire m r
    let tail := coherentReportWires P (i + 1) k
    let z : Qubits (m + r) := x
    let rhs := pathTranscript P message (i + 1) k (coherentPath P (i + 1) k (z ∘ core))
    change (List.ofFn (report : Fin r → Fin (m + r))).map z ::
      (tail.map (fun row => row.map core)).map (fun row => row.map z) =
      reply P.steps[i]? (cvqcPrivate7_replyEquiv P.steps[i]? (z ∘ report)) :: rhs.map Prod.snd
    rw [cvqcPrivate7_replyEquiv_raw, List.map_ofFn]
    congr 1
    simpa only [List.map_map, Function.comp_def, tail, rhs] using ih (i + 1) (z ∘ core)


/-- Physical report copies and the original persistent quantum data occupy
disjoint coordinates. Later private classifiers can read the report without
touching arbitrary core amplitudes. -/
theorem coherentReportWires_offData (P : Prover) (i k : ℕ) :
    ∀ row ∈ coherentReportWires P i k, ∀ j ∈ row, ∀ b : Fin P.n, j ≠ coherentDataWire P i k b := by
  induction k generalizing i with
  | zero => simp [coherentReportWires]
  | succ k ih =>
    let m := coherentWidth P (i + 1) k
    let r := (cvqcPrivate7_reportList P.steps[i]?).length
    let core := coreWire m r
    let report := packetWire m r
    let tail := coherentReportWires P (i + 1) k
    let data := coherentDataWire P (i + 1) k
    change ∀ row ∈ List.ofFn (report : Fin r → Fin (m + r)) :: tail.map (fun row => row.map core),
      ∀ j ∈ row, ∀ b : Fin P.n, j ≠ core (data b)
    intro row hRow j hJ b
    rcases List.mem_cons.mp hRow with rfl | hRow
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hJ
      exact cvqcPrivate7_packet_ne_core m r a (data b)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hRow
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hJ
      exact fun h => ih (i + 1) w hw j hj b (core.injective h)

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFairTape


set_option autoImplicit false

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable def uniformFactor : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private def cvqcPrivate8_fairWord {m : ℕ} : List (Fin m) → Layered m
  | [] => []
  | i :: rest => cvqcPrivate8_fairWord rest ++ [[.h i]]

private def cvqcPrivate8_cleanOff {m : ℕ} (w : List (Fin m)) (x : Qubits m) : Prop :=
  ∀ j, j ∉ w → x j = false

private theorem cvqcPrivate8_cleanOff_update {m : ℕ} (i : Fin m) (rest : List (Fin m)) (h : i ∉ rest)
    (x : Qubits m) (b : Bool) :
    cvqcPrivate8_cleanOff rest (Function.update x i b) ↔ cvqcPrivate8_cleanOff (i :: rest) x ∧ b = false := by
  constructor
  · intro hc
    refine ⟨?_, ?_⟩
    · intro j hj
      have hj' : j ≠ i ∧ j ∉ rest := by simpa using hj
      exact (Function.update_of_ne hj'.1 b x).symm.trans (hc _ hj'.2)
    · simpa only [Function.update_self] using hc i h
  · rintro ⟨hc, rfl⟩ j hj
    by_cases hji : j = i
    · subst j
      exact Function.update_self ..
    · rw [Function.update_of_ne hji]
      exact hc j (by simp [hji, hj])

private theorem cvqcPrivate8_fairWord_amplitude {m : ℕ} (w : List (Fin m)) (h : w.Nodup) (x : Qubits m) :
    runLayered (cvqcPrivate8_fairWord w) (zeroState m) x =
      if cvqcPrivate8_cleanOff w x then uniformFactor ^ w.length else 0 := by
  induction w generalizing x with
  | nil =>
    have hEq : cvqcPrivate8_cleanOff [] x ↔ x = fun _ => false := by
      exact ⟨fun h => funext fun j => h j (by simp), fun h => by subst x; simp [cvqcPrivate8_cleanOff]⟩
    change zeroState m x = _
    simp [zeroState, hEq]
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := List.nodup_cons.mp h
    have hAppend {n : ℕ} (a b : Layered n) (φ : QState n) :
        runLayered (a ++ b) φ = runLayered b (runLayered a φ) := List.foldl_append
    rw [cvqcPrivate8_fairWord, hAppend]
    change (∑ b : Bool, hMat (x i) b * runLayered (cvqcPrivate8_fairWord w) (zeroState m) (Function.update x i b)) = _
    simp only [ih hw, cvqcPrivate8_cleanOff_update i w hi x, Fintype.sum_bool, Bool.true_eq_false]
    by_cases hHere : cvqcPrivate8_cleanOff (i :: w) x
    · simp [hHere, hMat, uniformFactor, pow_succ, mul_comm]
    · simp [hHere]

/-- Prepare a fair coherent private tape on arbitrary distinct wires. All
scratch and spectator wires outside the tape start and remain zero. -/
def fairTapeCircuit {m tape : ℕ} (e : Fin tape ↪ Fin m) : Layered m :=
  cvqcPrivate8_fairWord ((List.finRange tape).map e)

theorem fairTapeCircuit_embed {m n tape : ℕ} (e : Fin tape ↪ Fin m) (f : Fin m ↪ Fin n) :
    Steane.embedCircuit f (fairTapeCircuit e) = fairTapeCircuit (e.trans f) := by
  have h (w : List (Fin m)) : Steane.embedCircuit f (cvqcPrivate8_fairWord w) = cvqcPrivate8_fairWord (w.map f) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      change Steane.embedCircuit f (cvqcPrivate8_fairWord w ++ [[.h i]]) = cvqcPrivate8_fairWord (w.map f) ++ [[.h (f i)]]
      rw [show Steane.embedCircuit f (cvqcPrivate8_fairWord w ++ [[.h i]]) =
        Steane.embedCircuit f (cvqcPrivate8_fairWord w) ++ Steane.embedCircuit f [[.h i]] from List.map_append ..,ih]
      rfl
  simp only [fairTapeCircuit,h,List.map_map,Function.comp_def]
  rfl

theorem fairTapeCircuit_amplitude {m tape : ℕ} (e : Fin tape ↪ Fin m) (x : Qubits m) :
    runLayered (fairTapeCircuit e) (zeroState m) x =
      if Steane.outsideZero e x then uniformFactor ^ tape else 0 := by
  have hd := (List.nodup_finRange tape).map e.injective
  have hOutside : cvqcPrivate8_cleanOff ((List.finRange tape).map e) x ↔ Steane.outsideZero e x := by
    simp only [cvqcPrivate8_cleanOff, Steane.outsideZero, List.mem_map, List.mem_finRange, true_and]
  rw [fairTapeCircuit, cvqcPrivate8_fairWord_amplitude _ hd, List.length_map, List.length_finRange]
  exact if_congr hOutside rfl rfl

theorem initializedTape_criterion {m tape : ℕ} (e : Fin tape ↪ Fin m) (a : Qubits tape) (x : Qubits m) :
    x = Steane.replaceBits e (fun _ => false) a ↔ Steane.outsideZero e x ∧ x ∘ e = a := by
  constructor
  · rintro rfl
    exact ⟨fun j hj => Steane.replaceBits_outside _ _ _ _ hj,
      funext (Steane.replaceBits_inside _ _ _)⟩
  · rintro ⟨ho, h⟩
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      exact (congrFun h i).trans (Steane.replaceBits_inside _ _ _ i).symm
    · exact (ho j hj).trans (Steane.replaceBits_outside e (fun _ => false) a j hj).symm

theorem initializedTape_basis {m tape : ℕ} (e : Fin tape ↪ Fin m) (a : Qubits tape) :
    basisAmplitudes (Steane.replaceBits e (fun _ => false) a) =
      Steane.onRegister e (basisAmplitudes a) := by
  funext x
  simp only [basisAmplitudes, initializedTape_criterion, Steane.onRegister]
  by_cases h : Steane.outsideZero e x <;> simp [h]

theorem withPacket_zero_basis (n tape : ℕ) (a : Qubits tape) :
    NativePacket.withPacket (zeroState n) a = Steane.onRegister (NativePacket.packetWire n tape) (basisAmplitudes a) := by
  funext x
  let core := NativePacket.coreWire n tape
  let packet := NativePacket.packetWire n tape
  have hSep (i : Fin n) (j : Fin tape) : core i ≠ packet j := by
    intro h
    have e := congrArg Fin.val h
    change i.val = n + j.val at e
    have hi := i.isLt
    omega
  have hOutside : Steane.outsideZero packet x ↔ x ∘ core = (fun _ => false) := by
    constructor
    · intro h
      funext i
      exact h _ (fun ⟨j, hj⟩ => hSep i j hj.symm)
    · intro h j hj
      let k := finSumFinEquiv.symm j
      have hk : finSumFinEquiv k = j := finSumFinEquiv.apply_symm_apply j
      cases t : k with
      | inl i =>
        rw [t] at hk
        exact (congrArg x hk).symm.trans (congrFun h i)
      | inr i =>
        rw [t] at hk
        exact (hj ⟨i, hk⟩).elim
  change (if x ∘ packet = a then zeroState n (x ∘ core) else 0) =
    (if Steane.outsideZero packet x then basisAmplitudes a (x ∘ packet) else 0)
  simp only [zeroState, basisAmplitudes, hOutside]
  split <;> split <;> rfl

/-- The native fair tape is a coherent sum over all literal coin assignments.
Keeping those wires through subsequent computation makes the assignments
orthogonal when probabilities are read. -/
theorem fairTapeCircuit_basis_sum {m tape : ℕ} (e : Fin tape ↪ Fin m) :
    runLayered (fairTapeCircuit e) (zeroState m) =
      ∑ a : Qubits tape, (uniformFactor ^ tape) • basisAmplitudes (Steane.replaceBits e (fun _ => false) a) := by
  funext x
  rw [fairTapeCircuit_amplitude]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes, initializedTape_criterion]
  by_cases hx : Steane.outsideZero e x
  · simp only [hx, true_and, if_true]
    rw [Finset.sum_eq_single (x ∘ e)]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  · simp [hx]

theorem uniformFactor_norm_sq (tape : ℕ) : ‖uniformFactor ^ tape‖ ^ 2 = (2 ^ tape : ℝ)⁻¹ := by
  have hScale : ‖uniformFactor‖ ^ 2 = (2 : ℝ)⁻¹ := by
    simp only [uniformFactor, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    ‖uniformFactor ^ tape‖ ^ 2 = (‖uniformFactor‖ ^ 2) ^ tape := by
      rw [norm_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = _ := by rw [hScale, inv_pow]


theorem fairTapeCircuit_numInstr {m tape : ℕ} (e : Fin tape ↪ Fin m) :
    numInstr (fairTapeCircuit e) = tape := by
  have h (w : List (Fin m)) : numInstr (cvqcPrivate8_fairWord w) = w.length := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      have ha : numInstr (cvqcPrivate8_fairWord w ++ [[.h i]]) = numInstr (cvqcPrivate8_fairWord w) + 1 := by simp [numInstr]
      exact ha.trans (by rw [ih, List.length_cons])
  rw [fairTapeCircuit, h, List.length_map, List.length_finRange]

theorem fairTapeCircuit_valid {m tape : ℕ} (e : Fin tape ↪ Fin m) :
    ∀ l ∈ fairTapeCircuit e, LayerOk l := by
  have h (w : List (Fin m)) : ∀ l ∈ cvqcPrivate8_fairWord w, LayerOk l := by
    induction w with
    | nil => simp [cvqcPrivate8_fairWord]
    | cons i w ih =>
      intro l hl
      rcases List.mem_append.mp hl with hb | hc
      · exact ih l hb
      · exact singletonLayers_layerOk [[.h i]] l hc
  exact h _

/-- Running a single circuit on the coherent fair tape gives the actual
uniform average whenever each final branch retains its original tape.
The terminal decision may depend jointly on the tape and the raw report. -/
theorem fairTapeCircuit_event {m tape : ℕ} (e : Fin tape ↪ Fin m) (body : Layered m)
    (read : Qubits m → Qubits tape) (event : Qubits m → Bool)
    (preserved : ∀ a x,
      runLayered body (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) x ≠ 0 → read x = a) :
    let ψ := runLayered body (runLayered (fairTapeCircuit e) (zeroState m))
    (∑ x : Qubits m, if event x then ‖ψ x‖ ^ 2 else 0) =
      (2 ^ tape : ℝ)⁻¹ * ∑ a : Qubits tape, ∑ x : Qubits m, if event x then
        ‖runLayered body (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) x‖ ^ 2 else 0 := by
  let branch (a : Qubits tape) := runLayered body (basisAmplitudes (Steane.replaceBits e (fun _ => false) a))
  let out := runLayered body (runLayered (fairTapeCircuit e) (zeroState m))
  have hOut : out = ∑ a : Qubits tape, (uniformFactor ^ tape) • branch a := by
    change runLayered body (runLayered (fairTapeCircuit e) (zeroState m)) = _
    rw [fairTapeCircuit_basis_sum, ← nativeCircuitLinear_apply, map_sum]
    simp only [map_smul, nativeCircuitLinear_apply, branch]
  have hz (a : Qubits tape) (x : Qubits m) (h : a ≠ read x) : branch a x = 0 := by
    by_contra hAmplitude
    exact h (preserved a x hAmplitude).symm
  have hOnly (x : Qubits m) : out x = uniformFactor ^ tape * branch (read x) x := by
    rw [hOut, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (read x)]
    · intro a _ ha
      rw [hz a x ha, mul_zero]
    · simp
  have hValue (x : Qubits m) :
      ‖out x‖ ^ 2 = (2 ^ tape : ℝ)⁻¹ * ∑ a : Qubits tape, ‖branch a x‖ ^ 2 := by
    rw [hOnly, norm_mul, mul_pow, uniformFactor_norm_sq, Finset.sum_eq_single (read x)]
    · intro a _ ha
      simp [hz a x ha]
    · simp
  change (∑ x : Qubits m, if event x then ‖out x‖ ^ 2 else 0) =
    (2 ^ tape : ℝ)⁻¹ * ∑ a : Qubits tape, ∑ x : Qubits m, if event x then ‖branch a x‖ ^ 2 else 0
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : event x
  · simp only [h, if_true, hValue]
  · simp [h]

end QSampVerif.NativeTapeTemplate

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePreparedFlag


set_option autoImplicit false

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem cvqcPrivate9_pattern_updated {m : ℕ} (L : NativeLiteralMatch.Layout m) (x : Qubits m) (b : Bool) :
    NativeLiteralMatch.patternMatches L (Function.update x L.target b) =
      NativeLiteralMatch.patternMatches L x := by
  apply Bool.eq_iff_iff.mpr
  simp only [NativeLiteralMatch.patternMatches, List.all_eq_true]
  constructor
  · intro h t ht
    simpa only [Function.update_of_ne (L.pattern_ne_target t ht)] using h t ht
  · intro h t ht
    simpa only [Function.update_of_ne (L.pattern_ne_target t ht)] using h t ht

private theorem cvqcPrivate9_literalCompare_basis {m : ℕ} (L : NativeLiteralMatch.Layout m) (x : Qubits m)
    (hClean : ¬ NativeLiteralMatch.dirty L x) :
    runLayered (NativeLiteralMatch.circuit L) (basisAmplitudes x) =
      basisAmplitudes (Function.update x L.target (xor (x L.target) (NativeLiteralMatch.patternMatches L x))) := by
  let changeTarget (y : Qubits m) :=
    Function.update y L.target (xor (y L.target) (NativeLiteralMatch.patternMatches L y))
  have hCleanState (y : Qubits m) (hy : NativeLiteralMatch.dirty L y) : basisAmplitudes x y = 0 := by
    have he : y ≠ x := by
      intro h
      subst y
      exact hClean hy
    simp [basisAmplitudes, he]
  have hInv (y : Qubits m) : changeTarget (changeTarget y) = y := by
    unfold changeTarget
    rw [Function.update_self, cvqcPrivate9_pattern_updated, Function.update_idem]
    have hBit : xor (xor (y L.target) (NativeLiteralMatch.patternMatches L y)) (NativeLiteralMatch.patternMatches L y) =
        y L.target := by cases y L.target <;> cases NativeLiteralMatch.patternMatches L y <;> rfl
    rw [hBit, Function.update_eq_self]
  funext y
  rw [NativeLiteralMatch.run_circuit L _ hCleanState]
  change basisAmplitudes x (changeTarget y) = basisAmplitudes (changeTarget x) y
  have hEq : changeTarget y = x ↔ y = changeTarget x :=
    ⟨fun h => by rw [← h, hInv], fun h => by rw [h, hInv]⟩
  simp [basisAmplitudes, hEq]

variable {m tape : ℕ} {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- Run the private verifier computation, then coherently mark equality of
its padded result with a fixed desired report or counter tuple. -/
noncomputable def programFlagCircuit (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) : Layered m :=
  programCircuit M cap t P w ++ NativeLiteralMatch.circuit L

private theorem cvqcPrivate9_programFlagCircuit_basis_with_local (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) (goalWord msg : Str) (x : Qubits m)
    (z : Qubits (Padded.width M.toTM2ComputableAux cap t))
    (hz : runLayered (programCircuit M cap t P w) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits P.work x z))
    (hOut : z ∘ Padded.outputWire M.toTM2ComputableAux cap t = paddedBank cap (f msg))
    (hPattern : L.pattern = List.ofFn (fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap goalWord i)))
    (hClean : ¬NativeLiteralMatch.dirty L x) (hFlag : x L.target = false)
    (hZeroOff : L.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, L.flags j ∉ Set.range P.work)
    (hTargetOff : L.target ∉ Set.range P.work) :
    runLayered (programFlagCircuit M cap t P L w) (basisAmplitudes x) =
      basisAmplitudes (Function.update (Steane.replaceBits P.work x z) L.target
        (decide (paddedBank cap (f msg) = paddedBank cap goalWord))) := by
  let before := Steane.replaceBits P.work x z
  have hReady : ¬ NativeLiteralMatch.dirty L before := by
    intro h
    apply hClean
    rcases h with h | ⟨j,h⟩
    · exact Or.inl ((Steane.replaceBits_outside _ _ _ _ hZeroOff).symm.trans h)
    · exact Or.inr ⟨j, (Steane.replaceBits_outside _ _ _ _ (hFlagsOff j)).symm.trans h⟩
  let found := f msg
  have hMatches : NativeLiteralMatch.patternMatches L before = decide (paddedBank cap found = paddedBank cap goalWord) := by
    apply Bool.eq_iff_iff.mpr
    simp only [NativeLiteralMatch.patternMatches, hPattern, List.all_eq_true, beq_iff_eq]
    have hRead (i : Fin (2 * cap)) : before (P.work (Padded.outputWire M.toTM2ComputableAux cap t i)) =
        paddedBank cap found i := (Steane.replaceBits_inside _ _ _ _).trans (congrFun hOut i)
    constructor
    · intro h
      apply decide_eq_true
      funext i
      exact (hRead i).symm.trans (h _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · intro h t ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      exact (hRead i).trans (congrFun (of_decide_eq_true h) i)
  have hAppend {n : ℕ} (v u : Layered n) (ψ : QState n) :
      runLayered (v ++ u) ψ = runLayered u (runLayered v ψ) := List.foldl_append
  rw [programFlagCircuit, hAppend, hz, cvqcPrivate9_literalCompare_basis L before hReady, hMatches]
  have hBefore : before L.target = false := (Steane.replaceBits_outside _ _ _ _ hTargetOff).trans hFlag
  rw [hBefore, Bool.false_xor]

theorem programFlagCircuit_basis (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) (goalWord : Str) (x : Qubits m)
    (hPattern : L.pattern = List.ofFn (fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap goalWord i)))
    (hZero : ∀ i, x (P.work i) = false)
    (hClean : ¬NativeLiteralMatch.dirty L x) (hFlag : x L.target = false)
    (hZeroOff : L.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, L.flags j ∉ Set.range P.work)
    (hTargetOff : L.target ∉ Set.range P.work)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    ∃ y, runLayered (programFlagCircuit M cap t P L w) (basisAmplitudes x) = basisAmplitudes y ∧
      y L.target = decide (paddedBank cap (f (instantiate (x ∘ P.source) w)) = paddedBank cap goalWord) ∧
      (∀ j, j ∉ Set.range P.work → j ≠ L.target → y j = x j) := by
  obtain ⟨z, hz, hOut⟩ := programCircuit_basis M cap t P w x hZero hTime hCap
  let bit := decide (paddedBank cap (f (instantiate (x ∘ P.source) w)) = paddedBank cap goalWord)
  let before := Steane.replaceBits P.work x z
  let after := Function.update before L.target bit
  exact ⟨after, cvqcPrivate9_programFlagCircuit_basis_with_local M cap t P L w goalWord _ x z hz hOut
    hPattern hClean hFlag hZeroOff hFlagsOff hTargetOff, Function.update_self .., fun j hj ht =>
      (Function.update_of_ne ht bit before).trans (Steane.replaceBits_outside _ _ _ _ hj)⟩


private theorem cvqcPrivate9_basisExtension_amplitude {m k : ℕ} (source : Fin k ↪ Fin m) (circ : Layered m)
    (output : Qubits k → Qubits m)
    (hBasis : ∀ a, runLayered circ (basisAmplitudes (Steane.replaceBits source (fun _ => false) a)) =
      basisAmplitudes (output a)) (ψ : QState k) (x : Qubits m) :
    runLayered circ (Steane.onRegister source ψ) x = ∑ a : Qubits k, if x = output a then ψ a else 0 := by
  let out := runLayered circ (Steane.onRegister source ψ)
  have hExpand : Steane.onRegister source ψ =
      ∑ a : Qubits k, ψ a • basisAmplitudes (Steane.replaceBits source (fun _ => false) a) := by
    funext x
    simp only [Steane.onRegister, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes,
      initializedTape_criterion, mul_ite, mul_one, mul_zero]
    by_cases hx : Steane.outsideZero source x
    · simp only [hx, true_and]
      rw [Finset.sum_eq_single (x ∘ source)]
      · simp
      · intro a _ h
        simp [h.symm]
      · simp
    · simp [hx]
  have hOut : out = ∑ a : Qubits k, ψ a • basisAmplitudes (output a) := by
    change runLayered circ (Steane.onRegister source ψ) = _
    rw [hExpand, ← nativeCircuitLinear_apply, map_sum]
    simp only [map_smul, nativeCircuitLinear_apply, hBasis]
  change out x = _
  rw [hOut]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes, mul_ite, mul_one, mul_zero]

/-- A native reversible record extension that retains the original wires
may be used on an arbitrary coherent input. The observed flag then has
exactly the original event's Born probability. -/
theorem basisFlag_probability {m k : ℕ} (source : Fin k ↪ Fin m) (circ : Layered m)
    (output : Qubits k → Qubits m) (flag : Fin m) (event : Qubits k → Bool)
    (hBasis : ∀ a, runLayered circ (basisAmplitudes (Steane.replaceBits source (fun _ => false) a)) =
      basisAmplitudes (output a))
    (hSource : ∀ a, output a ∘ source = a) (hFlag : ∀ a, output a flag = event a)
    (ψ : QState k) :
    let out := runLayered circ (Steane.onRegister source ψ)
    (∑ x : Qubits m, if x flag then ‖out x‖ ^ 2 else 0) =
      ∑ a : Qubits k, if event a then ‖ψ a‖ ^ 2 else 0 := by
  let out := runLayered circ (Steane.onRegister source ψ)
  have hInjective : Function.Injective output := fun a b h =>
    (hSource a).symm.trans ((congrArg (fun x => x ∘ source) h).trans (hSource b))
  have hAmplitude (x : Qubits m) : out x = ∑ a : Qubits k, if x = output a then ψ a else 0 :=
    cvqcPrivate9_basisExtension_amplitude source circ output hBasis ψ x
  have hPower (x : Qubits m) : ‖out x‖ ^ 2 = ∑ a : Qubits k, if x = output a then ‖ψ a‖ ^ 2 else 0 := by
    rw [hAmplitude]
    by_cases hx : x ∈ Set.range output
    · obtain ⟨a, rfl⟩ := hx
      rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
      · rw [if_pos rfl, if_pos rfl]
      all_goals
        first
        | intro b _ hb; rw [if_neg (fun h => hb (hInjective h.symm))]
        | simp
    · have hNo (a : Qubits k) : x ≠ output a := fun h => hx ⟨a, h.symm⟩
      simp [hNo]
  dsimp only
  change (∑ x : Qubits m, if x flag then ‖out x‖ ^ 2 else 0) = _
  simp only [hPower]
  trans ∑ x : Qubits m, ∑ a : Qubits k, if x = output a then if event a then ‖ψ a‖ ^ 2 else 0 else 0
  · apply Finset.sum_congr rfl
    intro x _
    trans ∑ a : Qubits k, if x flag then (if x = output a then ‖ψ a‖ ^ 2 else 0) else 0
    · by_cases h : x flag <;> simp [h]
    · apply Finset.sum_congr rfl
      intro a _
      by_cases h : x = output a
      · simp [h, hFlag]
      · simp [h]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp


/-- The actual program-produced flag works coherently for an arbitrary
prefix amplitude. The computed result and workspace remain private. -/
theorem programFlagCircuit_probability (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) (goalWord : Str)
    (hPattern : L.pattern = List.ofFn (fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap goalWord i)))
    (hZeroOff : L.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, L.flags j ∉ Set.range P.work)
    (hTargetOff : L.target ∉ Set.range P.work)
    (hZeroSource : L.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, L.flags j ∉ Set.range P.source)
    (hTargetSource : L.target ∉ Set.range P.source)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap) (ψ : QState tape) :
    let out := runLayered (programFlagCircuit M cap t P L w) (Steane.onRegister P.source ψ)
    (∑ x : Qubits m, if x L.target then ‖out x‖ ^ 2 else 0) =
      ∑ a : Qubits tape, if paddedBank cap (f (instantiate a w)) = paddedBank cap goalWord then ‖ψ a‖ ^ 2 else 0 := by
  let seed (a : Qubits tape) := Steane.replaceBits P.source (fun _ => false) a
  let event (a : Qubits tape) := decide (paddedBank cap (f (instantiate a w)) = paddedBank cap goalWord)
  have hRead (a : Qubits tape) : seed a ∘ P.source = a :=
    funext (Steane.replaceBits_inside P.source (fun _ => false) a)
  have hInit (a : Qubits tape) : ∃ y,
      runLayered (programFlagCircuit M cap t P L w) (basisAmplitudes (seed a)) = basisAmplitudes y ∧
      y ∘ P.source = a ∧ y L.target = event a := by
    have hZero (i : Fin (Padded.width M.toTM2ComputableAux cap t)) : seed a (P.work i) = false :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => P.disjoint j i hj)
    have hClean : ¬NativeLiteralMatch.dirty L (seed a) := by
      rintro (hz | ⟨j, hj⟩)
      · exact Bool.false_ne_true ((Steane.replaceBits_outside P.source (fun _ => false) a _ hZeroSource).symm.trans hz)
      · exact Bool.false_ne_true ((Steane.replaceBits_outside P.source (fun _ => false) a _ (hFlagsSource j)).symm.trans hj)
    have hFlag : seed a L.target = false := Steane.replaceBits_outside _ _ _ _ hTargetSource
    obtain ⟨y, hy, hBit, hOff⟩ := programFlagCircuit_basis M cap t P L w goalWord (seed a)
      hPattern hZero hClean hFlag hZeroOff hFlagsOff hTargetOff hTime hCap
    rw [hRead] at hBit
    refine ⟨y, hy, ?_, hBit⟩
    funext j
    exact (hOff _ (fun ⟨i, hi⟩ => P.disjoint j i hi.symm) (fun h => hTargetSource ⟨j, h⟩)).trans
      (congrFun (hRead a) j)
  choose F hF hSource hBit using hInit
  have h := basisFlag_probability P.source _ F L.target event hF hSource hBit ψ
  simpa only [event, decide_eq_true_eq] using h


/-- Appending a native flag computation preserves every local operator
expectation on the selected ensemble when the record extension commutes
with replacing the payload coordinates. The flag may depend on the rest
of the recorded history. -/
theorem basisFlag_effect {m n k : ℕ} (source : Fin n ↪ Fin m) (payload : Fin k ↪ Fin n) (circ : Layered m)
    (output : Qubits n → Qubits m) (flag : Fin m) (event : Qubits n → Bool)
    (hBasis : ∀ a, runLayered circ (basisAmplitudes (Steane.replaceBits source (fun _ => false) a)) =
      basisAmplitudes (output a))
    (hSource : ∀ a, output a ∘ source = a) (hFlag : ∀ a, output a flag = event a)
    (hReplace : ∀ a v, output (Steane.replaceBits payload a v) =
      Steane.replaceBits (payload.trans source) (output a) v)
    (ψ : QState n) (effect : Matrix (Qubits k) (Qubits k) ℂ) :
    let out := runLayered circ (Steane.onRegister source ψ)
    (∑ x : Qubits m, if x flag then star (out x) * (embedOp effect (payload.trans source) *ᵥ out) x else 0) =
      ∑ a : Qubits n, if event a then star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0 := by
  let out := runLayered circ (Steane.onRegister source ψ)
  have hInjective : Function.Injective output := fun a b h =>
    (hSource a).symm.trans ((congrArg (fun x => x ∘ source) h).trans (hSource b))
  have hAt (a : Qubits n) : out (output a) = ψ a := by
    change runLayered circ (Steane.onRegister source ψ) (output a) = _
    rw [cvqcPrivate9_basisExtension_amplitude source circ output hBasis ψ, Finset.sum_eq_single a]
    · rw [if_pos rfl]
    · intro b _ hb
      exact if_neg (fun h => hb (hInjective h.symm))
    · simp
  have hZero (x : Qubits m) (hx : x ∉ Set.range output) : out x = 0 := by
    change runLayered circ (Steane.onRegister source ψ) x = _
    rw [cvqcPrivate9_basisExtension_amplitude source circ output hBasis ψ]
    exact Finset.sum_eq_zero fun a _ => if_neg (fun h => hx ⟨a, h.symm⟩)
  have hLocal (a : Qubits n) :
      (embedOp effect (payload.trans source) *ᵥ out) (output a) =
        (embedOp effect payload *ᵥ ψ) a := by
    rw [NativeFirstSuccess.embedOp_mulVec_fiber, NativeFirstSuccess.embedOp_mulVec_fiber]
    have hRead : output a ∘ (payload.trans source) = a ∘ payload := by
      funext i
      exact congrFun (hSource a) (payload i)
    simp only [hRead, ← hReplace, hAt]
  let localEffect (a : Qubits n) :=
    if event a then star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0
  change (∑ x : Qubits m, if x flag then star (out x) * (embedOp effect (payload.trans source) *ᵥ out) x else 0)
    = ∑ a, localEffect a
  trans ∑ x : Qubits m, ∑ a : Qubits n, if x = output a then localEffect a else 0
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ Set.range output
    · obtain ⟨a, rfl⟩ := hx
      rw [hFlag, hAt, hLocal, Finset.sum_eq_single a]
      · rw [if_pos rfl]
      · intro b _ hb
        exact if_neg (fun h => hb (hInjective h.symm))
      · simp
    · have hNo (a : Qubits n) : x ≠ output a := fun h => hx ⟨a, h.symm⟩
      simp [hZero x hx, hNo]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp


/-- When the private input template reads only history coordinates, computing
its flag preserves every conditional local payload effect. Computing the
same private history yields the same classical workspace even for entangled
payloads. -/
theorem programFlagCircuit_effect {k : ℕ} (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) (goalWord : Str) (payload : Fin k ↪ Fin tape)
    (hPayload : ∀ a v, instantiate (Steane.replaceBits payload a v) w = instantiate a w)
    (hPattern : L.pattern = List.ofFn (fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap goalWord i)))
    (hZeroOff : L.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, L.flags j ∉ Set.range P.work)
    (hTargetOff : L.target ∉ Set.range P.work)
    (hZeroSource : L.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, L.flags j ∉ Set.range P.source)
    (hTargetSource : L.target ∉ Set.range P.source)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (ψ : QState tape) (effect : Matrix (Qubits k) (Qubits k) ℂ) :
    let out := runLayered (programFlagCircuit M cap t P L w) (Steane.onRegister P.source ψ)
    (∑ x : Qubits m, if x L.target then star (out x) * (embedOp effect (payload.trans P.source) *ᵥ out) x else 0) =
      ∑ a : Qubits tape, if paddedBank cap (f (instantiate a w)) = paddedBank cap goalWord then
        star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0 := by
  let seed (a : Qubits tape) := Steane.replaceBits P.source (fun _ => false) a
  let key (a : Qubits tape) : {s : Str // s.length = w.length} := ⟨instantiate a w, List.length_map _⟩
  let flag (a : Qubits tape) := decide (paddedBank cap (f (instantiate a w)) = paddedBank cap goalWord)
  choose workspace hOut hRun using (fun s : {s : Str // s.length = w.length} =>
    programCircuit_basis_family M cap t P w s.val s.property hTime hCap)
  let output (a : Qubits tape) :=
    Function.update (Steane.replaceBits P.work (seed a) (workspace (key a))) L.target (flag a)
  have hBasis (a : Qubits tape) :
      runLayered (programFlagCircuit M cap t P L w) (basisAmplitudes (seed a)) = basisAmplitudes (output a) := by
    have hZero (i : Fin (Padded.width M.toTM2ComputableAux cap t)) : seed a (P.work i) = false :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => P.disjoint j i hj)
    have hClean : ¬ NativeLiteralMatch.dirty L (seed a) := by
      rintro (hz | ⟨j, hj⟩)
      · exact Bool.false_ne_true ((Steane.replaceBits_outside P.source (fun _ => false) a _ hZeroSource).symm.trans hz)
      · exact Bool.false_ne_true ((Steane.replaceBits_outside P.source (fun _ => false) a _ (hFlagsSource j)).symm.trans hj)
    have hInit : seed a L.target = false := Steane.replaceBits_outside _ _ _ _ hTargetSource
    have hRead : seed a ∘ P.source = a := funext (Steane.replaceBits_inside P.source (fun _ => false) a)
    have hLocal := hRun (key a) (seed a) hZero (congrArg (fun x => instantiate x w) hRead)
    exact cvqcPrivate9_programFlagCircuit_basis_with_local M cap t P L w goalWord (instantiate a w) (seed a) (workspace (key a))
      hLocal (hOut (key a)) hPattern hClean hInit hZeroOff hFlagsOff hTargetOff
  have hSource (a : Qubits tape) : output a ∘ P.source = a := by
    funext i
    change Function.update (Steane.replaceBits P.work (seed a) (workspace (key a))) L.target (flag a)
      (P.source i) = a i
    rw [Function.update_of_ne (fun h => hTargetSource ⟨i, h⟩)]
    exact (Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => P.disjoint i j hj.symm)).trans
      (Steane.replaceBits_inside P.source (fun _ => false) a i)
  have hFlag (a : Qubits tape) : output a L.target = flag a := Function.update_self ..
  have hReplace (a : Qubits tape) (v : Qubits k) :
      output (Steane.replaceBits payload a v) = Steane.replaceBits (payload.trans P.source) (output a) v := by
    let a' := Steane.replaceBits payload a v
    let wire := payload.trans P.source
    have hKey : key a' = key a := Subtype.ext (hPayload a v)
    have hBit : flag a' = flag a := congrArg (fun s => decide (paddedBank cap (f s) = paddedBank cap goalWord)) (hPayload a v)
    funext j
    by_cases hj : j ∈ Set.range wire
    · obtain ⟨i, rfl⟩ := hj
      exact ((congrFun (hSource a') (payload i)).trans (Steane.replaceBits_inside payload a v i)).trans
        (Steane.replaceBits_inside wire (output a) v i).symm
    · have hSeed : seed a' j = seed a j := by
        by_cases h : j ∈ Set.range P.source
        · obtain ⟨i, rfl⟩ := h
          have hi : i ∉ Set.range payload := fun ⟨u, hu⟩ => hj ⟨u, congrArg P.source hu⟩
          exact ((Steane.replaceBits_inside P.source (fun _ => false) a' i).trans
            (Steane.replaceBits_outside payload a v i hi)).trans
              (Steane.replaceBits_inside P.source (fun _ => false) a i).symm
        · exact (Steane.replaceBits_outside P.source (fun _ => false) a' j h).trans
            (Steane.replaceBits_outside P.source (fun _ => false) a j h).symm
      rw [Steane.replaceBits_outside wire (output a) v j hj]
      change output a' j = output a j
      unfold output
      rw [hKey, hBit]
      by_cases hf : j = L.target
      · subst j
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hf, Function.update_of_ne hf]
        by_cases hw : j ∈ Set.range P.work
        · obtain ⟨i, rfl⟩ := hw
          rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
        · rw [Steane.replaceBits_outside _ _ _ _ hw, Steane.replaceBits_outside _ _ _ _ hw]
          exact hSeed
  have he := basisFlag_effect P.source payload (programFlagCircuit M cap t P L w)
    output L.target flag hBasis hSource hFlag hReplace ψ effect
  simpa only [flag, decide_eq_true_eq] using he

theorem programFlagCircuit_numInstr_le (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) :
    numInstr (programFlagCircuit M cap t P L w) ≤
      4 * cap + numInstr (Padded.circuit M.toTM2ComputableAux cap t) +
        (2 + 35 * (126 * (L.pattern.length + 1) + 92)) := by
  have hAppend {n : ℕ} (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  rw [programFlagCircuit, hAppend]
  exact Nat.add_le_add (programCircuit_numInstr_le M cap t P w) (NativeLiteralMatch.circuit_numInstr_le L)

theorem programFlagCircuit_valid (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) :
    ∀ l ∈ programFlagCircuit M cap t P L w, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact programCircuit_valid M cap t P w l h
  · exact NativeLiteralMatch.circuit_valid L l h

end QSampVerif.NativeTapeTemplate

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FiniteMarkedCounterMoment


set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 850000

namespace QSampVerif

private def cvqcPrivate10_keepOnly {i K d : ℕ} (x : SourceCounters i K d) : SourceCounters (i+1) K d :=
  ⟨x.tests.castSucc, x.wins.castSucc, x.keeps.succ, x.marks, x.failures, x.aborted⟩

private def cvqcPrivate10_testOnly {i K d : ℕ} (x : SourceCounters i K d) : SourceCounters (i+1) K d :=
  ⟨x.tests.succ, x.wins.castSucc, x.keeps.castSucc, x.marks, x.failures, x.aborted⟩

private noncomputable def cvqcPrivate10_laterJoint {i K d : ℕ} (q : ℝ) (mass : SourceCounters i K d → ℝ)
    (x : SourceCounters i K d) : SourceAttempt → SourceCounters (i+1) K d → ℝ
  | .keep => fun y => if y = cvqcPrivate10_keepOnly x then mass x * q else 0
  | .testLoss => fun y => if y = cvqcPrivate10_testOnly x then mass x * (1-q) else 0
  | _ => fun _ => 0

private theorem cvqcPrivate10_laterJoint_nonneg {i K d : ℕ} (q : ℝ) (mass : SourceCounters i K d → ℝ)
    (hq : q ∈ Set.Icc 0 1) (hMass : ∀ x, 0 ≤ mass x) (x : SourceCounters i K d)
    (a : SourceAttempt) (y : SourceCounters (i+1) K d) : 0 ≤ cvqcPrivate10_laterJoint q mass x a y := by
  cases a <;> simp only [cvqcPrivate10_laterJoint] <;> (try split) <;>
    first | exact le_rfl | exact mul_nonneg (hMass x) hq.1 | exact mul_nonneg (hMass x) (sub_nonneg.mpr hq.2)

private theorem cvqcPrivate10_laterJoint_lawful {i K d : ℕ} (q : ℝ) (mass : SourceCounters i K d → ℝ) (x : SourceCounters i K d)
    (a : SourceAttempt) (y : SourceCounters (i+1) K d) (h : cvqcPrivate10_laterJoint q mass x a y ≠ 0) : x.Lawful a y := by
  cases a
  case keep =>
    have hy : y = cvqcPrivate10_keepOnly x := by
      by_contra hne
      exact h (if_neg hne)
    subst y
    exact ⟨rfl, rfl, rfl, rfl, le_rfl, id⟩
  case testLoss =>
    have hy : y = cvqcPrivate10_testOnly x := by
      by_contra hne
      exact h (if_neg hne)
    subst y
    exact ⟨rfl, rfl, rfl, rfl, le_rfl, id⟩
  all_goals exact (h rfl).elim

private theorem cvqcPrivate10_laterJoint_rate {i K d : ℕ} (q : ℝ) (mass : SourceCounters i K d → ℝ) (x : SourceCounters i K d)
    (a : SourceAttempt) : (∑ y, cvqcPrivate10_laterJoint q mass x a y) = mass x * counterAttemptRate q 0 0 a := by
  classical
  cases a <;> simp [cvqcPrivate10_laterJoint, counterAttemptRate]

private noncomputable def cvqcPrivate10_extendMass {K d : ℕ} (N : ℕ) (q : ℝ)
    (mass : (i : ℕ) → SourceCounters i K d → ℝ) : (i : ℕ) → SourceCounters i K d → ℝ
  | 0 => mass 0
  | i+1 => fun y => if i < N then mass (i+1) y else
    ∑ x, eraseCounterAttempt (cvqcPrivate10_laterJoint q (cvqcPrivate10_extendMass N q mass i) x) y

private theorem cvqcPrivate10_extendMass_eq {K d : ℕ} (N : ℕ) (q : ℝ) (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (i : ℕ) (hi : i ≤ N) : cvqcPrivate10_extendMass N q mass i = mass i := by
  cases i with
  | zero => rfl
  | succ i => funext y; exact if_pos (by omega)

private theorem cvqcPrivate10_extendMass_nonneg {K d : ℕ} (N : ℕ) (q : ℝ) (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (hq : q ∈ Set.Icc 0 1) (hMass : ∀ i ≤ N, ∀ x, 0 ≤ mass i x) :
    ∀ i x, 0 ≤ cvqcPrivate10_extendMass N q mass i x := by
  intro i
  induction i with
  | zero => exact hMass 0 (Nat.zero_le _)
  | succ i ih =>
    intro y
    simp only [cvqcPrivate10_extendMass]
    split
    · exact hMass _ (by omega) _
    · apply Finset.sum_nonneg
      intro x _
      unfold eraseCounterAttempt
      positivity [cvqcPrivate10_laterJoint_nonneg q (cvqcPrivate10_extendMass N q mass i) hq ih x .keep y,
        cvqcPrivate10_laterJoint_nonneg q (cvqcPrivate10_extendMass N q mass i) hq ih x .keepFailure y,
        cvqcPrivate10_laterJoint_nonneg q (cvqcPrivate10_extendMass N q mass i) hq ih x .testLoss y,
        cvqcPrivate10_laterJoint_nonneg q (cvqcPrivate10_extendMass N q mass i) hq ih x .testWin y]

/-- The weighted comparison only uses recorded transitions of the finite
actual experiment, up to its declared stopping time. -/
theorem recordedSourceWeightedAcceptedMoment_finite {K d : ℕ} (N : ℕ) (hK : K ≤ N) (hD : d ≤ N)
    (mass : (i : ℕ) → SourceCounters i K d → ℝ)
    (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i+1) K d → ℝ)
    (hMass : ∀ i ≤ N, ∀ x, 0 ≤ mass i x) (hNorm : ∑ x, mass 0 x = 1)
    (hInit : ∀ x, mass 0 x ≠ 0 → x.failures.val = 0)
    (hPos : ∀ i < N, ∀ x a y, 0 ≤ joint i x a y)
    (hLegal : ∀ i < N, ∀ x a y, joint i x a y ≠ 0 → x.Lawful a y)
    (hNext : ∀ i < N, ∀ y, mass (i+1) y = ∑ x, eraseCounterAttempt (joint i x) y)
    (w p : (i : ℕ) → SourceCounters i K d → ℝ)
    (q ω r C₀ ε γ L s v δ : ℝ) (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 1) (hC : 0 ≤ C₀) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hw : ∀ i < N, ∀ x, w i x ∈ Set.Icc 0 1) (hp : ∀ i < N, ∀ x, p i x ∈ Set.Icc 0 1)
    (hRate : ∀ i < N, ∀ x a, (∑ y, joint i x a y) = mass i x * counterAttemptRate q (w i x) (p i x) a)
    (hZero : ∀ i < N, ∀ x, mass i x = 0 → w i x = 0 ∧ p i x = 0)
    (hApprox : ∀ i < N, ∀ x, γ ≤ mass i x → w i x ≤ ω + ε ∧ p i x ≤ r * C₀ * (ω - w i x) + r * ε)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : r * C₀ * (Real.exp s - 1) ≤ L) (hBalance : (1-q) * v = 2 * q * L) :
    (∑ x, mass N x * sourceAcceptedPayoff ω s (δ * N) x) ≤
      Real.exp (v * δ * N + N * v^2 / 8) + Real.exp (s*d) * (((2 * (N+1)^7 : ℕ) : ℝ)*γ + 2*N*ε) := by
  let μ := cvqcPrivate10_extendMass N q mass
  let trans (i : ℕ) (x : SourceCounters i K d) (a : SourceAttempt) (y : SourceCounters (i+1) K d) :=
    if i < N then joint i x a y else cvqcPrivate10_laterJoint q (μ i) x a y
  let ws (i : ℕ) (x : SourceCounters i K d) := if i < N then w i x else 0
  let ps (i : ℕ) (x : SourceCounters i K d) := if i < N then p i x else 0
  have hBefore (i : ℕ) (hi : i ≤ N) : μ i = mass i := cvqcPrivate10_extendMass_eq N q mass i hi
  have hNonneg := cvqcPrivate10_extendMass_nonneg N q mass hq hMass
  have hPos' i x a y : 0 ≤ trans i x a y := by
    by_cases hi : i < N
    · simp only [trans, hi, if_true]
      exact hPos i hi x a y
    · simp only [trans, hi, if_false]
      exact cvqcPrivate10_laterJoint_nonneg q (μ i) hq (hNonneg i) x a y
  have hLegal' i x a y (h : trans i x a y ≠ 0) : x.Lawful a y := by
    by_cases hi : i < N
    · simp only [trans, hi, if_true] at h
      exact hLegal i hi x a y h
    · simp only [trans, hi, if_false] at h
      exact cvqcPrivate10_laterJoint_lawful q (μ i) x a y h
  have hNext' i y : μ (i+1) y = ∑ x, eraseCounterAttempt (trans i x) y := by
    by_cases hi : i < N
    · rw [hBefore _ (by omega), hNext i hi y]
      apply Finset.sum_congr rfl
      intro x _
      simp only [eraseCounterAttempt, trans, hi, if_true]
    · change cvqcPrivate10_extendMass N q mass (i+1) y = _
      simp only [cvqcPrivate10_extendMass, hi, if_false, trans, eraseCounterAttempt, μ]
  have hw' i x : ws i x ∈ Set.Icc 0 1 := by
    by_cases hi : i < N
    · simpa [ws, hi] using hw i hi x
    · simp [ws, hi]
  have hp' i x : ps i x ∈ Set.Icc 0 1 := by
    by_cases hi : i < N
    · simpa [ps, hi] using hp i hi x
    · simp [ps, hi]
  have hRate' i x a : (∑ y, trans i x a y) = μ i x * counterAttemptRate q (ws i x) (ps i x) a := by
    by_cases hi : i < N
    · simpa only [trans, ws, ps, hi, if_true, hBefore i hi.le] using hRate i hi x a
    · simpa only [trans, ws, ps, hi, if_false] using cvqcPrivate10_laterJoint_rate q (μ i) x a
  have hZero' i x (hx : μ i x = 0) : ws i x = 0 ∧ ps i x = 0 := by
    by_cases hi : i < N
    · simpa only [ws, ps, hi, if_true] using hZero i hi x ((congrFun (hBefore i hi.le) x).symm.trans hx)
    · simp [ws, ps, hi]
  have hApprox' (i : ℕ) (hi : i < N) (x : SourceCounters i K d) (hx : γ ≤ μ i x) : ws i x ≤ ω + ε ∧ ps i x ≤ r * C₀ * (ω - ws i x) + r * ε := by
    have hsmall : i < N := hi
    simpa only [ws, ps, hsmall, if_true] using hApprox i hi x (by simpa only [hBefore i hsmall.le] using hx)
  have hBound := recordedSourceWeightedAcceptedMoment N hK hD μ trans hPos' hLegal' (hNonneg 0)
    hNorm hInit hNext' ws ps q ω r C₀ ε γ L s v δ hq hω hr hC hε hγ hw' hp' hRate' hZero' hApprox'
      hs hv hvLog hCost hBalance
  rwa [hBefore N le_rfl] at hBound

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSpectatorAmplitude


set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

/-- Embed the live history in an ambient state whose other coordinates
carry a specified classical assignment. -/
noncomputable def spectatorAmplitude {k m : ℕ} (live : Fin k ↪ Fin m) (spectators : Qubits m) (φ : QState k) : QState m :=
  ∑ v : Qubits k, φ v • basisAmplitudes (replaceBits live spectators v)

private theorem cvqcPrivate11_sameSpectators_iff {k m : ℕ} (live : Fin k ↪ Fin m) (x y : Qubits m) :
    (∀ j, j ∉ Set.range live → y j = x j) ↔ y = replaceBits live x (y ∘ live) := by
  constructor
  · intro h
    funext j
    by_cases hj : j ∈ Set.range live
    · obtain ⟨u,rfl⟩ := hj
      exact (replaceBits_inside live x (y ∘ live) u).symm
    · exact (h j hj).trans (replaceBits_outside _ _ _ _ hj).symm
  · intro h j hj
    exact (congrFun h j).trans (replaceBits_outside _ _ _ _ hj)

theorem spectatorAmplitude_apply {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) (φ : QState k) (y : Qubits m) :
    spectatorAmplitude live x φ y =
      if ∀ j, j ∉ Set.range live → y j = x j then φ (y ∘ live) else 0 := by
  simp only [spectatorAmplitude,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basisAmplitudes,mul_ite,mul_one,mul_zero]
  by_cases h : ∀ j, j ∉ Set.range live → y j = x j
  · rw [if_pos h,Finset.sum_eq_single (y ∘ live)]
    · exact if_pos ((cvqcPrivate11_sameSpectators_iff live x y).mp h)
    · intro v _ hv
      apply if_neg
      intro he
      apply hv
      funext j
      exact (replaceBits_inside live x v j).symm.trans (congrFun he (live j)).symm
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro v _
    exact if_neg (fun he => h (fun j hj => (congrFun he j).trans (replaceBits_outside _ _ _ _ hj)))

theorem spectatorAmplitude_zero {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) :
    spectatorAmplitude live x (0 : QState k) = 0 := by
  funext y
  rw [spectatorAmplitude_apply]
  simp only [Pi.zero_apply,ite_self]

theorem spectatorAmplitude_support {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) (φ : QState k)
    (y : Qubits m) (hy : spectatorAmplitude live x φ y ≠ 0) :
    ∀ j, j ∉ Set.range live → y j = x j := by
  by_contra h
  exact hy ((spectatorAmplitude_apply live x φ y).trans (if_neg h))

/-- A state supported on one spectator assignment is precisely its
unnormalized live amplitude on that assignment. -/
theorem spectatorAmplitude_eq_of_support {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) (ψ : QState m)
    (hSupport : ∀ y, ψ y ≠ 0 → ∀ j, j ∉ Set.range live → y j = x j) :
    spectatorAmplitude live x (fun v => ψ (replaceBits live x v)) = ψ := by
  funext y
  rw [spectatorAmplitude_apply]
  by_cases h : ∀ j, j ∉ Set.range live → y j = x j
  · rw [if_pos h,← (cvqcPrivate11_sameSpectators_iff live x y).mp h]
  · rw [if_neg h]
    exact (not_ne_iff.mp (fun hn => h (hSupport y hn))).symm

theorem spectatorAmplitude_bornWeight {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) (φ : QState k) :
    bornWeight (spectatorAmplitude live x φ) = bornWeight φ := by
  unfold bornWeight
  let e := wireSubsetBasisEquiv live
  let s := (e x).2
  rw [Fintype.sum_equiv e _ (fun p => ‖if p.2 = s then φ p.1 else 0‖^2)]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  · intro y
    have h : (∀ j, j ∉ Set.range live → y j = x j) ↔ (e y).2 = s :=
      ⟨fun h => funext fun j => h j.1 j.2,fun h j hj => congrFun h ⟨j,hj⟩⟩
    rw [spectatorAmplitude_apply]
    exact congrArg (fun z : ℂ => ‖z‖^2) (if_congr h rfl rfl)

theorem spectatorAmplitude_weighted {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) (φ : QState k)
    (weight : Qubits m → ℝ) (hWeight : ∀ y, (∀ j, j ∉ Set.range live → y j = x j) → weight y = weight x) :
    (∑ y, weight y * ‖spectatorAmplitude live x φ y‖^2) = weight x * bornWeight φ := by
  rw [← spectatorAmplitude_bornWeight live x φ]
  change _ = weight x * ∑ y, ‖spectatorAmplitude live x φ y‖^2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : spectatorAmplitude live x φ y = 0
  · rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]
  · rw [hWeight y (spectatorAmplitude_support live x φ y h)]

theorem spectatorAmplitude_basis {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) :
    spectatorAmplitude live x (basisAmplitudes (x ∘ live)) = basisAmplitudes x := by
  classical
  unfold spectatorAmplitude
  rw [Finset.sum_eq_single (x ∘ live)]
  · simp only [basisAmplitudes]
    rw [replaceBits_restrict]
    simp
  · intro v _ hv
    simp only [basisAmplitudes, if_neg hv, zero_smul]
  · simp

/-- Adding blank live coordinates, or returning them to the spectator
assignment, preserves the exact ambient state. -/
theorem spectatorAmplitude_onRegister {k r m : ℕ} (e : Fin k ↪ Fin r) (wide : Fin r ↪ Fin m)
    (x : Qubits m) (φ : QState k) (hBlank : ∀ j, j ∉ Set.range e → x (wide j) = false) :
    spectatorAmplitude wide x (onRegister e φ) = spectatorAmplitude (e.trans wide) x φ := by
  classical
  funext y
  rw [spectatorAmplitude_apply,spectatorAmplitude_apply]
  have h : (∀ j, j ∉ Set.range (e.trans wide) → y j = x j) ↔
      (∀ j, j ∉ Set.range wide → y j = x j) ∧ outsideZero e (y ∘ wide) := by
    constructor
    · intro h
      refine ⟨fun j hj => h j (fun ⟨u,hu⟩ => hj ⟨e u,hu⟩),fun j hj => ?_⟩
      exact (h (wide j) (fun ⟨u,hu⟩ => hj ⟨u,wide.injective hu⟩)).trans (hBlank j hj)
    · rintro ⟨hOuter,hInner⟩ j hj
      by_cases hw : j ∈ Set.range wide
      · obtain ⟨u,rfl⟩ := hw
        have hu : u ∉ Set.range e := fun ⟨v,hv⟩ => hj ⟨v,congrArg wide hv⟩
        exact (hInner u hu).trans (hBlank u hu).symm
      · exact hOuter j hw
  let same := ∀ j, j ∉ Set.range (e.trans wide) → y j = x j
  let outer := ∀ j, j ∉ Set.range wide → y j = x j
  let inner := outsideZero e (y ∘ wide)
  let val := φ ((y ∘ wide) ∘ e)
  change (if outer then if inner then val else 0 else 0) = if same then val else 0
  by_cases ho : outer
  · rw [if_pos ho]
    exact if_congr ((and_iff_right ho).symm.trans h.symm) rfl rfl
  · rw [if_neg ho,if_neg (fun hs : same => ho (h.mp hs).1)]

/-- Restrict a fixed-history state to the wires of an operation. The
overlap of the operation and the live chart is their shared core. -/
theorem spectatorAmplitude_localFiber {n k r m : ℕ} (live : Fin k ↪ Fin m) (slot : Fin r ↪ Fin m)
    (liveCore : Fin n ↪ Fin k) (slotCore : Fin n ↪ Fin r) (hCore : slotCore.trans slot = liveCore.trans live)
    (hSlot : ∀ j, j ∉ Set.range slotCore → slot j ∉ Set.range live) (x y : Qubits m) (φ : QState k) :
    (fun z => spectatorAmplitude live x φ (replaceBits slot y z)) =
      if ∀ j, j ∉ Set.range live → j ∉ Set.range slot → y j = x j then
        spectatorAmplitude slotCore (x ∘ slot) (fun v => φ (replaceBits liveCore (y ∘ live) v)) else 0 := by
  classical
  have hAt (i : Fin n) : slot (slotCore i) = live (liveCore i) :=
    congrArg (fun e : Fin n ↪ Fin m => e i) hCore
  have hRead (z : Qubits r) : replaceBits slot y z ∘ live = replaceBits liveCore (y ∘ live) (z ∘ slotCore) := by
    funext j
    by_cases hj : j ∈ Set.range liveCore
    · obtain ⟨i,rfl⟩ := hj
      change replaceBits slot y z (live (liveCore i)) = replaceBits liveCore (y ∘ live) (z ∘ slotCore) (liveCore i)
      rw [← hAt,replaceBits_inside,replaceBits_inside]
      rfl
    · have hOff : live j ∉ Set.range slot := by
        rintro ⟨i,hi⟩
        by_cases h : i ∈ Set.range slotCore
        · obtain ⟨u,rfl⟩ := h
          exact hj ⟨u,live.injective ((hAt u).symm.trans hi)⟩
        · exact hSlot i h ⟨j,hi.symm⟩
      exact (replaceBits_outside slot y z _ hOff).trans
        (replaceBits_outside liveCore (y ∘ live) (z ∘ slotCore) j hj).symm
  let outer := ∀ j, j ∉ Set.range live → j ∉ Set.range slot → y j = x j
  have hSame (z : Qubits r) : (∀ j, j ∉ Set.range live → replaceBits slot y z j = x j) ↔
      outer ∧ ∀ j, j ∉ Set.range slotCore → z j = x (slot j) := by
    constructor
    · intro h
      exact ⟨fun j hj hs => (replaceBits_outside slot y z j hs).symm.trans (h j hj),
        fun j hj => (replaceBits_inside slot y z j).symm.trans (h _ (hSlot j hj))⟩
    · rintro ⟨hOuter,hLocal⟩ j hj
      by_cases hs : j ∈ Set.range slot
      · obtain ⟨u,rfl⟩ := hs
        have hu : u ∉ Set.range slotCore := fun ⟨i,hi⟩ => hj ⟨liveCore i,(hAt i).symm.trans (congrArg slot hi)⟩
        exact (replaceBits_inside slot y z u).trans (hLocal u hu)
      · exact (replaceBits_outside slot y z j hs).trans (hOuter j hj hs)
  change _ = if outer then _ else _
  by_cases h : outer
  · rw [if_pos h]
    funext z
    rw [spectatorAmplitude_apply,spectatorAmplitude_apply]
    exact if_congr ((hSame z).trans (and_iff_right h)) (congrArg φ (hRead z)) rfl
  · rw [if_neg h]
    funext z
    exact (spectatorAmplitude_apply live x φ _).trans (if_neg (fun h' => h ((hSame z).mp h').1))

/-- Distinct assignments to a classical record outside the live chart
remain disjoint after summing the branches. -/
theorem spectatorAmplitude_sum_record_apply {k r m : ℕ} (live : Fin k ↪ Fin m) (report : Fin r ↪ Fin m)
    (hOff : ∀ j, report j ∉ Set.range live) (x y : Qubits m) (branch : Qubits r → QState k) :
    (∑ u : Qubits r, spectatorAmplitude live (replaceBits report x u) (branch u)) y =
      spectatorAmplitude live (replaceBits report x (y ∘ report)) (branch (y ∘ report)) y := by
  rw [Finset.sum_apply, Finset.sum_eq_single (y ∘ report)]
  · intro u _ hu
    rw [spectatorAmplitude_apply]
    apply if_neg
    intro h
    exact hu (funext fun j => (replaceBits_inside report x u j).symm.trans (h _ (hOff j)).symm)
  · simp

theorem runLayered_spectatorAmplitude {k m : ℕ} (live : Fin k ↪ Fin m) (x y : Qubits m) (c : Layered m)
    (hBasis : ∀ v, runLayered c (basisAmplitudes (replaceBits live x v)) = basisAmplitudes (replaceBits live y v))
    (φ : QState k) :
    runLayered c (spectatorAmplitude live x φ) = spectatorAmplitude live y φ := by
  rw [spectatorAmplitude,spectatorAmplitude,← nativeCircuitLinear_apply,map_sum]
  simp only [map_smul,nativeCircuitLinear_apply,hBasis]

/-- A classical involution acting off the live chart transports its
spectator assignment with exactly the original amplitudes. -/
theorem runLayered_spectatorAmplitude_involution {k m : ℕ} (live : Fin k ↪ Fin m) (c : Layered m)
    (f : Qubits m → Qubits m) (hInv : Function.Involutive f)
    (hRun : ∀ ψ y, runLayered c ψ y = ψ (f y))
    (hComm : ∀ x v, f (replaceBits live x v) = replaceBits live (f x) v) (x : Qubits m) (φ : QState k) :
    runLayered c (spectatorAmplitude live x φ) = spectatorAmplitude live (f x) φ := by
  apply runLayered_spectatorAmplitude live x (f x) c _ φ
  intro v
  funext y
  rw [hRun]
  have h : f y = replaceBits live x v ↔ y = replaceBits live (f x) v := by
    rw [← hComm]
    exact ⟨fun h => (hInv y).symm.trans (congrArg f h),fun h => (congrArg f h).trans (hInv _)⟩
  simp only [basisAmplitudes,h]

theorem replaceBits_commute_of_disjoint {k w m : ℕ} (live : Fin k ↪ Fin m) (work : Fin w ↪ Fin m)
    (hOff : ∀ j, work j ∉ Set.range live) (x : Qubits m) (v : Qubits k) (z : Qubits w) :
    replaceBits work (replaceBits live x v) z = replaceBits live (replaceBits work x z) v := by
  funext j
  by_cases hj : j ∈ Set.range work
  · obtain ⟨u,rfl⟩ := hj
    rw [replaceBits_inside,replaceBits_outside _ _ _ _ (hOff u),replaceBits_inside]
  · by_cases hk : j ∈ Set.range live
    · obtain ⟨u,rfl⟩ := hk
      rw [replaceBits_outside _ _ _ _ hj,replaceBits_inside,replaceBits_inside]
    · rw [replaceBits_outside _ _ _ _ hj,replaceBits_outside _ _ _ _ hk,
        replaceBits_outside _ _ _ _ hk,replaceBits_outside _ _ _ _ hj]

end QSampVerif.Steane

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- A configured bounded-stack program changes only its classical
workspace when its source word is outside the live quantum coordinates. -/
theorem programCircuit_spectatorAmplitude {k m tape cap time : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap time)) (w : Template tape)
    (live : Fin k ↪ Fin m) (x : Qubits m)
    (hSource : ∀ j, P.source j ∉ Set.range live) (hWork : ∀ j, P.work j ∉ Set.range live)
    (hBlank : ∀ j, x (P.work j) = false)
    (hTime : M.time.eval w.length ≤ time) (hCap : w.length + time * pushMax M.tm.m ≤ cap) :
    ∃ z, z ∘ Padded.outputWire M.toTM2ComputableAux cap time = paddedBank cap (f (instantiate (x ∘ P.source) w)) ∧
      ∀ φ, runLayered (programCircuit M cap time P w) (Steane.spectatorAmplitude live x φ) =
        Steane.spectatorAmplitude live (Steane.replaceBits P.work x z) φ := by
  let word := instantiate (x ∘ P.source) w
  have hLen : word.length = w.length := List.length_map ..
  obtain ⟨z,hOut,hBasis⟩ := programCircuit_basis_family M cap time P w word hLen hTime hCap
  refine ⟨z,hOut,fun φ => Steane.runLayered_spectatorAmplitude live x (Steane.replaceBits P.work x z) _ (fun v => ?_) φ⟩
  let input := Steane.replaceBits live x v
  have hSource' : input ∘ P.source = x ∘ P.source := funext (fun j => Steane.replaceBits_outside _ _ _ _ (hSource j))
  have hWork' (j : _) : input (P.work j) = false := (Steane.replaceBits_outside _ _ _ _ (hWork j)).trans (hBlank j)
  have h := hBasis input hWork' (congrArg (fun a => instantiate a w) hSource')
  dsimp only [input] at h
  rw [Steane.replaceBits_commute_of_disjoint live P.work hWork x v z] at h
  exact h

end QSampVerif.NativeTapeTemplate

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePreparedFlagPlacement


set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity NativePacket Turing BoundedStackExecution E261Clock

abbrev programFlagWidth (tape work cap : ℕ) := (tape+work)+(3+(2*cap+2))

/-- Append the comparison workspace after the original tape and the
bounded computation, so the flag leaves the full source state available. -/
def appendedProgramFlagProgram (tape work cap : ℕ) : ProgramLayout (programFlagWidth tape work cap) tape work where
  source := (coreWire tape work).trans (coreWire _ _)
  work := (packetWire tape work).trans (coreWire _ _)
  disjoint i j h := by
    have hv := congrArg Fin.val h
    change i.val = tape + j.val at hv
    omega

def appendedProgramFlagLayout {tape work cap : ℕ} (out : Fin (2*cap) ↪ Fin work) (goal : Str) :
    NativeLiteralMatch.Layout (programFlagWidth tape work cap) := by
  let P := appendedProgramFlagProgram tape work cap
  let auxiliary := packetWire (tape+work) (3+(2*cap+2))
  let first := (coreWire 3 (2*cap+2)).trans auxiliary
  let tail := (packetWire 3 (2*cap+2)).trans auxiliary
  let pattern := List.ofFn (fun j => (P.work (out j),paddedBank cap goal j))
  let target := first 0
  let zero := first 1
  let borrow := first 2
  have hLen : ((pattern ++ [(target,true)]).length + 1) = 2*cap+2 := by simp [pattern]
  let flags := (finCongr hLen).toEmbedding.trans tail
  have hFlag (j : _) : tape+work+3 ≤ (flags j).val := by
    change tape+work+3 ≤ tape+work+(3+j.val)
    omega
  have hWork (j : Fin work) : (P.work j).val < tape+work := by
    change tape+j.val < tape+work
    omega
  have hPattern (a : Fin (programFlagWidth tape work cap) × Bool) (ha : a ∈ pattern) : a.1.val < tape+work := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact hWork (out j)
  have hPattern' (a : Fin (programFlagWidth tape work cap) × Bool) (ha : a ∈ pattern ++ [(target,true)]) :
      a.1.val ≤ tape+work := by
    rcases List.mem_append.mp ha with h | h
    · exact (hPattern a h).le
    · obtain rfl := List.mem_singleton.mp h
      change tape+work+0 ≤ tape+work
      omega
  have hTarget : target.val = tape+work := by change tape+work+0 = tape+work; omega
  have hZero : zero.val = tape+work+1 := rfl
  have hBorrow : borrow.val = tape+work+2 := rfl
  refine { pattern := pattern, target := target, zero := zero, borrow := borrow, flags := flags
           zero_ne_borrow := ?_, flags_ne_zero := ?_, flags_ne_borrow := ?_, data_ne_zero := ?_,
           data_ne_borrow := ?_, data_ne_flags := ?_, pattern_ne_target := ?_ }
  · intro e
    have hv := congrArg Fin.val e
    omega
  · intro j e
    have hv := congrArg Fin.val e
    have hj := hFlag j
    omega
  · intro j e
    have hv := congrArg Fin.val e
    have hj := hFlag j
    omega
  · intro a ha e
    have hv := congrArg Fin.val e
    have h := hPattern' a ha
    omega
  · intro a ha e
    have hv := congrArg Fin.val e
    have h := hPattern' a ha
    omega
  · intro a ha j e
    have hv := congrArg Fin.val e
    have h := hPattern' a ha
    have hj := hFlag j
    omega
  · intro a ha e
    have hv := congrArg Fin.val e
    have h := hPattern a ha
    omega

theorem appendedProgramFlag_pattern {tape work cap : ℕ} (out : Fin (2*cap) ↪ Fin work) (goal : Str) :
    (appendedProgramFlagLayout (tape := tape) out goal).pattern = List.ofFn
      (fun j => ((appendedProgramFlagProgram tape work cap).work (out j),paddedBank cap goal j)) := rfl

theorem appendedProgramFlag_off {tape work cap : ℕ} (out : Fin (2*cap) ↪ Fin work) (goal : Str) :
    let P := appendedProgramFlagProgram tape work cap
    let F := appendedProgramFlagLayout (tape := tape) out goal
    F.zero ∉ Set.range P.work ∧ (∀ j, F.flags j ∉ Set.range P.work) ∧ F.target ∉ Set.range P.work ∧
    F.zero ∉ Set.range P.source ∧ (∀ j, F.flags j ∉ Set.range P.source) ∧ F.target ∉ Set.range P.source := by
  intro P F
  have hBelowWork (j : Fin work) : (P.work j).val < tape+work := by
    change tape+j.val < tape+work
    omega
  have hBelowTape (j : Fin tape) : (P.source j).val < tape+work := j.isLt.trans_le (Nat.le_add_right tape work)
  have hOutside (j : Fin (programFlagWidth tape work cap)) (hj : tape+work ≤ j.val) :
      j ∉ Set.range P.work ∧ j ∉ Set.range P.source := by
    constructor
    · rintro ⟨k,rfl⟩
      exact (hBelowWork k).not_ge hj
    · rintro ⟨k,rfl⟩
      exact (hBelowTape k).not_ge hj
  have hz : tape+work ≤ F.zero.val := by change tape+work ≤ tape+work+1; omega
  have ht : tape+work ≤ F.target.val := by change tape+work ≤ tape+work+0; omega
  have hf (j : _) : tape+work ≤ (F.flags j).val := by
    change tape+work ≤ tape+work+(3+j.val)
    omega
  exact ⟨(hOutside _ hz).1,fun j => (hOutside _ (hf j)).1,(hOutside _ ht).1,
    (hOutside _ hz).2,fun j => (hOutside _ (hf j)).2,(hOutside _ ht).2⟩

end QSampVerif.NativeTapeTemplate

end


