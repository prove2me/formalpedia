-- Prove2me | Definitions.hex_39.hex_f6.Def_CVQC_Authentication_631afe3e63
-- name    : CVQC_Authentication_631afe3e63
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T00:58:53.562876+00:00
-- url     : https://prove2.me/theorems/39f611df-e048-5694-a571-de32249831c8
-- title:
--   Distillation Trap Tree
-- statement:
--   - **Distillation Trap Tree.** The raw accepted physical branch with the paper's decoded trap predicates.
--   - **Pauli Raw Record Uniform.** One prescribed Pauli-basis report with its consumed pad averaged.
--   - **Steane Syndrome Node.** Compute the parity of a measured binary word by one finite-state pass.
--   - **Steane Syndrome Grid.** Every complete seven-child block of a power-of-seven width is a node of the decoder's syndrome grid.
--
--   The corresponding formal source files are [Lem_QSampVerif_DistillationTrapTree](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationTrapTree.lean), [Lem_QSampVerif_PauliRawRecordUniform](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PauliRawRecordUniform.lean), [Lem_QSampVerif_NativeSteaneSyndromeNode](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSteaneSyndromeNode.lean), [Lem_QSampVerif_NativeSteaneSyndromeGrid](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSteaneSyndromeGrid.lean), [Lem_QSampVerif_NativeSteaneDecoder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSteaneDecoder.lean), [Lem_QSampVerif_NativePermutedPauliReport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePermutedPauliReport.lean), [Lem_QSampVerif_NativeSteaneReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSteaneReadout.lean), [Lem_QSampVerif_NativePauliTagChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePauliTagChart.lean), [Lem_QSampVerif_NativePacketMeasuredPauli](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketMeasuredPauli.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationTrapTree.lean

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

import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
import Definitions.hex_e6.hex_7e.Def_CVQC_ExistingTheory_9d4be92576
import Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_b8.hex_61.Def_QSampVerif_refMass


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationTrapTree


set_option autoImplicit false
namespace QSampVerif.Distillation
open QAlgorithms CSS PauliBinary
open scoped Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate1_Word (n : ℕ) := Fin n → ZMod 2

private def cvqcPrivate1_trapTripleEquiv (n : ℕ) : cvqcPrivate1_Word n × (cvqcPrivate1_Word n × cvqcPrivate1_Word n) ≃ cvqcPrivate1_Word (3 * n) where
  toFun t := trapJoin ![t.1,t.2.1,t.2.2]
  invFun x := (trapBlock x 0, trapBlock x 1, trapBlock x 2)
  left_inv := by intro t; simp
  right_inv x := by
    funext j
    obtain ⟨⟨r,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    fin_cases r <;> simp [trapJoin, trapBlock]

private theorem cvqcPrivate1_plusTrapWeight (n : ℕ) : (∑ _ : cvqcPrivate1_Word n, ‖plusTrapAmplitude n‖ ^ 2) = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, plusTrapAmplitude,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  rw [← pow_mul, mul_comm n 2, pow_mul, inv_pow, hs, ← mul_pow,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]

theorem trapZeroPlaintext_normalized (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) :
    vectorWeight (trapZeroPlaintextAmplitudes v π) = 1 := by
  have hData : (∑ x : cvqcPrivate1_Word (7 ^ v), ‖(logicalState v false).ofLp (bitsOfZMod x)‖ ^ 2) = 1 := by
    have he := EuclideanSpace.norm_sq_eq (logicalState v false)
    rw [logicalState_norm, one_pow, ← Equiv.sum_comp (bitsEquiv (7 ^ v))] at he
    exact he.symm
  unfold vectorWeight trapZeroPlaintextAmplitudes
  simp only [Function.comp_apply]
  change (∑ x, ‖trapZeroAmplitudes v ((trapUnpermute π).toEquiv x)‖ ^ 2) = 1
  rw [Equiv.sum_comp (trapUnpermute π).toEquiv (fun x => ‖trapZeroAmplitudes v x‖ ^ 2),
    ← Equiv.sum_comp (cvqcPrivate1_trapTripleEquiv (7 ^ v)) (fun x => ‖trapZeroAmplitudes v x‖ ^ 2)]
  simp only [Fintype.sum_prod_type]
  have hAmp (a b c : cvqcPrivate1_Word (7 ^ v)) :
      trapZeroAmplitudes v (cvqcPrivate1_trapTripleEquiv (7 ^ v) (a,b,c)) =
        (logicalState v false).ofLp (bitsOfZMod a) * (if b = 0 then 1 else 0) * plusTrapAmplitude (7 ^ v) := by
    simp [trapZeroAmplitudes, cvqcPrivate1_trapTripleEquiv]
  simp only [hAmp, norm_mul, mul_pow]
  simp_rw [← Finset.mul_sum, cvqcPrivate1_plusTrapWeight, mul_one]
  simp_rw [apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_one, norm_zero, one_pow,
    zero_pow (show (2 : ℕ) ≠ 0 by decide), ← Finset.mul_sum, Fintype.sum_ite_eq', mul_one]
  exact hData

/-- The raw accepted physical branch with the paper's decoded trap predicates. -/
noncomputable def acceptedTrapZero {v : ℕ} (π : Equiv.Perm (Fin (3 * 7 ^ v)))
    (ψ : (Fin 4 → cvqcPrivate1_Word (3 * 7 ^ v)) → ℂ)
    (u : cvqcPrivate1_Word (3 * 7 ^ v)) (r : Fin 3 → cvqcPrivate1_Word (3 * 7 ^ v)) : ℂ :=
  open Classical in
  if trapZeroAcceptZ v (trapUnpermute π (r 0)) ∧
      trapZeroAcceptX v (trapUnpermute π (r 1)) ∧
      trapZeroAcceptZ v (trapUnpermute π (r 2)) then
    binaryWalsh (fun y => ψ (Fin.cons u (Function.update r 1 y))) (r 1)
  else 0

/-- The CSS acceptance block used in the tree is exactly the strict decoded trap
acceptance block under the shared permutation. -/
theorem acceptedTrapZero_eq {v : ℕ} (π : Equiv.Perm (Fin (3 * 7 ^ v)))
    (ψ : (Fin 4 → cvqcPrivate1_Word (3 * 7 ^ v)) → ℂ)
    (u : cvqcPrivate1_Word (3 * 7 ^ v)) (r : Fin 3 → cvqcPrivate1_Word (3 * 7 ^ v)) :
    acceptedTrapZero π ψ u r = acceptedPhysicalCSS (trapZeroPlaintextSpace v π) ψ u r := by
  classical
  unfold acceptedTrapZero acceptedPhysicalCSS
  simp only [trapZeroPlaintextAcceptZ_iff, trapZeroPlaintextAcceptX_iff]

open Classical in
/-- The accepted tree for trap-encoded zeros under a fixed outer ciphertext history.
Its common Pauli byproduct depends on the fixed fault support and outer history. -/
theorem trapZero_correlated_tree_density {v h : ℕ} {α : Type*} [Fintype α]
    (π : Equiv.Perm (Fin (3 * 7 ^ v))) (H : CSSOuterTree (3 * 7 ^ v) h)
    (hLeaves : H.supportTree.badLeafCount < 2 ^ h) (K : α → LeafOperators (3 * 7 ^ v) h)
    (hKraus : (∑ a, (H.jointOperator (K a))ᴴ * H.jointOperator (K a)) ≤ 1) :
    let V := trapZeroPlaintextSpace v π
    let s := logicalNormalization v * plusTrapAmplitude (7 ^ v)
    let T := fun a => H.instantiate (trapZeroPlaintextAmplitudes v π) (K a)
    let kept := cssWithPauli V s H.rootReplacement.1 H.rootReplacement.2
    let mass := ∑ a, treeMass V s (T a)
    (∀ u u', (∑ a, ∑ r : TreeReports (3 * 7 ^ v) h,
      rawTreeRoot V s (T a) r u * star (rawTreeRoot V s (T a) r u')) =
      (kept u * star (kept u')) * (mass : ℂ)) ∧ 0 ≤ mass ∧ mass ≤ 1 := by
  dsimp only
  let V := trapZeroPlaintextSpace v π
  let s := logicalNormalization v * plusTrapAmplitude (7 ^ v)
  have hNorm : vectorWeight (cssAmplitudes V s) = 1 :=
    (congrArg vectorWeight (trapZeroPlaintextAmplitudes_css v π)).symm.trans
      (trapZeroPlaintext_normalized v π)
  have hs : s ≠ 0 := by
    intro hz
    simp [hz, vectorWeight, cssAmplitudes] at hNorm
  exact (trapZeroPlaintextAmplitudes_css v π).symm ▸
    H.correlated_density_below_threshold V s hs hNorm hLeaves K hKraus

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PauliRawRecordUniform


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- Logical amplitude after a single prescribed Pauli-basis report. -/
noncomputable def MeasurementBasis.logicalRead {Ref : Type*} (B : MeasurementBasis)
    (ψ : Bool → Ref → ℂ) (b : Bool) (r : Ref) : ℂ :=
  match B with
  | .z => ψ b r
  | .x => ∑ j, hadamard b j * ψ j r

private noncomputable def MeasurementBasis.cvqcPrivate2_rawScale (B : MeasurementBasis) (v : ℕ)
    (p : Pad (Positions v)) (a : Report v) : ℂ :=
  match B with
  | .z => zBranchScale v p a
  | .x => xBranchScale v p a

private theorem MeasurementBasis.cvqcPrivate2_rawScale_norm_eq (B : MeasurementBasis) (v : ℕ)
    (p q : Pad (Positions v)) (a b : Report v) :
    ‖B.cvqcPrivate2_rawScale v p a‖ = ‖B.cvqcPrivate2_rawScale v q b‖ := by
  have h (x : ZMod 2) : ‖sign x‖ = 1 := by
    unfold sign
    split <;> simp
  cases B <;> simp only [MeasurementBasis.cvqcPrivate2_rawScale, zBranchScale, xBranchScale, norm_mul, h, one_mul]

private def MeasurementBasis.cvqcPrivate2_rawShift {v : ℕ} (B : MeasurementBasis) (a b : Report v) :
    Equiv.Perm (Pad (Positions v)) :=
  B.translateKeyEquiv ⟨a + b, a + b⟩

private theorem MeasurementBasis.cvqcPrivate2_rawShift_decode {v : ℕ} (B : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (a b : Report v) (p : Pad (Positions v)) :
    B.decode v π (B.cvqcPrivate2_rawShift a b p) a = B.decode v π p b := by
  have hf (u w z : Report v) : u + (z + (u + w)) = w + z := by
    have h : u + u = 0 := funext fun i => (show ∀ x : ZMod 2, x + x = 0 by decide) (u i)
    calc
      _ = (u + u) + (w + z) := by abel
      _ = _ := by rw [h, zero_add]
  cases B
  · unfold MeasurementBasis.decode decodeRawZ rawZIndex
    change (if zeroTraps ((a + (p.x + (a+b))) ∘ π) then
      strictDecZ (Steane.checks v) (dataPart ((a + (p.x + (a+b))) ∘ π)) else none) = _
    simp only [hf]
  · simp only [MeasurementBasis.decode, decodeRawX, rawXIndex, MeasurementBasis.cvqcPrivate2_rawShift,
      MeasurementBasis.translateKeyEquiv, Function.Involutive.toPerm, Equiv.coe_fn_mk,
      MeasurementBasis.translateKey, hf]
    by_cases h : plusPart ((b + p.z) ∘ π) = 0
    · rw [if_pos h]
      exact (if_pos h).symm
    · rw [if_neg h]
      exact (if_neg h).symm

private theorem MeasurementBasis.cvqcPrivate2_encodedRead {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (a : Report v) (b : Bool) (r : Ref) (h : B.decode v π p a = some b) :
    B.amplitude (encrypt π p (encodeWithTraps v ψ)) a r =
      B.cvqcPrivate2_rawScale v p a * B.logicalRead ψ b r := by
  cases B
  · simp only [MeasurementBasis.amplitude, MeasurementBasis.cvqcPrivate2_rawScale, MeasurementBasis.logicalRead]
    rw [decodeRawZ_branch]
    exact show (match decodeRawZ (strictDecZ (Steane.checks v)) π p a with
      | none => 0 | some b => zBranchScale v p a * ψ b r) = _ by
      change decodeRawZ _ _ _ _ = _ at h
      rw [h]
  · simp only [MeasurementBasis.amplitude, MeasurementBasis.cvqcPrivate2_rawScale, MeasurementBasis.logicalRead]
    rw [decodeRawX_branch]
    exact show (match decodeRawX (strictDecX (Steane.checks v)) π p a with
      | none => 0 | some b => xBranchScale v p a * ∑ d, hadamard b d * ψ d r) = _ by
      change decodeRawX _ _ _ _ = _ at h
      rw [h]

private theorem MeasurementBasis.cvqcPrivate2_decodedDensity_branch {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (a : Report v) (b : Bool) (r s : Ref) :
    B.decodedDensity v π p (encrypt π p (encodeWithTraps v ψ)) a b r s =
    if B.decode v π p a = some b then (↑(‖B.cvqcPrivate2_rawScale v p a‖ ^ 2) : ℂ) *
      (B.logicalRead ψ b r * star (B.logicalRead ψ b s)) else 0 := by
  unfold MeasurementBasis.decodedDensity
  split
  · rename_i h
    rw [B.cvqcPrivate2_encodedRead v π p ψ a b r h, B.cvqcPrivate2_encodedRead v π p ψ a b s h, star_mul]
    rw [show ∀ (a b c : ℂ), a * b * (star c * star a) = (a * star a) * (b * star c) by
      intros; ring]
    have hs := Complex.mul_conj (B.cvqcPrivate2_rawScale v p a)
    rw [← Complex.star_def] at hs
    rw [hs, Complex.normSq_eq_norm_sq]
  · rfl

/-- One prescribed Pauli-basis report with its consumed pad averaged. -/
noncomputable def MeasurementBasis.honestRawDensity {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (ψ : Bool → Ref → ℂ)
    (a : Report v) (b : Bool) (r s : Ref) : ℂ :=
  (Fintype.card (Report v × Report v) : ℂ)⁻¹ * ∑ k : Report v × Report v,
    let p := padComponents (Positions v) k
    B.decodedDensity v π p (encrypt π p (encodeWithTraps v ψ)) a b r s

private theorem MeasurementBasis.cvqcPrivate2_honestRawDensity_eq {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (ψ : Bool → Ref → ℂ) (a d : Report v)
    (b : Bool) (r s : Ref) :
    B.honestRawDensity v π ψ a b r s = B.honestRawDensity v π ψ d b r s := by
  let K := padComponents (Positions v)
  let E := K.trans ((B.cvqcPrivate2_rawShift a d).trans K.symm)
  let F (a : Report v) (k : Report v × Report v) :=
    B.decodedDensity v π (K k) (encrypt π (K k) (encodeWithTraps v ψ)) a b r s
  change _ * (∑ k, F a k) = _ * (∑ k, F d k)
  rw [← Equiv.sum_comp E (F a)]
  apply congrArg ((Fintype.card (Report v × Report v) : ℂ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro k _
  have hk : K (E k) = B.cvqcPrivate2_rawShift a d (K k) := by
    simp only [E, Equiv.trans_apply, Equiv.apply_symm_apply]
  dsimp only [F]
  rw [B.cvqcPrivate2_decodedDensity_branch, B.cvqcPrivate2_decodedDensity_branch, hk, B.cvqcPrivate2_rawShift_decode]
  rw [B.cvqcPrivate2_rawScale_norm_eq v _ (K k) a d]

private theorem MeasurementBasis.cvqcPrivate2_sum_decodedDensity {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (b : Bool) (r s : Ref) :
    (∑ a : Report v, B.decodedDensity v π p (encrypt π p (encodeWithTraps v ψ)) a b r s) =
      B.logicalRead ψ b r * star (B.logicalRead ψ b s) := by
  let D := B.decode v π p
  let A := B.amplitude (encrypt π p (encodeWithTraps v ψ))
  have h : reportDensity D A b r s = B.logicalRead ψ b r * star (B.logicalRead ψ b s) := by
    cases B
    · exact reportDensity_decodeRawZ v π p ψ b r s
    · exact reportDensity_decodeRawX v π p ψ b r s
  unfold reportDensity at h
  rw [Finset.sum_filter] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro a _
  unfold MeasurementBasis.decodedDensity
  by_cases ha : B.decode v π p a = some b <;> simp only [D, A, ha, if_true, if_false]

/-- The three direct injection readouts use this identity one at a time.
Each retained raw record has the same conditional mass for a fixed logical outcome
and surviving state, even with an arbitrary entangled reference. -/
theorem MeasurementBasis.honestRawDensity_uniform {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (ψ : Bool → Ref → ℂ) (a : Report v) (b : Bool) (r s : Ref) :
    B.honestRawDensity v π ψ a b r s =
      (Fintype.card (Report v) : ℂ)⁻¹ * (B.logicalRead ψ b r * star (B.logicalRead ψ b s)) := by
  have hh : (∑ a : Report v, B.honestRawDensity v π ψ a b r s) =
      B.logicalRead ψ b r * star (B.logicalRead ψ b s) := by
    unfold MeasurementBasis.honestRawDensity
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [B.cvqcPrivate2_sum_decodedDensity, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (Report v × Report v) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [← hh]
  exact uniformRawDensity _ a (fun d => B.cvqcPrivate2_honestRawDensity_eq v π ψ d a b r s)

/-- Fine-grained low-weight identity or rejection for a direct physical injection readout. -/
theorem MeasurementBasis.rawDensity_lowWeight_uniform {Ref : Type*} (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (e : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (a : Report v) (b : Bool) (r s : Ref) (hLow : (B.flipSupport e).card < 3 ^ v) :
    ((Fintype.card (Report v × Report v) : ℂ)⁻¹ * ∑ k : Report v × Report v,
      let p := padComponents (Positions v) k
      B.decodedDensity v π p (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v ψ))) a b r s) =
    if B.undetectedFlip v π e then
      (Fintype.card (Report v) : ℂ)⁻¹ * (B.logicalRead ψ b r * star (B.logicalRead ψ b s))
    else 0 := by
  rw [B.sumDecodedDensity_lowWeight v π e ψ a b r s hLow]
  by_cases h : B.undetectedFlip v π e
  · rw [if_pos h, if_pos h]
    exact B.honestRawDensity_uniform v π ψ a b r s
  · simp [h]

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSteaneSyndromeNode


set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open scoped Matrix

private def cvqcPrivate3_bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem cvqcPrivate3_bitValue_word (a : ZMod 2) : cvqcPrivate3_bitValue (decide (a = 1)) = a := by decide +revert

private theorem cvqcPrivate3_bitValue_eq_one (b : Bool) : decide (cvqcPrivate3_bitValue b = 1) = b := by cases b <;> decide

private theorem cvqcPrivate3_binaryParityWord (n : ℕ) (w : Fin n → ZMod 2) (a : ZMod 2) :
    (wordStr w).foldl Bool.xor (decide (a = 1)) = decide (a + ∑ i,w i = 1) := by
  have hXor : ∀ x y : ZMod 2, Bool.xor (decide (x = 1)) (decide (y = 1)) = decide (x+y=1) := by decide
  induction n generalizing a with
  | zero => simp [wordStr]
  | succ n ih =>
    simp only [wordStr,List.ofFn_succ,List.foldl_cons,Fin.sum_univ_succ]
    rw [hXor]
    change (wordStr (Fin.tail w)).foldl Bool.xor (decide (a+w 0=1)) = _
    rw [ih (Fin.tail w) (a+w 0),add_assoc]
    rfl

/-- Compute the parity of a measured binary word by one finite-state pass. -/
theorem binaryParity_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n (w : Fin n → ZMod 2), f (wordStr w) = [decide ((∑ i,w i) = 1)] := by
  let f (w : Str) := [w.foldl Bool.xor false]
  refine ⟨f,FiniteStateReadout.polytime Bool.xor (fun b => [b]) false,?_⟩
  intro n w
  change [(wordStr w).foldl Bool.xor (decide ((0 : ZMod 2) = 1))] = _
  rw [cvqcPrivate3_binaryParityWord,zero_add]

/-- Interpret a consecutive report segment in binary, filling missing
positions by zero as in the verifier's message reader. -/
def reportSlice (raw : Str) (start width : ℕ) : Fin width → ZMod 2 :=
  fun i => cvqcPrivate3_bitValue (raw.getD (start+i.val) false)

theorem wordStr_reportSlice (raw : Str) (start width : ℕ) :
    wordStr (reportSlice raw start width) = List.ofFn (fun i : Fin width => raw.getD (start+i.val) false) := by
  apply congrArg List.ofFn
  funext i
  exact cvqcPrivate3_bitValue_eq_one (raw.getD (start+i.val) false)

theorem reportSlice_wordStr {n : ℕ} (w : Fin n → ZMod 2) : reportSlice (wordStr w) 0 n = w := by
  funext i
  simp only [reportSlice,Nat.zero_add]
  rw [wordStr,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn,cvqcPrivate3_bitValue_word]

/-- The seven parities checked at one internal node of the concatenated
code, indexed by its first report position and the width of each child. -/
def syndromeNodeWord (raw : Str) (start width : ℕ) : Fin 7 → ZMod 2 :=
  fun child => ∑ i, reportSlice raw (start+child.val*width) width i

private theorem cvqcPrivate3_syndromeNodeWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ raw start width,
    f (tup [raw,unary start,unary width]) = wordStr (syndromeNodeWord raw start width) := by
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  obtain ⟨parity,hParity,hp⟩ := binaryParity_polytime
  obtain ⟨addBlock,hAddBlock,ha⟩ := add (argument (0 : Fin 3)) (mul (argument 1) (argument 2))
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let item (i : Fin 3) := field i ∘ outer 0
  have hItem (i : Fin 3) : PolyTimeComputable (item i) := (hField i).comp (hOuter 0)
  let coords (w : Str) := tup [item 1 w,outer 1 w,item 2 w]
  have hCoords : PolyTimeComputable coords := by
    apply tuple_polytime [item 1,outer 1,item 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hItem 1
    · exact hOuter 1
    · exact hItem 2
  let frame := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hFrame : PolyTimeComputable frame := StringTransducers.rewriteBits_polytime ..
  have hEncode (n : ℕ) : frame (unary n) = encNat n := by
    simp [frame,encNat,unary,StringTransducers.rewriteBits]
  let segment (w : Str) := frame (addBlock (coords w)) ++ (frame (item 2 w) ++ item 0 w)
  have hSegment : PolyTimeComputable segment := (hFrame.comp (hAddBlock.comp hCoords)).append
    ((hFrame.comp (hItem 2)).append (hItem 0))
  let row := parity ∘ read ∘ segment
  have hRow : PolyTimeComputable row := hParity.comp (hRead.comp hSegment)
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hRow
  let seven := StringTransducers.rewriteBits (unary 7) [] (fun _ => [])
  have hSeven : PolyTimeComputable seven := StringTransducers.rewriteBits_polytime ..
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,seven w]),hLoop.comp (hIdent.tup2 hSeven),?_⟩
  intro raw start width
  let a : Fin 3 → Str := ![raw,unary start,unary width]
  let input := tup (List.ofFn a)
  have hRowEq (i : ℕ) : row (tup [input,unary i]) = [decide ((∑ j, reportSlice raw (start+i*width) width j) = 1)] := by
    let w := tup [input,unary i]
    have h0 : outer 0 w = input := hO 0 ![input,unary i]
    have h1 : outer 1 w = unary i := hO 1 ![input,unary i]
    have hA (j : Fin 3) : item j w = a j := by
      change field j (outer 0 w) = _
      rw [h0]
      exact hF j a
    have hAddress : addBlock (coords w) = unary (start+i*width) := by
      change addBlock (tup [item 1 w,outer 1 w,item 2 w]) = _
      rw [show item 1 w = unary start from hA 1,h1,show item 2 w = unary width from hA 2]
      exact ha ![start,i,width]
    change parity (read (frame (addBlock (coords w)) ++ (frame (item 2 w) ++ item 0 w))) = _
    rw [hAddress,show item 2 w = unary width from hA 2,hEncode,hEncode,show item 0 w = raw from hA 0,hr,← wordStr_reportSlice,hp]
  have hSevenEq : seven input = unary 7 := by
    have hn : input.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [seven,StringTransducers.rewriteBits,hn,List.append_nil]
  change loop (tup [ident input,seven input]) = _
  rw [show ident input = input by simp [ident,StringTransducers.rewriteBits],hSevenEq,h]
  rw [List.flatMap_congr (fun i _ => hRowEq i)]
  let b (i : ℕ) := decide ((∑ j, reportSlice raw (start+i*width) width j) = 1)
  change (List.range 7).flatMap (fun i => [b i]) = List.ofFn (fun i : Fin 7 => b i.val)
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]

open Classical in
private theorem cvqcPrivate3_baseSyndrome_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ x : Fin 7 → ZMod 2, f (wordStr x) = [decide (x ∈ binDual checkSpace)] := by
  let answer (w : Str) := [decide (checkMatrix *ᵥ (fun i => cvqcPrivate3_bitValue (w.getD i.val false)) = 0)]
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 7 answer
  refine ⟨f,hf,?_⟩
  intro x
  rw [h _ (by simp [wordStr])]
  have hWord : (fun i : Fin 7 => cvqcPrivate3_bitValue ((wordStr x).getD i.val false)) = x := by
    funext i
    rw [show (wordStr x).getD i.val false = decide (x i = 1) by
      rw [wordStr,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn],cvqcPrivate3_bitValue_word]
  change [decide (checkMatrix *ᵥ (fun i => cvqcPrivate3_bitValue ((wordStr x).getD i.val false)) = 0)] = _
  rw [hWord,mem_binDual_checkSpace_iff]
  exact congrArg (fun inst : Decidable (checkMatrix *ᵥ x = 0) => [@decide _ inst]) (Subsingleton.elim _ _)

open Classical in
/-- Check the exact Steane syndrome at a single node, for the original
measured word and arbitrary offsets and child widths. -/
theorem syndromeNodeCheck_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ raw start width,
    f (tup [raw,unary start,unary width]) = [decide (syndromeNodeWord raw start width ∈ binDual checkSpace)] := by
  obtain ⟨parities,hParities,hp⟩ := cvqcPrivate3_syndromeNodeWord_polytime
  obtain ⟨test,hTest,ht⟩ := cvqcPrivate3_baseSyndrome_polytime
  refine ⟨test ∘ parities,hTest.comp hParities,?_⟩
  intro raw start width
  change test (parities (tup [raw,unary start,unary width])) = _
  rw [hp,ht]

end QSampVerif.Steane

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSteaneSyndromeGrid


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open Classical

/-- Every complete seven-child block of a power-of-seven width is a node
of the decoder's syndrome grid. -/
def syndromeGridActive (n width i : ℕ) : Prop :=
  7^Nat.clog 7 width = width ∧ 7*width*(i+1) ≤ n

noncomputable def syndromeGridBit (raw : Str) (start n width i : ℕ) : Bool :=
  if syndromeGridActive n width i then
    decide (syndromeNodeWord raw (start+7*width*i) width ∈ binDual checkSpace)
  else true

private theorem cvqcPrivate4_chooseSyndromeNode_program : HasProgram (fun a : Fin 4 → ℕ =>
    if a 0 < a 1 then 0 else if a 1 < a 0 then 0 else if a 2 < 7*a 0*(a 3+1) then 0 else 1) :=
  ifLt (argument 0) (argument 1) (constant 0)
    (ifLt (argument 1) (argument 0) (constant 0)
      (ifLt (argument 2) (mul (mul (constant 7) (argument 0)) (add (argument 3) (constant 1))) (constant 0) (constant 1)))

private theorem cvqcPrivate4_chooseSyndromeNode_correct (n width i : ℕ) :
    (if width < 7^Nat.clog 7 width then 0 else if 7^Nat.clog 7 width < width then 0
      else if n < 7*width*(i+1) then 0 else 1) = (if syndromeGridActive n width i then 1 else 0) := by
  unfold syndromeGridActive
  by_cases h : 7^Nat.clog 7 width = width
  · simp only [h,lt_self_iff_false,if_false,true_and]
    split <;> split <;> omega
  · by_cases hLt : width < 7^Nat.clog 7 width
    · simp [h,hLt]
    · have hGt : 7^Nat.clog 7 width < width := by omega
      simp [h,hLt,hGt]

private theorem cvqcPrivate4_syndromeGridBit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (raw : Str) (start n width i : ℕ),
    f (tup [tup [raw,unary start,unary n,unary width],unary i]) = [syndromeGridBit raw start n width i] := by
  obtain ⟨node,hNode,hn⟩ := syndromeNodeCheck_polytime
  obtain ⟨power,hPower,hp⟩ := UnaryCeilingPower.polytime 7 7 1 (by decide) (by decide) (by decide)
  obtain ⟨chooseNode,hChooseNode,hChoose⟩ := cvqcPrivate4_chooseSyndromeNode_program
  obtain ⟨position,hPosition,ha⟩ := add (argument (0 : Fin 3)) (mul (mul (constant 7) (argument 1)) (argument 2))
  obtain ⟨pick,hPick,hk⟩ := unaryTupleLookup_polytime
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let item (j : Fin 4) := field j ∘ outer 0
  have hItem (j : Fin 4) : PolyTimeComputable (item j) := (hField j).comp (hOuter 0)
  let activeArgs (w : Str) := tup [item 3 w,power (item 3 w),item 2 w,outer 1 w]
  have hActiveArgs : PolyTimeComputable activeArgs := by
    apply tuple_polytime [item 3,power ∘ item 3,item 2,outer 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hItem 3
    · exact hPower.comp (hItem 3)
    · exact hItem 2
    · exact hOuter 1
  let atPos (w : Str) := tup [item 1 w,item 3 w,outer 1 w]
  have hAtPos : PolyTimeComputable atPos := by
    apply tuple_polytime [item 1,item 3,outer 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hItem 1
    · exact hItem 3
    · exact hOuter 1
  let nodeArgs (w : Str) := tup [item 0 w,position (atPos w),item 3 w]
  have hNodeArgs : PolyTimeComputable nodeArgs := by
    apply tuple_polytime [item 0,position ∘ atPos,item 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hItem 0
    · exact hPosition.comp hAtPos
    · exact hItem 3
  let yes := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hYes : PolyTimeComputable yes := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => pick (tup [chooseNode (activeArgs w),tup [yes w,node (nodeArgs w)]]),
    hPick.comp ((hChooseNode.comp hActiveArgs).tup2 (hYes.tup2 (hNode.comp hNodeArgs))),?_⟩
  intro raw start n width i
  let a : Fin 4 → Str := ![raw,unary start,unary n,unary width]
  let head := tup (List.ofFn a)
  let w := tup [head,unary i]
  have h0 : outer 0 w = head := hO 0 ![head,unary i]
  have h1 : outer 1 w = unary i := hO 1 ![head,unary i]
  have hA (j : Fin 4) : item j w = a j := by
    change field j (outer 0 w) = _
    rw [h0]
    exact hF j a
  have hWidth : item 3 w = unary width := hA 3
  have hBranch : chooseNode (activeArgs w) = unary (if syndromeGridActive n width i then 1 else 0) := by
    change chooseNode (tup [item 3 w,power (item 3 w),item 2 w,outer 1 w]) = _
    rw [hWidth,show item 2 w = unary n from hA 2,h1,hp]
    exact (hChoose ![width,7^Nat.clog 7 width,n,i]).trans (congrArg unary (cvqcPrivate4_chooseSyndromeNode_correct n width i))
  have hPos : position (atPos w) = unary (start+7*width*i) := by
    change position (tup [item 1 w,item 3 w,outer 1 w]) = _
    rw [show item 1 w = unary start from hA 1,hWidth,h1]
    exact ha ![start,width,i]
  have hNodeEq : node (nodeArgs w) = [decide (syndromeNodeWord raw (start+7*width*i) width ∈ binDual checkSpace)] := by
    change node (tup [item 0 w,position (atPos w),item 3 w]) = _
    rw [show item 0 w = raw from hA 0,hPos,hWidth,hn]
  have hYesEq : yes w = [true] := by
    have h : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [yes,StringTransducers.rewriteBits,h,List.append_nil]
  change pick (tup [chooseNode (activeArgs w),tup [yes w,node (nodeArgs w)]]) = _
  rw [hBranch,hYesEq,hNodeEq]
  by_cases hActive : syndromeGridActive n width i
  · rw [if_pos hActive,hk _ 1 (by change 1 < 2; decide),syndromeGridBit,if_pos hActive]
    rfl
  · rw [if_neg hActive,hk _ 0 (by change 0 < 2; decide),syndromeGridBit,if_neg hActive]
    rfl

private theorem cvqcPrivate4_syndromeGridWidth_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (raw : Str) (start n width : ℕ),
    f (tup [raw,unary start,unary n,unary width]) = (List.range n).map (syndromeGridBit raw start n width) := by
  obtain ⟨cell,hCell,hc⟩ := cvqcPrivate4_syndromeGridBit_polytime
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hCell
  obtain ⟨count,hCount,hn⟩ := tupField_polytime (2 : Fin 4)
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,count w]),hLoop.comp (hIdent.tup2 hCount),?_⟩
  intro raw start n width
  let w := tup [raw,unary start,unary n,unary width]
  change loop (tup [ident w,count w]) = _
  rw [show ident w = w by simp [ident,StringTransducers.rewriteBits],show count w = unary n from hn ![raw,unary start,unary n,unary width],h]
  rw [List.flatMap_congr (fun i _ => hc raw start n width i),← List.map_eq_flatMap]

/-- Enumerate all candidate nodes using the measured word's public unary
width. The live positions are precisely the full power-of-seven checks. -/
theorem syndromeGrid_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (raw : Str) (start n : ℕ),
    f (tup [raw,unary start,unary n]) =
      (List.range n).flatMap (fun w => (List.range n).map (syndromeGridBit raw start n (w+1))) := by
  obtain ⟨column,hColumn,hc⟩ := cvqcPrivate4_syndromeGridWidth_polytime
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let item (j : Fin 3) := field j ∘ outer 0
  have hItem (j : Fin 3) : PolyTimeComputable (item j) := (hField j).comp (hOuter 0)
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let args (w : Str) := tup [item 0 w,item 1 w,item 2 w,inc (outer 1 w)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [item 0,item 1,item 2,inc ∘ outer 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hItem 0
    · exact hItem 1
    · exact hItem 2
    · exact hInc.comp (hOuter 1)
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime (hColumn.comp hArgs)
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,field 2 w]),hLoop.comp (hIdent.tup2 (hField 2)),?_⟩
  intro raw start n
  let a : Fin 3 → Str := ![raw,unary start,unary n]
  let input := tup (List.ofFn a)
  change loop (tup [ident input,field 2 input]) = _
  rw [show ident input = input by simp [ident,StringTransducers.rewriteBits],show field 2 input = unary n from hF 2 a,h]
  apply List.flatMap_congr
  intro i _
  let w := tup [input,unary i]
  have hA (j : Fin 3) : item j w = a j := by
    change field j (outer 0 w) = _
    rw [show outer 0 w = input from hO 0 ![input,unary i]]
    exact hF j a
  have hIncEq : inc (outer 1 w) = unary (i+1) := by
    rw [show outer 1 w = unary i from hO 1 ![input,unary i]]
    simp [inc,unary,StringTransducers.rewriteBits,List.replicate_succ]
  change column (tup [item 0 w,item 1 w,item 2 w,inc (outer 1 w)]) = _
  rw [show item 0 w = raw from hA 0,show item 1 w = unary start from hA 1,show item 2 w = unary n from hA 2,hIncEq,hc]

end QSampVerif.Steane

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSteaneDecoder


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open scoped Matrix

private theorem cvqcPrivate5_reportSlice_child (raw : Str) (start width : ℕ) (i : Fin 7) :
    block (reportSlice raw start (7*width)) i = reportSlice raw (start+i.val*width) width := by
  funext j
  change reportSlice raw start (7*width) (finProdFinEquiv (i,j)) = _
  have hVal : (finProdFinEquiv (i,j)).val = j.val+width*i.val := rfl
  simp only [reportSlice,hVal,Nat.mul_comm width i.val]
  congr 2
  omega

private theorem cvqcPrivate5_syndromeNodeWord_blockParity (raw : Str) (start width : ℕ) :
    blockParity (reportSlice raw start (7*width)) = syndromeNodeWord raw start width := by
  funext i
  change (∑ j, block (reportSlice raw start (7*width)) i j) = _
  rw [cvqcPrivate5_reportSlice_child]
  rfl

private theorem cvqcPrivate5_reportSlice_binDual_cast {n m : ℕ} (e : n = m) (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (raw : Str) (start : ℕ) :
    reportSlice raw start m ∈ binDual (e ▸ C) ↔ reportSlice raw start n ∈ binDual C := by
  subst m
  rfl

/-- The recursive code test is the root test and the seven smaller tests
on the original contiguous report intervals. -/
theorem reportSlice_checks_succ_iff (raw : Str) (start v : ℕ) :
    reportSlice raw start (7^(v+1)) ∈ binDual (checks (v+1)) ↔
      (∀ i : Fin 7, reportSlice raw (start+i.val*7^v) (7^v) ∈ binDual (checks v)) ∧
      syndromeNodeWord raw start (7^v) ∈ binDual checkSpace := by
  rw [checks,cvqcPrivate5_reportSlice_binDual_cast,mem_binDual_checks_next_iff,cvqcPrivate5_syndromeNodeWord_blockParity]
  simp only [cvqcPrivate5_reportSlice_child]

/-- The conditions retained from the public padded syndrome grid. -/
def syndromeGridPass (raw : Str) (start n : ℕ) : Prop :=
  ∀ width i : ℕ, 0 < width → syndromeGridActive n width i →
    syndromeNodeWord raw (start+7*width*i) width ∈ binDual checkSpace

private theorem cvqcPrivate5_gridWidth_dvd_pow (v width : ℕ) (hWidth : 7^Nat.clog 7 width = width)
    (hlt : width < 7^v) : 7*width ∣ 7^v := by
  have hlt' : 7^Nat.clog 7 width < 7^v := hWidth.trans_lt hlt
  have he : Nat.clog 7 width < v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 7)).mp hlt'
  have hPower : 7*width = 7^(Nat.clog 7 width+1) := by rw [pow_succ',hWidth]
  rw [hPower]
  exact Nat.pow_dvd_pow 7 he

private theorem cvqcPrivate5_gridActive_position_lt (n width i : ℕ) (hWidth : 0 < width) (h : syndromeGridActive n width i) :
    width ≤ n ∧ i < n := by
  have hChild : width ≤ 7*width := by omega
  have hWidth' : 7*width ≤ 7*width*(i+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (7*width) (Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero i))
  have hIndex : i+1 ≤ 7*width*(i+1) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (i+1) (show 1 ≤ 7*width by omega)
  exact ⟨hChild.trans (hWidth'.trans h.2),lt_of_lt_of_le (Nat.lt_succ_self i) (hIndex.trans h.2)⟩

private theorem cvqcPrivate5_syndromeGridPass_succ (raw : Str) (start v : ℕ) :
    syndromeGridPass raw start (7^(v+1)) ↔
      (∀ i : Fin 7, syndromeGridPass raw (start+i.val*7^v) (7^v)) ∧
      syndromeNodeWord raw start (7^v) ∈ binDual checkSpace := by
  rw [pow_succ']
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i width g hw hActive
      let a := 7*width
      let b := 7^v
      have ha : 0 < a := by dsimp only [a]; omega
      have hab : a ≤ b := (by simpa only [a,Nat.mul_one] using Nat.mul_le_mul_left a (show 1 ≤ g+1 by omega) :
        a ≤ a*(g+1)).trans hActive.2
      have hwb : width < b := by dsimp only [a] at hab; omega
      obtain ⟨m,hm⟩ := cvqcPrivate5_gridWidth_dvd_pow v width hActive.1 hwb
      change b = a*m at hm
      have hSize : g+1 ≤ m := by
        apply Nat.le_of_mul_le_mul_left _ ha
        rw [← hm]
        exact hActive.2
      have hLocal : i.val*m+g+1 ≤ 7*m := by
        calc
          i.val*m+g+1 = i.val*m+(g+1) := by omega
          _ ≤ i.val*m+m := Nat.add_le_add_left hSize _
          _ = (i.val+1)*m := by rw [Nat.add_mul,Nat.one_mul]
          _ ≤ 7*m := Nat.mul_le_mul_right _ i.isLt
      have hGlobal : syndromeGridActive (7*b) width (i.val*m+g) := by
        refine ⟨hActive.1,?_⟩
        change a*(i.val*m+g+1) ≤ 7*b
        simpa only [hm] using (Nat.mul_le_mul_left a hLocal).trans (show a*(7*m) ≤ 7*b by rw [hm]; ring_nf; omega)
      have hAt : start+a*(i.val*m+g) = start+i.val*b+a*g := by rw [hm]; ring
      exact hAt ▸ h width (i.val*m+g) hw hGlobal
    · have hb : 0 < 7^v := Nat.pow_pos (by decide)
      have hTop : syndromeGridActive (7*7^v) (7^v) 0 := by
        refine ⟨?_,by simp⟩
        rw [Nat.clog_pow 7 v (by decide)]
      simpa only [Nat.mul_zero,Nat.add_zero] using h (7^v) 0 hb hTop
  · rintro ⟨hInner,hTop⟩ width g hw hActive
    let a := 7*width
    let b := 7^v
    have ha : 0 < a := by dsimp only [a]; omega
    have hSize : a*(g+1) ≤ 7*b := hActive.2
    have hwidth : width ≤ b := by
      have hFirst : a ≤ a*(g+1) := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1 ≤ g+1 by omega)
      have hh := hFirst.trans hSize
      dsimp only [a] at hh
      omega
    by_cases hEq : width = b
    · have hg : g = 0 := by
        have h : (7*b)*(g+1) ≤ (7*b)*1 := by simpa only [a,hEq,Nat.mul_one] using hSize
        have hb : 0 < b := Nat.pow_pos (by decide)
        have := Nat.le_of_mul_le_mul_left h (show 0 < 7*b by omega)
        omega
      simpa only [hEq,hg,Nat.mul_zero,Nat.add_zero,b] using hTop
    · obtain ⟨m,hm⟩ := cvqcPrivate5_gridWidth_dvd_pow v width hActive.1 (lt_of_le_of_ne hwidth hEq)
      change b = a*m at hm
      have hmPos : 0 < m := by
        have hB : 0 < b := Nat.pow_pos (by decide)
        by_contra h
        have hz : m = 0 := by omega
        rw [hm,hz,Nat.mul_zero] at hB
        omega
      have hWide : g+1 ≤ 7*m := by
        apply Nat.le_of_mul_le_mul_left _ ha
        exact hSize.trans (by rw [hm]; ring_nf; omega)
      have hIx : g/m < 7 := (Nat.div_lt_iff_lt_mul hmPos).mpr (by omega)
      have hRem : g % m + 1 ≤ m := Nat.mod_lt _ hmPos
      let i : Fin 7 := ⟨g/m,hIx⟩
      have hShifted : syndromeGridActive b width (g%m) :=
        ⟨hActive.1,hm ▸ Nat.mul_le_mul_left a hRem⟩
      have hAt : start+i.val*b+a*(g%m) = start+a*g := by
        rw [hm]
        change start+(g/m)*(a*m)+a*(g%m) = _
        calc
          _ = start+a*(g%m + m*(g/m)) := by ring
          _ = _ := by rw [Nat.mod_add_div]
      exact hAt ▸ hInner i width (g%m) hw hShifted

/-- Every active node in the public grid checks exactly one of the
concatenated Steane code's syndrome conditions. -/
theorem syndromeGridPass_iff (raw : Str) (start v : ℕ) :
    syndromeGridPass raw start (7^v) ↔ reportSlice raw start (7^v) ∈ binDual (checks v) := by
  induction v generalizing start with
  | zero =>
    change syndromeGridPass raw start 1 ↔ reportSlice raw start 1 ∈ binDual (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))
    constructor
    · intro _ y hy
      simp [(Submodule.mem_bot (ZMod 2)).mp hy]
    · intro _ width i hw hh
      have hFirst : 7*width ≤ 7*width*(i+1) := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (7*width) (show 1 ≤ i+1 by omega)
      have := hFirst.trans hh.2
      omega
  | succ v ih => rw [cvqcPrivate5_syndromeGridPass_succ,reportSlice_checks_succ_iff]; simp only [ih]

private theorem cvqcPrivate5_conjunction_polytime : PolyTimeComputable (fun w : Str => [w.all id]) := by
  have hFold (a : Bool) (w : Str) : w.foldl Bool.and a = (a && w.all id) := by
    induction w generalizing a with
    | nil => simp
    | cons b rest ih => simp [ih,Bool.and_assoc]
  have h : (fun w : Str => [w.foldl Bool.and true]) = (fun w : Str => [w.all id]) := by
    funext w
    simp [hFold]
  exact h ▸ FiniteStateReadout.polytime Bool.and (fun b => [b]) true

open Classical in
/-- The complete public syndrome computation for the actual concatenated
Steane code, expressed as a polynomial-time operation on its unary width. -/
theorem concatenatedSyndromeCheck_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ raw start v,
    f (tup [raw,unary start,unary (7^v)]) = [decide (reportSlice raw start (7^v) ∈ binDual (checks v))] := by
  obtain ⟨grid,hGrid,hg⟩ := syndromeGrid_polytime
  refine ⟨(fun w : Str => [w.all id]) ∘ grid,cvqcPrivate5_conjunction_polytime.comp hGrid,?_⟩
  intro raw start v
  let n := 7^v
  let rows := (List.range n).flatMap (fun w => (List.range n).map (syndromeGridBit raw start n (w+1)))
  have hPass : rows.all id = true ↔ syndromeGridPass raw start n := by
    rw [List.all_eq_true]
    constructor
    · intro h width i hw hActive
      obtain ⟨hw',hi⟩ := cvqcPrivate5_gridActive_position_lt n width i hw hActive
      have hW : width-1 ∈ List.range n := List.mem_range.mpr (by omega)
      have hI : i ∈ List.range n := List.mem_range.mpr hi
      have hIndex : width-1+1 = width := by omega
      have hBit : syndromeGridBit raw start n width i ∈ rows := by
        apply List.mem_flatMap.mpr
        refine ⟨width-1,hW,?_⟩
        rw [hIndex]
        exact List.mem_map_of_mem hI
      simpa only [id_eq,syndromeGridBit,if_pos hActive,decide_eq_true_eq] using h _ hBit
    · intro h b hb
      obtain ⟨width,_,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      by_cases hActive : syndromeGridActive n (width+1) i
      · simpa only [id_eq,syndromeGridBit,if_pos hActive,decide_eq_true_eq] using h (width+1) i (by omega) hActive
      · simp [syndromeGridBit,hActive]
  change [(grid (tup [raw,unary start,unary n])).all id] = _
  rw [hg]
  have hBit : rows.all id = decide (reportSlice raw start n ∈ binDual (checks v)) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact hPass.trans (syndromeGridPass_iff raw start v)
  exact congrArg (fun b => [b]) hBit

end QSampVerif.Steane

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePermutedPauliReport


set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Read the original raw outcome address and remove the matching
ciphertext-frame bit at that address, before interpreting the result as
a plaintext data or trap coordinate. -/
theorem permutedPauliReport_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n m : ℕ} (perm : Fin n → Fin m) (raw pad : Fin m → ZMod 2),
      f (tup [wireList (List.ofFn perm),wordStr raw,wordStr pad,unary n]) =
        wordStr (fun i => raw (perm i)+pad (perm i)) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  obtain ⟨xorBit,hXorBit,hx⟩ := FiniteStateReadout.bounded_polytime 2
    (fun w => [Bool.xor (w.getD 0 false) (w.getD 1 false)])
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let item (i : Fin 4) := field i ∘ outer 0
  have hItem (i : Fin 4) : PolyTimeComputable (item i) := (hField i).comp (hOuter 0)
  let atPos (w : Str) := lookup (tup [outer 1 w,item 0 w])
  have hAtPos : PolyTimeComputable atPos := hLookup.comp ((hOuter 1).tup2 (hItem 0))
  let addr := StringTransducers.rewriteBits [] ([false] ++ encNat 1) (fun b => [b])
  have hAddr : PolyTimeComputable addr := StringTransducers.rewriteBits_polytime ..
  let matchBit (i : Fin 4) (w : Str) := read (addr (atPos w) ++ item i w)
  have hMatchBit (i : Fin 4) : PolyTimeComputable (matchBit i) := hRead.comp ((hAddr.comp hAtPos).append (hItem i))
  let row (w : Str) := xorBit (matchBit 1 w ++ matchBit 2 w)
  have hRow : PolyTimeComputable row := hXorBit.comp ((hMatchBit 1).append (hMatchBit 2))
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hRow
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,field 3 w]),hLoop.comp (hIdent.tup2 (hField 3)),?_⟩
  intro n m perm raw pad
  let address := (List.ofFn perm).map (fun j => unary j.val)
  let a : Fin 4 → Str := ![tup address,wordStr raw,wordStr pad,unary n]
  let input := tup (List.ofFn a)
  let y (i : Fin n) := decide (raw (perm i)+pad (perm i) = 1)
  have hRowEq (i : ℕ) (hi : i < n) : row (tup [input,unary i]) = [y ⟨i,hi⟩] := by
    let j : Fin n := ⟨i,hi⟩
    let w := tup [input,unary i]
    have hA (k : Fin 4) : item k w = a k := by
      change field k (outer 0 w) = _
      rw [show outer 0 w = input from hO 0 ![input,unary i]]
      exact hF k a
    have hAt : atPos w = unary (perm j).val := by
      change lookup (tup [outer 1 w,item 0 w]) = _
      rw [show outer 1 w = unary i from hO 1 ![input,unary i],show item 0 w = tup address from hA 0,
        hl _ _ (by simpa only [address,List.length_map,List.length_ofFn] using hi)]
      simp only [address,List.getElem_map,List.getElem_ofFn,j]
    have hAddrEq : addr (atPos w) = encNat (perm j).val ++ encNat 1 := by
      rw [hAt]
      simp [addr,encNat,unary,StringTransducers.rewriteBits,List.append_assoc]
    have hBitAt (k : Fin 4) (d : Fin m → ZMod 2) (hk : item k w = wordStr d) :
        matchBit k w = [decide (d (perm j) = 1)] := by
      change read (addr (atPos w) ++ item k w) = _
      rw [hAddrEq,hk,List.append_assoc,hr,List.ofFn_succ,List.ofFn_zero]
      rw [show (perm j).val+(0 : Fin 1).val = (perm j).val from Nat.add_zero _,
        show (wordStr d).getD (perm j).val false = decide (d (perm j) = 1) by
          rw [wordStr,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]]
    change xorBit (matchBit 1 w ++ matchBit 2 w) = _
    rw [hBitAt 1 raw (hA 1),hBitAt 2 pad (hA 2),hx _ (by simp)]
    have he : ∀ b c : ZMod 2, Bool.xor (decide (b = 1)) (decide (c = 1)) = decide (b+c = 1) := by decide
    exact congrArg (fun b => [b]) (he (raw (perm j)) (pad (perm j)))
  change loop (tup [ident input,field 3 input]) = List.ofFn y
  rw [show ident input = input by simp [ident,StringTransducers.rewriteBits],show field 3 input = unary n from hF 3 a,h]
  let pickBit (i : ℕ) := (List.ofFn y).getD i false
  have hRowList : ((List.range n).flatMap fun i => row (tup [input,unary i])) = (List.range n).map pickBit := by
    rw [List.map_eq_flatMap]
    apply List.flatMap_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [hRowEq i hi']
    change [y ⟨i,hi'⟩] = [(List.ofFn y).getD i false]
    rw [List.getD_eq_getElem _ _ (by simp [hi']),List.getElem_ofFn]
  change ((List.range n).flatMap fun i => row (tup [input,unary i])) = List.ofFn y
  rw [hRowList]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_map,List.getElem_range]
    change (List.ofFn y).getD i false = _
    exact List.getD_eq_getElem _ _ hi'

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSteaneReadout


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Classical
open scoped Matrix

/-- Strict logical X and Z readout use the same check space and parity.
The implementation checks every concatenated syndrome before decoding. -/
theorem strictSteaneReadout_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v (w : Fin (7^v) → ZMod 2),
    f (tup [unary (7^v),wordStr w]) = encOptBool (strictDecZ (checks v) w) ∧
    f (tup [unary (7^v),wordStr w]) = encOptBool (strictDecX (checks v) w) := by
  obtain ⟨syndrome,hSyndrome,hs⟩ := concatenatedSyndromeCheck_polytime
  obtain ⟨parity,hParity,hp⟩ := binaryParity_polytime
  obtain ⟨pick,hPick,hk⟩ := unaryTupleLookup_polytime
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => unary (w.getD 0 false).toNat)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let testArgs (w : Str) := tup [field 1 w,zero w,field 0 w]
  have hTestArgs : PolyTimeComputable testArgs := by
    apply tuple_polytime [field 1,zero,field 0]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 1
    · exact hZero
    · exact hField 0
  let index := bit ∘ syndrome ∘ testArgs
  have hIndex : PolyTimeComputable index := hBit.comp (hSyndrome.comp hTestArgs)
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let prefixTrue := StringTransducers.rewriteBits [true] [] (fun x => [x])
  have hPrefixTrue : PolyTimeComputable prefixTrue := StringTransducers.rewriteBits_polytime ..
  let accept := prefixTrue ∘ parity ∘ field 1
  have hAccept : PolyTimeComputable accept := hPrefixTrue.comp (hParity.comp (hField 1))
  refine ⟨fun w => pick (tup [index w,tup [reject w,accept w]]),hPick.comp (hIndex.tup2 (hReject.tup2 hAccept)),?_⟩
  intro v x
  let data := wordStr x
  let n := 7^v
  let w := tup [unary n,data]
  have h0 : field 0 w = unary n := hF 0 ![unary n,data]
  have h1 : field 1 w = data := hF 1 ![unary n,data]
  let ok : Bool := decide (x ∈ binDual (checks v))
  let b : Bool := decide ((∑ i,x i) = 1)
  have hEmpty : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  have hZeroEq : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,hEmpty,unary]
  have hTest : syndrome (testArgs w) = [ok] := by
    change syndrome (tup [field 1 w,zero w,field 0 w]) = _
    rw [h1,hZeroEq,h0,show data = wordStr x from rfl,show n = 7^v from rfl,hs,reportSlice_wordStr]
  have hIndexEq : index w = unary ok.toNat := by
    change bit (syndrome (testArgs w)) = _
    rw [hTest,hb _ (by simp)]
    rfl
  have hRejectEq : reject w = [false] := by simp [reject,StringTransducers.rewriteBits,hEmpty]
  have hRead : accept w = [true,b] := by
    change prefixTrue (parity (field 1 w)) = _
    rw [h1,show data = wordStr x from rfl,hp]
    rfl
  have hCode : (fun _ : Fin (7^v) => (1 : ZMod 2)) ⬝ᵥ x = ∑ i,x i := by simp only [dotProduct,one_mul]
  have hDecode : pick (tup [index w,tup [reject w,accept w]]) = encOptBool (strictDecZ (checks v) x) := by
    rw [hIndexEq,hRejectEq,hRead]
    unfold strictDecZ
    by_cases hv : x ∈ binDual (checks v)
    · have hAll : ∀ u ∈ checks v, u ⬝ᵥ x = 0 := hv
      rw [if_pos hAll,hCode,show ok = true from decide_eq_true hv]
      exact hk [[false],[true,b]] 1 (by change 1 < 2; decide)
    · have hAll : ¬∀ u ∈ checks v, u ⬝ᵥ x = 0 := hv
      rw [if_neg hAll,show ok = false from decide_eq_false hv]
      exact hk [[false],[true,b]] 0 (by change 0 < 2; decide)
  exact ⟨hDecode,hDecode⟩

end QSampVerif.Steane

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePauliTagChart


set_option autoImplicit false

namespace QSampVerif.NativePauliTag

open QAlgorithms QAlgorithms.Complexity

/-- Flip one physical tag bit in a computational basis assignment. -/
def flipAt {n : ℕ} (i : Fin n) (b : Qubits n) : Qubits n :=
  Function.update b i (!(b i))

def bitFlip {n : ℕ} (i : Fin n) (v : QState n) : QState n :=
  fun b => v (flipAt i b)

noncomputable def bitPhase {n : ℕ} (i : Fin n) (v : QState n) : QState n :=
  fun b => answerSign (b i) * v b

def bitFlipWord {n : ℕ} (i : Fin n) : Layered n := [[.x i]]

def bitPhaseWord {n : ℕ} (i : Fin n) : Layered n := [[.s i], [.s i]]

theorem run_bitFlipWord {n : ℕ} (i : Fin n) (v : QState n) :
    runLayered (bitFlipWord i) v = bitFlip i v := by
  funext b
  cases h : b i <;> simp [bitFlipWord, bitFlip, flipAt, runLayered, runLayer,
    Instr.apply, apply1, xMat, h]

theorem run_bitPhaseWord {n : ℕ} (i : Fin n) (v : QState n) :
    runLayered (bitPhaseWord i) v = bitPhase i v := by
  funext b
  change (Instr.s i).apply ((Instr.s i).apply v) b = _
  rw [nativePhaseGate_run, nativePhaseGate_run]
  cases h : b i <;> simp [bitPhase, answerSign, h, ← mul_assoc]

theorem apply1_bitFlip_offWire {n : ℕ} (U : Matrix Bool Bool ℂ) (i j : Fin n) (h : i ≠ j) (v : QState n) :
    apply1 U j (bitFlip i v) = bitFlip i (apply1 U j v) := by
  funext b
  simp only [apply1, bitFlip, flipAt, Function.update_of_ne h, Function.update_of_ne h.symm]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun t => U (b j) a * v t) (Function.update_comm h.symm _ _ _)

theorem apply1_bitPhase_offWire {n : ℕ} (U : Matrix Bool Bool ℂ) (i j : Fin n) (h : i ≠ j) (v : QState n) :
    apply1 U j (bitPhase i v) = bitPhase i (apply1 U j v) := by
  funext b
  simp only [apply1, bitPhase, Function.update_of_ne h, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- If each native block commutes with an action on amplitudes, their
chronological concatenation does as well. -/
theorem run_flatten_commutes {n : ℕ} (words : List (Layered n)) (T : QState n → QState n)
    (h : ∀ word ∈ words, ∀ u, runLayered word (T u) = T (runLayered word u)) (u : QState n) :
    runLayered words.flatten (T u) = T (runLayered words.flatten u) := by
  induction words generalizing u with
  | nil => rfl
  | cons a l ih =>
    have hRun (c d : Layered n) (v : QState n) : runLayered (c ++ d) v = runLayered d (runLayered c v) :=
      List.foldl_append
    simp only [List.flatten_cons, hRun]
    rw [h a List.mem_cons_self, ih (fun word hw => h word (List.mem_cons_of_mem _ hw))]


/-- The first normal-form tag has one X, G and Z bit per data coordinate. -/
structure TagCoordinate (n : ℕ) where
  x : Fin n
  g : Fin n
  z : Fin n
  xg : x ≠ g
  xz : x ≠ z
  gz : g ≠ z

namespace TagCoordinate

variable {n : ℕ}

/-- Fourier transform the Z bit, then add it and the G bit into the X bit. -/
def dataChart (c : TagCoordinate n) : Layered n :=
  [[.h c.z], [.cnot c.g c.x c.xg.symm], [.cnot c.z c.x c.xz.symm]]

/-- The uncharted regular action of Z on a central-minus amplitude. -/
noncomputable def signedZ (c : TagCoordinate n) (v : QState n) : QState n :=
  fun b => answerSign (xor (b c.x) (b c.g)) * v (flipAt c.z b)

private def cvqcPrivate8_pullback (c : TagCoordinate n) (b : Qubits n) (z : Bool) : Qubits n :=
  Function.update (Function.update b c.x (xor (xor (b c.x) (b c.z)) (b c.g))) c.z z

private theorem cvqcPrivate8_dataChart_apply (c : TagCoordinate n) (v : QState n) (b : Qubits n) :
    runLayered c.dataChart v b = ∑ z : Bool, hMat (b c.z) z * v (c.cvqcPrivate8_pullback b z) := by
  unfold dataChart cvqcPrivate8_pullback
  simp only [runLayered, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply, cnotState, apply1]
  simp only [Function.update_of_ne c.xg.symm, Function.update_of_ne c.xz.symm,
    Function.update_self, Function.update_idem]

private theorem cvqcPrivate8_pullback_flip_data (c : TagCoordinate n) (b : Qubits n) (z : Bool) :
    c.cvqcPrivate8_pullback (flipAt c.x b) z = flipAt c.x (c.cvqcPrivate8_pullback b z) := by
  have hBit (x y w : Bool) : xor (xor (!x) y) w = !(xor (xor x y) w) := by decide +revert
  unfold cvqcPrivate8_pullback flipAt
  rw [Function.update_self, Function.update_of_ne c.xz.symm, Function.update_of_ne c.xg.symm,
    hBit, Function.update_idem, Function.update_of_ne c.xz, Function.update_self]
  rw [Function.update_comm c.xz (xor (xor (b c.x) (b c.z)) (b c.g)) z b, Function.update_idem]
  exact Function.update_comm c.xz _ _ _

/-- The retained data qubit carries the original left X action. -/
theorem dataChart_X (c : TagCoordinate n) (v : QState n) :
    runLayered c.dataChart (bitFlip c.x v) = bitFlip c.x (runLayered c.dataChart v) := by
  funext b
  simp only [cvqcPrivate8_dataChart_apply, bitFlip, cvqcPrivate8_pullback_flip_data]
  have hz : flipAt c.x b c.z = b c.z := Function.update_of_ne c.xz.symm _ _
  simp only [hz]

private theorem cvqcPrivate8_pullback_z_phase (c : TagCoordinate n) (b : Qubits n) (z : Bool) :
    answerSign (xor (c.cvqcPrivate8_pullback b z c.x) (c.cvqcPrivate8_pullback b z c.g)) =
      answerSign (xor (b c.x) (b c.z)) := by
  simp only [cvqcPrivate8_pullback, Function.update_of_ne c.xz, Function.update_self,
    Function.update_of_ne c.gz, Function.update_of_ne c.xg.symm, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem cvqcPrivate8_pullback_flip_z (c : TagCoordinate n) (b : Qubits n) (z : Bool) :
    flipAt c.z (c.cvqcPrivate8_pullback b z) = c.cvqcPrivate8_pullback b (!z) := by
  simp only [flipAt, cvqcPrivate8_pullback, Function.update_self, Function.update_idem]

private theorem cvqcPrivate8_hadamard_flip_col (b z : Bool) :
    hMat b (!z) = answerSign b * hMat b z := by
  cases b <;> cases z <;> simp [hMat, answerSign]

private theorem cvqcPrivate8_signedHadamard_fold (a b : Bool) (u : Bool → ℂ) :
    (∑ z : Bool, hMat b z * (answerSign (xor a b) * u (!z))) =
      answerSign a * (∑ z : Bool, hMat b z * u z) := by
  rw [← Fintype.sum_equiv (Equiv.swap false true)
    (fun z => hMat b (!z) * (answerSign (xor a b) * u z))
    (fun z => hMat b z * (answerSign (xor a b) * u (!z)))]
  · simp only [cvqcPrivate8_hadamard_flip_col, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    cases a <;> cases b <;> simp [answerSign]
  · intro z
    cases z <;> rfl

/-- The retained data qubit carries the regular Z action as its basis sign. -/
theorem dataChart_Z (c : TagCoordinate n) (v : QState n) :
    runLayered c.dataChart (c.signedZ v) = bitPhase c.x (runLayered c.dataChart v) := by
  funext b
  simp only [cvqcPrivate8_dataChart_apply, signedZ, cvqcPrivate8_pullback_z_phase, cvqcPrivate8_pullback_flip_z, bitPhase]
  exact cvqcPrivate8_signedHadamard_fold _ _ (fun z => v (c.cvqcPrivate8_pullback b z))

private theorem cvqcPrivate8_pullback_offCoordinate (c : TagCoordinate n) (i : Fin n) (hX : i ≠ c.x) (hZ : i ≠ c.z)
    (b : Qubits n) (z : Bool) : c.cvqcPrivate8_pullback b z i = b i := by
  simp only [cvqcPrivate8_pullback, Function.update_of_ne hX, Function.update_of_ne hZ]

private theorem cvqcPrivate8_pullback_flip_offCoordinate (c : TagCoordinate n) (i : Fin n) (hX : i ≠ c.x)
    (hG : i ≠ c.g) (hZ : i ≠ c.z) (b : Qubits n) (z : Bool) :
    c.cvqcPrivate8_pullback (flipAt i b) z = flipAt i (c.cvqcPrivate8_pullback b z) := by
  let x := xor (xor (b c.x) (b c.z)) (b c.g)
  simp only [cvqcPrivate8_pullback, flipAt, Function.update_of_ne hX.symm, Function.update_of_ne hG.symm,
    Function.update_of_ne hZ.symm, Function.update_of_ne hZ, Function.update_of_ne hX]
  change Function.update (Function.update (Function.update b i (!(b i))) c.x x) c.z z =
    Function.update (Function.update (Function.update b c.x x) c.z z) i (!(b i))
  rw [Function.update_comm hX (!(b i)) x b,
    Function.update_comm hZ (!(b i)) z (Function.update b c.x x)]

/-- A chart for one coordinate leaves every unrelated bit flip intact. -/
theorem dataChart_X_offCoordinate (c : TagCoordinate n) (i : Fin n) (hX : i ≠ c.x)
    (hG : i ≠ c.g) (hZ : i ≠ c.z) (v : QState n) :
    runLayered c.dataChart (bitFlip i v) = bitFlip i (runLayered c.dataChart v) := by
  funext b
  simp only [cvqcPrivate8_dataChart_apply, bitFlip, cvqcPrivate8_pullback_flip_offCoordinate c i hX hG hZ]
  have hz : flipAt i b c.z = b c.z := Function.update_of_ne hZ.symm _ _
  simp only [hz]

/-- A chart leaves the phase of every outside wire intact. -/
theorem dataChart_phase_offCoordinate (c : TagCoordinate n) (i : Fin n) (hX : i ≠ c.x)
    (hZ : i ≠ c.z) (v : QState n) :
    runLayered c.dataChart (bitPhase i v) = bitPhase i (runLayered c.dataChart v) := by
  funext b
  simp only [cvqcPrivate8_dataChart_apply, bitPhase, cvqcPrivate8_pullback_offCoordinate c i hX hZ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem signedZ_eq (d : TagCoordinate n) (v : QState n) :
    d.signedZ v = bitPhase d.x (bitPhase d.g (bitFlip d.z v)) := by
  funext b
  simp only [signedZ, answerSign_xor, bitFlip, bitPhase, mul_assoc]

/-- An unrelated regular Z translation commutes with the local chart. -/
theorem dataChart_Z_offCoordinate (c d : TagCoordinate n) (v : QState n)
    (hXX : d.x ≠ c.x) (hXZ : d.x ≠ c.z) (hGX : d.g ≠ c.x) (hGZ : d.g ≠ c.z)
    (hZX : d.z ≠ c.x) (hZG : d.z ≠ c.g) (hZZ : d.z ≠ c.z) :
    runLayered c.dataChart (d.signedZ v) = d.signedZ (runLayered c.dataChart v) := by
  simp only [signedZ_eq, dataChart_phase_offCoordinate c d.x hXX hXZ,
    dataChart_phase_offCoordinate c d.g hGX hGZ, dataChart_X_offCoordinate c d.z hZX hZG hZZ]

end TagCoordinate
end QSampVerif.NativePauliTag

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketMeasuredPauli


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation
open scoped Matrix Kronecker Classical

abbrev NativeMeasuredWord (width : ℕ) := Fin width → ZMod 2

/-- Parse the measured prefix after the actual verifier clipping. Both
decoder width guards and the copy of the complete raw word stay separate
from this basis label. -/
def nativeMeasuredPrefix {reports : ℕ} (width cap : ℕ) (raw : Qubits reports) : NativeMeasuredWord width :=
  fun i => (((List.ofFn raw).take cap).getD i.val false).toNat

/-- A guarded native decoder uses exactly the first measured-width bits.
Trailing original reply bytes are still carried by the raw-row index. -/
theorem nativeMeasuredPrefix_get {reports width cap : ℕ} (raw : Qubits reports)
    (hReport : width ≤ reports) (hCap : width ≤ cap) (i : Fin width) :
    nativeMeasuredPrefix width cap raw i = (raw (i.castLE hReport)).toNat := by
  have hi : i.val < ((List.ofFn raw).take cap).length := by
    simp only [List.length_take,List.length_ofFn]
    exact i.isLt.trans_le (Nat.le_min.mpr ⟨hCap,hReport⟩)
  unfold nativeMeasuredPrefix
  rw [List.getD_eq_getElem _ _ hi,List.getElem_take,List.getElem_ofFn]
  rfl

/-- Retain every original reported coordinate and the entire arbitrary
prover workspace when extracting the word on which to expand the Pauli. -/
def nativePacketReportCopy {n width : ℕ} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (x : Qubits n) :
    NativeMeasuredWord width × (Qubits n × Qubits s.outW.length) :=
  let raw := x ∘ s.outW.get
  (select raw,x,raw)

theorem nativePacketReportCopy_word {n width : ℕ} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (x : Qubits n) :
    List.ofFn (nativePacketReportCopy s select x).2.2 = s.outW.map x := by
  change List.ofFn (x ∘ s.outW.get) = _
  rw [← List.map_ofFn,show List.ofFn s.outW.get = s.outW from List.ofFn_getElem]

/-- The actual arbitrary RoundStep on a measured packet and a general
reference. Its full raw classical word is present in the output basis. -/
noncomputable def nativePacketMeasuredRound {n width : ℕ} {A : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) :
    Matrix (NativeMeasuredWord width × (Qubits n × Qubits s.outW.length)) (NativeMeasuredWord width × A) ℂ :=
  Matrix.of fun p q =>
    if nativePacketReportCopy s select p.2.1 = p then s.responseMatrix msg p.2.1 (chart q) else 0

private theorem cvqcPrivate9_nativePacketReportCopy_eq_iff {n width : ℕ} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width)
    (p : NativeMeasuredWord width × (Qubits n × Qubits s.outW.length)) :
    nativePacketReportCopy s select p.2.1 = p ↔
      p.1 = select p.2.2 ∧ s.outW.map p.2.1 = List.ofFn p.2.2 := by
  rw [← nativePacketReportCopy_word s select p.2.1]
  rcases p with ⟨b,x,a⟩
  change (select (x ∘ s.outW.get),x,x ∘ s.outW.get) = (b,x,a) ↔
    b = select a ∧ List.ofFn (x ∘ s.outW.get) = List.ofFn a
  constructor
  · intro h
    have hA := congrArg (fun r : NativeMeasuredWord width × (Qubits n × Qubits s.outW.length) => r.2.2) h
    exact ⟨(congrArg Prod.fst h).symm.trans (congrArg select hA),congrArg List.ofFn hA⟩
  · rintro ⟨hb,ha⟩
    have ha := List.ofFn_injective ha
    rw [ha,hb]

/-- At any prescribed raw report the native packet matrix is exactly the
actual transcript-projected RoundStep, including unused reported bytes. -/
theorem nativePacketMeasuredRound_mulVec {n width : ℕ} {A : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) (u : NativeMeasuredWord width × A → ℂ)
    (p : NativeMeasuredWord width × (Qubits n × Qubits s.outW.length)) :
    (nativePacketMeasuredRound s select msg chart *ᵥ u) p =
      if p.1 = select p.2.2 then rawResponse (some s) msg (List.ofFn p.2.2) (u ∘ chart.symm) p.2.1 else 0 := by
  let x := p.2.1
  have hReindex : (∑ j : NativeMeasuredWord width × A, s.responseMatrix msg x (chart j) * u j) =
      (s.responseMatrix msg *ᵥ (u ∘ chart.symm)) x := by
    change _ = ∑ y : Qubits n, s.responseMatrix msg x y * (u ∘ chart.symm) y
    exact Fintype.sum_equiv chart _ _ (fun j => by simp)
  unfold rawResponse
  have hCopy : nativePacketReportCopy s select x = p ↔
      p.1 = select p.2.2 ∧ s.outW.map x = List.ofFn p.2.2 :=
    cvqcPrivate9_nativePacketReportCopy_eq_iff s select p
  change (∑ j, (if nativePacketReportCopy s select x = p then s.responseMatrix msg x (chart j) else 0) * u j) =
    if p.1 = select p.2.2 then
      if s.outW.map x = List.ofFn p.2.2 then runLayered s.circ (loadX s.inW (padEnc msg) (u ∘ chart.symm)) x else 0
    else 0
  by_cases hb : p.1 = select p.2.2
  · by_cases hr : s.outW.map x = List.ofFn p.2.2
    · simp only [if_pos hb,if_pos hr,if_pos (hCopy.mpr ⟨hb,hr⟩)]
      rw [hReindex,RoundStep.responseMatrix_mulVec]
    · have hn := fun h => hr (hCopy.mp h).2
      simp only [if_pos hb,if_neg hr,if_neg hn,zero_mul,Finset.sum_const_zero]
  · have hn := fun h => hb (hCopy.mp h).1
    simp only [if_neg hb,if_neg hn,zero_mul,Finset.sum_const_zero]

/-- Recording the selected word and every original report retains the
native response's norm exactly. This holds for any selector, including
empty, shortened or repeated measured wire lists. -/
theorem nativePacketMeasuredRound_isometry {n width : ℕ} {A : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) :
    (nativePacketMeasuredRound s select msg chart)ᴴ * nativePacketMeasuredRound s select msg chart = 1 := by
  ext i j
  have inj : Function.Injective (nativePacketReportCopy s select) := by
    intro x y he
    exact congrArg (fun p => p.2.1) he
  let e : Qubits n ↪ NativeMeasuredWord width × (Qubits n × Qubits s.outW.length) :=
    ⟨nativePacketReportCopy s select,inj⟩
  let U := s.responseMatrix msg
  let f (p : NativeMeasuredWord width × (Qubits n × Qubits s.outW.length)) :=
    star (if nativePacketReportCopy s select p.2.1 = p then U p.2.1 (chart i) else 0) *
      (if nativePacketReportCopy s select p.2.1 = p then U p.2.1 (chart j) else 0)
  have hOutside (p : NativeMeasuredWord width × (Qubits n × Qubits s.outW.length))
      (hp : p ∉ Finset.univ.map e) : f p = 0 := by
    have hn : nativePacketReportCopy s select p.2.1 ≠ p := fun he =>
      hp (Finset.mem_map.mpr ⟨p.2.1,Finset.mem_univ _,he⟩)
    simp [f,hn]
  change (∑ p, f p) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun p _ hp => hOutside p hp),Finset.sum_map]
  have hAt (x : Qubits n) : f (e x) = star (U x (chart i)) * U x (chart j) := by
    dsimp only [f,e,nativePacketReportCopy,Function.Embedding.coeFn_mk]
    simp only [if_true]
  simp only [hAt]
  change (Uᴴ * U) (chart i) (chart j) = _
  rw [RoundStep.responseMatrix_unitary,Matrix.one_apply,Matrix.one_apply]
  simp only [chart.injective.eq_iff]

/-- Fix the complete original raw report, leaving the measured-packet
output and native prover workspace as the two matrix row coordinates. -/
noncomputable def nativePacketRawRound {n width : ℕ} {A : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) (raw : Qubits s.outW.length) :
    Matrix (NativeMeasuredWord width × Qubits n) (NativeMeasuredWord width × A) ℂ :=
  (nativePacketMeasuredRound s select msg chart).submatrix (fun p => (p.1,p.2,raw)) id

theorem nativePacketRawRound_mulVec {n width : ℕ} {A : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) (raw : Qubits s.outW.length)
    (u : NativeMeasuredWord width × A → ℂ) (w : NativeMeasuredWord width) (x : Qubits n) :
    (nativePacketRawRound s select msg chart raw *ᵥ u) (w,x) =
      if w = select raw then rawResponse (some s) msg (List.ofFn raw) (u ∘ chart.symm) x else 0 :=
  nativePacketMeasuredRound_mulVec s select msg chart u (w,x,raw)

/-- Pauli coefficients commute with selection of the original raw-word
record. The actual raw labels used by verifier feedback are still present. -/
theorem nativePacketRawRound_pauliCoeff {n width : ℕ} {A : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) (raw : Qubits s.outW.length)
    (q : NativeMeasuredWord width × NativeMeasuredWord width) :
    measuredPauliCoeff (nativePacketRawRound s select msg chart raw) q =
      (measuredPauliCoeff (nativePacketMeasuredRound s select msg chart) q).submatrix (fun x => (x,raw)) id := rfl

private theorem cvqcPrivate9_nativePacket_refMass_rawRows {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]
    (Ω : Matrix A A ℂ) (K : Matrix (B × R) A ℂ) :
    ∑ r, refMass Ω (K.submatrix (fun x : B => (x,r)) id) = refMass Ω K := by
  have h (r : R) : (K.submatrix (fun x : B => (x,r)) id) * Ω * (K.submatrix (fun x : B => (x,r)) id)ᴴ =
      (K * Ω * Kᴴ).submatrix (fun x : B => (x,r)) (fun x : B => (x,r)) := by
    symm
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]
  simp only [refMass,h,Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,Complex.re_sum]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Each actual raw report remains a separate refinement of the native
Pauli expansion, with exactly the original total ciphertext reference
mass. The reference can be an arbitrary matrix. -/
theorem nativePacketRawRound_pauli_reference {n width : ℕ} {A : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) (Ω : Matrix A A ℂ) :
    (∑ raw : Qubits s.outW.length, ∑ q : NativeMeasuredWord width × NativeMeasuredWord width,
      refMass Ω (measuredPauliCoeff (nativePacketRawRound s select msg chart raw) q)) = Ω.trace.re := by
  rw [Finset.sum_comm]
  simp only [nativePacketRawRound_pauliCoeff,cvqcPrivate9_nativePacket_refMass_rawRows]
  let M := nativePacketMeasuredRound s select msg chart
  have h := congrArg Complex.re (retainedReport_reference_trace M Ω)
  rw [Complex.re_sum,Matrix.trace_mul_cycle,nativePacketMeasuredRound_isometry,Matrix.one_mul,
    Matrix.trace_kronecker,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul] at h
  exact h

/-- Add the new measured-packet Pauli history to a carried coherent
ciphertext operator while keeping the complete current raw report. -/
noncomputable def nativePacketPauliCarriedRawBranch {n width : ℕ} {A C : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n)
    (K : Matrix (NativeMeasuredWord width × A) (NativeMeasuredWord width × C) ℂ)
    (raw : Qubits s.outW.length) (q : NativeMeasuredWord width × NativeMeasuredWord width) :
    Matrix (Qubits n) C ℂ :=
  measuredPauliCoeff (nativePacketRawRound s select msg chart raw * K) q

/-- The exact native raw-and-Pauli refinement of an arbitrary already
carried ciphertext map preserves the previous live reference mass. -/
theorem nativePacketPauliCarriedRawBranch_reference {n width : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (s : RoundStep n) (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n)
    (K : Matrix (NativeMeasuredWord width × A) (NativeMeasuredWord width × C) ℂ) (Ω : Matrix C C ℂ) :
    let W := NativeMeasuredWord width
    let Ω₀ := (((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ Ω
    (∑ raw : Qubits s.outW.length, ∑ q : W × W,
      refMass Ω (nativePacketPauliCarriedRawBranch s select msg chart K raw q)) = refMass Ω₀ K := by
  intro W Ω₀
  let U := nativePacketMeasuredRound s select msg chart
  let M := U * K
  have hRaw (raw : Qubits s.outW.length) (q : W × W) :
      nativePacketPauliCarriedRawBranch s select msg chart K raw q =
        (measuredPauliCoeff M q).submatrix (fun x => (x,raw)) id := by
    have hComp : nativePacketRawRound s select msg chart raw * K =
        M.submatrix (fun p => (p.1,p.2,raw)) id := by
      unfold nativePacketRawRound M
      rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id]
    rw [nativePacketPauliCarriedRawBranch,hComp]
    rfl
  rw [Finset.sum_comm]
  simp only [hRaw,cvqcPrivate9_nativePacket_refMass_rawRows]
  have h := congrArg Complex.re (retainedReport_reference_trace M Ω)
  simp only [refMass]
  simp only [Complex.re_sum] at h
  rw [h]
  change (((U * K) * Ω₀ * (U * K)ᴴ).trace).re = _
  have hRotate : (U * K) * Ω₀ * (U * K)ᴴ = U * (K * Ω₀ * Kᴴ) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hRotate,Matrix.trace_mul_cycle,nativePacketMeasuredRound_isometry,Matrix.one_mul]

/-- The original independently uniformly padded measured packet acts
on the complete incoming vector, with no restriction on its reference. -/
def nativePacketIncomingMaskedVector {width : ℕ} {A : Type*}
    (p : NativeMeasuredWord width × NativeMeasuredWord width) (u : NativeMeasuredWord width × A → ℂ) :
    NativeMeasuredWord width × A → ℂ :=
  fun q => PauliBinary.sign (p.2 ⬝ᵥ (q.1+p.1)) * u (q.1+p.1,q.2)

private theorem cvqcPrivate9_nativePacketPad_add_cancel {width : ℕ} (a b : NativeMeasuredWord width) :
    (a+b)+b = a := by
  funext i
  exact (by decide : ∀ x y : ZMod 2, (x+y)+y = x) (a i) (b i)

/-- Removing the consumed pad from the branch description preserves the
actual physical ket and the exact retained ciphertext report. -/
theorem retainedPaddedBranch_nativePacketMaskedVector {width : ℕ} {A B : Type*} [Fintype A]
    (M : Matrix (NativeMeasuredWord width × B) (NativeMeasuredWord width × A) ℂ)
    (decoded : NativeMeasuredWord width) (pad : NativeMeasuredWord width × NativeMeasuredWord width)
    (u : NativeMeasuredWord width × A → ℂ) (b : B) :
    (retainedPaddedBranch M decoded pad *ᵥ u) b =
      (M *ᵥ nativePacketIncomingMaskedVector pad u) (decoded+pad.1,b) := by
  let e := (Equiv.addRight pad.1).prodCongr (Equiv.refl A)
  simp only [Matrix.mulVec,dotProduct,retainedPaddedBranch,Matrix.of_apply]
  apply Fintype.sum_equiv e
  intro p
  change (M (decoded+pad.1,b) (p.1+pad.1,p.2) * PauliBinary.sign (pad.2 ⬝ᵥ p.1)) * u p =
    M (decoded+pad.1,b) (p.1+pad.1,p.2) *
      (PauliBinary.sign (pad.2 ⬝ᵥ ((p.1+pad.1)+pad.1)) * u ((p.1+pad.1)+pad.1,p.2))
  rw [cvqcPrivate9_nativePacketPad_add_cancel,mul_assoc]

/-- The shifted Pad-Pauli row used by the packet twirl is the exact raw
path of the actual arbitrary prover round. -/
theorem nativePacketRawRound_originalPad_branch {n width : ℕ} {A : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n)
    (decoded : NativeMeasuredWord width) (pad : NativeMeasuredWord width × NativeMeasuredWord width)
    (u : NativeMeasuredWord width × A → ℂ) (raw : Qubits s.outW.length) (x : Qubits n) :
    (retainedPaddedBranch (nativePacketRawRound s select msg chart raw) decoded pad *ᵥ u) x =
      if decoded+pad.1 = select raw then
        rawResponse (some s) msg (List.ofFn raw) (nativePacketIncomingMaskedVector pad u ∘ chart.symm) x
      else 0 := by
  rw [retainedPaddedBranch_nativePacketMaskedVector]
  exact nativePacketRawRound_mulVec s select msg chart raw _ _ x

end QSampVerif.NativeFixedTranscript

end


