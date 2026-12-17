-- Prove2me | Definitions.hex_35.hex_43.Def_CVQC_CCZ_825584ca9f
-- name    : CVQC_CCZ_825584ca9f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T03:03:26.725683+00:00
-- url     : https://prove2.me/theorems/35438092-18eb-57dc-95a9-0ffeefcf0f1e
-- title:
--   CCZ Use Fresh Twirl
-- statement:
--   - **CCZ Use Fresh Twirl.** A fixed raw-report branch can consume a differently sized fresh pad at each round. The powers of two here count physical measured wires.
--   - **CCZ Use Honest Input.** Split a basis word at the boundary between independent resources and the live register.
--   - **CCZ Physical Gadget Matrices.** Prepare the two measured endpoint families before their Bell CNOTs. The remaining encrypted output packets stay in the second coordinate.
--   - **CCZ Use Chronological Pads.** One physical packet read. The second endpoint of each Bell pair uses Z basis.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZUseFreshTwirl](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseFreshTwirl.lean), [Lem_QSampVerif_CCZUseHonestInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseHonestInput.lean), [Lem_QSampVerif_CCZPhysicalGadgetMatrices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalGadgetMatrices.lean), [Lem_QSampVerif_CCZUseChronologicalPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseChronologicalPads.lean), [Lem_QSampVerif_TriorthogonalSyndromeExtraction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalSyndromeExtraction.lean), [Lem_QSampVerif_CCZPhysicalBellRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalBellRound.lean), [Lem_QSampVerif_CCZPhysicalDirectRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalDirectRound.lean), [Lem_QSampVerif_TriorthogonalCoordinateMarginal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalCoordinateMarginal.lean), [Lem_QSampVerif_TriorthogonalDecoderState](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalDecoderState.lean), [Lem_QSampVerif_CCZPhysicalBellReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalBellReplay.lean), [Lem_QSampVerif_CCZPhysicalBellPauliHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalBellPauliHistory.lean), [Lem_QSampVerif_CCZPhysicalReadAggregation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalReadAggregation.lean), [Lem_QSampVerif_TriorthogonalJointHonestSyndrome](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalJointHonestSyndrome.lean), [Lem_QSampVerif_CCZNativeTreeRoster](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeRoster.lean), [Lem_QSampVerif_CCZPhysicalBellTwirl](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalBellTwirl.lean), [Lem_QSampVerif_CCZPhysicalDirectPauliHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalDirectPauliHistory.lean), [Lem_QSampVerif_CCZSequentialBellReads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZSequentialBellReads.lean), [Lem_QSampVerif_CCZGroupedReadPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZGroupedReadPads.lean), [Lem_QSampVerif_CCZNativeHadamardTwirl](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHadamardTwirl.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseFreshTwirl.lean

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

import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_52.hex_79.Def_CVQC_CCZ_ad479dd2fc
import Definitions.hex_9e.hex_3e.Def_CVQC_Authentication_38f8c303ce
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_4b.hex_6b.Def_CVQC_QuantumCircuits_6f0b53bf15
import Definitions.hex_f7.hex_a6.Def_CVQC_Cryptography_3b64088586
import Definitions.hex_b1.hex_d5.Def_QSampVerif_CCZTreeAddresses
import Theorems.hex_39.hex_0e.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_bottomUp
import Theorems.hex_c9.hex_f1.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_length
import Theorems.hex_f2.hex_7f.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_nodes
import Theorems.hex_7d.hex_5c.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_nodup
import Theorems.hex_34.hex_97.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_ordinal
import Theorems.hex_bc.hex_00.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNode_card
import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
import Definitions.hex_39.hex_f6.Def_CVQC_Authentication_631afe3e63


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseFreshTwirl


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation TrapCode PauliBinary
open scoped Classical Matrix

private abbrev cvqcPrivate1_Binary (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate1_Masks (n : ℕ) := cvqcPrivate1_Binary n × cvqcPrivate1_Binary n
private abbrev cvqcPrivate1_Density (V : Type*) := Matrix V V ℂ

/-- A fixed raw-report branch can consume a differently sized fresh pad at each
round. The powers of two here count physical measured wires. -/
structure UseFreshRound (In Prep Out Report : Type*) (m : ℕ) where
  prepare : Matrix (cvqcPrivate1_Binary m × Prep) In ℂ
  attack : Matrix (cvqcPrivate1_Binary m × (Report × Out)) (cvqcPrivate1_Binary m × Prep) ℂ
  accept : Report → Finset (cvqcPrivate1_Binary m)
  raw : Report

/-- One simultaneous assignment of the original fresh pads to a fixed report path. -/
def followUsePathAt {V K : ℕ → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
    (step : ∀ i, K i → V i →ₗ[ℂ] V (i + 1)) :
    (n : ℕ) → (∀ i : Fin n, K i) → V 0 →ₗ[ℂ] V n
  | 0, _ => LinearMap.id
  | n + 1, p => (step n (p (Fin.last n))).comp (followUsePathAt step n (fun j => p j.castSucc))

private def cvqcPrivate1_splitUseLast (K : ℕ → Type*) (n : ℕ) :
    (∀ i : Fin (n + 1), K i) ≃ ((∀ i : Fin n, K i) × K n) where
  toFun p := (Fin.init p, p (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv p :=
    Prod.ext (Fin.init_snoc (α := fun i : Fin (n + 1) => K i) p.2 p.1)
      (Fin.snoc_last (α := fun i : Fin (n + 1) => K i) p.2 p.1)

private theorem cvqcPrivate1_averageComposition {A B C P Q : Type*}
    [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B] [Module ℂ B]
    [AddCommMonoid C] [Module ℂ C] [Fintype P] [Fintype Q]
    (a b : ℂ) (g : P → A →ₗ[ℂ] B) (f : Q → B →ₗ[ℂ] C) :
    (a * b) • (∑ p, ∑ q, (f q).comp (g p)) =
      (b • ∑ q, f q).comp (a • ∑ p, g p) := by
  ext ρ
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum, map_smul, ← Finset.smul_sum, smul_smul]

/-- Independently averaging the originally assigned pads gives the staged average
even when the widths and the remaining quantum registers change at each cut. -/
theorem followUsePath_explicit_average {V K : ℕ → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)] [∀ i, Fintype (K i)]
    (step : ∀ i, K i → V i →ₗ[ℂ] V (i + 1)) (n : ℕ) :
    (∏ i ∈ Finset.range n, (Fintype.card (K i) : ℂ)⁻¹) • ∑ p, followUsePathAt step n p =
      followUsePath (fun i => (Fintype.card (K i) : ℂ)⁻¹ • ∑ p, step i p) n := by
  induction n with
  | zero => simp [followUsePathAt, followUsePath]
  | succ n ih =>
    let e := cvqcPrivate1_splitUseLast K n
    simp only [followUsePathAt]
    have hReindex :
        (∑ p : ∀ i : Fin (n + 1), K i,
          (step n (p (Fin.last n))).comp (followUsePathAt step n (fun j => p j.castSucc))) =
        ∑ p : (∀ i : Fin n, K i) × K n, (step n p.2).comp (followUsePathAt step n p.1) :=
      Equiv.sum_comp e (fun p => (step n p.2).comp (followUsePathAt step n p.1))
    rw [hReindex, Fintype.sum_prod_type, Finset.prod_range_succ, cvqcPrivate1_averageComposition, ih]
    rfl

/-- The exact physical pad average at one complete original history equals the
partial Pauli twirl followed along that history. Each round may use a different
number of consumed packets and have a different input/output dimension. -/
theorem freshUsePath_eq_twirl {V A R : ℕ → Type*}
    [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i)) (n : ℕ) :
    (∏ i ∈ Finset.range n, (Fintype.card (cvqcPrivate1_Masks (m i)) : ℂ)⁻¹) •
      (∑ p, followUsePathAt
        (fun i k => acceptingPhysicalRoundAt (round i).prepare (round i).attack (round i).accept (round i).raw k) n p) =
      followUsePath
        (fun i => acceptingTwirlRound (round i).prepare (round i).attack (round i).accept (round i).raw) n := by
  rw [followUsePath_explicit_average]
  apply congrArg (fun p => followUsePath p n)
  funext i
  rw [← acceptingPhysicalRound_average, acceptingPhysicalRound_eq_twirl]

/-- Copy the actual computational-basis readout to the retained public record.
A prior Fourier basis rotation handles an X-basis packet. -/
def keepMeasuredWord {m : ℕ} {A B : Type*}
    (M : Matrix (cvqcPrivate1_Binary m × B) (cvqcPrivate1_Binary m × A) ℂ) :
    Matrix (cvqcPrivate1_Binary m × (cvqcPrivate1_Binary m × B)) (cvqcPrivate1_Binary m × A) ℂ :=
  Matrix.of fun row x => if row.1 = row.2.1 then M (row.1,row.2.2) x else 0

/-- Retaining the measured word itself does not spend any additional Kraus budget. -/
theorem keepMeasuredWord_effect {m : ℕ} {A B : Type*} [Fintype B]
    (M : Matrix (cvqcPrivate1_Binary m × B) (cvqcPrivate1_Binary m × A) ℂ) :
    (keepMeasuredWord M)ᴴ * keepMeasuredWord M = Mᴴ * M := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, keepMeasuredWord, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h (b : cvqcPrivate1_Binary m) (z : B) :
      star (if a = b then M (a,z) x else 0) * (if a = b then M (a,z) y else 0) =
        if a = b then star (M (a,z) x) * M (a,z) y else 0 := by
    by_cases hab : a = b <;> simp [hab]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem retainedPaddedBranch_keepMeasuredWord {m : ℕ} {A B : Type*}
    (M : Matrix (cvqcPrivate1_Binary m × B) (cvqcPrivate1_Binary m × A) ℂ) (raw : cvqcPrivate1_Binary m)
    (p : cvqcPrivate1_Masks m) (y : cvqcPrivate1_Binary m) (b : B) (x : cvqcPrivate1_Binary m × A) :
    retainedPaddedBranch (keepMeasuredWord M) y p (raw,b) x =
      if y + p.1 = raw then retainedPaddedBranch M y p b x else 0 := by
  unfold retainedPaddedBranch keepMeasuredWord
  simp only [Matrix.of_apply, ite_mul, zero_mul]

private theorem cvqcPrivate1_addXorSelf {m : ℕ} (p : cvqcPrivate1_Binary m) : p + p = 0 :=
  funext fun i => (by decide : ∀ x : ZMod 2, x + x = 0) (p i)

/-- On the physical fixed-pad path, the retained raw report selects exactly the
decoded word obtained by XORing the consumed X pad. Its strict verifier check
determines whether the original encrypted branch is included. -/
theorem acceptingPhysicalRoundAt_keepMeasuredWord {m : ℕ} {C A B : Type*}
    [Fintype C] [Fintype A]
    (pre : Matrix (cvqcPrivate1_Binary m × A) C ℂ) (M : Matrix (cvqcPrivate1_Binary m × B) (cvqcPrivate1_Binary m × A) ℂ)
    (accept : cvqcPrivate1_Binary m → Finset (cvqcPrivate1_Binary m)) (raw : cvqcPrivate1_Binary m) (p : cvqcPrivate1_Masks m)
    (ρ : cvqcPrivate1_Density C) :
    acceptingPhysicalRoundAt pre (keepMeasuredWord M) accept raw p ρ =
      if raw + p.1 ∈ accept raw then
        let K := retainedPaddedBranch M (raw + p.1) p * pre
        K * ρ * Kᴴ
      else 0 := by
  have hEq (y : cvqcPrivate1_Binary m) : y + p.1 = raw ↔ y = raw + p.1 := by
    constructor
    · intro h
      rw [← h, add_assoc, cvqcPrivate1_addXorSelf, add_zero]
    · intro h
      rw [h, add_assoc, cvqcPrivate1_addXorSelf, add_zero]
  ext u v
  unfold acceptingPhysicalRoundAt
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]
  change (∑ y ∈ accept raw,
    (retainedPaddedBranch (keepMeasuredWord M) y p * pre) * ρ *
      (retainedPaddedBranch (keepMeasuredWord M) y p * pre)ᴴ) (raw,u) (raw,v) = _
  simp only [Matrix.sum_apply]
  have hAt (y : cvqcPrivate1_Binary m) (w : B) (x : C) :
      (retainedPaddedBranch (keepMeasuredWord M) y p * pre) (raw,w) x =
      if y = raw + p.1 then (retainedPaddedBranch M y p * pre) w x else 0 := by
    simp only [Matrix.mul_apply, retainedPaddedBranch_keepMeasuredWord, hEq, ite_mul, zero_mul]
    split <;> simp
  have hBranch (y : cvqcPrivate1_Binary m) :
      (((retainedPaddedBranch (keepMeasuredWord M) y p * pre) * ρ *
        (retainedPaddedBranch (keepMeasuredWord M) y p * pre)ᴴ) (raw,u) (raw,v)) =
      if y = raw + p.1 then
        ((retainedPaddedBranch M y p * pre) * ρ * (retainedPaddedBranch M y p * pre)ᴴ) u v
      else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hAt]
    split <;> simp
  simp only [hBranch, Finset.sum_ite_eq']
  by_cases h : raw + p.1 ∈ accept raw <;> simp [h]

/-- The literal flattening of a trap packet into the measured binary-word index. -/
def useReportWord (v : ℕ) : Report v ≃ cvqcPrivate1_Binary (3 * 7 ^ v) :=
  Equiv.arrowCongr finProdFinEquiv (Equiv.refl (ZMod 2))

/-- The postselected unpadded physical words for the actual strict X or Z decoder. -/
noncomputable def strictUseMeasurementWords (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (decoded : Bool) : Finset (cvqcPrivate1_Binary (3 * 7 ^ v)) :=
  Finset.univ.filter fun y => B.decode v π ⟨0,0⟩ ((useReportWord v).symm y) = some decoded

private theorem cvqcPrivate1_decodeRawUnpad (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) (raw : Report v) :
    B.decode v π p raw = B.decode v π ⟨0,0⟩ (raw + B.flipMask p) := by
  cases B
  · simp only [MeasurementBasis.decode, MeasurementBasis.flipMask, decodeRawZ, rawZIndex, add_zero]
    by_cases h : zeroTraps ((raw + p.x) ∘ π) <;> simp only [h, if_true, if_false]
  · simp only [MeasurementBasis.decode, MeasurementBasis.flipMask, decodeRawX, rawXIndex, add_zero]
    by_cases h : plusPart ((raw + p.z) ∘ π) = 0 <;> simp only [h, if_true, if_false]

/-- Physical word selection of the fresh-pad twirl agrees exactly with a decoded
bit from the strict trap and inner-code check of the original basis report. -/
theorem strictUseMeasurementWords_iff (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) (raw : Report v) (b : Bool) :
    useReportWord v raw + useReportWord v (B.flipMask p) ∈ strictUseMeasurementWords B v π b ↔
      B.decode v π p raw = some b := by
  have h : useReportWord v raw + useReportWord v (B.flipMask p) =
      useReportWord v (raw + B.flipMask p) := rfl
  rw [h]
  simp only [strictUseMeasurementWords, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.symm_apply_apply, ← cvqcPrivate1_decodeRawUnpad]

private theorem cvqcPrivate1_conj_reportSlice {C R B : Type*} [Fintype C]
    (M : Matrix (R × B) C ℂ) (ρ : cvqcPrivate1_Density C) (raw : R) :
    (M * ρ * Mᴴ).submatrix (fun b => (raw,b)) (fun b => (raw,b)) =
      (M.submatrix (fun b => (raw,b)) id) * ρ * (M.submatrix (fun b => (raw,b)) id)ᴴ := by
  ext a b
  rfl

private theorem cvqcPrivate1_sign_weight_one (x : ZMod 2) :
    PauliBinary.sign x * star (PauliBinary.sign x) = 1 := by
  have h : x = 0 ∨ x = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x
  rcases h with rfl | rfl <;> simp

/-- A twirled round has a single ciphertext residual for each original raw report
and fixed Pauli label. It can be kept outside the sum over all accepted decoded
words of that same report. The matrix dimensions may change across the round. -/
theorem acceptingTwirlRound_sharedResidual {m : ℕ} {C A R B : Type*}
    [Fintype C] [Fintype A] [DecidableEq A]
    (pre : Matrix (cvqcPrivate1_Binary m × A) C ℂ)
    (M : Matrix (cvqcPrivate1_Binary m × (R × B)) (cvqcPrivate1_Binary m × A) ℂ)
    (accept : R → Finset (cvqcPrivate1_Binary m)) (raw : R) (ρ : cvqcPrivate1_Density C) :
    acceptingTwirlRound pre M accept raw ρ =
      ∑ q : cvqcPrivate1_Masks m, let G := retainedPauliResidual M q raw
        G * (∑ y ∈ accept raw, let J := measuredWordSlice (A := A) (y + q.1) * pre
          J * ρ * Jᴴ) * Gᴴ := by
  unfold acceptingTwirlRound
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]
  change (∑ q : cvqcPrivate1_Masks m, ∑ y ∈ accept raw,
    let K := retainedDecodedPauliBranch (measuredPauliCoeff M) y q * pre
    K * ρ * Kᴴ).submatrix (fun b => (raw,b)) (fun b => (raw,b)) = _
  ext u v
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro q _
  let G := retainedPauliResidual M q raw
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  let P := retainedDecodedPauliBranch (measuredPauliCoeff M) y q
  let J := measuredWordSlice (A := A) (y + q.1) * pre
  let L := P * pre
  let s := PauliBinary.sign (q.2 ⬝ᵥ (y + q.1))
  change (L * ρ * Lᴴ) (raw,u) (raw,v) = (G * (J * ρ * Jᴴ) * Gᴴ) u v
  have hP : L.submatrix (fun b => (raw,b)) id = s • (G * J) := by
    have hSplit : L.submatrix (fun b => (raw,b)) id =
        (P.submatrix (fun b => (raw,b)) id) * pre := by
      ext a b
      rfl
    rw [hSplit, retainedDecodedPauliBranch_factor M y q raw]
    simp only [Matrix.smul_mul]
    exact congrArg (s • ·) (Matrix.mul_assoc G (measuredWordSlice (y + q.1)) pre)
  have hL := congrArg (fun F : Matrix B B ℂ => F u v) (cvqcPrivate1_conj_reportSlice L ρ raw)
  change (L * ρ * Lᴴ) (raw,u) (raw,v) = _ at hL
  rw [hL, hP]
  simp only [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [mul_comm (star s), cvqcPrivate1_sign_weight_one, one_smul]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseHonestInput


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms

/-- Split a basis word at the boundary between independent resources and the live register. -/
def registerAppendBasis (m n : ℕ) (A : Type*) :
    (Fin (m+n) → A) ≃ (Fin m → A) × (Fin n → A) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow _ _ A)

private theorem cvqcPrivate2_registerAppendBasis_left {m n : ℕ} {A : Type*} (a : Fin (m+n) → A) :
    (registerAppendBasis m n A a).1 = a ∘ Fin.castAdd n := rfl

private theorem cvqcPrivate2_registerAppendBasis_right {m n : ℕ} {A : Type*} (a : Fin (m+n) → A) :
    (registerAppendBasis m n A a).2 = a ∘ Fin.natAdd m := rfl

/-- A newly supplied independently encoded resource tensored with a possibly
entangled data register is the single composite register encoding. -/
theorem encodeRegister_append {Ref : Type*} (v m n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v (m+n)) (χ : Qubits m → ℂ) (ψ : Qubits n → Ref → ℂ)
    (a : RegisterBasis v (m+n)) (r : Ref) :
    encodeRegister v (m+n) π k (fun x t =>
      χ ((registerAppendBasis m n Bool x).1) * ψ ((registerAppendBasis m n Bool x).2) t) a r =
      encodeRegister v m π (k ∘ Fin.castAdd n) (fun x (_ : Unit) => χ x) (a ∘ Fin.castAdd n) () *
        encodeRegister v n π (k ∘ Fin.natAdd m) ψ (a ∘ Fin.natAdd m) r := by
  classical
  let S := registerAppendBasis m n Bool
  unfold encodeRegister
  rw [← Equiv.sum_comp S.symm, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  let b := S.symm (x,y)
  have hS : S b = (x,y) := S.apply_symm_apply _
  have h1 : b ∘ Fin.castAdd n = x := by
    rw [← cvqcPrivate2_registerAppendBasis_left]
    exact congrArg Prod.fst hS
  have h2 : b ∘ Fin.natAdd m = y := by
    rw [← cvqcPrivate2_registerAppendBasis_right]
    exact congrArg Prod.snd hS
  change (∏ j, cipherBasis v π (k j) (b j) (a j)) * (χ (S b).1 * ψ (S b).2 r) = _
  rw [hS, ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  simp_rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  simp only [← Function.comp_apply (f := b), h1,h2]
  ac_rfl

end QSampVerif.TrapCode

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode

/-- The literal fresh CCZ magic state supplies the first three encrypted
blocks. The last three carry the current logical data and its reference. -/
theorem encodeNativeUseInput {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (initial : RegisterKeys v 6) (ψ : Bits → Ref → ℂ) (a : RegisterBasis v 6) (r : Ref) :
    encodeRegister v 6 π initial
      (fun y t => (magicState (y 0,y 1,y 2) : ℂ) * ψ (y 3,y 4,y 5) t) a r =
      encodeRegister v 3 π (initial ∘ Fin.castAdd 3)
        (fun y (_ : Unit) => (magicState (y 0,y 1,y 2) : ℂ)) (a ∘ Fin.castAdd 3) () *
      encodeRegister v 3 π (initial ∘ Fin.natAdd 3) (fun y t => ψ (y 0,y 1,y 2) t)
        (a ∘ Fin.natAdd 3) r := by
  exact encodeRegister_append v 3 3 π initial (fun y => (magicState (y 0,y 1,y 2) : ℂ))
    (fun y t => ψ (y 0,y 1,y 2) t) a r

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPhysicalGadgetMatrices


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode GardenHose PauliBinary
open scoped Matrix Kronecker Classical

theorem mulVec_tensoredIdentity {A B W R : Type*} [Fintype A] [Fintype W] [DecidableEq W]
    (M : Matrix B A ℂ) (ψ : A → W × R → ℂ) (b : B) (w : W) (r : R) :
    ((M ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ (fun x : A × W => ψ x.1 (x.2,r))) (b,w) =
      (M *ᵥ (ψ · (w,r))) b := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_zero, mul_one, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private def cvqcPrivate3_endpointPreparation {U V W : Type*} [DecidableEq U]
    (readInput : V → U) (resource : V → W → ℂ) : Matrix (V × W) U ℂ :=
  Matrix.of fun x j => if readInput x.1 = j then resource x.1 x.2 else 0

private theorem cvqcPrivate3_endpointPreparation_apply {U V W R : Type*} [Fintype U] [DecidableEq U]
    (readInput : V → U) (resource : V → W → ℂ) (ψ : U → R → ℂ)
    (x : V × W) (r : R) :
    (cvqcPrivate3_endpointPreparation readInput resource *ᵥ (ψ · r)) x =
      resource x.1 x.2 * ψ (readInput x.1) r := by
  simp only [cvqcPrivate3_endpointPreparation, Matrix.mulVec, dotProduct, Matrix.of_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Prepare the two measured endpoint families before their Bell CNOTs. The
remaining encrypted output packets stay in the second coordinate. -/
noncomputable def physicalBellGadgetPrepareMatrix {U W : Type*}
    [Fintype W] [DecidableEq U] [DecidableEq W]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (readInput : (Fin n → BellLabel) → U) (resource : (Fin n → BellLabel) → W → ℂ) :
    Matrix ((Fin n → BellRecord v) × W) U ℂ :=
  (bellPacketMatrix v n π p q ⊗ₖ (1 : Matrix W W ℂ)) * cvqcPrivate3_endpointPreparation readInput resource

/-- Compile preparation of the fresh endpoint resources, encoding of the measured
packets, and their literal Bell readouts. All physical readout coordinates and
both surviving output tracks remain in the output basis. -/
noncomputable def physicalBellGadgetMatrix {U W : Type*} [Fintype W] [DecidableEq U] [DecidableEq W]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (p q e f : Fin n → Pad (Positions v))
    (readInput : (Fin n → BellLabel) → U) (resource : (Fin n → BellLabel) → W → ℂ) :
    Matrix ((Fin n → BellRecord v) × W) U ℂ :=
  ((bellReadMatrix v n e f * bellPacketMatrix v n π p q) ⊗ₖ (1 : Matrix W W ℂ)) *
    cvqcPrivate3_endpointPreparation readInput resource

theorem physicalBellGadget_read_prepare {U W : Type*} [Fintype W] [DecidableEq U] [DecidableEq W]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (p q e f : Fin n → Pad (Positions v))
    (readInput : (Fin n → BellLabel) → U) (resource : (Fin n → BellLabel) → W → ℂ) :
    (bellReadMatrix v n e f ⊗ₖ (1 : Matrix W W ℂ)) *
        physicalBellGadgetPrepareMatrix v n π p q readInput resource =
      physicalBellGadgetMatrix v n π p q e f readInput resource := by
  rw [physicalBellGadgetPrepareMatrix, physicalBellGadgetMatrix, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem physicalBellGadgetMatrix_apply {U W Ref : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Fin n → Pad (Positions v)) (readInput : (Fin n → BellLabel) → U)
    (resource : (Fin n → BellLabel) → W → ℂ) (ψ : U → Ref → ℂ)
    (raw : Fin n → BellRecord v) (w : W) (r : Ref) :
    (physicalBellGadgetMatrix v n π p q e f readInput resource *ᵥ (ψ · r)) (raw,w) =
      attackedBellPairs v n π p q e f
        (fun a (t : W × Ref) => resource a t.1 * ψ (readInput a) t.2) raw (w,r) := by
  unfold physicalBellGadgetMatrix
  rw [← Matrix.mulVec_mulVec]
  let K := bellReadMatrix v n e f * bellPacketMatrix v n π p q
  let φ (a : Fin n → BellLabel) (t : W × Ref) := resource a t.1 * ψ (readInput a) t.2
  have h : cvqcPrivate3_endpointPreparation readInput resource *ᵥ (ψ · r) = fun t => φ t.1 (t.2,r) :=
    funext fun t => cvqcPrivate3_endpointPreparation_apply readInput resource ψ t r
  rw [h]
  exact (mulVec_tensoredIdentity K φ raw w r).trans
    (bellReadMatrix_mul_bellPacketMatrix v n π p q e f φ raw (w,r))

private theorem cvqcPrivate3_hadamardMagicInput_factor {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (a : BellLabel) (w : Report v) (r : Ref) :
    hadamardMagicInput v π k ψ a (w,r) =
      hadamardMagicInput v π k (fun _ (_ : Unit) => 1) a (w,()) * ψ a.1 r := by
  unfold hadamardMagicInput encrypt encodeWithTraps
  by_cases hz : zeroTraps (rawZIndex π k w)
  · simp only [hz, if_true, mul_one, Finset.sum_mul, mul_assoc]
  · simp [hz]

/-- The physical Kraus matrix of the compiled homomorphic H, with the original
Bell report and the encrypted second endpoint kept in its output basis. -/
noncomputable def physicalHadamardMatrix (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k p q e f : Pad (Positions v)) :
    Matrix ((Fin 1 → BellRecord v) × Report v) Bool ℂ :=
  physicalBellGadgetMatrix v 1 π (fun _ => p) (fun _ => q) (fun _ => e) (fun _ => f)
    (fun a => (a 0).1)
    (fun a w => hadamardMagicInput v π k (fun _ (_ : Unit) => 1) (a 0) (w,()))

theorem physicalHadamardMatrix_apply {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k p q e f : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (raw : Fin 1 → BellRecord v) (w : Report v) (r : Ref) :
    (physicalHadamardMatrix v π k p q e f *ᵥ (ψ · r)) (raw,w) =
      attackedBellPairs v 1 π (fun _ => p) (fun _ => q) (fun _ => e) (fun _ => f)
        (fun a => hadamardMagicInput v π k ψ (a 0)) raw (w,r) := by
  rw [physicalHadamardMatrix, physicalBellGadgetMatrix_apply]
  congr 1
  funext a t
  exact (cvqcPrivate3_hadamardMagicInput_factor v π k ψ (a 0) t.1 t.2).symm

/-- The incoming upper logical data labels, in the order of the first Bell layer. -/
def controlledUpperInput {N n m : ℕ} (split : Fin N ≃ Fin n ⊕ Fin n)
    (tr : Fin n ≃ Bool × Fin m) (a : Fin N → BellLabel) : BinaryWord (Fin m) :=
  (controls tr (splitLayerLabels split a).1).1

private theorem cvqcPrivate3_controlledBellInput_factor {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : BinaryWord (Fin m) → Ref → ℂ) (χ : BinaryWord (Fin m) → ℂ)
    (a : Fin N → BellLabel) (w : Fin n → Report v) (r : Ref) :
    controlledBellInput split tr π k c E ψ (fun x _ => χ x) a (w,r) =
      controlledBellInput split tr π k c E (fun _ (_ : Unit) => 1) (fun x _ => χ x) a (w,()) *
        ψ (controlledUpperInput split tr a) r := by
  simp only [controlledBellInput, gadgetInputs, layerInputs, tensorTracks, encodeTracks,
    controlledUpperInput, controls, one_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Physical controlled-gate matrix with the two layers of original Bell words and
both encrypted output tracks. For CNOT, use `bundleCNOT` and `cnotLowerTrack`. -/
noncomputable def physicalControlledGadgetMatrix {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (χ : BinaryWord (Fin m) → ℂ) (p q e f : Fin N → Pad (Positions v)) :
    Matrix ((Fin N → BellRecord v) × (Fin n → Report v)) (BinaryWord (Fin m)) ℂ :=
  physicalBellGadgetMatrix v N π p q e f (controlledUpperInput split tr)
    (fun a w => controlledBellInput split tr π k c E (fun _ (_ : Unit) => 1) (fun x _ => χ x) a (w,()))

theorem physicalControlledGadgetMatrix_apply {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : BinaryWord (Fin m) → Ref → ℂ) (χ : BinaryWord (Fin m) → ℂ)
    (p q e f : Fin N → Pad (Positions v))
    (raw : Fin N → BellRecord v) (w : Fin n → Report v) (r : Ref) :
    (physicalControlledGadgetMatrix split tr π k c E χ p q e f *ᵥ (ψ · r)) (raw,w) =
      attackedBellPairs v N π p q e f
        (controlledBellInput split tr π k c E ψ (fun x _ => χ x)) raw (w,r) := by
  rw [physicalControlledGadgetMatrix, physicalBellGadgetMatrix_apply]
  congr 1
  funext a t
  exact (cvqcPrivate3_controlledBellInput_factor split tr π k c E ψ χ a t.1 t.2).symm

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseChronologicalPads


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical Matrix

/-- One physical packet read. The second endpoint of each Bell pair uses Z basis. -/
inductive UseReadSlot
  | hadamard (call : Fin 4) (second : Bool)
  | controlled (call : Fin 3) (pair : Fin 8) (second : Bool)
  | direct (call : Fin 3)
  deriving DecidableEq, Fintype

/-- The direct injection reports are X, Z, Z in order. -/
def UseReadSlot.basis : UseReadSlot → MeasurementBasis
  | .hadamard _ second | .controlled _ _ second => if second then .z else .x
  | .direct g => if g = 0 then .x else .z

private def cvqcPrivate4_hReads (g : Fin 4) : List UseReadSlot := [.hadamard g false, .hadamard g true]

private def cvqcPrivate4_controlledReads (g : Fin 3) : List UseReadSlot :=
  (List.finRange 8).flatMap fun j => [.controlled g j false, .controlled g j true]

/-- Original read order across the gated corrections in Figure CCZ-use.
A controlled use lists all first-layer pairs before all second-layer pairs. -/
def cczUseReadOrder : List UseReadSlot :=
  cvqcPrivate4_hReads 0 ++ [.direct 0] ++ cvqcPrivate4_hReads 1 ++ cvqcPrivate4_controlledReads 0 ++ cvqcPrivate4_hReads 2 ++ [.direct 1] ++
    cvqcPrivate4_controlledReads 1 ++ [.direct 2] ++ cvqcPrivate4_controlledReads 2 ++ cvqcPrivate4_hReads 3

theorem cczUseReadOrder_length : cczUseReadOrder.length = 59 := by decide

private theorem cvqcPrivate4_cczUseReadOrder_nodup : cczUseReadOrder.Nodup := by decide

private theorem cvqcPrivate4_card_useReadSlot : Fintype.card UseReadSlot = 59 := by decide

private noncomputable def cvqcPrivate4_baseReadEquiv : Fin 59 ≃ UseReadSlot := by
  let sameCard : Fin cczUseReadOrder.length ≃ UseReadSlot :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, cczUseReadOrder_length, cvqcPrivate4_card_useReadSlot])
  have hinj := cvqcPrivate4_cczUseReadOrder_nodup.injective_get
  exact (finCongr cczUseReadOrder_length.symm).trans
    (Equiv.ofBijective cczUseReadOrder.get ⟨hinj,
      (Finite.injective_iff_surjective_of_equiv sameCard).1 hinj⟩)

private def cvqcPrivate4_relabelControlledPairs (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) : Equiv.Perm UseReadSlot := by
  let e := (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).symm.trans split.symm
  exact {
    toFun := fun s => match s with
      | .controlled g j b => .controlled g (e j) b
      | .hadamard g b => .hadamard g b
      | .direct g => .direct g
    invFun := fun s => match s with
      | .controlled g j b => .controlled g (e.symm j) b
      | .hadamard g b => .hadamard g b
      | .direct g => .direct g
    left_inv := fun s => by cases s <;> simp
    right_inv := fun s => by cases s <;> simp }

noncomputable def cczUseReadEquiv (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) : Fin 59 ≃ UseReadSlot :=
  cvqcPrivate4_baseReadEquiv.trans (cvqcPrivate4_relabelControlledPairs split)

theorem cczUseReadEquiv_direct (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) :
    cczUseReadEquiv split 2 = .direct 0 ∧
      cczUseReadEquiv split 23 = .direct 1 ∧
      cczUseReadEquiv split 40 = .direct 2 :=
  ⟨rfl,rfl,rfl⟩

/-- The grouped cut containing one original physical packet. Both
endpoints of every Bell pair and all pairs of one controlled invocation
have the same grouped rank. -/
def UseReadSlot.groupRank : UseReadSlot → Fin 10
  | .hadamard h _ => ![0,2,4,9] h
  | .controlled c _ _ => ![3,6,8] c
  | .direct d => ![1,5,7] d

private theorem cvqcPrivate4_cczUseReadEquiv_groupRank_base (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (j : Fin 59) :
    (cczUseReadEquiv split j).groupRank = (cvqcPrivate4_baseReadEquiv j).groupRank := by
  unfold cczUseReadEquiv
  rw [Equiv.trans_apply]
  cases cvqcPrivate4_baseReadEquiv j <;> rfl

private def cvqcPrivate4_groupedPacketCuts : Fin 9 → ℕ := ![2,3,5,21,23,24,40,41,57]

private theorem cvqcPrivate4_cczUseRead_groupRank_thresholds (j : Fin 59) :
    ((cvqcPrivate4_baseReadEquiv j).groupRank : ℕ) =
      ∑ t : Fin 9, if cvqcPrivate4_groupedPacketCuts t ≤ j.val then (1 : ℕ) else 0 := by
  fin_cases j <;> decide

/-- Reading all original packets in chronological order visits grouped
cuts in nondecreasing order, for every first/second Bell-layer layout. -/
theorem cczUseReadEquiv_groupRank_mono (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) :
    Monotone (fun j : Fin 59 => (cczUseReadEquiv split j).groupRank) := by
  intro i j hij
  change (cczUseReadEquiv split i).groupRank ≤ (cczUseReadEquiv split j).groupRank
  rw [cvqcPrivate4_cczUseReadEquiv_groupRank_base, cvqcPrivate4_cczUseReadEquiv_groupRank_base]
  change ((cvqcPrivate4_baseReadEquiv i).groupRank : ℕ) ≤ ((cvqcPrivate4_baseReadEquiv j).groupRank : ℕ)
  rw [cvqcPrivate4_cczUseRead_groupRank_thresholds, cvqcPrivate4_cczUseRead_groupRank_thresholds]
  apply Finset.sum_le_sum
  intro t _
  change i.val ≤ j.val at hij
  split_ifs <;> omega

/-- Read a consumed key at its labeled physical packet. -/
def chooseUseReadPad {K : Type*} (p : UseConsumedPads K) : UseReadSlot → K
  | .hadamard g b => if b then (p.1 g).2 else (p.1 g).1
  | .controlled g j b => if b then (p.2.1 g j).2 else (p.2.1 g j).1
  | .direct g => p.2.2 g

/-- Repack the measured pads in the actual 59-packet execution order. -/
noncomputable def useChronologicalReadPads {K : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) :
    UseConsumedPads K ≃ (Fin 59 → K) :=
  (show UseConsumedPads K ≃ (UseReadSlot → K) from
    { toFun := chooseUseReadPad
      invFun := fun f =>
        (fun g => (f (.hadamard g false),f (.hadamard g true)),
         fun g j => (f (.controlled g j false),f (.controlled g j true)),
         fun g => f (.direct g))
      left_inv := by intro p; rfl
      right_inv := by
        intro f
        funext s
        rcases s with ⟨g,b⟩ | ⟨g,j,b⟩ | g
        · cases b <;> rfl
        · cases b <;> rfl
        · rfl }).trans (Equiv.arrowCongr (cczUseReadEquiv split).symm (Equiv.refl _))

theorem useChronologicalReadPads_apply {K : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (p : UseConsumedPads K) (i : Fin 59) :
    useChronologicalReadPads split p i = chooseUseReadPad p (cczUseReadEquiv split i) := rfl

/-- All fourteen original physical pad tables are equivalent to separate live keys,
chronologically indexed measured-basis keys, and discarded lower-track keys. -/
noncomputable def originalUseChronologicalPadEquiv {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports) :
    (Fin 14 → OriginalUsePads v) ≃
      (Fin 14 → Fin 3 → Report v × Report v) ×
        (Fin 14 → Fin 59 → Report v × Report v) ×
        (Fin 14 → UseDiscardedPads (Report v × Report v)) :=
  let E := Equiv.piCongrRight fun _ : Fin 14 =>
    (useConsumedMeasurementBasis v).trans (useChronologicalReadPads split)
  (originalUseLayerPadEquiv split tr π h c t).trans
    ((Equiv.refl _).prodCongr (E.prodCongr (Equiv.refl _)))

/-- The computational-word encoding of the flip and phase coordinates of one
prescribed physical trap packet. -/
abbrev UseTwirlWordPad (v : ℕ) :=
  (Fin (3 * 7 ^ v) → ZMod 2) × (Fin (3 * 7 ^ v) → ZMod 2)

/-- Flatten a coordinate-first schedule of fourteen injections into the exact
826 consecutive physical packet reads. -/
def flattenChronologicalUsePads (v : ℕ) :
    (Fin 14 → Fin 59 → Report v × Report v) ≃ (Fin (14 * 59) → UseTwirlWordPad v) := by
  let W := (useReportWord v).prodCongr (useReportWord v)
  let I : Fin 14 × Fin 59 ≃ Fin (14 * 59) := finProdFinEquiv
  exact {
    toFun := fun p i => W (p (I.symm i).1 (I.symm i).2)
    invFun := fun p i j => W.symm (p (I (i,j)))
    left_inv := by intro p; funext i j; simp
    right_inv := by intro p; funext i; simp }

/-- From original key samples to the exact tape expected by the word-basis twirl,
with every live and discarded lower-track pad still retained. -/
noncomputable def originalUseTwirlPadEquiv {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports) :
    (Fin 14 → OriginalUsePads v) ≃
      (Fin 14 → Fin 3 → Report v × Report v) ×
        (Fin (14 * 59) → UseTwirlWordPad v) ×
        (Fin 14 → UseDiscardedPads (Report v × Report v)) :=
  (originalUseChronologicalPadEquiv split tr π h c t).trans
    ((Equiv.refl _).prodCongr ((flattenChronologicalUsePads v).prodCongr (Equiv.refl _)))

private abbrev cvqcPrivate4_WordPad (m : ℕ) := (Fin m → ZMod 2) × (Fin m → ZMod 2)

private theorem cvqcPrivate4_wordPadTableAverage (m : ℕ → ℕ) (n : ℕ) :
    (Fintype.card (∀ i : Fin n, cvqcPrivate4_WordPad (m i)) : ℂ)⁻¹ =
      ∏ i ∈ Finset.range n, (Fintype.card (cvqcPrivate4_WordPad (m i)) : ℂ)⁻¹ := by
  rw [Fintype.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib]
  exact Fin.prod_univ_eq_prod_range (fun i => (Fintype.card (cvqcPrivate4_WordPad (m i)) : ℂ)⁻¹) n

/-- An exact original key reindex lets the whole raw-record path use the
chronological partial twirl while still averaging the live and discarded keys. -/
theorem averagedOriginalPads_eq_twirl {Orig Live Discard : Type*}
    [Fintype Orig] [Fintype Live] [Fintype Discard]
    {V A R : ℕ → Type*} [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (n : ℕ) (E : Orig ≃ Live × (∀ i : Fin n, cvqcPrivate4_WordPad (m i)) × Discard)
    (round : Live → Discard → ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i)) :
    (Fintype.card Orig : ℂ)⁻¹ •
      (∑ o : Orig, let p := E o
        followUsePathAt (fun i k =>
          let a := round p.1 p.2.2 i
          acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) n p.2.1) =
      ((Fintype.card Live : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹) •
        (∑ live : Live, ∑ discarded : Discard,
          followUsePath (fun i =>
            let a := round live discarded i
            acceptingTwirlRound a.prepare a.attack a.accept a.raw) n) := by
  let P := ∀ i : Fin n, cvqcPrivate4_WordPad (m i)
  let F (l : Live) (d : Discard) (p : P) := followUsePathAt (fun i k =>
    let a := round l d i
    acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) n p
  let a := (Fintype.card Live : ℂ)⁻¹
  let b := (Fintype.card Discard : ℂ)⁻¹
  let z := ∏ i ∈ Finset.range n, (Fintype.card (cvqcPrivate4_WordPad (m i)) : ℂ)⁻¹
  have hn : (Fintype.card Orig : ℂ)⁻¹ = a * b * z := by
    rw [Fintype.card_congr E]
    simp only [a, b, z, Fintype.card_prod, Nat.cast_mul, mul_inv_rev, ← cvqcPrivate4_wordPadTableAverage]
    ring
  change _ • (∑ o, F (E o).1 (E o).2.2 (E o).2.1) = _
  rw [Equiv.sum_comp E (fun p => F p.1 p.2.2 p.2.1), hn]
  simp only [Fintype.sum_prod_type]
  have hComm : (∑ l : Live, ∑ p : P, ∑ d : Discard, F l d p) =
      ∑ l : Live, ∑ d : Discard, ∑ p : P, F l d p :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  refine (congrArg ((a * b * z) • ·) hComm).trans ?_
  rw [← smul_smul]
  apply congrArg ((a * b) • ·)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  exact freshUsePath_eq_twirl m (round l d) n

/-- The joint original input-pad average for the fourteen-injection layer is
exactly the chronological twirl of its 826 raw basis reads. Each branch may use
arbitrary compatible quantum dimensions and retain the original raw records. -/
theorem originalUseLayerPads_eq_twirl {v : ℕ} {V A R : ℕ → Type*}
    [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports)
    (round : (Fin 14 → Fin 3 → Report v × Report v) →
      (Fin 14 → UseDiscardedPads (Report v × Report v)) →
       ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (3 * 7 ^ v)) :
    (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ •
      (∑ o : Fin 14 → OriginalUsePads v, let p := originalUseTwirlPadEquiv split tr π h c t o
        followUsePathAt (fun i k =>
          let a := round p.1 p.2.2 i
          acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) (14 * 59) p.2.1) =
      ((Fintype.card (Fin 14 → Fin 3 → Report v × Report v) : ℂ)⁻¹ *
        (Fintype.card (Fin 14 → UseDiscardedPads (Report v × Report v)) : ℂ)⁻¹) •
        (∑ live, ∑ discarded,
          followUsePath (fun i =>
            let a := round live discarded i
            acceptingTwirlRound a.prepare a.attack a.accept a.raw) (14 * 59)) :=
  averagedOriginalPads_eq_twirl (fun _ => 3 * 7 ^ v) (14 * 59)
    (originalUseTwirlPadEquiv split tr π h c t) round

private def NativeUseInstruction.cvqcPrivate4_canonicalReadSlots : NativeUseInstruction → List UseReadSlot
  | .cnot .. | .pauli .. => []
  | .hadamard _ h => cvqcPrivate4_hReads h
  | .measure _ _ g => [.direct g]
  | .controlledCNOT g .. => cvqcPrivate4_controlledReads g

/-- Read the native instruction schedule in physical packet order. Within each
controlled use, preserve its two Bell layers and the specified pair ordering. -/
def nativeUsePhysicalReadOrder (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) : List UseReadSlot :=
  (nativeUseInstructions.flatMap NativeUseInstruction.cvqcPrivate4_canonicalReadSlots).map
    (cvqcPrivate4_relabelControlledPairs split)

private theorem cvqcPrivate4_nativeUseCanonicalReadOrder :
    nativeUseInstructions.flatMap NativeUseInstruction.cvqcPrivate4_canonicalReadSlots = cczUseReadOrder := by
  decide

theorem nativeUsePhysicalReadOrder_length (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) :
    (nativeUsePhysicalReadOrder split).length = 59 := by
  simp only [nativeUsePhysicalReadOrder, cvqcPrivate4_nativeUseCanonicalReadOrder, List.length_map,
    cczUseReadOrder_length]

/-- The exact packet index used to rearrange the original pads is the index
used by the native injection instructions, including a noncanonical split. -/
theorem nativeUsePhysicalReadOrder_get (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (i : Fin 59) :
    (nativeUsePhysicalReadOrder split)[i.val]'(by
      rw [nativeUsePhysicalReadOrder_length]
      exact i.isLt) = cczUseReadEquiv split i := by
  simp only [nativeUsePhysicalReadOrder, cvqcPrivate4_nativeUseCanonicalReadOrder, List.getElem_map]
  rfl

/-- The pad table read by the physical instruction at each position is the
corresponding independent chronological pad used in the twirl. -/
theorem useChronologicalReadPads_native {K : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (p : UseConsumedPads K) (i : Fin 59) :
    useChronologicalReadPads split p i = chooseUseReadPad p
      ((nativeUsePhysicalReadOrder split)[i.val]'(by
        rw [nativeUsePhysicalReadOrder_length]
        exact i.isLt)) := by
  rw [nativeUsePhysicalReadOrder_get, useChronologicalReadPads_apply]

/-- Combining the fourteen actual invocation schedules gives exactly the
packet count of the chronological original-pad twirl. -/
theorem nativeUseLayerReadOrder_length (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) :
    ((List.finRange 14).flatMap fun i => (nativeUsePhysicalReadOrder split).map (i, ·)).length =
      14 * 59 := by
  simp [List.length_flatMap, nativeUsePhysicalReadOrder_length]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalSyndromeExtraction


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open PauliBinary TrapCode
open scoped Matrix Classical

/-- Computational-label shift from the three X-check control ancillas. -/
def xCheckShift (b : Check) : Physical :=
  fun i => ∑ j, b j * xCheck j i

/-- Computational-label parity copied into the nine Z-check target ancillas. -/
def zCheckSyndrome (p : Physical) : Fin 9 → ZMod 2 :=
  fun c => zCheck c ⬝ᵥ p

/-- Pullback of the ordered syndrome extraction CNOT network. The X-check controls come
first in the physical forward network, followed by the Z-check targets. -/
def syndromePullback {Ref : Type*} (ψ : Physical → Check → (Fin 9 → ZMod 2) → Ref → ℂ)
    (p : Physical) (x : Check) (z : Fin 9 → ZMod 2) (r : Ref) : ℂ :=
  ψ (p + xCheckShift x) x (z + zCheckSyndrome p) r

private theorem cvqcPrivate5_codeword_split (l : Logical) (g : Check) (i : Fin 14) :
    codeword l g i = (∑ j : Fin 2, l j * generator (Fin.castAdd 3 j) i) + xCheckShift g i := by
  change (∑ j : Fin (2 + 3), Fin.addCases l g j * generator j i) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, xCheckShift, xCheck]

theorem codeword_add_xCheckShift (l : Logical) (g h : Check) :
    codeword l (g + h) = codeword l g + xCheckShift h := by
  funext i
  simp only [cvqcPrivate5_codeword_split, Pi.add_apply, xCheckShift, add_mul, Finset.sum_add_distrib,
    xCheck, add_assoc]

/-- A single outer block in exactly the same encoding convention as the Section 10
three-block transversal CCZ calculation. -/
noncomputable def encodeOuterBlock {Ref : Type*} (ψ : Logical → Ref → ℂ) (p : Physical) (r : Ref) : ℂ :=
  ∑ l : Logical, ∑ g : Check,
    if p = codeword l g then ((Real.sqrt 8)⁻¹ : ℝ) * ψ l r else 0

theorem encodeOuterBlock_xCheckShift {Ref : Type*} (ψ : Logical → Ref → ℂ)
    (p : Physical) (r : Ref) (x : Check) :
    encodeOuterBlock ψ (p + xCheckShift x) r = encodeOuterBlock ψ p r := by
  unfold encodeOuterBlock
  apply Finset.sum_congr rfl
  intro l _
  let e := Equiv.addRight x
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro g _
  change (if p + xCheckShift x = codeword l (g + x) then _ else _) = _
  simp only [codeword_add_xCheckShift, add_right_cancel_iff]

theorem encodeOuterBlock_badZ_zero {Ref : Type*} (ψ : Logical → Ref → ℂ)
    (p : Physical) (r : Ref) (h : zCheckSyndrome p ≠ 0) :
    encodeOuterBlock ψ p r = 0 := by
  unfold encodeOuterBlock
  apply Finset.sum_eq_zero
  intro l _
  apply Finset.sum_eq_zero
  intro g _
  have hneq : p ≠ codeword l g := by
    intro he
    apply h
    funext a
    rw [he]
    exact zCheck_encodeRows a _
  exact if_neg hneq

/-- On arbitrary logical inputs entangled with a reference, the source's honest outer
syndrome CNOT network leaves the prepared plus/zero ancillas in product with the data. -/
theorem syndromePullback_honest {Ref : Type*} (ψ : Logical → Ref → ℂ)
    (xPlus : ℂ) (p : Physical) (x : Check) (z : Fin 9 → ZMod 2) (r : Ref) :
    syndromePullback (fun p _ z r => if z = 0 then xPlus * encodeOuterBlock ψ p r else 0)
      p x z r = if z = 0 then xPlus * encodeOuterBlock ψ p r else 0 := by
  unfold syndromePullback
  dsimp only
  rw [encodeOuterBlock_xCheckShift]
  by_cases h : zCheckSyndrome p = 0
  · rw [h, add_zero]
  · simp [encodeOuterBlock_badZ_zero ψ p r h]

/-- Phase label copied from the data into the X-basis check controls. -/
def xCheckPhase (p : Physical) : Check := fun c => xCheck c ⬝ᵥ p

private theorem cvqcPrivate5_zCheckSyndrome_add (a b : Physical) :
    zCheckSyndrome (a + b) = zCheckSyndrome a + zCheckSyndrome b := by
  funext c
  exact dotProduct_add _ _ _

private theorem cvqcPrivate5_xCheckShift_pairing (a : Physical) (x : Check) :
    a ⬝ᵥ xCheckShift x = xCheckPhase a ⬝ᵥ x := by
  simp only [dotProduct, xCheckShift, xCheckPhase, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The data Pauli before extraction, with no changes to ancillas. -/
noncomputable def dataPauli {Ref : Type*} (a b : Physical)
    (ψ : Physical → Check → (Fin 9 → ZMod 2) → Ref → ℂ)
    (p : Physical) (x : Check) (z : Fin 9 → ZMod 2) (r : Ref) : ℂ :=
  sign (b ⬝ᵥ (p + a)) * ψ (p + a) x z r

/-- The same data Pauli after propagation through the syndrome CNOT network. -/
noncomputable def propagatedSyndromePauli {Ref : Type*} (a b : Physical)
    (ψ : Physical → Check → (Fin 9 → ZMod 2) → Ref → ℂ)
    (p : Physical) (x : Check) (z : Fin 9 → ZMod 2) (r : Ref) : ℂ :=
  sign ((b ⬝ᵥ (p + a)) + (xCheckPhase b ⬝ᵥ x)) *
    ψ (p + a) x (z + zCheckSyndrome a) r

/-- Exact syndrome CNOT covariance. Every data-X flip contributes to each incident
Z-check target and every data-Z flip contributes to each incident X-check control. -/
theorem syndromePullback_dataPauli {Ref : Type*} (a b : Physical)
    (ψ : Physical → Check → (Fin 9 → ZMod 2) → Ref → ℂ)
    (p : Physical) (x : Check) (z : Fin 9 → ZMod 2) (r : Ref) :
    syndromePullback (dataPauli a b ψ) p x z r =
      propagatedSyndromePauli a b (syndromePullback ψ) p x z r := by
  have h (c : ZMod 2) : c + c = 0 := by decide +revert
  have hzz : zCheckSyndrome a + zCheckSyndrome a = 0 := funext fun c => h (zCheckSyndrome a c)
  have hz : z + zCheckSyndrome a + zCheckSyndrome (p + a) = z + zCheckSyndrome p := by
    rw [cvqcPrivate5_zCheckSyndrome_add]
    calc
      _ = z + zCheckSyndrome p + (zCheckSyndrome a + zCheckSyndrome a) := by abel
      _ = _ := by rw [hzz, add_zero]
  unfold syndromePullback dataPauli propagatedSyndromePauli
  dsimp only
  rw [hz, add_right_comm p (xCheckShift x) a, dotProduct_add, cvqcPrivate5_xCheckShift_pairing]

/-- Only the checks incident to the bad coordinate acquire a measurement bit flip. -/
theorem singleCoordinateSyndrome (i : Fin 14) (a b : ZMod 2) :
    (∀ c, zCheckSyndrome (Pi.single i a) c = zCheck c i * a) ∧
      (∀ c, xCheckPhase (Pi.single i b) c = xCheck c i * b) := by
  constructor
  · intro c
    simp [zCheckSyndrome, dotProduct, Pi.single_apply, mul_ite]
  · intro c
    simp [xCheckPhase, dotProduct, Pi.single_apply, mul_ite]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPhysicalBellRound


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate6_PacketWidth (v : ℕ) := 3 * 7 ^ v
private abbrev cvqcPrivate6_BellWidth (v n : ℕ) := n * (cvqcPrivate6_PacketWidth v + cvqcPrivate6_PacketWidth v)
private abbrev cvqcPrivate6_BellWord (v n : ℕ) := Fin (cvqcPrivate6_BellWidth v n) → ZMod 2

/-- Flatten the physical reports in Bell-pair order, with X on the first packet
and Z on the second packet. -/
def packBellWords (v n : ℕ) : (Fin n → BellRecord v) ≃ cvqcPrivate6_BellWord v n := by
  let I : Fin (cvqcPrivate6_BellWidth v n) ≃ Fin n × Fin (cvqcPrivate6_PacketWidth v + cvqcPrivate6_PacketWidth v) :=
    finProdFinEquiv.symm
  let J : Fin (cvqcPrivate6_PacketWidth v + cvqcPrivate6_PacketWidth v) ≃ Fin (cvqcPrivate6_PacketWidth v) ⊕ Fin (cvqcPrivate6_PacketWidth v) :=
    finSumFinEquiv.symm
  let E := useReportWord v
  exact {
    toFun := fun p x => match J (I x).2 with
      | .inl j => E (p (I x).1).1 j
      | .inr j => E (p (I x).1).2 j
    invFun := fun p i =>
      (E.symm (fun j => p (I.symm (i,J.symm (.inl j)))),
        E.symm (fun j => p (I.symm (i,J.symm (.inr j)))))
    left_inv := by
      intro p
      funext i
      apply Prod.ext <;> simp
    right_inv := by
      intro p
      funext x
      cases h : J (I x).2 <;> simp [h] <;>
        rw [← h, Equiv.symm_apply_apply, Prod.eta, Equiv.symm_apply_apply] }

theorem packBellWords_add (v n : ℕ) (x y : Fin n → BellRecord v) :
    packBellWords v n (x + y) = packBellWords v n x + packBellWords v n y := by
  funext i
  unfold packBellWords
  dsimp only [Equiv.coe_fn_mk, Pi.add_apply]
  split <;> rfl

private def cvqcPrivate6_measurementPairs (v n : ℕ) (p q : Fin n → Pad (Positions v)) :
    Fin n → (Report v × Report v) × (Report v × Report v) :=
  fun i => useBellMeasuredPad v
    ((padComponents (Positions v)).symm (p i), (padComponents (Positions v)).symm (q i))

/-- The two computational-basis mask coordinates after the prescribed Bell CNOT
and its X/Z readout rotations. -/
def physicalBellWordPad (v n : ℕ) (p q : Fin n → Pad (Positions v)) : cvqcPrivate6_BellWord v n × cvqcPrivate6_BellWord v n :=
  let k := cvqcPrivate6_measurementPairs v n p q
  (packBellWords v n (fun i => ((k i).1.1,(k i).2.1)),
   packBellWords v n (fun i => ((k i).1.2,(k i).2.2)))

/-- The literal Bell readout matrix before its one-time pad is inserted at the
computational-word cut. The trap permutation is pushed into the row basis. -/
noncomputable def preparePhysicalBellRead {A C : Type*} [Fintype A] [DecidableEq A]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ) :
    Matrix (cvqcPrivate6_BellWord v n × A) C ℂ :=
  ((bellReadMatrix v n (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ⊗ₖ (1 : Matrix A A ℂ)) * P).submatrix
    (fun x => ((fun j => let b := (packBellWords v n).symm x.1 j
                        (b.1 ∘ π,b.2 ∘ π)),x.2)) id

theorem preparePhysicalBellRead_apply {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (ψ : C → ℂ) (raw : cvqcPrivate6_BellWord v n) (a : A) :
    (preparePhysicalBellRead v n π P *ᵥ ψ) (raw,a) =
      measureRawPairs v n (fun x b => (P *ᵥ ψ) (x,b))
        (fun j => let b := (packBellWords v n).symm raw j
                  (b.1 ∘ π,b.2 ∘ π)) a := by
  let φ : (Fin n → BellRecord v) → A × Unit → ℂ := fun w x => (P *ᵥ ψ) (w,x.1)
  let w : Fin n → BellRecord v := fun j =>
    let b := (packBellWords v n).symm raw j
    (b.1 ∘ π,b.2 ∘ π)
  let M := bellReadMatrix v n (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
  change (((M ⊗ₖ (1 : Matrix A A ℂ)) * P) *ᵥ ψ) (w,a) = _
  rw [← Matrix.mulVec_mulVec]
  exact (mulVec_tensoredIdentity M φ w a ()).trans
    (bellReadMatrix_clean v n (fun x b => (P *ᵥ ψ) (x,b)) w a)

noncomputable def strictBellWords (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (b : Fin n → BellLabel) : Finset (cvqcPrivate6_BellWord v n) :=
  Finset.univ.filter fun y =>
    let r := (packBellWords v n).symm y
    ∀ i, MeasurementBasis.x.decode v π ⟨0,0⟩ (r i).1 = some (b i).1 ∧
      MeasurementBasis.z.decode v π ⟨0,0⟩ (r i).2 = some (b i).2

private theorem cvqcPrivate6_decodeBell_local (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel) :
    decodeBell v π p q raw = some b ↔
      MeasurementBasis.x.decode v π (cnotPadUpdate p q).1 raw.1 = some b.1 ∧
      MeasurementBasis.z.decode v π (cnotPadUpdate p q).2 raw.2 = some b.2 := by
  rcases b with ⟨b₁,b₂⟩
  unfold decodeBell MeasurementBasis.decode
  cases decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1 raw.1 <;>
    cases decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2 raw.2 <;> simp

private theorem cvqcPrivate6_decodeUnoriented_iff (basis : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) (a : Report v) (b : Bool) :
    basis.decode v π ⟨0,0⟩ (a + basis.flipMask p) = some b ↔
      basis.decode v π p a = some b := by
  have h := strictUseMeasurementWords_iff basis v π p a b
  have he : useReportWord v a + useReportWord v (basis.flipMask p) =
      useReportWord v (a + basis.flipMask p) := rfl
  simpa only [he, strictUseMeasurementWords, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.symm_apply_apply] using h

/-- Strict acceptance of the shifted computational word is exactly the actual
original decoded-label condition, for all prescribed X/Z reports together. -/
theorem physicalBellWordPad_accept (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v) (b : Fin n → BellLabel) :
    packBellWords v n raw + (physicalBellWordPad v n p q).1 ∈ strictBellWords v n π b ↔
      decodeBellPairs v n π p q raw = some b := by
  unfold physicalBellWordPad strictBellWords
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← packBellWords_add, Equiv.symm_apply_apply, decodeBellPairs_eq_some]
  refine forall_congr' fun i => ?_
  have h := useBellMeasuredPad_flips v
    ((padComponents (Positions v)).symm (p i)) ((padComponents (Positions v)).symm (q i))
  have h₁ : ((cvqcPrivate6_measurementPairs v n p q i).1).1 = (cnotPadUpdate (p i) (q i)).1.z := by
    simpa only [Equiv.apply_symm_apply, cvqcPrivate6_measurementPairs] using h.1
  have h₂ : ((cvqcPrivate6_measurementPairs v n p q i).2).1 = (cnotPadUpdate (p i) (q i)).2.x := by
    simpa only [Equiv.apply_symm_apply, cvqcPrivate6_measurementPairs] using h.2
  change (MeasurementBasis.x.decode v π ⟨0,0⟩ ((raw i).1 + (cvqcPrivate6_measurementPairs v n p q i).1.1)
      = some (b i).1 ∧
    MeasurementBasis.z.decode v π ⟨0,0⟩ ((raw i).2 + (cvqcPrivate6_measurementPairs v n p q i).2.1)
      = some (b i).2) ↔ _
  rw [h₁, h₂, cvqcPrivate6_decodeBell_local]
  exact and_congr (cvqcPrivate6_decodeUnoriented_iff .x v π _ _ _) (cvqcPrivate6_decodeUnoriented_iff .z v π _ _ _)

/-- The actual simultaneous Bell reads, in computational-word form for a fixed
raw report. The intervening ciphertext operation can act on arbitrary remaining
quantum registers and arbitrary private workspace. -/
noncomputable def physicalBellUseRound {A B C : Type*} [Fintype A] [DecidableEq A]
    (v n : ℕ) (π : Equiv.Perm (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (M : Matrix (cvqcPrivate6_BellWord v n × B) (cvqcPrivate6_BellWord v n × A) ℂ)
    (raw : Fin n → BellRecord v) (b : Fin n → BellLabel) :
    UseFreshRound C A B (cvqcPrivate6_BellWord v n) (cvqcPrivate6_BellWidth v n) where
  prepare := preparePhysicalBellRead v n π P
  attack := keepMeasuredWord M
  accept := fun _ => strictBellWords v n π b
  raw := packBellWords v n raw

private theorem cvqcPrivate6_scalePacketFourier {v : ℕ} {Ref : Type*} (a : ℂ)
    (ψ : Report v → Ref → ℂ) (raw : Report v) (r : Ref) :
    TrapCode.fourier (fun x t => a * ψ x t) raw r = a * TrapCode.fourier ψ raw r := by
  simp only [TrapCode.fourier, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Moving the two physical pads through a Bell CNOT and its two basis reads
gives exactly the ordered flip coordinates used by the native Bell round.
The original raw report stays fixed and both surviving phases are signs. -/
theorem measureRawPair_orientedPads {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (ψ : Report v → Report v → Ref → ℂ) (raw : BellRecord v) (r : Ref) :
    let h := cnotPadUpdate p q
    measureRawPair (encryptPair π p q ψ) raw r =
      (PauliBinary.sign (raw.1 ⬝ᵥ h.1.x) * PauliBinary.sign (h.2.z ⬝ᵥ (raw.2 + h.2.x))) *
        measureRawPair ψ (rawXIndex π h.1 raw.1, rawZIndex π h.2 raw.2) r := by
  dsimp only
  let p' := (cnotPadUpdate p q).1
  let q' := (cnotPadUpdate p q).2
  let z := PauliBinary.sign (q'.z ⬝ᵥ (raw.2 + q'.x))
  let φ a t := cnot ψ a (rawZIndex π q' raw.2) t
  change measureXZ (cnot (encryptPair π p q ψ)) raw.1 raw.2 r = _
  have hc : cnot (encryptPair π p q ψ) = encryptPair π p' q' (cnot ψ) := by
    funext a b t
    exact cnot_encryptPair π p q ψ a b t
  rw [hc]
  have h (a : Report v) (t : Ref) :
      encryptPair π p' q' (cnot ψ) a raw.2 t = z * encrypt π p' φ a t := by
    simp only [encryptPair, encrypt, PauliBinary.sign_add, z, φ]
    ring
  unfold measureXZ
  change TrapCode.fourier (fun a t => encryptPair π p' q' (cnot ψ) a raw.2 t) raw.1 r = _
  simp_rw [h]
  rw [cvqcPrivate6_scalePacketFourier, fourier_encrypt]
  change z * (PauliBinary.sign (raw.1 ⬝ᵥ p'.x) *
      measureRawPair ψ (rawXIndex π p' raw.1, rawZIndex π q' raw.2) r) = _
  ring

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPhysicalDirectRound


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate7_UseWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2

/-- Rotation from the prescribed basis to the computational-basis measurement. -/
noncomputable def physicalPacketBasisMatrix (v : ℕ) (basis : MeasurementBasis) :
    Matrix (Report v) (Report v) ℂ :=
  match basis with
  | .z => 1
  | .x => Matrix.of fun a b => plusTrapScale (Positions v) * PauliBinary.sign (a ⬝ᵥ b)

theorem physicalPacketBasisMatrix_apply {Ref : Type*} (v : ℕ) (basis : MeasurementBasis)
    (φ : Report v → Ref → ℂ) (raw : Report v) (r : Ref) :
    (physicalPacketBasisMatrix v basis *ᵥ (φ · r)) raw = basis.amplitude φ raw r := by
  cases basis
  · simp only [MeasurementBasis.amplitude, physicalPacketBasisMatrix, Matrix.one_mulVec]
  · simp only [MeasurementBasis.amplitude, physicalPacketBasisMatrix, Matrix.mulVec, Matrix.of_apply, dotProduct,
      TrapCode.fourier, Finset.mul_sum, mul_assoc]

/-- The prescribed physical X/Z readout basis is a unitary change of the
packet coordinates, before its original report is selected. -/
theorem physicalPacketBasisMatrix_unitary (v : ℕ) (basis : MeasurementBasis) :
    (physicalPacketBasisMatrix v basis)ᴴ * physicalPacketBasisMatrix v basis = 1 ∧
      physicalPacketBasisMatrix v basis * (physicalPacketBasisMatrix v basis)ᴴ = 1 := by
  have h : (physicalPacketBasisMatrix v basis)ᴴ * physicalPacketBasisMatrix v basis = 1 := by
    cases basis with
    | z => simp [physicalPacketBasisMatrix]
    | x => exact physicalFourierMatrix_isometry
  exact ⟨h, mul_eq_one_comm.mp h⟩

/-- Move the packet's physical basis choice and its trap permutation into the
prepare map of the computational-word twirl. The remaining quantum register
is kept explicitly in the second matrix coordinate. -/
noncomputable def preparePhysicalDirectRead {A C : Type*} [Fintype A] [DecidableEq A]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) : Matrix (cvqcPrivate7_UseWord v × A) C ℂ :=
  ((physicalPacketBasisMatrix v basis ⊗ₖ (1 : Matrix A A ℂ)) * P).submatrix
    (fun x => ((useReportWord v).symm x.1 ∘ π,x.2)) id

theorem preparePhysicalDirectRead_apply {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (ψ : C → ℂ) (raw : cvqcPrivate7_UseWord v) (a : A) :
    (preparePhysicalDirectRead v basis π P *ᵥ ψ) (raw,a) =
      basis.amplitude (fun x b => (P *ᵥ ψ) (x,b)) ((useReportWord v).symm raw ∘ π) a := by
  let ψ' : Report v → A × Unit → ℂ := fun w x => (P *ᵥ ψ) (w,x.1)
  let w := (useReportWord v).symm raw ∘ π
  let K := physicalPacketBasisMatrix v basis ⊗ₖ (1 : Matrix A A ℂ)
  change ((K * P) *ᵥ ψ) (w,a) = _
  rw [← Matrix.mulVec_mulVec]
  exact (mulVec_tensoredIdentity (physicalPacketBasisMatrix v basis) ψ' w a ()).trans
    (physicalPacketBasisMatrix_apply v basis (fun x b => (P *ᵥ ψ) (x,b)) w a)

/-- Write a directly measured pad in the computed basis and physical word layout. -/
def directWordPad (v : ℕ) (basis : MeasurementBasis) (p : Pad (Positions v)) :
    UseTwirlWordPad v :=
  ((useReportWord v).prodCongr (useReportWord v)) (useBasisPad v basis ((padComponents (Positions v)).symm p))

/-- Exact native X/Z measurement subroutine with its raw word recorded at the
physical output, its stringent decoded-bit check, and an arbitrary ciphertext
operation in the rotated physical basis. -/
noncomputable def physicalDirectUseRound {A B C : Type*} [Fintype A] [DecidableEq A]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ)
    (M : Matrix (cvqcPrivate7_UseWord v × B) (cvqcPrivate7_UseWord v × A) ℂ)
    (raw : Report v) (decoded : Bool) : UseFreshRound C A B (cvqcPrivate7_UseWord v) (3 * 7 ^ v) where
  prepare := preparePhysicalDirectRead v basis π P
  attack := keepMeasuredWord M
  accept := fun _ => strictUseMeasurementWords basis v π decoded
  raw := useReportWord v raw

/-- The decoded condition of the matrix subroutine is exactly the original
verifier's check against the physical pad and its retained raw record. -/
theorem physicalDirectUseRound_accept {A B C : Type*} [Fintype A] [DecidableEq A]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (M : Matrix (cvqcPrivate7_UseWord v × B) (cvqcPrivate7_UseWord v × A) ℂ)
    (raw : Report v) (decoded : Bool) (p : Pad (Positions v)) :
    let a := physicalDirectUseRound v basis π P M raw decoded
    a.raw + (directWordPad v basis p).1 ∈ a.accept a.raw ↔
      basis.decode v π p raw = some decoded := by
  have hp : (directWordPad v basis p).1 = useReportWord v (basis.flipMask p) := by
    change useReportWord v
      ((useBasisPad v basis ((padComponents (Positions v)).symm p)).1) = _
    rw [useBasisPad_flip, Equiv.apply_symm_apply]
  dsimp only [physicalDirectUseRound]
  rw [hp]
  exact strictUseMeasurementWords_iff basis v π p raw decoded

/-- The direct native measurement matrix has the expected contraction when the
rotated attack is identity. The scalar is the phase from the oriented pad. -/
theorem physicalDirectUseRound_identity_amplitude {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v)) (P : Matrix (Report v × A) C ℂ)
    (raw : Report v) (decoded : Bool) (p : Pad (Positions v)) (ψ : C → ℂ) (b : A) :
    let a := physicalDirectUseRound v basis π P (1 : Matrix (cvqcPrivate7_UseWord v × A) (cvqcPrivate7_UseWord v × A) ℂ) raw decoded
    let k := directWordPad v basis p
    let y := a.raw + k.1
    ((retainedPaddedBranch (1 : Matrix (cvqcPrivate7_UseWord v × A) (cvqcPrivate7_UseWord v × A) ℂ) y k * a.prepare) *ᵥ ψ) b =
      PauliBinary.sign (k.2 ⬝ᵥ y) *
        basis.amplitude (fun x s => (P *ᵥ ψ) (x,s)) ((useReportWord v).symm y ∘ π) b := by
  dsimp only
  let k := directWordPad v basis p
  let y := useReportWord v raw + k.1
  let Q := preparePhysicalDirectRead v basis π P
  change ((retainedPaddedBranch (1 : Matrix (cvqcPrivate7_UseWord v × A) (cvqcPrivate7_UseWord v × A) ℂ) y k * Q) *ᵥ ψ) b =
    PauliBinary.sign (k.2 ⬝ᵥ y) * _
  rw [← Matrix.mulVec_mulVec]
  have h (x : cvqcPrivate7_UseWord v × A) : (y + k.1,b) = (x.1 + k.1,x.2) ↔ (y,b) = x := by
    simp only [Prod.ext_iff, add_right_cancel_iff]
  simp only [Matrix.mulVec, dotProduct, retainedPaddedBranch, Matrix.of_apply, Matrix.one_apply, h,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  exact preparePhysicalDirectRead_apply v basis π P ψ y b

private theorem cvqcPrivate7_phase_unit' (x : ZMod 2) :
    PauliBinary.sign x * star (PauliBinary.sign x) = 1 := by
  have h : x = 0 ∨ x = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x
  rcases h with rfl | rfl <;> simp

/-- For identity ciphertext action, the physical X/Z round's actual report and
acceptance branch give the same complete density as measuring the encrypted
packet directly. Two independent input amplitudes retain all coherences. -/
theorem physicalDirectUseRound_identity_dyad {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (raw : Report v) (decoded : Bool)
    (p : Pad (Positions v)) (ψ χ : C → ℂ) :
    let a := physicalDirectUseRound v basis π P (1 : Matrix (cvqcPrivate7_UseWord v × A) (cvqcPrivate7_UseWord v × A) ℂ) raw decoded
    acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw (directWordPad v basis p)
      (Matrix.vecMulVec ψ (star χ)) =
      if basis.decode v π p raw = some decoded then
        let f (u : C → ℂ) (b : A) := basis.amplitude
          (encrypt π p (fun x s => (P *ᵥ u) (x,s))) raw b
        Matrix.vecMulVec (f ψ) (star (f χ))
      else 0 := by
  dsimp only
  let k := directWordPad v basis p
  let y := useReportWord v raw + k.1
  let a := physicalDirectUseRound v basis π P (1 : Matrix (cvqcPrivate7_UseWord v × A) (cvqcPrivate7_UseWord v × A) ℂ) raw decoded
  let F (u : C → ℂ) (b : A) := basis.amplitude (encrypt π p (fun x s => (P *ᵥ u) (x,s))) raw b
  have ha : useReportWord v raw + k.1 ∈ a.accept (useReportWord v raw) ↔
      basis.decode v π p raw = some decoded :=
    physicalDirectUseRound_accept v basis π P _ raw decoded p
  change acceptingPhysicalRoundAt a.prepare (keepMeasuredWord (1 : Matrix (cvqcPrivate7_UseWord v × A)
      (cvqcPrivate7_UseWord v × A) ℂ)) a.accept (useReportWord v raw) k (Matrix.vecMulVec ψ (star χ)) =
    if basis.decode v π p raw = some decoded then Matrix.vecMulVec (F ψ) (star (F χ)) else 0
  rw [acceptingPhysicalRoundAt_keepMeasuredWord]
  by_cases h : basis.decode v π p raw = some decoded
  · rw [if_pos (ha.2 h), if_pos h]
    let Q := retainedPaddedBranch (1 : Matrix (cvqcPrivate7_UseWord v × A) (cvqcPrivate7_UseWord v × A) ℂ) y k * a.prepare
    change Q * Matrix.vecMulVec ψ (star χ) * Qᴴ = Matrix.vecMulVec (F ψ) (star (F χ))
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    let p' := padComponents (Positions v) (useBasisPad v basis ((padComponents (Positions v)).symm p))
    let G (u : C → ℂ) (b : A) :=
      basis.amplitude (fun x s => (P *ᵥ u) (x,s)) ((raw + p'.x) ∘ π) b
    have hy : (useReportWord v).symm y = raw + p'.x := by
      change (useReportWord v).symm (useReportWord v (raw + p'.x)) = raw + p'.x
      exact Equiv.symm_apply_apply _ _
    let s := PauliBinary.sign (k.2 ⬝ᵥ y)
    let t := PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) *
      PauliBinary.sign (p'.z ⬝ᵥ (raw + p'.x))
    have hQ (u : C → ℂ) (b : A) : (Q *ᵥ u) b = s * G u b := by
      have e := physicalDirectUseRound_identity_amplitude v basis π P raw decoded p u b
      dsimp only at e
      change (Q *ᵥ u) b = s * basis.amplitude (fun x s => (P *ᵥ u) (x,s))
        ((useReportWord v).symm y ∘ π) b at e
      rw [hy] at e
      exact e
    have hF (u : C → ℂ) (b : A) : F u b = t * G u b := by
      have e := useBasisPad_amplitude v basis π ((padComponents (Positions v)).symm p)
        (fun x s => (P *ᵥ u) (x,s)) raw b
      rw [Equiv.apply_symm_apply] at e
      change F u b = PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) *
        (PauliBinary.sign (p'.z ⬝ᵥ (raw + p'.x)) * G u b) at e
      simpa only [t, mul_assoc] using e
    have hₛ : s * star s = 1 := cvqcPrivate7_phase_unit' _
    have hₜ : t * star t = 1 := by
      dsimp only [t]
      rw [star_mul]
      rw [show ∀ a b : ℂ, a * b * (star b * star a) = (a * star a) * (b * star b) by
        intros; ring]
      rw [cvqcPrivate7_phase_unit', cvqcPrivate7_phase_unit', one_mul]
    ext b d
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, hQ, hF, star_mul]
    simp only [show ∀ a b c : ℂ, a * b * (star c * star a) = (a * star a) * (b * star c) by
      intros; ring, hₛ, hₜ, one_mul]
  · rw [if_neg (fun h' => h (ha.1 h')), if_neg h]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalCoordinateMarginal


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open PauliBinary
open scoped Matrix Classical

abbrev OuterBlockLabels := Fin 3 → Physical
abbrev AccusedLabels := Fin 3 → ZMod 2
abbrev OtherLabels (i : Fin 14) := Fin 3 → {j : Fin 14 // j ≠ i} → ZMod 2

/-- Split the selected coordinate from the remainder of all three outer blocks. -/
def accusedSplit (i : Fin 14) : OuterBlockLabels ≃ AccusedLabels × OtherLabels i :=
  (Equiv.piCongrRight (fun _ : Fin 3 => Equiv.funSplitAt i (ZMod 2))).trans
    (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => ZMod 2) (fun _ => {j : Fin 14 // j ≠ i} → ZMod 2))

private theorem cvqcPrivate8_accusedSplit_fst (i : Fin 14) (p : OuterBlockLabels) (r : Fin 3) :
    (accusedSplit i p).1 r = p r i := rfl

private theorem cvqcPrivate8_accusedSplit_snd (i : Fin 14) (p : OuterBlockLabels) (r : Fin 3)
    (j : {j : Fin 14 // j ≠ i}) : (accusedSplit i p).2 r j = p r j := rfl

private theorem cvqcPrivate8_accusedSplit_symm_selected (i : Fin 14) (u : AccusedLabels)
    (w : OtherLabels i) (r : Fin 3) : (accusedSplit i).symm (u, w) r i = u r := by
  exact congrFun (congrArg Prod.fst ((accusedSplit i).apply_symm_apply (u, w))) r

private theorem cvqcPrivate8_accusedSplit_symm_other (i : Fin 14) (u : AccusedLabels)
    (w : OtherLabels i) (r : Fin 3) (j : {j : Fin 14 // j ≠ i}) :
    (accusedSplit i).symm (u, w) r j = w r j := by
  exact congrFun (congrFun (congrArg Prod.snd ((accusedSplit i).apply_symm_apply (u, w))) r) j

/-- Reduced density on the three selected physical bits and an arbitrary reference. -/
noncomputable def accusedDensity {Ref : Type*} (i : Fin 14) (φ : OuterBlockLabels → Ref → ℂ)
    (u v : AccusedLabels) (r s : Ref) : ℂ :=
  ∑ w : OtherLabels i, φ ((accusedSplit i).symm (u, w)) r *
    star (φ ((accusedSplit i).symm (v, w)) s)

/-- Reduced density on the reference, without any selected physical bits. -/
noncomputable def referenceDensity {Ref : Type*} (φ : OuterBlockLabels → Ref → ℂ) (r s : Ref) : ℂ :=
  ∑ p, φ p r * star (φ p s)

private theorem cvqcPrivate8_orthogonalFixedRest {Ref : Type*} (i : Fin 14) (φ : OuterBlockLabels → Ref → ℂ)
    (hZ : ∀ p (s : Ref), (∃ b, zCheckSyndrome (p b) ≠ 0) → φ p s = 0)
    (u v : AccusedLabels) (h : u ≠ v) (r s : Ref) :
    accusedDensity i φ u v r s = 0 := by
  unfold accusedDensity
  apply Finset.sum_eq_zero
  intro w _
  let a := (accusedSplit i).symm (u, w)
  let b := (accusedSplit i).symm (v, w)
  have hb0 : ∃ k, u k ≠ v k := by
    by_contra! hn
    exact h (funext hn)
  obtain ⟨k, hk⟩ := hb0
  let c := selectedZ i
  have hd : a k + b k = Pi.single i (u k + v k) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Pi.add_apply, Pi.single_eq_same]
      change (accusedSplit i).symm (u, w) k i + (accusedSplit i).symm (v, w) k i = _
      rw [cvqcPrivate8_accusedSplit_symm_selected, cvqcPrivate8_accusedSplit_symm_selected]
    · have hjj : j ≠ i := hj
      simp only [Pi.add_apply, Pi.single_eq_of_ne hj]
      change (accusedSplit i).symm (u, w) k j +
        (accusedSplit i).symm (v, w) k j = 0
      rw [cvqcPrivate8_accusedSplit_symm_other i u w k ⟨j, hjj⟩, cvqcPrivate8_accusedSplit_symm_other i v w k ⟨j, hjj⟩]
      have h2 (x : ZMod 2) : x + x = 0 := by decide +revert
      exact h2 _
  have hrecon : zCheckSyndrome (a k) c + zCheckSyndrome (b k) c = u k + v k := by
    change (zCheck c ⬝ᵥ a k) + (zCheck c ⬝ᵥ b k) = _
    rw [← dotProduct_add, hd]
    exact (singleCoordinateSyndrome i (u k + v k) 0).1 c |>.trans (by
      rw [(selectedZ_correct i).1, one_mul])
  by_cases ha : zCheckSyndrome (a k) = 0
  · by_cases hb : zCheckSyndrome (b k) = 0
    · have ha0 := congrFun ha c
      have hb0 := congrFun hb c
      change zCheckSyndrome (a k) c = 0 at ha0
      change zCheckSyndrome (b k) c = 0 at hb0
      rw [ha0, hb0, add_zero] at hrecon
      have hz (p q : ZMod 2) : p + q = 0 → p = q := by decide +revert
      exact (hk (hz _ _ hrecon.symm)).elim
    · have hs := hZ b s ⟨k, hb⟩
      change φ a r * star (φ b s) = 0
      simp [hs]
  · have hr := hZ a r ⟨k, ha⟩
    change φ a r * star (φ b s) = 0
    simp [hr]

private theorem cvqcPrivate8_xCheckShift_single (i : Fin 14) (z : ZMod 2) :
    xCheckShift (Pi.single (selectedX i) z) i = z := by
  simp [xCheckShift, Pi.single_apply, ite_mul, (selectedX_correct i).1]

/-- The diagonal of the selected-coordinate marginal is uniform. Shifting each block
by an appropriate visible X check gives a bijection on the discarded rest labels. -/
theorem accusedDensity_diag_eq {Ref : Type*} (i : Fin 14) (φ : OuterBlockLabels → Ref → ℂ)
    (hX : ∀ p (x : Fin 3 → Check) r, φ (fun k => p k + xCheckShift (x k)) r = φ p r)
    (u v : AccusedLabels) (r s : Ref) :
    accusedDensity i φ u u r s = accusedDensity i φ v v r s := by
  let x (k : Fin 3) : Check := Pi.single (selectedX i) (u k + v k)
  let shift (k : Fin 3) (j : {j : Fin 14 // j ≠ i}) := xCheckShift (x k) j
  let e := Equiv.addRight shift
  unfold accusedDensity
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro w _
  have he : (accusedSplit i).symm (v, e w) =
      (fun k => ((accusedSplit i).symm (u, w) k) + xCheckShift (x k)) := by
    funext k j
    by_cases hj : j = i
    · subst j
      change (accusedSplit i).symm (v, e w) k i =
        (accusedSplit i).symm (u, w) k i + xCheckShift (Pi.single (selectedX i) (u k + v k)) i
      rw [cvqcPrivate8_accusedSplit_symm_selected, cvqcPrivate8_accusedSplit_symm_selected, cvqcPrivate8_xCheckShift_single]
      have h (a b : ZMod 2) : b = a + (a + b) := by decide +revert
      exact h _ _
    · change (accusedSplit i).symm (v, e w) k j =
        (accusedSplit i).symm (u, w) k j + xCheckShift (x k) j
      rw [cvqcPrivate8_accusedSplit_symm_other i v (e w) k ⟨j, hj⟩, cvqcPrivate8_accusedSplit_symm_other i u w k ⟨j, hj⟩]
      rfl
  change _ = φ ((accusedSplit i).symm (v, e w)) r * star (φ ((accusedSplit i).symm (v, e w)) s)
  rw [he, hX, hX]

/-- Every selected coordinate triple is maximally mixed and uncorrelated with the
reference, even for encoded inputs entangled among the three outer blocks. -/
theorem accusedDensity_maximallyMixed {Ref : Type*} (i : Fin 14) (φ : OuterBlockLabels → Ref → ℂ)
    (hX : ∀ p (x : Fin 3 → Check) r, φ (fun k => p k + xCheckShift (x k)) r = φ p r)
    (hZ : ∀ p (s : Ref), (∃ b, zCheckSyndrome (p b) ≠ 0) → φ p s = 0)
    (u v : AccusedLabels) (r s : Ref) :
    accusedDensity i φ u v r s =
      if u = v then (8 : ℂ)⁻¹ * referenceDensity φ r s else 0 := by
  by_cases hu : u = v
  · subst v
    rw [if_pos rfl]
    have hm : referenceDensity φ r s = (8 : ℂ) * accusedDensity i φ u u r s := by
      unfold referenceDensity
      rw [← Equiv.sum_comp (accusedSplit i).symm, Fintype.sum_prod_type]
      change (∑ v : AccusedLabels, accusedDensity i φ v v r s) = _
      simp_rw [accusedDensity_diag_eq i φ hX _ u r s]
      simp [AccusedLabels, ZMod.card]
    rw [hm]
    ring
  · rw [if_neg hu]
    exact cvqcPrivate8_orthogonalFixedRest i φ hZ u v hu r s

private def cvqcPrivate8_asBlocks {A : Type*} (p : Fin 3 → A) : Blocks A := (p 0, p 1, p 2)

/-- The actual three-block encoding from the transversal proof, using coordinate notation. -/
noncomputable def nativeOuterEncoding {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (p : OuterBlockLabels) (r : Ref) : ℂ :=
  encodeThree ψ (cvqcPrivate8_asBlocks p) r

/-- Each joint outer-code word has zero Z syndrome in all three blocks. -/
theorem nativeOuterEncoding_badZ {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (p : OuterBlockLabels) (r : Ref) (h : ∃ b, zCheckSyndrome (p b) ≠ 0) :
    nativeOuterEncoding ψ p r = 0 := by
  obtain ⟨j, h⟩ := h
  unfold nativeOuterEncoding encodeThree
  apply Finset.sum_eq_zero
  intro l _
  apply Finset.sum_eq_zero
  intro g _
  apply if_neg
  intro he
  have hh : p j = codeword (![l.1, l.2.1, l.2.2] j) (![g.1, g.2.1, g.2.2] j) := by
    fin_cases j
    · exact congrArg Prod.fst he
    · exact congrArg (fun t => t.2.1) he
    · exact congrArg (fun t => t.2.2) he
  apply h
  funext c
  rw [hh]
  exact zCheck_encodeRows c _

/-- The exact joint outer-code amplitudes are invariant under the three
independent rows of X-check translations. -/
theorem nativeOuterEncoding_shiftX {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (p : OuterBlockLabels) (x : Fin 3 → Check) (r : Ref) :
    nativeOuterEncoding ψ (fun k => p k + xCheckShift (x k)) r =
      nativeOuterEncoding ψ p r := by
  unfold nativeOuterEncoding encodeThree
  apply Finset.sum_congr rfl
  intro l _
  let e := Equiv.addRight (cvqcPrivate8_asBlocks x)
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro g _
  let s := cvqcPrivate8_asBlocks (fun j => xCheckShift (x j))
  change
      (if cvqcPrivate8_asBlocks p + s = (codeword l.1 (g.1 + x 0), codeword l.2.1 (g.2.1 + x 1),
        codeword l.2.2 (g.2.2 + x 2)) then _ else 0) =
      (if cvqcPrivate8_asBlocks p = (codeword l.1 g.1, codeword l.2.1 g.2.1, codeword l.2.2 g.2.2) then _ else 0)
  have h : (codeword l.1 (g.1 + x 0), codeword l.2.1 (g.2.1 + x 1), codeword l.2.2 (g.2.2 + x 2)) =
      (codeword l.1 g.1, codeword l.2.1 g.2.1, codeword l.2.2 g.2.2) + s := by
    rw [codeword_add_xCheckShift, codeword_add_xCheckShift, codeword_add_xCheckShift]
    rfl
  simp only [h, add_right_cancel_iff]

/-- The exact native 14-to-2 outer encoding has the maximally mixed three-qubit marginal
needed in the paper's refinement budget, for any selected coordinate and any reference. -/
theorem nativeOuterEncoding_accusedDensity {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (i : Fin 14) (u v : AccusedLabels) (r s : Ref) :
    accusedDensity i (nativeOuterEncoding ψ) u v r s =
      if u = v then (8 : ℂ)⁻¹ * referenceDensity (nativeOuterEncoding ψ) r s else 0 :=
  accusedDensity_maximallyMixed i (nativeOuterEncoding ψ)
    (nativeOuterEncoding_shiftX ψ) (nativeOuterEncoding_badZ ψ) u v r s

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalDecoderState


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open scoped Matrix Classical

abbrev ZeroAncilla := Fin 9 → ZMod 2

/-- Split the inverse encoder's output into the two data, three plus, and nine zero positions. -/
def decoderLogicals (p : Physical) : Logical := fun i => p (Fin.castAdd 9 (Fin.castAdd 3 i))

def decoderPluses (p : Physical) : Check := fun i => p (Fin.castAdd 9 (Fin.natAdd 2 i))

def decoderZeros (p : Physical) : ZeroAncilla := fun i => p (Fin.natAdd 5 i)

private def cvqcPrivate9_decoderSeed (l : Logical) (g : Check) (z : ZeroAncilla) : Physical :=
  @Fin.addCases 5 9 (fun _ => ZMod 2) (@Fin.addCases 2 3 (fun _ => ZMod 2) l g) z

private theorem cvqcPrivate9_seed_logicals (l : Logical) (g : Check) (z : ZeroAncilla) :
    decoderLogicals (cvqcPrivate9_decoderSeed l g z) = l := by
  funext i
  simp [decoderLogicals, cvqcPrivate9_decoderSeed]

private theorem cvqcPrivate9_seed_pluses (l : Logical) (g : Check) (z : ZeroAncilla) :
    decoderPluses (cvqcPrivate9_decoderSeed l g z) = g := by
  funext i
  simp [decoderPluses, cvqcPrivate9_decoderSeed]

private theorem cvqcPrivate9_seed_zeros (l : Logical) (g : Check) (z : ZeroAncilla) :
    decoderZeros (cvqcPrivate9_decoderSeed l g z) = z := by
  funext i
  simp [decoderZeros, cvqcPrivate9_decoderSeed]

private theorem cvqcPrivate9_seed_split (p : Physical) :
    cvqcPrivate9_decoderSeed (decoderLogicals p) (decoderPluses p) (decoderZeros p) = p := by
  funext i
  refine Fin.addCases (motive := fun j : Fin (5 + 9) =>
    cvqcPrivate9_decoderSeed (decoderLogicals p) (decoderPluses p) (decoderZeros p) j = p j) ?_ ?_ i
  · intro j
    refine Fin.addCases (motive := fun k : Fin (2 + 3) =>
      cvqcPrivate9_decoderSeed (decoderLogicals p) (decoderPluses p) (decoderZeros p) (Fin.castAdd 9 k) =
        p (Fin.castAdd 9 k)) ?_ ?_ j <;> intro k <;>
      simp [cvqcPrivate9_decoderSeed, decoderLogicals, decoderPluses]
  · intro j
    simp [cvqcPrivate9_decoderSeed, decoderZeros]

private theorem cvqcPrivate9_codeword_seed (l : Logical) (g : Check) :
    cvqcPrivate9_decoderSeed l g 0 ᵥ* encoderMatrix = codeword l g := by
  funext i
  unfold Matrix.vecMul dotProduct
  change (∑ j : Fin (5 + 9), cvqcPrivate9_decoderSeed l g 0 j * encoderMatrix j i) = _
  rw [Fin.sum_univ_add]
  have he (j : Fin 5) : encoderMatrix (Fin.castAdd 9 j) i = generator j i := by
    exact congrFun (@Fin.addCases_left 5 9 (fun _ => Physical) generator
      (fun r j => if zPivot r = j then 1 else 0) j) i
  simp [cvqcPrivate9_decoderSeed, codeword, encodeRows, he]

private theorem cvqcPrivate9_decoder_matches_codeword (p : Physical) (l : Logical) (g : Check) :
    p ᵥ* encoderMatrix = codeword l g ↔ decoderLogicals p = l ∧ decoderPluses p = g ∧ decoderZeros p = 0 := by
  constructor
  · intro h
    have h' := congrArg (· ᵥ* decoderMatrix) (h.trans (cvqcPrivate9_codeword_seed l g).symm)
    simp only [Matrix.vecMul_vecMul, encoder_mul_decoder, Matrix.vecMul_one] at h'
    rw [h', cvqcPrivate9_seed_logicals, cvqcPrivate9_seed_pluses, cvqcPrivate9_seed_zeros]
    simp
  · rintro ⟨h₁,h₂,h₃⟩
    rw [← cvqcPrivate9_seed_split p, h₁, h₂, h₃, cvqcPrivate9_codeword_seed]

/-- Actual ket pullback of the verified CNOT decoder. It retains the data and returns the
same independent |+> and |0> ancilla states used to prepare the code. -/
theorem decoderPullback_encodeOuterBlock {Ref : Type*} (ψ : Logical → Ref → ℂ)
    (p : Physical) (r : Ref) :
    decoderPullback (encodeOuterBlock ψ) p r =
      if decoderZeros p = 0 then (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) * ψ (decoderLogicals p) r else 0 := by
  unfold decoderPullback encodeOuterBlock
  simp only [cvqcPrivate9_decoder_matches_codeword]
  by_cases hz : decoderZeros p = 0
  · simp only [hz, and_true, if_true]
    have h (l : Logical) (g : Check) :
        (if decoderLogicals p = l ∧ decoderPluses p = g then
            (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) * ψ l r else 0) =
          if decoderLogicals p = l then
            if decoderPluses p = g then (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) * ψ l r else 0
          else 0 := by
      by_cases hl : decoderLogicals p = l <;> by_cases hg : decoderPluses p = g <;> simp [hl,hg]
    simp only [h, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · simp [hz]

private def cvqcPrivate9_blockwise {A B : Type*} (f : A → B) (p : Blocks A) : Blocks B :=
  (f p.1, f p.2.1, f p.2.2)

/-- The verified CNOT decoder acts on all three encoded blocks, including arbitrary
logical entanglement. Its three sets of syndrome-free ancillas are independent. -/
theorem decoderPullback_encodeThree {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (p : Blocks Physical) (r : Ref) :
    encodeThree ψ (cvqcPrivate9_blockwise (· ᵥ* encoderMatrix) p) r =
      if cvqcPrivate9_blockwise decoderZeros p = 0 then
        ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) * ψ (cvqcPrivate9_blockwise decoderLogicals p) r else 0 := by
  have h (l : Blocks Logical) (g : Blocks Check) :
      cvqcPrivate9_blockwise (· ᵥ* encoderMatrix) p =
          (codeword l.1 g.1, codeword l.2.1 g.2.1, codeword l.2.2 g.2.2) ↔
        cvqcPrivate9_blockwise decoderLogicals p = l ∧ cvqcPrivate9_blockwise decoderPluses p = g ∧ cvqcPrivate9_blockwise decoderZeros p = 0 := by
    rcases p with ⟨a,b,c⟩
    rcases l with ⟨x,y,z⟩
    rcases g with ⟨d,e,f⟩
    have h0 : (0 : Blocks ZeroAncilla) = (0,0,0) := rfl
    simp only [h0, cvqcPrivate9_blockwise, Prod.mk.injEq, cvqcPrivate9_decoder_matches_codeword]
    tauto
  unfold encodeThree
  simp only [h]
  by_cases hz : cvqcPrivate9_blockwise decoderZeros p = 0
  · simp only [hz, and_true, if_true]
    have h' (l : Blocks Logical) (g : Blocks Check) :
        (if cvqcPrivate9_blockwise decoderLogicals p = l ∧ cvqcPrivate9_blockwise decoderPluses p = g then
            ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) * ψ l r else 0) =
          if cvqcPrivate9_blockwise decoderLogicals p = l then
            if cvqcPrivate9_blockwise decoderPluses p = g then ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) * ψ l r else 0
          else 0 := by
      by_cases hl : cvqcPrivate9_blockwise decoderLogicals p = l <;> by_cases hg : cvqcPrivate9_blockwise decoderPluses p = g <;> simp [hl,hg]
    simp only [h', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · simp [hz]


/-- The literal transversal CCZ and CNOT decoder yield the two logical CCZ actions,
with the original independent preparation ancillas and arbitrary untouched reference. -/
theorem decodeAfterTransversalCCZ {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (p : Blocks Physical) (r : Ref) :
    let x := cvqcPrivate9_blockwise (· ᵥ* encoderMatrix) p
    PauliBinary.sign (parity x.1 x.2.1 x.2.2) * encodeThree ψ x r =
      if cvqcPrivate9_blockwise decoderZeros p = 0 then
        ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) *
          (PauliBinary.sign (parity (decoderLogicals p.1) (decoderLogicals p.2.1) (decoderLogicals p.2.2)) *
            ψ (cvqcPrivate9_blockwise decoderLogicals p) r)
      else 0 := by
  dsimp only
  rw [transversal_ccz_encodeThree]
  exact decoderPullback_encodeThree _ _ _

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPhysicalBellReplay


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Classical

private theorem cvqcPrivate10_bellWord_add_self {v : ℕ} (x : Report v) : x + x = 0 :=
  funext fun i => (by decide : ∀ a : ZMod 2, a + a = 0) (x i)

/-- Apply the original independent physical pads and common secret permutation
on a collection of Bell inputs, retaining all input coherences. -/
noncomputable def encryptBellPackets {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (a : Fin n → BellRecord v) (r : Ref) : ℂ :=
  (∏ i, PauliBinary.sign ((p i).z ⬝ᵥ ((a i).1 + (p i).x) + (q i).z ⬝ᵥ ((a i).2 + (q i).x))) *
    ψ (fun i => (rawZIndex π (p i) (a i).1, rawZIndex π (q i) (a i).2)) r

/-- The physical pad action agrees with the encoder on its native Steane
and trap packets, including entangled logical inputs and output endpoints. -/
theorem encryptBellPackets_encode {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ) :
    encryptBellPackets v n π p q
      (encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ) =
      encodeBellPairs v n π p q ψ := by
  funext a r
  unfold encryptBellPackets encodeBellPairs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro labels _
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg (· * ψ labels r)
  apply Finset.prod_congr rfl
  intro i _
  simp only [encodedPairKernel, zero_dotProduct, add_zero, sign_zero, one_mul]
  have h (a : Report v) : rawZIndex (Equiv.refl _) ⟨0,0⟩ a = a := by
    simp [rawZIndex]
  simp only [h]

/-- Original raw Bell reports oriented by the post-CNOT pads and trap permutation. -/
def orientBellReports {v n : ℕ} (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v) : Fin n → BellRecord v :=
  fun i => let k := cnotPadUpdate (p i) (q i)
    (rawXIndex π k.1 (raw i).1, rawZIndex π k.2 (raw i).2)

/-- The X-read phase from reindexing the translated computational word.
The extra independent Z-read phase appears unchanged on both sides. -/
theorem bellFourierPhase_move (D : ℂ) (a x z c : ZMod 2) :
    (D * PauliBinary.sign a) * PauliBinary.sign (z + c) =
      (PauliBinary.sign x * PauliBinary.sign c) * (D * PauliBinary.sign (a + x + z)) := by
  have hzero : x + x = 0 := (by decide : ∀ a : ZMod 2, a + a = 0) x
  have he : a + (z + c) = x + (c + (a + x + z)) := by
    calc
      _ = a + (z + c) + (x + x) := by rw [hzero, add_zero]
      _ = _ := by abel
  calc
    _ = D * PauliBinary.sign (a + (z + c)) := by simp only [PauliBinary.sign_add, mul_assoc]
    _ = D * PauliBinary.sign (x + (c + (a + x + z))) := by rw [he]
    _ = _ := by simp only [PauliBinary.sign_add]; ring

/-- Moving all the original pads to the physical Bell read cut changes the
retained amplitude by one input-independent sign, even for entangled input. -/
theorem measureRawPairs_orientedPads {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    measureRawPairs v n (encryptBellPackets v n π p q ψ) raw r =
      (∏ i, let k := cnotPadUpdate (p i) (q i)
        PauliBinary.sign ((raw i).1 ⬝ᵥ k.1.x) * PauliBinary.sign (k.2.z ⬝ᵥ ((raw i).2 + k.2.x))) *
      measureRawPairs v n ψ (orientBellReports π p q raw) r := by
  let P i := (cnotPadUpdate (p i) (q i)).1
  let Q i := (cnotPadUpdate (p i) (q i)).2
  let E : (Fin n → Report v) ≃ (Fin n → Report v) :=
    Equiv.piCongrRight (fun i => unpadEquiv π (P i).x)
  let s i := PauliBinary.sign ((raw i).1 ⬝ᵥ (P i).x) * PauliBinary.sign ((Q i).z ⬝ᵥ ((raw i).2 + (Q i).x))
  let w := orientBellReports π p q raw
  let D : ℂ := plusTrapScale (Positions v)
  change (∑ a : Fin n → Report v,
    (∏ i, D * PauliBinary.sign ((raw i).1 ⬝ᵥ a i)) *
      encryptBellPackets v n π p q ψ (fun i => (a i, (raw i).2 + a i)) r) =
      (∏ i, s i) * (∑ a : Fin n → Report v,
        (∏ i, D * PauliBinary.sign ((w i).1 ⬝ᵥ a i)) * ψ (fun i => (a i, (w i).2 + a i)) r)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv E _ _ fun a => ?_
  change (∏ i, D * PauliBinary.sign ((raw i).1 ⬝ᵥ a i)) *
      ((∏ i, PauliBinary.sign ((p i).z ⬝ᵥ (a i + (p i).x) + (q i).z ⬝ᵥ (((raw i).2 + a i) + (q i).x))) *
        ψ (fun i => (rawZIndex π (p i) (a i), rawZIndex π (q i) ((raw i).2 + a i))) r) =
    (∏ i, s i) * ((∏ i, D * PauliBinary.sign ((w i).1 ⬝ᵥ E a i)) *
      ψ (fun i => (E a i, (w i).2 + E a i)) r)
  rw [← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have second (i : Fin n) : ((raw i).2 + (Q i).x) + (a i + (P i).x) =
      ((raw i).2 + a i) + (q i).x := by
    change ((raw i).2 + ((q i).x + (p i).x)) + (a i + (p i).x) = _
    calc
      _ = (((raw i).2 + a i) + (q i).x) + ((p i).x + (p i).x) := by abel
      _ = _ := by rw [cvqcPrivate10_bellWord_add_self, add_zero]
  have hword : (fun i => (rawZIndex π (p i) (a i), rawZIndex π (q i) ((raw i).2 + a i))) =
      (fun i => (E a i, (w i).2 + E a i)) := by
    funext i
    apply Prod.ext
    · rfl
    · change (((raw i).2 + a i) + (q i).x) ∘ π =
        (((raw i).2 + (Q i).x) + (a i + (P i).x)) ∘ π
      rw [second]
  rw [hword]
  apply congrArg (· * ψ (fun i => (E a i, (w i).2 + E a i)) r)
  apply Finset.prod_congr rfl
  intro i _
  have hdot : (w i).1 ⬝ᵥ E a i = ((raw i).1 + (P i).z) ⬝ᵥ (a i + (P i).x) := by
    exact Equiv.sum_comp π (fun j => ((raw i).1 + (P i).z) j * (a i + (P i).x) j)
  have update : (p i).z ⬝ᵥ (a i + (p i).x) + (q i).z ⬝ᵥ (((raw i).2 + a i) + (q i).x) =
      (P i).z ⬝ᵥ (a i + (P i).x) + (Q i).z ⬝ᵥ ((raw i).2 + (Q i).x) := by
    rw [← second i]
    change (p i).z ⬝ᵥ (a i + (p i).x) +
        (q i).z ⬝ᵥ (((raw i).2 + (Q i).x) + (a i + (p i).x)) =
      ((p i).z + (q i).z) ⬝ᵥ (a i + (p i).x) + (q i).z ⬝ᵥ ((raw i).2 + (Q i).x)
    simp only [dotProduct_add, add_dotProduct]
    abel
  rw [update, hdot]
  let a₀ := (raw i).1 ⬝ᵥ a i
  let x := (raw i).1 ⬝ᵥ (P i).x
  let z := (P i).z ⬝ᵥ (a i + (P i).x)
  let c := (Q i).z ⬝ᵥ ((raw i).2 + (Q i).x)
  let native := ((raw i).1 + (P i).z) ⬝ᵥ (a i + (P i).x)
  have hnative : native = a₀ + x + z := by
    dsimp only [native, a₀, x, z]
    rw [add_dotProduct, dotProduct_add (raw i).1]
  change (D * PauliBinary.sign a₀) * PauliBinary.sign (z + c) =
    (PauliBinary.sign x * PauliBinary.sign c) * (D * PauliBinary.sign native)
  rw [hnative]
  exact bellFourierPhase_move D a₀ x z c

private abbrev cvqcPrivate10_BellReadWord (v n : ℕ) := Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

/-- The compiler decodes the same unpadded report at every Bell endpoint. -/
theorem physicalBellWordPad_orient (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v) :
    (fun i : Fin n =>
      let r := (packBellWords v n).symm (packBellWords v n raw + (physicalBellWordPad v n p q).1) i
      (r.1 ∘ π, r.2 ∘ π)) = orientBellReports π p q raw := by
  let k i := useBellMeasuredPad v
    ((padComponents (Positions v)).symm (p i), (padComponents (Positions v)).symm (q i))
  change (fun i : Fin n =>
    let r := (packBellWords v n).symm
      (packBellWords v n raw + packBellWords v n (fun i => ((k i).1.1, (k i).2.1))) i
    (r.1 ∘ π, r.2 ∘ π)) = _
  rw [← packBellWords_add, Equiv.symm_apply_apply]
  funext i
  have h := useBellMeasuredPad_flips v ((padComponents (Positions v)).symm (p i))
    ((padComponents (Positions v)).symm (q i))
  simp only [Equiv.apply_symm_apply] at h
  exact Prod.ext (congrArg (fun x : Report v => ((raw i).1 + x) ∘ π) h.1)
    (congrArg (fun x : Report v => ((raw i).2 + x) ∘ π) h.2)

/-- The identity Bell cut reads the same rows as the physical CNOT followed
by the separate X/Z rotations, in their oriented report coordinates. -/
theorem physicalBellUseRound_identity_amplitude {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (raw : Fin n → BellRecord v) (decoded : Fin n → BellLabel)
    (p q : Fin n → Pad (Positions v)) (ψ : C → ℂ) (b : A) :
    let M : Matrix (cvqcPrivate10_BellReadWord v n × A) (cvqcPrivate10_BellReadWord v n × A) ℂ := 1
    let a := physicalBellUseRound v n π P M raw decoded
    let k := physicalBellWordPad v n p q
    let y := a.raw + k.1
    ((retainedPaddedBranch M y k * a.prepare) *ᵥ ψ) b =
      PauliBinary.sign (k.2 ⬝ᵥ y) *
        measureRawPairs v n (fun x s => (P *ᵥ ψ) (x,s)) (orientBellReports π p q raw) b := by
  dsimp only
  let k := physicalBellWordPad v n p q
  let y := packBellWords v n raw + k.1
  let Q := preparePhysicalBellRead v n π P
  change ((retainedPaddedBranch (1 : Matrix (cvqcPrivate10_BellReadWord v n × A) (cvqcPrivate10_BellReadWord v n × A) ℂ)
    y k * Q) *ᵥ ψ) b = PauliBinary.sign (k.2 ⬝ᵥ y) * _
  rw [← Matrix.mulVec_mulVec]
  have h (x : cvqcPrivate10_BellReadWord v n × A) : (y + k.1,b) = (x.1 + k.1,x.2) ↔ (y,b) = x := by
    simp only [Prod.ext_iff, add_right_cancel_iff]
  simp only [Matrix.mulVec, dotProduct, retainedPaddedBranch, Matrix.of_apply, Matrix.one_apply, h,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  have he := preparePhysicalBellRead_apply v n π P ψ
    (packBellWords v n raw + (physicalBellWordPad v n p q).1) b
  rw [physicalBellWordPad_orient v n π p q raw] at he
  exact he

/-- Binary Pauli signs have unit squared magnitude. -/
theorem bellPhase_unit (x : ZMod 2) :
    PauliBinary.sign x * star (PauliBinary.sign x) = 1 := by
  have h : x = 0 ∨ x = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x
  rcases h with rfl | rfl <;> simp

/-- The computational-coordinate Bell cut retains precisely the fixed original
raw quantum instrument, including acceptance and all surviving cross terms. -/
theorem physicalBellUseRound_identity_dyad {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (raw : Fin n → BellRecord v) (decoded : Fin n → BellLabel)
    (p q : Fin n → Pad (Positions v)) (ψ χ : C → ℂ) :
    let M : Matrix (cvqcPrivate10_BellReadWord v n × A) (cvqcPrivate10_BellReadWord v n × A) ℂ := 1
    let a := physicalBellUseRound v n π P M raw decoded
    acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw (physicalBellWordPad v n p q)
      (Matrix.vecMulVec ψ (star χ)) =
      if decodeBellPairs v n π p q raw = some decoded then
        let f (u : C → ℂ) (b : A) := measureRawPairs v n
          (encryptBellPackets v n π p q (fun x s => (P *ᵥ u) (x,s))) raw b
        Matrix.vecMulVec (f ψ) (star (f χ))
      else 0 := by
  dsimp only
  let M : Matrix (cvqcPrivate10_BellReadWord v n × A) (cvqcPrivate10_BellReadWord v n × A) ℂ := 1
  let a := physicalBellUseRound v n π P M raw decoded
  let k := physicalBellWordPad v n p q
  let y := packBellWords v n raw + k.1
  let F (u : C → ℂ) (b : A) := measureRawPairs v n
    (encryptBellPackets v n π p q (fun x s => (P *ᵥ u) (x,s))) raw b
  have ha : a.raw + k.1 ∈ a.accept a.raw ↔ decodeBellPairs v n π p q raw = some decoded :=
    physicalBellWordPad_accept v n π p q raw decoded
  change acceptingPhysicalRoundAt a.prepare (keepMeasuredWord M) a.accept a.raw k
    (Matrix.vecMulVec ψ (star χ)) =
      if decodeBellPairs v n π p q raw = some decoded then Matrix.vecMulVec (F ψ) (star (F χ)) else 0
  rw [acceptingPhysicalRoundAt_keepMeasuredWord]
  by_cases h : decodeBellPairs v n π p q raw = some decoded
  · rw [if_pos (ha.2 h), if_pos h]
    let K := retainedPaddedBranch M y k * a.prepare
    change K * Matrix.vecMulVec ψ (star χ) * Kᴴ = Matrix.vecMulVec (F ψ) (star (F χ))
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    let G (u : C → ℂ) (b : A) := measureRawPairs v n (fun x s => (P *ᵥ u) (x,s))
      (orientBellReports π p q raw) b
    let s := PauliBinary.sign (k.2 ⬝ᵥ y)
    let t := ∏ i, let k := cnotPadUpdate (p i) (q i)
      PauliBinary.sign ((raw i).1 ⬝ᵥ k.1.x) * PauliBinary.sign (k.2.z ⬝ᵥ ((raw i).2 + k.2.x))
    have hK (u : C → ℂ) (b : A) : (K *ᵥ u) b = s * G u b :=
      physicalBellUseRound_identity_amplitude v n π P raw decoded p q u b
    have hF (u : C → ℂ) (b : A) : F u b = t * G u b :=
      measureRawPairs_orientedPads v n π p q (fun x s => (P *ᵥ u) (x,s)) raw b
    have hs : s * star s = 1 := bellPhase_unit _
    have ht : t * star t = 1 := by
      dsimp only [t]
      rw [star_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      rw [star_mul, show ∀ a b : ℂ, a * b * (star b * star a) = (a * star a) * (b * star b) by
        intros; ring, bellPhase_unit, bellPhase_unit, one_mul]
    ext b d
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, hK, hF, star_mul]
    simp only [show ∀ a b c : ℂ, a * b * (star c * star a) = (a * star a) * (b * star c) by
      intros; ring, hs, ht, one_mul]
  · rw [if_neg (fun h' => h (ha.1 h')), if_neg h]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPhysicalBellPauliHistory


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Classical

/-- A fixed physical Pauli after each transversal CNOT flips the raw X report
by its Z word and the raw Z report by its X word. -/
def shiftBellFaultReports {v n : ℕ} (e f : Fin n → Pad (Positions v))
    (raw : Fin n → BellRecord v) : Fin n → BellRecord v :=
  raw + fun i => ((e i).z, (f i).x)

/-- Apply the actual transversal Bell circuit with a fixed physical Pauli to
arbitrary incoming physical packets, including states outside the code. -/
noncomputable def attackedPhysicalBellPackets {Ref : Type*} (v n : ℕ)
    (e f : Fin n → Pad (Positions v)) (φ : (Fin n → BellRecord v) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (r : Ref) : ℂ :=
  (bellReadMatrix v n e f *ᵥ (φ · r)) raw

theorem attackedPhysicalBellPackets_encoded {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q e f : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    attackedPhysicalBellPackets v n e f (encodeBellPairs v n π p q ψ) raw r =
      attackedBellPairs v n π p q e f ψ raw r := by
  unfold attackedPhysicalBellPackets
  have h : (encodeBellPairs v n π p q ψ · r) = bellPacketMatrix v n π p q *ᵥ (ψ · r) :=
    (funext fun a => bellPacketMatrix_apply v n π p q ψ a r).symm
  rw [h, Matrix.mulVec_mulVec]
  exact bellReadMatrix_mul_bellPacketMatrix v n π p q e f ψ raw r

/-- Exact branch covariance of the physical Bell preparation and measurement
with a fixed post-CNOT Pauli history and all original keys retained. -/
theorem attackedPhysicalBellPackets_shiftReports {Ref : Type*} (v n : ℕ)
    (e f : Fin n → Pad (Positions v))
    (φ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    attackedPhysicalBellPackets v n e f φ raw r =
      (∏ i, PauliBinary.sign ((raw i).1 ⬝ᵥ (e i).x) *
        PauliBinary.sign ((f i).z ⬝ᵥ ((raw i).2 + (f i).x))) *
      measureRawPairs v n φ (shiftBellFaultReports e f raw) r := by
  rw [attackedPhysicalBellPackets, bellReadMatrix_apply]
  let E : (Fin n → Report v) ≃ (Fin n → Report v) :=
    Equiv.piCongrRight (fun i => unpadEquiv (Equiv.refl _) (e i).x)
  let D : ℂ := plusTrapScale (Positions v)
  let s i := PauliBinary.sign ((raw i).1 ⬝ᵥ (e i).x) *
    PauliBinary.sign ((f i).z ⬝ᵥ ((raw i).2 + (f i).x))
  change (∑ a : Fin n → Report v,
      (∏ i, D * PauliBinary.sign ((raw i).1 ⬝ᵥ a i) *
        PauliBinary.sign ((e i).z ⬝ᵥ (a i + (e i).x) + (f i).z ⬝ᵥ ((raw i).2 + (f i).x))) *
        φ (fun i => (a i + (e i).x, ((raw i).2 + (f i).x) + (a i + (e i).x))) r) =
    (∏ i, s i) * (∑ a : Fin n → Report v,
      (∏ i, D * PauliBinary.sign (((raw i).1 + (e i).z) ⬝ᵥ a i)) *
        φ (fun i => (a i, ((raw i).2 + (f i).x) + a i)) r)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv E _ _ fun a => ?_
  change (∏ i, D * PauliBinary.sign ((raw i).1 ⬝ᵥ a i) *
        PauliBinary.sign ((e i).z ⬝ᵥ (a i + (e i).x) + (f i).z ⬝ᵥ ((raw i).2 + (f i).x))) *
        φ (fun i => (a i + (e i).x, ((raw i).2 + (f i).x) + (a i + (e i).x))) r =
    (∏ i, s i) * ((∏ i, D * PauliBinary.sign (((raw i).1 + (e i).z) ⬝ᵥ (a i + (e i).x))) *
      φ (fun i => (a i + (e i).x, ((raw i).2 + (f i).x) + (a i + (e i).x))) r)
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg (· * φ (fun i => (a i + (e i).x, ((raw i).2 + (f i).x) + (a i + (e i).x))) r)
  apply Finset.prod_congr rfl
  intro i _
  let a₀ := (raw i).1 ⬝ᵥ a i
  let x := (raw i).1 ⬝ᵥ (e i).x
  let z := (e i).z ⬝ᵥ (a i + (e i).x)
  let c := (f i).z ⬝ᵥ ((raw i).2 + (f i).x)
  let native := ((raw i).1 + (e i).z) ⬝ᵥ (a i + (e i).x)
  have hnative : native = a₀ + x + z := by
    dsimp only [native, a₀, x, z]
    rw [add_dotProduct, dotProduct_add (raw i).1]
  change (D * PauliBinary.sign a₀) * PauliBinary.sign (z + c) =
    (PauliBinary.sign x * PauliBinary.sign c) * (D * PauliBinary.sign native)
  rw [hnative]
  exact bellFourierPhase_move D a₀ x z c

/-- Exact branch covariance of the physical Bell preparation and measurement
with a fixed post-CNOT Pauli history and all original keys retained. -/
theorem attackedBellPairs_shiftReports {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q e f : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    attackedBellPairs v n π p q e f ψ raw r =
      (∏ i, PauliBinary.sign ((raw i).1 ⬝ᵥ (e i).x) *
        PauliBinary.sign ((f i).z ⬝ᵥ ((raw i).2 + (f i).x))) *
      measureRawPairs v n (encodeBellPairs v n π p q ψ) (shiftBellFaultReports e f raw) r := by
  rw [← attackedPhysicalBellPackets_encoded, attackedPhysicalBellPackets_shiftReports]

/-- Pack the post-CNOT Paulis in the computational basis used by the
physical Bell cut, including the Fourier swap on its first endpoint. -/
def bellFaultWord (v n : ℕ) (e f : Fin n → Pad (Positions v)) :=
  (packBellWords v n (fun i => ((e i).z, (f i).x)),
   packBellWords v n (fun i => ((e i).x, (f i).z)))

/-- The physical post-CNOT Pauli table indexes the computational Pauli
expansion bijectively, including the signs discarded from report values. -/
def bellFaultWordEquiv (v n : ℕ) :
    ((Fin n → Pad (Positions v)) × (Fin n → Pad (Positions v))) ≃
      ((Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2) ×
        (Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2)) where
  toFun k := bellFaultWord v n k.1 k.2
  invFun w :=
    let x := (packBellWords v n).symm w.1
    let z := (packBellWords v n).symm w.2
    (fun i => ⟨(z i).1, (x i).1⟩, fun i => ⟨(x i).2, (z i).2⟩)
  left_inv k := by
    rcases k with ⟨e,f⟩
    simp only [bellFaultWord, Equiv.symm_apply_apply]
  right_inv w := by
    apply Prod.ext
    · change packBellWords v n (fun i => (((packBellWords v n).symm w.1 i).1,
        ((packBellWords v n).symm w.1 i).2)) = w.1
      simpa only [Prod.eta] using (packBellWords v n).apply_symm_apply w.1
    · change packBellWords v n (fun i => (((packBellWords v n).symm w.2 i).1,
        ((packBellWords v n).symm w.2 i).2)) = w.2
      simpa only [Prod.eta] using (packBellWords v n).apply_symm_apply w.2

/-- A fixed term of the measured Pauli expansion keeps the original
report coordinate and applies the same output residual to all amplitudes of
the corresponding shifted physical Bell readout. -/
theorem physicalBellRead_decodedPauli_amplitude {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (p q e f : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v)
    (R : Matrix B A ℂ) (ψ : C → ℂ) (b : B) :
    let y := packBellWords v n raw + (physicalBellWordPad v n p q).1
    let fault := bellFaultWord v n e f
    ((retainedDecodedPauliBranch (fun _ => R) y fault * preparePhysicalBellRead v n π P) *ᵥ ψ) b =
      PauliBinary.sign (fault.2 ⬝ᵥ (y + fault.1)) *
        (R *ᵥ (fun a => measureRawPairs v n (fun x s => (P *ᵥ ψ) (x,s))
          (orientBellReports π p q (shiftBellFaultReports e f raw)) a)) b := by
  dsimp only
  let y := packBellWords v n raw + (physicalBellWordPad v n p q).1
  let fault := bellFaultWord v n e f
  let a := y + fault.1
  let V := preparePhysicalBellRead v n π P *ᵥ ψ
  change ((retainedDecodedPauliBranch (fun _ => R) y fault * preparePhysicalBellRead v n π P) *ᵥ ψ) b = _
  rw [← Matrix.mulVec_mulVec]
  have hcoord : a = packBellWords v n (shiftBellFaultReports e f raw) + (physicalBellWordPad v n p q).1 := by
    unfold a y fault bellFaultWord shiftBellFaultReports
    rw [packBellWords_add]
    abel
  have hRead (s : A) : V (a,s) = measureRawPairs v n (fun x s => (P *ᵥ ψ) (x,s))
      (orientBellReports π p q (shiftBellFaultReports e f raw)) s := by
    unfold V
    rw [hcoord, preparePhysicalBellRead_apply, physicalBellWordPad_orient]
  simp only [Matrix.mulVec, dotProduct, retainedDecodedPauliBranch, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change (PauliBinary.sign (fault.2 ⬝ᵥ a) * R b s) * V (a,s) = _
  rw [hRead, mul_assoc]
  rfl

private theorem cvqcPrivate11_bellPhase_pairProduct_unit {I : Type*} [Fintype I] (x z : I → ZMod 2) :
    (∏ i, PauliBinary.sign (x i) * PauliBinary.sign (z i)) *
      star (∏ i, PauliBinary.sign (x i) * PauliBinary.sign (z i)) = 1 := by
  rw [star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rw [star_mul, show ∀ a b : ℂ, a * b * (star b * star a) = (a * star a) * (b * star b) by
    intros; ring, bellPhase_unit, bellPhase_unit, one_mul]

private theorem cvqcPrivate11_bellMulVec_scale {A B : Type*} [Fintype A]
    (R : Matrix B A ℂ) (s : ℂ) (f : A → ℂ) (b : B) :
    (R *ᵥ (fun x => s * f x)) b = s * (R *ᵥ f) b := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- A fixed term of the measured Pauli expansion acts by the literal physical
Bell circuit with that Pauli, even on arbitrary malformed input packets. Both
halves of the density retain the same arbitrary surviving residual. -/
theorem physicalBellRead_decodedPauli_packets {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (p q e f : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v)
    (R : Matrix B A ℂ) (ψ χ : C → ℂ) :
    let y := packBellWords v n raw + (physicalBellWordPad v n p q).1
    let fault := bellFaultWord v n e f
    let K := retainedDecodedPauliBranch (fun _ => R) y fault * preparePhysicalBellRead v n π P
    let F (u : C → ℂ) := R *ᵥ attackedPhysicalBellPackets v n e f
      (encryptBellPackets v n π p q (fun x a => (P *ᵥ u) (x,a))) raw
    K * Matrix.vecMulVec ψ (star χ) * Kᴴ = Matrix.vecMulVec (F ψ) (star (F χ)) := by
  dsimp only
  let y := packBellWords v n raw + (physicalBellWordPad v n p q).1
  let fault := bellFaultWord v n e f
  let K := retainedDecodedPauliBranch (fun _ => R) y fault * preparePhysicalBellRead v n π P
  let F (u : C → ℂ) := R *ᵥ attackedPhysicalBellPackets v n e f
    (encryptBellPackets v n π p q (fun x a => (P *ᵥ u) (x,a))) raw
  let shifted := shiftBellFaultReports e f raw
  let Q (u : C → ℂ) := measureRawPairs v n (fun x a => (P *ᵥ u) (x,a)) (orientBellReports π p q shifted)
  let s := PauliBinary.sign (fault.2 ⬝ᵥ (y + fault.1))
  let t := ∏ i, PauliBinary.sign ((raw i).1 ⬝ᵥ (e i).x) *
    PauliBinary.sign ((f i).z ⬝ᵥ ((raw i).2 + (f i).x))
  let k i := cnotPadUpdate (p i) (q i)
  let w := ∏ i, PauliBinary.sign ((shifted i).1 ⬝ᵥ (k i).1.x) *
    PauliBinary.sign ((k i).2.z ⬝ᵥ ((shifted i).2 + (k i).2.x))
  have hK (u : C → ℂ) (b : B) : (K *ᵥ u) b = s * (R *ᵥ Q u) b :=
    physicalBellRead_decodedPauli_amplitude v n π P p q e f raw R u b
  have hF (u : C → ℂ) (b : B) : F u b = (t * w) * (R *ᵥ Q u) b := by
    have hLogical (a : A) : attackedPhysicalBellPackets v n e f
        (encryptBellPackets v n π p q (fun x a => (P *ᵥ u) (x,a))) raw a = (t * w) * Q u a := by
      rw [attackedPhysicalBellPackets_shiftReports, measureRawPairs_orientedPads]
      change t * (w * Q u a) = _
      rw [mul_assoc]
    unfold F
    rw [funext hLogical, cvqcPrivate11_bellMulVec_scale]
  have hs : s * star s = 1 := bellPhase_unit _
  have ht : t * star t = 1 := cvqcPrivate11_bellPhase_pairProduct_unit _ _
  have hw : w * star w = 1 := cvqcPrivate11_bellPhase_pairProduct_unit _ _
  have htw : (t * w) * star (t * w) = 1 := by
    rw [star_mul, show ∀ a b : ℂ, a * b * (star b * star a) = (a * star a) * (b * star b) by
      intros; ring, ht, hw, one_mul]
  change K * Matrix.vecMulVec ψ (star χ) * Kᴴ = Matrix.vecMulVec (F ψ) (star (F χ))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  ext b d
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, hK, hF]
  rw [show ∀ a b c : ℂ, (a * b) * star (a * c) = (a * star a) * (b * star c) by
    intros; rw [star_mul]; ring, hs,
    show ∀ a b c : ℂ, (a * b) * star (a * c) = (a * star a) * (b * star c) by
      intros; rw [star_mul]; ring, htw, one_mul]

/-- The fixed term of the twirled physical Bell cut is exactly the original
post-CNOT Pauli-history instrument on encoded packets, including all cross
terms. The same arbitrary ciphertext residual is left on the output. -/
theorem physicalBellRead_decodedPauli_dyad {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (p q e f : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v)
    (R : Matrix B A ℂ) (ψ χ : C → ℂ) (η ξ : (Fin n → BellLabel) → A → ℂ)
    (hψ : ∀ x a, (P *ᵥ ψ) (x,a) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) η x a)
    (hχ : ∀ x a, (P *ᵥ χ) (x,a) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ξ x a) :
    let y := packBellWords v n raw + (physicalBellWordPad v n p q).1
    let fault := bellFaultWord v n e f
    let K := retainedDecodedPauliBranch (fun _ => R) y fault * preparePhysicalBellRead v n π P
    let F (u : (Fin n → BellLabel) → A → ℂ) :=
      R *ᵥ (attackedBellPairs v n π p q e f u raw)
    K * Matrix.vecMulVec ψ (star χ) * Kᴴ = Matrix.vecMulVec (F η) (star (F ξ)) := by
  have hψ' : (fun x a => (P *ᵥ ψ) (x,a)) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) η :=
    funext fun x => funext (hψ x)
  have hχ' : (fun x a => (P *ᵥ χ) (x,a)) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ξ :=
    funext fun x => funext (hχ x)
  have h := physicalBellRead_decodedPauli_packets v n π P p q e f raw R ψ χ
  dsimp only at h ⊢
  have hRead (u : (Fin n → BellLabel) → A → ℂ) :
      attackedPhysicalBellPackets v n e f (encodeBellPairs v n π p q u) raw =
        attackedBellPairs v n π p q e f u raw :=
    funext fun a => attackedPhysicalBellPackets_encoded v n π p q e f u raw a
  simpa only [hψ', hχ', encryptBellPackets_encode, hRead] using h

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPhysicalReadAggregation


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate12_ReadWord (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate12_ReadMasks (m : ℕ) := cvqcPrivate12_ReadWord m × cvqcPrivate12_ReadWord m

private theorem cvqcPrivate12_sum_guardedShiftPads {m : ℕ} {T : Type*} [AddCommMonoid T]
    (raw : Fin m → ZMod 2) (S : Finset (Fin m → ZMod 2)) (F : (Fin m → ZMod 2) → T) :
    (∑ k : (Fin m → ZMod 2) × (Fin m → ZMod 2),
      if raw + k.1 ∈ S then F (raw + k.1) else 0) =
      Fintype.card (Fin m → ZMod 2) • ∑ y ∈ S, F y := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ← Finset.smul_sum]
  apply congrArg (Fintype.card (Fin m → ZMod 2) • ·)
  let E := Equiv.addLeft raw
  change (∑ k : Fin m → ZMod 2, (fun y => if y ∈ S then F y else 0) (E k)) = _
  rw [Equiv.sum_comp E (fun y => if y ∈ S then F y else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext y
  simp

private theorem cvqcPrivate12_retainedReadBranch_conjugate {m : ℕ} {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (pre : Matrix ((Fin m → ZMod 2) × A) C ℂ) (R : Matrix B A ℂ)
    (y : Fin m → ZMod 2) (q : (Fin m → ZMod 2) × (Fin m → ZMod 2)) (ρ : Matrix C C ℂ) :
    let K := retainedDecodedPauliBranch (fun _ => R) y q * pre
    let J := measuredWordSlice (A := A) (y + q.1) * pre
    K * ρ * Kᴴ = R * (J * ρ * Jᴴ) * Rᴴ := by
  dsimp only
  let z := y + q.1
  let s := PauliBinary.sign (q.2 ⬝ᵥ z)
  have h : retainedDecodedPauliBranch (fun _ => R) y q = s • (R * measuredWordSlice z) := by
    ext b x
    change (if x.1 = z then PauliBinary.sign (q.2 ⬝ᵥ x.1) * R b x.2 else 0) =
      s * ∑ a : A, R b a * (if x.1 = z ∧ x.2 = a then 1 else 0)
    by_cases hx : x.1 = z
    · simp only [hx, s, if_true, true_and, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    · simp only [hx, if_false, false_and, mul_zero, Finset.sum_const_zero]
  let J := measuredWordSlice (A := A) z * pre
  have hK : retainedDecodedPauliBranch (fun _ => R) y q * pre = s • (R * J) := by
    rw [h, Matrix.smul_mul]
    exact congrArg (s • ·) (Matrix.mul_assoc R (measuredWordSlice z) pre)
  change (retainedDecodedPauliBranch (fun _ => R) y q * pre) * ρ *
    (retainedDecodedPauliBranch (fun _ => R) y q * pre)ᴴ = R * (J * ρ * Jᴴ) * Rᴴ
  rw [hK]
  simp only [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [mul_comm (star s), (show s * star s = 1 from bellPhase_unit _), one_smul]

/-- Collect an exact physical model of each retained Pauli history into the
whole measured twirl. The original keys and the fault labels may use any finite
coordinates bijective with the masks of the computational read word. -/
theorem acceptingTwirlRound_replayOriginalFaults {m : ℕ} {P Q A B C R : Type*}
    [Fintype P] [Fintype Q] [Fintype A] [DecidableEq A] [Fintype C]
    (E : P ≃ cvqcPrivate12_ReadMasks m) (H : Q ≃ cvqcPrivate12_ReadMasks m)
    (a : UseFreshRound C A B R m) (rawWord : cvqcPrivate12_ReadWord m) (Accept : P → Prop) [DecidablePred Accept]
    (ρ : Matrix C C ℂ) (G : P → Q → Matrix B B ℂ)
    (hGuard : ∀ p, Accept p ↔ rawWord + (E p).1 ∈ a.accept a.raw)
    (hG : ∀ p q,
      let K := retainedDecodedPauliBranch (fun _ => retainedPauliResidual a.attack (H q) a.raw)
        (rawWord + (E p).1) (H q) * a.prepare
      G p q = K * ρ * Kᴴ) :
    (∑ p, if Accept p then ∑ q, G p q else 0) =
      (Fintype.card (cvqcPrivate12_ReadWord m) : ℂ) • acceptingTwirlRound a.prepare a.attack a.accept a.raw ρ := by
  let S := a.accept a.raw
  let R₀ (q : cvqcPrivate12_ReadMasks m) := retainedPauliResidual a.attack q a.raw
  let F (q : cvqcPrivate12_ReadMasks m) (y : cvqcPrivate12_ReadWord m) :=
    let K := retainedDecodedPauliBranch (fun _ => R₀ q) y q * a.prepare
    K * ρ * Kᴴ
  have hEach (p : P) :
      (if Accept p then ∑ q, G p q else 0) =
      if rawWord + (E p).1 ∈ S then ∑ q, F q (rawWord + (E p).1) else 0 := by
    by_cases h : Accept p
    · rw [if_pos h, if_pos ((hGuard p).1 h)]
      have hSum : (∑ q, G p q) = ∑ q, F (H q) (rawWord + (E p).1) :=
        Finset.sum_congr rfl (fun q _ => hG p q)
      rw [hSum]
      exact Equiv.sum_comp H (fun q => F q (rawWord + (E p).1))
    · rw [if_neg h, if_neg (fun hs => h ((hGuard p).2 hs))]
  simp only [hEach]
  rw [Equiv.sum_comp E (fun p => if rawWord + p.1 ∈ S then ∑ q, F q (rawWord + p.1) else 0)]
  rw [cvqcPrivate12_sum_guardedShiftPads rawWord S (fun y => ∑ q, F q y), ← Nat.cast_smul_eq_nsmul ℂ]
  apply congrArg ((Fintype.card (cvqcPrivate12_ReadWord m) : ℂ) • ·)
  change (∑ y ∈ S, ∑ q, F q y) = acceptingTwirlRound a.prepare a.attack a.accept a.raw ρ
  rw [Finset.sum_comm, acceptingTwirlRound_sharedResidual]
  apply Finset.sum_congr rfl
  intro q _
  change (∑ y ∈ S, F q y) = R₀ q * (∑ y ∈ S,
    let J := measuredWordSlice (A := A) (y + q.1) * a.prepare
    J * ρ * Jᴴ) * (R₀ q)ᴴ
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  exact cvqcPrivate12_retainedReadBranch_conjugate a.prepare (R₀ q) y q ρ

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalJointHonestSyndrome


set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

/-- The ordered extraction CNOT network, with the three independent plus
control and zero target ancilla registers still explicit. -/
def threeSyndromePullback {Ref : Type*}
    (ψ : OuterBlockLabels → (Fin 3 → Check) → (Fin 3 → Fin 9 → ZMod 2) → Ref → ℂ)
    (p : OuterBlockLabels) (x : Fin 3 → Check) (z : Fin 3 → Fin 9 → ZMod 2) (r : Ref) : ℂ :=
  ψ (fun i => p i + xCheckShift (x i)) x (z + fun i => zCheckSyndrome (p i)) r

/-- Applying all three honest syndrome CNOT networks to the post-injection
outer codespaces leaves their exact coherent amplitudes and all prepared
ancillas in product. The data already may be entangled across the three
blocks and with any untouched reference. -/
theorem threeSyndromePullback_honest {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ) (plusScale : ℂ)
    (p : OuterBlockLabels) (x : Fin 3 → Check) (z : Fin 3 → Fin 9 → ZMod 2) (r : Ref) :
    threeSyndromePullback
      (fun p _ z r => if z = 0 then plusScale * nativeOuterEncoding ψ p r else 0)
        p x z r = if z = 0 then plusScale * nativeOuterEncoding ψ p r else 0 := by
  unfold threeSyndromePullback
  dsimp only
  rw [nativeOuterEncoding_shiftX]
  by_cases h : ∀ j : Fin 3, zCheckSyndrome (p j) = 0
  · rw [show (fun j => zCheckSyndrome (p j)) = (0 : Fin 3 → Fin 9 → ZMod 2) from funext h, add_zero]
  · have hz := nativeOuterEncoding_badZ ψ p r (not_forall.mp h)
    rw [hz, mul_zero]
    simp

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeTreeRoster


set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open CCZInjection Distillation

/-- The exact fresh packet types of the Section 10 block. The order is
outer input rows, X and Z checks, H resources, ordered pair resources,
and lower zero inputs. Incoming child triples have their own addresses. -/
abbrev CCZNodeAuxPacket := (Fin 3 × Fin 14) ⊕ ((Fin 3 × Fin 3) ⊕ ((Fin 3 × Fin 9) ⊕
  ((Fin 67 × Fin 2) ⊕ ((Fin 14 × Fin 3 × GadgetEndpoint 2) ⊕ (Fin 14 × Fin 3 × Fin 2)))))

namespace CCZNodeAuxPacket

def outer (r : Fin 3) (i : Fin 14) : CCZNodeAuxPacket := .inl (r,i)
def checkX (r c : Fin 3) : CCZNodeAuxPacket := .inr (.inl (r,c))
def checkZ (r : Fin 3) (c : Fin 9) : CCZNodeAuxPacket := .inr (.inr (.inl (r,c)))
def hadamard (j : Fin 67) (s : Fin 2) : CCZNodeAuxPacket := .inr (.inr (.inr (.inl (j,s))))
def gadget (i : Fin 14) (g : Fin 3) (j : GadgetEndpoint 2) : CCZNodeAuxPacket :=
  .inr (.inr (.inr (.inr (.inl (i,g,j)))))
def lower (i : Fin 14) (g : Fin 3) (j : Fin 2) : CCZNodeAuxPacket :=
  .inr (.inr (.inr (.inr (.inr (i,g,j)))))

/-- The paper's 56 injection H calls are followed by the 11 decoder
H calls. Both sets use the same original one-pass resource roster. -/
def hadamardRoster : (Fin 14 × Fin 4) ⊕ Fin 11 ≃ Fin 67 :=
  (finProdFinEquiv.sumCongr (Equiv.refl (Fin 11))).trans finSumFinEquiv

def useH (i : Fin 14) (g : Fin 4) (s : Fin 2) : CCZNodeAuxPacket :=
  hadamard (hadamardRoster (.inl (i,g))) s

def decoderH (g : Fin 11) (s : Fin 2) : CCZNodeAuxPacket := hadamard (hadamardRoster (.inr g)) s

theorem hadamardRoster_use (i : Fin 14) (g : Fin 4) :
    (hadamardRoster (.inl (i,g))).val = 4*i.val+g.val := by
  change g.val+4*i.val = _
  omega

theorem hadamardRoster_decode (g : Fin 11) : (hadamardRoster (.inr g)).val = 56+g.val := rfl

theorem useH_ne_decoderH (i : Fin 14) (g : Fin 4) (j : Fin 11) (s t : Fin 2) :
    useH i g s ≠ decoderH j t := by
  intro h
  simp only [useH,decoderH,hadamard,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at h
  have hn := hadamardRoster.injective h.1
  cases hn

theorem card : Fintype.card CCZNodeAuxPacket = 1640 := by
  simp [CCZNodeAuxPacket,Fintype.card_sum,Fintype.card_prod,GadgetEndpoint,GadgetSlot]

/-- The selected original member's second-layer upper output endpoint.
The public member bit fixes this address; its packet is on the second
endpoint, where the private first-endpoint selector swap does not act. -/
def upper (i : Fin 14) (g : Fin 3) (member : Bool) (r : Fin 2) : CCZNodeAuxPacket :=
  gadget i g ((member,false,false,r),1)

end CCZNodeAuxPacket

/-- One fixed physical allocation for the tree. Every child triple is
either an original ordered leaf or a former block's retained endpoint. -/
abbrev CCZTreePacket (depth : ℕ) := (Fin (14^depth) × Fin 3) ⊕ (CCZTreeNode depth × CCZNodeAuxPacket)

theorem cczTreePacket_card (depth : ℕ) :
    Fintype.card (CCZTreePacket depth) = 3*14^depth + 1640*((14^depth-1)/13) := by
  change Fintype.card ((Fin (14^depth) × Fin 3) ⊕ (CCZTreeNode depth × CCZNodeAuxPacket)) = _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,CCZNodeAuxPacket.card,cczTreeNode_card]
  simp only [Fintype.card_fin]
  omega

namespace CCZNodeAuxPacket

/-- Physical wire labels selected by one literal injection instruction.
Bell consumption replaces each working label by its original sourced
endpoint, and an ordinary X/Z read deletes its working label. -/
def routeUseInstruction {A : Type*} (hadamard : Fin 4 → A) (upper : Fin 3 → Fin 2 → A)
    (current : Fin 6 → Option A) : NativeUseInstruction → Fin 6 → Option A
  | .cnot _ _ _ | .pauli _ _ _ _ => current
  | .hadamard i g => Function.update current i (some (hadamard g))
  | .measure i _ _ => Function.update current i none
  | .controlledCNOT g i j _ _ => Function.update (Function.update current i (some (upper g 0))) j (some (upper g 1))

/-- The active live packet of an injection at outer coordinate `i`.
Each of the three retained wires comes from a different use resource. -/
def useOutput (member : Fin 3 → Bool) (i : Fin 14) (r : Fin 3) : CCZNodeAuxPacket :=
  ![upper i 1 (member 1) 0, upper i 2 (member 2) 0, useH i 3 1] r

/-- Feed the actual chronological use word through the physical packet
address updates. All three survivors come from their stated original
endpoints, while every remaining logical role was physically read. -/
theorem nativeUseInstructions_route {A : Type*} (i : Fin 14) (member : Fin 3 → Bool)
    (place : CCZNodeAuxPacket → A) (current : Fin 6 → Option A) (w : Fin 6) :
    nativeUseInstructions.foldl (routeUseInstruction (fun g => place (useH i g 1))
      (fun g r => place (upper i g (member g) r))) current w =
      if h : w.val < 3 then some (place (useOutput member i ⟨w.val,h⟩)) else none := by
  fin_cases w <;> rfl

theorem useOutput_injective (member : Fin 14 → Fin 3 → Bool) :
    Function.Injective (fun p : Fin 3 × Fin 14 => useOutput (member p.2) p.2 p.1) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ h
  fin_cases r <;> fin_cases s <;>
    simp [useOutput,upper,gadget,useH,hadamard,hadamardRoster.injective.eq_iff] at h ⊢ <;> tauto

end CCZNodeAuxPacket

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPhysicalBellTwirl


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate15_BellWord (v n : ℕ) := Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2
private abbrev cvqcPrivate15_BellPadTable (v n : ℕ) := (Fin n → Pad (Positions v)) × (Fin n → Pad (Positions v))

/-- The old independent input packet pads give exactly the independent
computational Pauli coordinates after the transversal CNOT and basis changes. -/
def physicalBellPadEquiv (v n : ℕ) : cvqcPrivate15_BellPadTable v n ≃ cvqcPrivate15_BellWord v n × cvqcPrivate15_BellWord v n :=
  let E := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Pad (Positions v)) (fun _ => Pad (Positions v))
  E.symm.trans ((Equiv.piCongrRight (fun _ => cnotPadEquiv (Positions v))).trans
    (E.trans (bellFaultWordEquiv v n)))

private noncomputable instance cvqcPrivate15_instFintypeBellPadTable (v n : ℕ) : Fintype (cvqcPrivate15_BellPadTable v n) :=
  Fintype.ofEquiv _ (physicalBellPadEquiv v n).symm

theorem physicalBellPadEquiv_apply (v n : ℕ) (p q : Fin n → Pad (Positions v)) :
    physicalBellPadEquiv v n (p,q) = physicalBellWordPad v n p q := by
  unfold physicalBellPadEquiv physicalBellWordPad bellFaultWordEquiv bellFaultWord
  simp only [Equiv.trans_apply, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk,
    Equiv.piCongrRight_apply, Pi.map_apply]
  rfl

/-- Exact expansion of a physically compiled Bell round on arbitrary incoming
packets at the original raw
report. All post-CNOT Pauli histories are included, and the ciphertext residual
is the actual measured Fourier coefficient selected by that same raw report.
Summing the redundant phase coordinate of the original input pad contributes
one computational-word cardinality. -/
theorem physicalBellUseRound_twirl_attackedPackets {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (M : Matrix (cvqcPrivate15_BellWord v n × B) (cvqcPrivate15_BellWord v n × A) ℂ)
    (raw : Fin n → BellRecord v) (decoded : Fin n → BellLabel)
    (ψ χ : C → ℂ) :
    let a := physicalBellUseRound v n π P M raw decoded
    (∑ pads : cvqcPrivate15_BellPadTable v n,
      if decodeBellPairs v n π pads.1 pads.2 raw = some decoded then
        ∑ faults : cvqcPrivate15_BellPadTable v n,
          let q := bellFaultWord v n faults.1 faults.2
          let R := retainedPauliResidual a.attack q a.raw
          let F (u : C → ℂ) := R *ᵥ attackedPhysicalBellPackets v n faults.1 faults.2
            (encryptBellPackets v n π pads.1 pads.2 (fun x a => (P *ᵥ u) (x,a))) raw
          Matrix.vecMulVec (F ψ) (star (F χ))
      else 0) = (Fintype.card (cvqcPrivate15_BellWord v n) : ℂ) •
        acceptingTwirlRound a.prepare a.attack a.accept a.raw (Matrix.vecMulVec ψ (star χ)) := by
  dsimp only
  let a := physicalBellUseRound v n π P M raw decoded
  let S := a.accept a.raw
  let ρ := Matrix.vecMulVec ψ (star χ)
  let E := physicalBellPadEquiv v n
  let Q := bellFaultWordEquiv v n
  let R (q : cvqcPrivate15_BellWord v n × cvqcPrivate15_BellWord v n) := retainedPauliResidual a.attack q a.raw
  let F (q : cvqcPrivate15_BellWord v n × cvqcPrivate15_BellWord v n) (y : cvqcPrivate15_BellWord v n) :=
    let K := retainedDecodedPauliBranch (fun _ => R q) y q * a.prepare
    K * ρ * Kᴴ
  let G (p f : cvqcPrivate15_BellPadTable v n) : Matrix B B ℂ :=
    let H (u : C → ℂ) := R (Q f) *ᵥ attackedPhysicalBellPackets v n f.1 f.2
      (encryptBellPackets v n π p.1 p.2 (fun x a => (P *ᵥ u) (x,a))) raw
    Matrix.vecMulVec (H ψ) (star (H χ))
  have hG (p f : cvqcPrivate15_BellPadTable v n) : G p f = F (Q f) (a.raw + (E p).1) := by
    rcases p with ⟨p,q⟩
    rcases f with ⟨e,f⟩
    have h := (physicalBellRead_decodedPauli_packets v n π P p q e f raw
      (R (Q (e,f))) ψ χ).symm
    dsimp only at h
    have hE := physicalBellPadEquiv_apply v n p q
    change G (p,q) (e,f) = F (Q (e,f)) (a.raw + (physicalBellPadEquiv v n (p,q)).1)
    rw [hE]
    exact h
  have hGuard (p : cvqcPrivate15_BellPadTable v n) : decodeBellPairs v n π p.1 p.2 raw = some decoded ↔
      a.raw + (E p).1 ∈ S := by
    rcases p with ⟨p,q⟩
    change decodeBellPairs v n π p q raw = some decoded ↔
      a.raw + (physicalBellPadEquiv v n (p,q)).1 ∈ S
    rw [physicalBellPadEquiv_apply]
    exact (physicalBellWordPad_accept v n π p q raw decoded).symm
  exact acceptingTwirlRound_replayOriginalFaults E Q a a.raw
    (fun p => decodeBellPairs v n π p.1 p.2 raw = some decoded) ρ G hGuard hG

/-- The Bell-cut Fourier sum on the native Steane-encoded inputs, in the
original physical history notation used by the low-weight estimates. -/
theorem physicalBellUseRound_twirl_attackedDyads {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (M : Matrix (cvqcPrivate15_BellWord v n × B) (cvqcPrivate15_BellWord v n × A) ℂ)
    (raw : Fin n → BellRecord v) (decoded : Fin n → BellLabel)
    (ψ χ : C → ℂ) (η ξ : (Fin n → BellLabel) → A → ℂ)
    (hψ : ∀ x a, (P *ᵥ ψ) (x,a) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) η x a)
    (hχ : ∀ x a, (P *ᵥ χ) (x,a) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ξ x a) :
    let a := physicalBellUseRound v n π P M raw decoded
    (∑ pads : cvqcPrivate15_BellPadTable v n,
      if decodeBellPairs v n π pads.1 pads.2 raw = some decoded then
        ∑ faults : cvqcPrivate15_BellPadTable v n,
          let q := bellFaultWord v n faults.1 faults.2
          let R := retainedPauliResidual a.attack q a.raw
          let F (u : (Fin n → BellLabel) → A → ℂ) :=
            R *ᵥ (attackedBellPairs v n π pads.1 pads.2 faults.1 faults.2 u raw)
          Matrix.vecMulVec (F η) (star (F ξ))
      else 0) = (Fintype.card (cvqcPrivate15_BellWord v n) : ℂ) •
        acceptingTwirlRound a.prepare a.attack a.accept a.raw (Matrix.vecMulVec ψ (star χ)) := by
  have hψ' : (fun x a => (P *ᵥ ψ) (x,a)) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) η :=
    funext fun x => funext (hψ x)
  have hχ' : (fun x a => (P *ᵥ χ) (x,a)) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ξ :=
    funext fun x => funext (hχ x)
  have h := physicalBellUseRound_twirl_attackedPackets v n π P M raw decoded ψ χ
  dsimp only at h ⊢
  have hRead (p q e f : Fin n → Pad (Positions v)) (u : (Fin n → BellLabel) → A → ℂ) :
      attackedPhysicalBellPackets v n e f (encodeBellPairs v n π p q u) raw =
        attackedBellPairs v n π p q e f u raw :=
    funext fun a => attackedPhysicalBellPackets_encoded v n π p q e f u raw a
  simpa only [hψ', hχ', encryptBellPackets_encode, hRead] using h

/-- For a fixed low-weight physical Bell history, averaging the original keys
leaves either the exact decoded logical branch or zero. The outside residual
is the same map for both branches and all fresh keys. -/
theorem physicalBellHistory_lowWeight_sum {A B : Type*} [Fintype A]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (e f : Fin n → Pad (Positions v))
    (raw : Fin n → BellRecord v) (decoded : Fin n → BellLabel)
    (R : Matrix B A ℂ) (η ξ : (Fin n → BellLabel) → A → ℂ)
    (he : ∀ i, (MeasurementBasis.x.flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, (MeasurementBasis.z.flipSupport (f i)).card < 3 ^ v) :
    (∑ pads : cvqcPrivate15_BellPadTable v n,
      if decodeBellPairs v n π pads.1 pads.2 raw = some decoded then
        let F (u : (Fin n → BellLabel) → A → ℂ) :=
          R *ᵥ (attackedBellPairs v n π pads.1 pads.2 e f u raw)
        Matrix.vecMulVec (F η) (star (F ξ))
      else 0) =
      if bellPairHistoryPasses v n π e f then
        (Fintype.card (cvqcPrivate15_BellWord v n) : ℂ) •
          Matrix.vecMulVec (R *ᵥ logicalBellPairs n η decoded) (star (R *ᵥ logicalBellPairs n ξ decoded))
      else 0 := by
  let E := (bellPads v n).trans (Equiv.arrowProdEquivProdArrow (Fin n)
    (fun _ => Pad (Positions v)) (fun _ => Pad (Positions v)))
  let d : ℂ := Fintype.card (cvqcPrivate15_BellWord v n)
  have hPad : (Fintype.card (BellPads v n) : ℂ) = d * d := by
    rw [Fintype.card_congr (E.trans (physicalBellPadEquiv v n)), Fintype.card_prod, Nat.cast_mul]
  have hReport : (Fintype.card (Fin n → BellRecord v) : ℂ) = d := by
    rw [Fintype.card_congr (packBellWords v n)]
  have hd : d ≠ 0 := by
    change (Fintype.card (cvqcPrivate15_BellWord v n) : ℂ) ≠ 0
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let F (u : (Fin n → BellLabel) → A → ℂ) (p : cvqcPrivate15_BellPadTable v n) :=
    attackedBellPairs v n π p.1 p.2 e f u raw
  let G (p : cvqcPrivate15_BellPadTable v n) : Matrix A A ℂ :=
    if decodeBellPairs v n π p.1 p.2 raw = some decoded then Matrix.vecMulVec (F η p) (star (F ξ p))
    else 0
  have hG : (∑ p, G p) =
      if bellPairHistoryPasses v n π e f then
        d • Matrix.vecMulVec (logicalBellPairs n η decoded) (star (logicalBellPairs n ξ decoded))
      else 0 := by
    rw [← Equiv.sum_comp E G]
    let J (u : Fin n → BellLabel) (r : A × Bool) := if r.2 then ξ u r.1 else η u r.1
    ext x y
    rw [Matrix.sum_apply]
    have hLow := sumAttackedBellPairs_rawDensity v n π e f J raw decoded (x,false) (y,true) he hf
    let Q : ℂ := ∑ k : BellPads v n,
      if decodeBellPairs v n π (E k).1 (E k).2 raw = some decoded then
        let H := measureRawPairs v n (encodeBellPairs v n π (E k).1 (E k).2 J) raw
        H (x,false) * star (H (y,true))
      else 0
    have hTerm (p : cvqcPrivate15_BellPadTable v n) : G p x y =
        if decodeBellPairs v n π p.1 p.2 raw = some decoded then
          attackedBellPairs v n π p.1 p.2 e f J raw (x,false) *
            star (attackedBellPairs v n π p.1 p.2 e f J raw (y,true)) else 0 := by
      unfold G
      split
      · simp only [Matrix.vecMulVec_apply, Pi.star_apply, F, attackedBellPairs, encodeBellPairs,
          J, Bool.false_eq_true, if_false, if_true]
      · rfl
    simp only [hTerm]
    have hSum : (∑ k : BellPads v n, if decodeBellPairs v n π (E k).1 (E k).2 raw = some decoded then
          attackedBellPairs v n π (E k).1 (E k).2 e f J raw (x,false) *
            star (attackedBellPairs v n π (E k).1 (E k).2 e f J raw (y,true)) else 0) =
        if bellPairHistoryPasses v n π e f then Q else 0 := hLow
    rw [hSum]
    by_cases hp : bellPairHistoryPasses v n π e f
    · rw [if_pos hp, if_pos hp]
      have hUniform := honestRawBellDensity_uniform v n π J raw decoded (x,false) (y,true)
      change (Fintype.card (BellPads v n) : ℂ)⁻¹ * Q = _ at hUniform
      rw [hPad, hReport] at hUniform
      have hWeight := congrArg ((d*d) * ·) hUniform
      rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hd hd), one_mul,
        show d * d * (d⁻¹ * (logicalBellPairs n J decoded (x,false) *
          star (logicalBellPairs n J decoded (y,true)))) =
            d * (logicalBellPairs n J decoded (x,false) * star (logicalBellPairs n J decoded (y,true))) by
          rw [mul_assoc d d, ← mul_assoc d d⁻¹, mul_inv_cancel₀ hd, one_mul]] at hWeight
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, logicalBellPairs,
        J, Bool.false_eq_true, if_false, if_true] using hWeight
    · rw [if_neg hp, if_neg hp, Matrix.zero_apply]
  change (∑ p : cvqcPrivate15_BellPadTable v n, if decodeBellPairs v n π p.1 p.2 raw = some decoded then
      Matrix.vecMulVec (R *ᵥ F η p) (star (R *ᵥ F ξ p)) else 0) = _
  have hPull : (∑ p : cvqcPrivate15_BellPadTable v n, if decodeBellPairs v n π p.1 p.2 raw = some decoded then
      Matrix.vecMulVec (R *ᵥ F η p) (star (R *ᵥ F ξ p)) else 0) = R * (∑ p, G p) * Rᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    unfold G
    split
    · rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    · simp only [Matrix.mul_zero, Matrix.zero_mul]
  rw [hPull, hG]
  split
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  · simp only [Matrix.mul_zero, Matrix.zero_mul]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPhysicalDirectPauliHistory


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Classical

private theorem cvqcPrivate16_physicalReadPauli_apply {m : ℕ} {A B : Type*} [Fintype A]
    (R : Matrix B A ℂ) (y : Fin m → ZMod 2) (q : (Fin m → ZMod 2) × (Fin m → ZMod 2))
    (ψ : ((Fin m → ZMod 2) × A) → ℂ) (b : B) :
    (retainedDecodedPauliBranch (fun _ => R) y q *ᵥ ψ) b =
      PauliBinary.sign (q.2 ⬝ᵥ (y + q.1)) * (R *ᵥ (fun a => ψ (y + q.1,a))) b := by
  simp only [Matrix.mulVec, dotProduct, retainedDecodedPauliBranch, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]

private theorem cvqcPrivate16_unitComplex_mul (a b : ℂ) (ha : a * star a = 1) (hb : b * star b = 1) :
    (a * b) * star (a * b) = 1 := by
  rw [star_mul]
  calc
    _ = (a * star a) * (b * star b) := by ring
    _ = _ := by rw [ha, hb, one_mul]

/-- A fixed Pauli term at the direct physical X/Z cut gives the original
attacked readout on both halves of the input density, followed by the same
arbitrary residual on unmeasured quantum registers. -/
theorem physicalDirectRead_decodedPauli_dyad {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (p e : Pad (Positions v)) (raw : Report v)
    (R : Matrix B A ℂ) (ψ χ : C → ℂ) :
    let y := useReportWord v raw + (directWordPad v basis p).1
    let q := directWordPad v basis e
    let K := retainedDecodedPauliBranch (fun _ => R) y q * preparePhysicalDirectRead v basis π P
    let F (u : C → ℂ) := R *ᵥ basis.amplitude
      (encrypt (Equiv.refl _) e (encrypt π p (fun x a => (P *ᵥ u) (x,a)))) raw
    K * Matrix.vecMulVec ψ (star χ) * Kᴴ = Matrix.vecMulVec (F ψ) (star (F χ)) := by
  dsimp only
  let y := useReportWord v raw + (directWordPad v basis p).1
  let q := directWordPad v basis e
  let prep := preparePhysicalDirectRead v basis π P
  let K := retainedDecodedPauliBranch (fun _ => R) y q * prep
  let p₀ := (padComponents (Positions v)).symm p
  let e₀ := (padComponents (Positions v)).symm e
  let p₁ := useBasisPad v basis p₀
  let e₁ := useBasisPad v basis e₀
  let shifted := raw + e₁.1
  let index := (shifted + p₁.1) ∘ π
  let s := PauliBinary.sign (q.2 ⬝ᵥ (y + q.1))
  let a := PauliBinary.sign (if basis = .x then e₀.1 ⬝ᵥ e₀.2 else 0)
  let b := PauliBinary.sign (e₁.2 ⬝ᵥ shifted)
  let c := PauliBinary.sign (if basis = .x then p₀.1 ⬝ᵥ p₀.2 else 0)
  let d := PauliBinary.sign (p₁.2 ⬝ᵥ (shifted + p₁.1))
  let t := a * (b * (c * d))
  let G (u : C → ℂ) := basis.amplitude (fun x a => (P *ᵥ u) (x,a)) index
  let F (u : C → ℂ) := R *ᵥ basis.amplitude
    (encrypt (Equiv.refl _) e (encrypt π p (fun x a => (P *ᵥ u) (x,a)))) raw
  have hIndex : (useReportWord v).symm (y + q.1) ∘ π = index := by
    change ((useReportWord v).symm (useReportWord v (raw + p₁.1 + e₁.1))) ∘ π = _
    rw [Equiv.symm_apply_apply]
    unfold index shifted
    rw [add_right_comm]
  have hK (u : C → ℂ) (b : B) : (K *ᵥ u) b = s * (R *ᵥ G u) b := by
    unfold K
    rw [← Matrix.mulVec_mulVec, cvqcPrivate16_physicalReadPauli_apply]
    have h (a : A) : (prep *ᵥ u) (y + q.1,a) = G u a := by
      unfold prep G
      rw [preparePhysicalDirectRead_apply, hIndex]
    rw [funext h]
  have hF (u : C → ℂ) (w : A) :
      basis.amplitude (encrypt (Equiv.refl _) e (encrypt π p (fun x a => (P *ᵥ u) (x,a)))) raw w =
        t * G u w := by
    have hOuter := useBasisPad_amplitude v basis (Equiv.refl _) e₀
      (encrypt π p (fun x a => (P *ᵥ u) (x,a))) raw w
    rw [show padComponents (Positions v) e₀ = e from Equiv.apply_symm_apply _ _] at hOuter
    change _ = a * (b * basis.amplitude (encrypt π p (fun x a => (P *ᵥ u) (x,a))) shifted w) at hOuter
    have hInner := useBasisPad_amplitude v basis π p₀ (fun x a => (P *ᵥ u) (x,a)) shifted w
    rw [show padComponents (Positions v) p₀ = p from Equiv.apply_symm_apply _ _] at hInner
    change _ = c * (d * G u w) at hInner
    rw [hOuter, hInner]
    unfold t
    simp only [mul_assoc]
  have hFR (u : C → ℂ) (w : B) : F u w = t * (R *ᵥ G u) w := by
    unfold F
    rw [show basis.amplitude (encrypt (Equiv.refl _) e (encrypt π p (fun x a => (P *ᵥ u) (x,a)))) raw =
      t • G u from funext (hF u), Matrix.mulVec_smul]
    rfl
  have hs : s * star s = 1 := bellPhase_unit _
  have ht : t * star t = 1 := cvqcPrivate16_unitComplex_mul a _ (bellPhase_unit _) <|
    cvqcPrivate16_unitComplex_mul b _ (bellPhase_unit _) <| cvqcPrivate16_unitComplex_mul c d (bellPhase_unit _) (bellPhase_unit _)
  change K * Matrix.vecMulVec ψ (star χ) * Kᴴ = Matrix.vecMulVec (F ψ) (star (F χ))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  ext u w
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, hK, hFR, star_mul]
  simp only [show ∀ a b c : ℂ, a * b * (star c * star a) = (a * star a) * (b * star c) by
    intros; ring, hs, ht, one_mul]

private abbrev cvqcPrivate16_DirectWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2

/-- The directly measured Pauli coordinates are a bijection, for both the
original packet pad and every physical fault on the same packet. -/
def directWordPadEquiv (v : ℕ) (basis : MeasurementBasis) :
    Pad (Positions v) ≃ cvqcPrivate16_DirectWord v × cvqcPrivate16_DirectWord v :=
  (padComponents (Positions v)).symm.trans ((useBasisPad v basis).trans
    ((useReportWord v).prodCongr (useReportWord v)))

private noncomputable instance cvqcPrivate16_instFintypePadPositions (v : ℕ) : Fintype (Pad (Positions v)) :=
  Fintype.ofEquiv _ (padComponents (Positions v))

/-- Exact measured Fourier expansion of an atomic X/Z cut with the literal
strict decoder, the original raw report, and an arbitrary ciphertext operator. -/
theorem physicalDirectUseRound_twirl_attackedDyads {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ)
    (M : Matrix (cvqcPrivate16_DirectWord v × B) (cvqcPrivate16_DirectWord v × A) ℂ)
    (raw : Report v) (decoded : Bool) (ψ χ : C → ℂ) :
    let a := physicalDirectUseRound v basis π P M raw decoded
    (∑ p : Pad (Positions v), if basis.decode v π p raw = some decoded then
      ∑ e : Pad (Positions v),
        let R := retainedPauliResidual a.attack (directWordPad v basis e) a.raw
        let F (u : C → ℂ) := R *ᵥ basis.amplitude
          (encrypt (Equiv.refl _) e (encrypt π p (fun x a => (P *ᵥ u) (x,a)))) raw
        Matrix.vecMulVec (F ψ) (star (F χ))
      else 0) = (Fintype.card (cvqcPrivate16_DirectWord v) : ℂ) •
        acceptingTwirlRound a.prepare a.attack a.accept a.raw (Matrix.vecMulVec ψ (star χ)) := by
  dsimp only
  let a := physicalDirectUseRound v basis π P M raw decoded
  let E := directWordPadEquiv v basis
  let ρ := Matrix.vecMulVec ψ (star χ)
  let G (p e : Pad (Positions v)) :=
    let R := retainedPauliResidual a.attack (E e) a.raw
    let F (u : C → ℂ) := R *ᵥ basis.amplitude
      (encrypt (Equiv.refl _) e (encrypt π p (fun x a => (P *ᵥ u) (x,a)))) raw
    Matrix.vecMulVec (F ψ) (star (F χ))
  exact acceptingTwirlRound_replayOriginalFaults E E a a.raw
    (fun p => basis.decode v π p raw = some decoded) ρ G
    (fun p => (physicalDirectUseRound_accept v basis π P M raw decoded p).symm)
    (fun p e => (physicalDirectRead_decodedPauli_dyad v basis π P p e raw
      (retainedPauliResidual a.attack (E e) a.raw) ψ χ).symm)

/-- A fixed low-weight atomic history removes to the exact decoded X/Z
logical read or rejection while retaining an arbitrary outside residual. -/
theorem physicalDirectHistory_lowWeight_sum {A B : Type*} [Fintype A]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (e : Pad (Positions v)) (raw : Report v) (decoded : Bool)
    (R : Matrix B A ℂ) (η ξ : Bool → A → ℂ) (he : (basis.flipSupport e).card < 3 ^ v) :
    (∑ p : Pad (Positions v), if basis.decode v π p raw = some decoded then
      let F (u : Bool → A → ℂ) := R *ᵥ basis.amplitude
        (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v u))) raw
      Matrix.vecMulVec (F η) (star (F ξ))
      else 0) =
      if basis.undetectedFlip v π e then
        (Fintype.card (cvqcPrivate16_DirectWord v) : ℂ) •
          Matrix.vecMulVec (R *ᵥ basis.logicalRead η decoded) (star (R *ᵥ basis.logicalRead ξ decoded))
      else 0 := by
  let E := padComponents (Positions v)
  let d : ℂ := Fintype.card (cvqcPrivate16_DirectWord v)
  have hReport : (Fintype.card (Report v) : ℂ) = d := by
    rw [Fintype.card_congr (useReportWord v)]
  have hPad : (Fintype.card (Report v × Report v) : ℂ) = d * d := by
    rw [Fintype.card_prod, Nat.cast_mul, hReport]
  have hd : d ≠ 0 := by
    change (Fintype.card (cvqcPrivate16_DirectWord v) : ℂ) ≠ 0
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let F (u : Bool → A → ℂ) (p : Pad (Positions v)) := basis.amplitude
    (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v u))) raw
  let G (p : Pad (Positions v)) : Matrix A A ℂ :=
    if basis.decode v π p raw = some decoded then Matrix.vecMulVec (F η p) (star (F ξ p)) else 0
  have hG : (∑ p, G p) = if basis.undetectedFlip v π e then
      d • Matrix.vecMulVec (basis.logicalRead η decoded) (star (basis.logicalRead ξ decoded)) else 0 := by
    rw [← Equiv.sum_comp E G]
    let J (u : Bool) (r : A × Bool) := if r.2 then ξ u r.1 else η u r.1
    ext x y
    rw [Matrix.sum_apply]
    have hTerm (p : Pad (Positions v)) : G p x y = basis.decodedDensity v π p
        (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v J))) raw decoded (x,false) (y,true) := by
      unfold G MeasurementBasis.decodedDensity
      split
      · change F η p x * star (F ξ p y) = _
        cases basis <;> rfl
      · rfl
    simp only [hTerm]
    have hLow := basis.rawDensity_lowWeight_uniform v π e J raw decoded (x,false) (y,true) he
    by_cases hPass : basis.undetectedFlip v π e
    · rw [if_pos hPass, hPad, hReport] at hLow
      rw [if_pos hPass]
      have h := congrArg ((d*d) * ·) hLow
      rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hd hd), one_mul,
        show d * d * (d⁻¹ * (basis.logicalRead J decoded (x,false) *
          star (basis.logicalRead J decoded (y,true)))) =
            d * (basis.logicalRead J decoded (x,false) * star (basis.logicalRead J decoded (y,true))) by
          rw [mul_assoc d d, ← mul_assoc d d⁻¹, mul_inv_cancel₀ hd, one_mul]] at h
      cases basis <;> exact h
    · rw [if_neg hPass, hPad] at hLow
      rw [if_neg hPass, Matrix.zero_apply]
      have h := congrArg ((d*d) * ·) hLow
      rwa [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hd hd), one_mul, mul_zero] at h
  change (∑ p : Pad (Positions v), if basis.decode v π p raw = some decoded then
      Matrix.vecMulVec (R *ᵥ F η p) (star (R *ᵥ F ξ p)) else 0) = _
  have hPull : (∑ p : Pad (Positions v), if basis.decode v π p raw = some decoded then
      Matrix.vecMulVec (R *ᵥ F η p) (star (R *ᵥ F ξ p)) else 0) = R * (∑ p, G p) * Rᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    unfold G
    split
    · rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    · simp only [Matrix.mul_zero, Matrix.zero_mul]
  rw [hPull, hG]
  split
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  · simp only [Matrix.mul_zero, Matrix.zero_mul]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZSequentialBellReads


set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary
open scoped Matrix Classical

/-- Consume the prescribed Bell pair at the front, then its successor, keeping
the original physical X/Z label of each pair and all live amplitudes. -/
noncomputable def sequentialBellReads {Ref : Type*} (v : ℕ) :
    (n : ℕ) → ((Fin n → BellRecord v) → Ref → ℂ) → (Fin n → BellRecord v) → Ref → ℂ
  | 0, ψ, _, r => ψ Fin.elim0 r
  | n + 1, ψ, raw, r => sequentialBellReads v n
      (fun a => measureRawPair (fun x z s => ψ (Fin.cons (x,z) a) s) (raw 0)) (Fin.tail raw) r

/-- Factoring the parallel Bell row into its true chronological X/Z pair order
leaves exactly the same amplitudes, including arbitrary entangled references. -/
theorem sequentialBellReads_eq_measureRawPairs {Ref : Type*} (v : ℕ) (n : ℕ)
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    sequentialBellReads v n ψ raw r = measureRawPairs v n ψ raw r := by
  induction n with
  | zero =>
    simp only [sequentialBellReads, measureRawPairs, Fin.prod_univ_zero, one_mul]
    have h (a : Fin 0 → Report v) : (fun i => (a i, (raw i).2 + a i)) = Fin.elim0 :=
      funext fun i => i.elim0
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, pow_zero, one_nsmul]
  | succ n ih =>
    rw [sequentialBellReads, ih]
    let D : ℂ := plusTrapScale (Positions v)
    let s (a : Fin n → Report v) := ∏ i, D * PauliBinary.sign ((raw i.succ).1 ⬝ᵥ a i)
    let L (x : Report v) := D * PauliBinary.sign ((raw 0).1 ⬝ᵥ x)
    let P (x : Report v) (a : Fin n → Report v) :=
      ψ (Fin.cons (x,(raw 0).2 + x) (fun i => (a i, (raw i.succ).2 + a i))) r
    let H (a : Fin (n+1) → Report v) : ℂ :=
      (∏ i : Fin (n+1), D * PauliBinary.sign ((raw i).1 ⬝ᵥ a i)) *
        ψ (fun i => (a i, (raw i).2 + a i)) r
    let E := Fin.consEquiv (fun _ : Fin (n+1) => Report v)
    change (∑ a : Fin n → Report v, s a * (D * ∑ x : Report v,
      PauliBinary.sign ((raw 0).1 ⬝ᵥ x) * P x a)) = ∑ a, H a
    have hTail (x : Report v) (a : Fin n → Report v) :
        (fun i : Fin (n+1) => ((E (x,a) i, (raw i).2 + E (x,a) i) : BellRecord v)) =
          Fin.cons (α := fun _ : Fin (n+1) => BellRecord v)
            (x,(raw 0).2 + x) (fun i => (a i, (raw i.succ).2 + a i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [E, Fin.consEquiv]
    have hH (x : Report v) (a : Fin n → Report v) : H (E (x,a)) = (L x * s a) * P x a := by
      unfold H
      rw [hTail, Fin.prod_univ_succ]
      rfl
    rw [← Equiv.sum_comp E H, Fintype.sum_prod_type]
    simp only [hH, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro a _
    unfold L
    ring

/-- A physical relabeling of pairs keeps its complete Bell amplitude. This
allows the explicit split order of a controlled gadget to be used in the
literal sequential replay. -/
theorem measureRawPairs_relabel {Ref : Type*} (v n : ℕ) (e : Equiv.Perm (Fin n))
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    measureRawPairs v n ψ raw r =
      measureRawPairs v n (fun a s => ψ (a ∘ e.symm) s) (raw ∘ e) r := by
  let E : (Fin n → Report v) ≃ (Fin n → Report v) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  let coefficient (a : Fin n → Report v) (i : Fin n) :=
    plusTrapScale (Positions v) * PauliBinary.sign ((raw i).1 ⬝ᵥ a i)
  let words (a : Fin n → Report v) (i : Fin n) := (a i, (raw i).2 + a i)
  unfold measureRawPairs
  refine Fintype.sum_equiv E _ _ fun a => ?_
  change (∏ i, coefficient a i) * ψ (words a) r =
    (∏ i, coefficient a (e i)) * ψ ((words a ∘ e) ∘ e.symm) r
  rw [Equiv.prod_comp e (coefficient a)]
  have h : (words a ∘ e) ∘ e.symm = words a := by
    funext i
    simp
  rw [h]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZGroupedReadPads


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

/-- A native injection cut that actually consumes one or more wire packets. -/
inductive NativeUseGroup
  | hadamard (call : Fin 4)
  | controlled (call : Fin 3)
  | direct (call : Fin 3)
  deriving DecidableEq, Fintype

private def NativeUseInstruction.cvqcPrivate18_readGroup : NativeUseInstruction → Option NativeUseGroup
  | .hadamard _ h => some (.hadamard h)
  | .controlledCNOT c .. => some (.controlled c)
  | .measure _ _ r => some (.direct r)
  | .cnot .. | .pauli .. => none

/-- The order of the ten measured groups in the literal native instruction list. -/
def nativeUseGroupOrder : List NativeUseGroup := nativeUseInstructions.filterMap NativeUseInstruction.cvqcPrivate18_readGroup

theorem nativeUseGroupOrder_length : nativeUseGroupOrder.length = 10 := by decide

private theorem cvqcPrivate18_nativeUseGroupOrder_nodup : nativeUseGroupOrder.Nodup := by decide

private theorem cvqcPrivate18_card_nativeUseGroup : Fintype.card NativeUseGroup = 10 := by decide

/-- Indices of complete Bell and direct round matrices, in gate order. -/
noncomputable def nativeUseGroupEquiv : Fin 10 ≃ NativeUseGroup := by
  let sameCard : Fin nativeUseGroupOrder.length ≃ NativeUseGroup := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, nativeUseGroupOrder_length, cvqcPrivate18_card_nativeUseGroup])
  have hInj := cvqcPrivate18_nativeUseGroupOrder_nodup.injective_get
  exact (finCongr nativeUseGroupOrder_length.symm).trans (Equiv.ofBijective nativeUseGroupOrder.get
    ⟨hInj,(Finite.injective_iff_surjective_of_equiv sameCard).1 hInj⟩)

private abbrev cvqcPrivate18_WordPad (m : ℕ) := (Fin m → ZMod 2) × (Fin m → ZMod 2)
private abbrev cvqcPrivate18_PacketPad (v : ℕ) := Report v × Report v
private abbrev cvqcPrivate18_PacketWidth (v : ℕ) := 3 * 7 ^ v

/-- The compiled width of the actual H, controlled, or direct read matrix. -/
def NativeUseGroup.width (v : ℕ) : NativeUseGroup → ℕ
  | .hadamard _ => 1 * (cvqcPrivate18_PacketWidth v + cvqcPrivate18_PacketWidth v)
  | .controlled _ => 8 * (cvqcPrivate18_PacketWidth v + cvqcPrivate18_PacketWidth v)
  | .direct _ => cvqcPrivate18_PacketWidth v

/-- Group the already basis-oriented flip and phase coordinates into the
word used by the complete Bell matrix. -/
def packBellPadCoordinates (v n : ℕ) :
    (Fin n → cvqcPrivate18_PacketPad v × cvqcPrivate18_PacketPad v) ≃ cvqcPrivate18_WordPad (n * (cvqcPrivate18_PacketWidth v + cvqcPrivate18_PacketWidth v)) where
  toFun p := (packBellWords v n (fun i => ((p i).1.1,(p i).2.1)),
    packBellWords v n (fun i => ((p i).1.2,(p i).2.2)))
  invFun p i :=
    let x := (packBellWords v n).symm p.1 i
    let z := (packBellWords v n).symm p.2 i
    ((x.1,z.1),(x.2,z.2))
  left_inv p := by
    funext i
    simp only [Equiv.symm_apply_apply]
  right_inv p := by
    apply Prod.ext <;> simp only [Prod.eta, Equiv.apply_symm_apply]

private def cvqcPrivate18_oneBellPadEquiv (v : ℕ) :
    (cvqcPrivate18_PacketPad v × cvqcPrivate18_PacketPad v) ≃ cvqcPrivate18_WordPad (1 * (cvqcPrivate18_PacketWidth v + cvqcPrivate18_PacketWidth v)) :=
  (Equiv.funUnique (Fin 1) (cvqcPrivate18_PacketPad v × cvqcPrivate18_PacketPad v)).symm.trans (packBellPadCoordinates v 1)

/-- The measured-pad table on one invocation, grouped exactly by the native
Hadamard, controlled-CNOT, and atomic X/Z matrix cuts. -/
def packNativeUseGroupPads (v : ℕ) :
    UseConsumedPads (cvqcPrivate18_PacketPad v) ≃ (∀ g : NativeUseGroup, cvqcPrivate18_WordPad (g.width v)) where
  toFun p g := match g with
    | .hadamard h => cvqcPrivate18_oneBellPadEquiv v (p.1 h)
    | .controlled c => packBellPadCoordinates v 8 (p.2.1 c)
    | .direct x => ((useReportWord v).prodCongr (useReportWord v)) (p.2.2 x)
  invFun k := (fun h => (cvqcPrivate18_oneBellPadEquiv v).symm (k (.hadamard h)),
    fun c => (packBellPadCoordinates v 8).symm (k (.controlled c)),
    fun x => ((useReportWord v).prodCongr (useReportWord v)).symm (k (.direct x)))
  left_inv p := by
    simp only [Equiv.symm_apply_apply, Prod.eta]
  right_inv k := by
    funext g
    cases g with
    | hadamard h => exact (cvqcPrivate18_oneBellPadEquiv v).apply_symm_apply (k (.hadamard h))
    | controlled c => exact (packBellPadCoordinates v 8).apply_symm_apply (k (.controlled c))
    | direct x => exact ((useReportWord v).prodCongr (useReportWord v)).apply_symm_apply (k (.direct x))

/-- Direct comparison to the native physical Bell matrix's pad coordinates. -/
theorem packBellPadCoordinates_native (v n : ℕ) (p q : Fin n → Pad (Positions v)) :
    packBellPadCoordinates v n (fun i => useBellMeasuredPad v
      ((padComponents (Positions v)).symm (p i),(padComponents (Positions v)).symm (q i))) =
        physicalBellWordPad v n p q := rfl

/-- One layer has fourteen consecutively executed native ten-cut invocations. -/
noncomputable def nativeUseLayerGroup (i : ℕ) : NativeUseGroup :=
  nativeUseGroupEquiv ⟨i % 10, Nat.mod_lt _ (by decide)⟩

noncomputable def nativeUseLayerGroupWidth (v i : ℕ) : ℕ := (nativeUseLayerGroup i).width v

private noncomputable def cvqcPrivate18_flattenNativeUseGroups (v : ℕ) :
    (Fin 14 → ∀ g : NativeUseGroup, cvqcPrivate18_WordPad (g.width v)) ≃
      (∀ i : Fin (14 * 10), cvqcPrivate18_WordPad (nativeUseLayerGroupWidth v i)) := by
  let T := Equiv.piCongrLeft' (fun g : NativeUseGroup => cvqcPrivate18_WordPad (g.width v)) nativeUseGroupEquiv.symm
  let E : (Fin 14 → ∀ j : Fin 10, cvqcPrivate18_WordPad ((nativeUseGroupEquiv j).width v)) ≃
      (∀ i : Fin 14 × Fin 10, cvqcPrivate18_WordPad ((nativeUseGroupEquiv i.2).width v)) :=
    { toFun := fun p i => p i.1 i.2
      invFun := fun p i j => p (i,j)
      left_inv := fun _ => rfl
      right_inv := fun p => funext fun ⟨i,j⟩ => rfl }
  exact ((Equiv.piCongrRight fun _ : Fin 14 => T).trans E).trans
    (Equiv.piCongrLeft' (fun i : Fin 14 × Fin 10 =>
      cvqcPrivate18_WordPad ((nativeUseGroupEquiv i.2).width v)) finProdFinEquiv)

/-- The actual original key coordinates may be regrouped into 140 literal
matrix cuts while leaving the live and discarded keys separate. -/
noncomputable def originalUseGroupedPadEquiv {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports) :
    (Fin 14 → OriginalUsePads v) ≃
      (Fin 14 → Fin 3 → cvqcPrivate18_PacketPad v) ×
        (∀ i : Fin (14*10), cvqcPrivate18_WordPad (nativeUseLayerGroupWidth v i)) ×
        (Fin 14 → UseDiscardedPads (cvqcPrivate18_PacketPad v)) :=
  (originalUseLayerPadEquiv split tr π h c t).trans ((Equiv.refl _).prodCongr
    (((Equiv.piCongrRight fun _ : Fin 14 => (useConsumedMeasurementBasis v).trans (packNativeUseGroupPads v)).trans
      (cvqcPrivate18_flattenNativeUseGroups v)).prodCongr (Equiv.refl _)))

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHadamardTwirl


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary
open scoped Matrix Classical

/-- The physical Hadamard pair with its live output endpoint encrypted. Its
consumed first endpoint has yet to receive its independent input pad. -/
noncomputable def hadamardOutputResource (v : ℕ) (π : Equiv.Perm (Positions v))
    (second : Pad (Positions v)) (a b : Report v) : ℂ :=
  encrypt π second (attachTrapsPair (steanePairAmplitude v
    (fun ij (_ : Unit) => Distillation.hadamardPair ij.1 ij.2)) a) b ()

theorem encryptedHadamardResource_outputOnly (v : ℕ) (π : Equiv.Perm (Positions v))
    (first second : Pad (Positions v)) (a b : Report v) :
    encryptedHadamardResource v π first second a b = PauliBinary.sign (first.z ⬝ᵥ (a + first.x)) *
      hadamardOutputResource v π second (rawZIndex π first a) b := by
  simp only [encryptedHadamardResource, encryptPair, hadamardOutputResource, encrypt,
    PauliBinary.sign_add, mul_assoc]

private abbrev cvqcPrivate19_LiveBasis (v n : ℕ) (Ref : Type*) := RegisterBasis v n × Ref

/-- Literal resource loading before the Bell cut on the addressed wire. The
other authenticated packets and prover reference remain in their original basis. -/
noncomputable def nativeHadamardPreparation (v n : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin n) (second : Pad (Positions v)) (Ref : Type*) :
    Matrix ((Fin 1 → BellRecord v) × cvqcPrivate19_LiveBasis v n Ref) (cvqcPrivate19_LiveBasis v n Ref) ℂ :=
  Matrix.of fun w y =>
    if y = (Function.update w.2.1 i (w.1 0).1,w.2.2) then
      hadamardOutputResource v π second (w.1 0).2 (w.2.1 i)
    else 0

theorem nativeHadamardPreparation_apply {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (second : Pad (Positions v))
    (ψ : RegisterBasis v n → Ref → ℂ) (w : Fin 1 → BellRecord v) (a : cvqcPrivate19_LiveBasis v n Ref) :
    (nativeHadamardPreparation v n π i second Ref *ᵥ (fun x => ψ x.1 x.2)) (w,a) =
      hadamardOutputResource v π second (w 0).2 (a.1 i) *
        ψ (Function.update a.1 i (w 0).1) a.2 := by
  simp only [Matrix.mulVec, dotProduct, nativeHadamardPreparation, Matrix.of_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Only the data ciphertext sent to the Bell gadget receives this independent
pad. Its auxiliary output pad remains the fixed parameter of the cut. -/
noncomputable def padHadamardInput {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin n) (p : Pad (Positions v))
    (ψ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  encrypt π p (fun z t => ψ (Function.update a i z) t) (a i) r

theorem nativeHadamardPreparation_withPads {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (p first second : Pad (Positions v)) (ψ : RegisterBasis v n → Ref → ℂ)
    (w : Fin 1 → BellRecord v) (a : cvqcPrivate19_LiveBasis v n Ref) :
    encryptBellPackets v 1 π (fun _ => p) (fun _ => first) (fun x s =>
      (nativeHadamardPreparation v n π i second Ref *ᵥ (fun t => ψ t.1 t.2)) (x,s)) w a =
      padHadamardInput π i p ψ (Function.update a.1 i (w 0).1) a.2 *
        encryptedHadamardResource v π first second (w 0).2 (a.1 i) := by
  simp only [encryptBellPackets, Fin.prod_univ_one, nativeHadamardPreparation_apply,
    encryptedHadamardResource_outputOnly, padHadamardInput, encrypt, Function.update_self,
    Function.update_idem, PauliBinary.sign_add]
  ring

/-- The zero-history branch of the compiled cut agrees exactly with the
literal physical Hadamard invocation, even on malformed data ciphertext. -/
theorem nativeHadamardPreparation_clean {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (p first second : Pad (Positions v)) (ψ : RegisterBasis v n → Ref → ℂ)
    (raw : BellRecord v) (a : RegisterBasis v n) (r : Ref) :
    attackedPhysicalBellPackets v 1 (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (encryptBellPackets v 1 π (fun _ => p) (fun _ => first) (fun x s =>
        (nativeHadamardPreparation v n π i second Ref *ᵥ (fun y => ψ y.1 y.2)) (x,s)))
        (fun _ => raw) (a,r) =
      physicalHadamardAt v n π i first second raw (padHadamardInput π i p ψ) a r := by
  rw [attackedPhysicalBellPackets, bellReadMatrix_clean, ← sequentialBellReads_eq_measureRawPairs]
  simp only [sequentialBellReads, nativeHadamardPreparation_withPads, Fin.cons_zero]
  rfl

private abbrev cvqcPrivate19_NativeHadamardPadTable (v : ℕ) :=
  (Fin 1 → Pad (Positions v)) × (Fin 1 → Pad (Positions v))

private abbrev cvqcPrivate19_NativeHadamardWord (v : ℕ) := Fin (1 * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

private noncomputable instance cvqcPrivate19_instFintypeNativeHadamardPadTable (v : ℕ) : Fintype (cvqcPrivate19_NativeHadamardPadTable v) :=
  Fintype.ofEquiv _ (physicalBellPadEquiv v 1).symm

/-- The literal H Bell measurement with a fixed physical post-CNOT Pauli.
The measured data packet and the first resource endpoint keep their raw labels. -/
noncomputable def attackedNativeHadamardAt {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin n) (first second : Pad (Positions v)) (faults : cvqcPrivate19_NativeHadamardPadTable v)
    (raw : BellRecord v) (input : RegisterBasis v n → Ref → ℂ) : cvqcPrivate19_LiveBasis v n Ref → ℂ :=
  attackedPhysicalBellPackets v 1 faults.1 faults.2
    (fun w (s : cvqcPrivate19_LiveBasis v n Ref) => input (Function.update s.1 i (w 0).1) s.2 *
      encryptedHadamardResource v π first second (w 0).2 (s.1 i)) (fun _ => raw)

private theorem cvqcPrivate19_decodeBellPairs_one (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin 1 → Pad (Positions v)) (raw : BellRecord v) (d : BellLabel) :
    decodeBellPairs v 1 π p q (fun _ => raw) = some (fun _ => d) ↔ decodeBell v π (p 0) (q 0) raw = some d := by
  rw [decodeBellPairs_eq_some]
  exact ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

/-- The actual one-pair Hadamard invocation admits the compiled arbitrary-M
Fourier expansion with its original strict Bell check and live endpoint pad. -/
theorem nativeHadamardUseRound_twirl_attackedDyads {Ref B : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (second : Pad (Positions v))
    (M : Matrix (cvqcPrivate19_NativeHadamardWord v × B) (cvqcPrivate19_NativeHadamardWord v × cvqcPrivate19_LiveBasis v n Ref) ℂ)
    (raw : BellRecord v) (decoded : BellLabel) (ψ χ : RegisterBasis v n → Ref → ℂ) :
    let a := physicalBellUseRound v 1 π (nativeHadamardPreparation v n π i second Ref)
      M (fun _ => raw) (fun _ => decoded)
    (∑ p : cvqcPrivate19_NativeHadamardPadTable v,
      if decodeBell v π (p.1 0) (p.2 0) raw = some decoded then
        ∑ faults : cvqcPrivate19_NativeHadamardPadTable v,
          let R := Distillation.retainedPauliResidual a.attack (bellFaultWord v 1 faults.1 faults.2) a.raw
          let F (φ : RegisterBasis v n → Ref → ℂ) := R *ᵥ attackedNativeHadamardAt v n π i
            (p.2 0) second faults raw (padHadamardInput π i (p.1 0) φ)
          Matrix.vecMulVec (F ψ) (star (F χ))
      else 0) = (Fintype.card (cvqcPrivate19_NativeHadamardWord v) : ℂ) •
        Distillation.acceptingTwirlRound a.prepare a.attack a.accept a.raw
          (Matrix.vecMulVec (fun x => ψ x.1 x.2) (star (fun x => χ x.1 x.2))) := by
  dsimp only
  have h := physicalBellUseRound_twirl_attackedPackets v 1 π
    (nativeHadamardPreparation v n π i second Ref) M (fun _ => raw) (fun _ => decoded)
      (fun x => ψ x.1 x.2) (fun x => χ x.1 x.2)
  dsimp only at h
  have hPrepare (p : cvqcPrivate19_NativeHadamardPadTable v) (φ : RegisterBasis v n → Ref → ℂ) :
      encryptBellPackets v 1 π p.1 p.2 (fun x s =>
        (nativeHadamardPreparation v n π i second Ref *ᵥ (fun y => φ y.1 y.2)) (x,s)) =
      fun w (s : cvqcPrivate19_LiveBasis v n Ref) => padHadamardInput π i (p.1 0) φ
        (Function.update s.1 i (w 0).1) s.2 * encryptedHadamardResource v π (p.2 0) second (w 0).2 (s.1 i) := by
    have hFirst : (fun _ : Fin 1 => p.1 0) = p.1 := funext fun j => congrArg p.1 (Subsingleton.elim 0 j)
    have hSecond : (fun _ : Fin 1 => p.2 0) = p.2 := funext fun j => congrArg p.2 (Subsingleton.elim 0 j)
    funext w s
    have h := nativeHadamardPreparation_withPads v n π i (p.1 0) (p.2 0) second φ w s
    rw [hFirst, hSecond] at h
    exact h
  have hCheck (p : cvqcPrivate19_NativeHadamardPadTable v) := cvqcPrivate19_decodeBellPairs_one v π p.1 p.2 raw decoded
  simpa only [hPrepare, hCheck, attackedNativeHadamardAt] using h

private theorem cvqcPrivate19_encodeBellPairs_one {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : BellLabel → Ref → ℂ) (w : Fin 1 → BellRecord v) (r : Ref) :
    encodeBellPairs v 1 π (fun _ => p) (fun _ => q) (fun z => ψ (z 0)) w r =
      encodedPair v π p q ψ (w 0).1 (w 0).2 r := by
  unfold encodeBellPairs
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) BellLabel).symm]
  simpa only [Equiv.funUnique, Equiv.piUnique_symm_apply, Fin.prod_univ_one, uniqueElim_const] using
    (encodedPair_as_kernel v π p q ψ (w 0).1 (w 0).2 r).symm

/-- On the authenticated input block, each actual H Pauli term matches the
encoded one-pair formula, with every other ciphertext block in the reference. -/
theorem attackedNativeHadamardAt_eq_attackedBellPairs {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin n) (key : RegisterKeys v n)
    (first second e f : Pad (Positions v)) (raw : BellRecord v) (ψ : QAlgorithms.Qubits n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    attackedNativeHadamardAt v n π i first second (fun _ => e, fun _ => f) raw
        (encodeRegister v n π key ψ) (a,r) =
      attackedBellPairs v 1 π (fun _ => key i) (fun _ => first) (fun _ => e) (fun _ => f)
        (fun x => hadamardMagicInput v π second (focusEncodedRegister v n π key i ψ) (x 0))
        (fun _ => raw) (a i,((fun j : Off i => a j.1),r)) := by
  let ar := ((fun j : Off i => a j.1),r)
  let φ := focusEncodedRegister v n π key i ψ
  have hInput (x : Report v) : encodeRegister v n π key ψ (Function.update a i x) r =
      encrypt π (key i) (encodeWithTraps v φ) x ar := by
    rw [encodeRegister_focus v n π key i, Function.update_self]
    have hOff : (fun j : Off i => (Function.update a i x) j.1) = (fun j : Off i => a j.1) := by
      funext j
      exact Function.update_of_ne j.2 x a
    rw [hOff]
  rw [← attackedPhysicalBellPackets_encoded]
  unfold attackedNativeHadamardAt attackedPhysicalBellPackets
  congr 1
  funext w
  simp only [hInput, cvqcPrivate19_encodeBellPairs_one]
  exact (authenticatedHadamardInput_factors v π (key i) first second φ (w 0).1 (w 0).2 (a i) ar).symm

/-- The actual trailing resource endpoint remains encrypted under its supplied
key while only the two original measured H pads are averaged. -/
noncomputable def nativeHadamardRawDensity {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin n) (key : RegisterKeys v n)
    (second e f : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    (ψ : QAlgorithms.Qubits n → Ref → ℂ) (a a' : RegisterBasis v n) (r s : Ref) : ℂ :=
  (Fintype.card (BellPads v 1) : ℂ)⁻¹ * ∑ P : BellPads v 1,
    let K := bellPads v 1 P
    let p := (K 0).1
    let first := (K 0).2
    let F := attackedNativeHadamardAt v n π i first second (fun _ => e, fun _ => f)
      raw (encodeRegister v n π (Function.update key i p) ψ)
    if decodeBell v π p first raw = some b then F (a,r) * star (F (a',s)) else 0

/-- Each low-weight physical H history either rejects or leaves exactly the
updated authenticated Hadamard output at the original raw report. -/
theorem nativeHadamardRawDensity_lowWeight {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin n) (key : RegisterKeys v n)
    (second e f : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    (ψ : QAlgorithms.Qubits n → Ref → ℂ) (a a' : RegisterBasis v n) (r s : Ref)
    (he : (MeasurementBasis.x.flipSupport e).card < 3 ^ v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3 ^ v) :
    nativeHadamardRawDensity π i key second e f raw b ψ a a' r s =
      if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then
        let k' := Function.update key i (absorbLogicalFrame π second b.1 b.2)
        let φ := logicalHadamardAt i ψ
        (Fintype.card (BellRecord v) : ℂ)⁻¹ * ((4 : ℂ)⁻¹ *
          (encodeRegister v n π k' φ a r * star (encodeRegister v n π k' φ a' s)))
      else 0 := by
  let φ := focusEncodedRegister v n π key i ψ
  let R (a : RegisterBasis v n) (t : Ref) := (a i,((fun j : Off i => a j.1),t))
  let Q := encryptedHadamardRawDensity v π second φ e f raw b (R a r) (R a' s)
  have hDensity : nativeHadamardRawDensity π i key second e f raw b ψ a a' r s = Q := by
    unfold nativeHadamardRawDensity Q encryptedHadamardRawDensity
    apply congrArg ((Fintype.card (BellPads v 1) : ℂ)⁻¹ * ·)
    apply Finset.sum_congr rfl
    intro P _
    let p j := (bellPads v 1 P j).1
    let q j := (bellPads v 1 P j).2
    have hp : (fun _ : Fin 1 => p 0) = p := funext fun j => congrArg p (Subsingleton.elim 0 j)
    have hq : (fun _ : Fin 1 => q 0) = q := funext fun j => congrArg q (Subsingleton.elim 0 j)
    have hRaw (a : RegisterBasis v n) (r : Ref) := attackedNativeHadamardAt_eq_attackedBellPairs π i
      (Function.update key i (p 0)) (q 0) second e f raw ψ a r
    have hCheck := cvqcPrivate19_decodeBellPairs_one v π p q raw b
    change (if decodeBell v π (p 0) (q 0) raw = some b then _ else 0) =
      (if decodeBellPairs v 1 π p q (fun _ => raw) = some (fun _ => b) then _ else 0)
    by_cases hGood : decodeBell v π (p 0) (q 0) raw = some b
    · rw [if_pos hGood, if_pos (hCheck.2 hGood), hRaw a r, hRaw a' s, Function.update_self,
        focusEncodedRegister_update, hp, hq]
    · rw [if_neg hGood, if_neg (fun h => hGood (hCheck.1 h))]
  rw [hDensity]
  unfold Q
  rw [encryptedHadamardRawDensity_eq _ _ _ _ _ _ _ _ _ _ he hf]
  let k' := Function.update key i (absorbLogicalFrame π second b.1 b.2)
  have hOut (a : RegisterBasis v n) (t : Ref) : encodeRegister v n π k' (logicalHadamardAt i ψ) a t =
      encrypt π (absorbLogicalFrame π second b.1 b.2) (encodeWithTraps v (logicalHadamard φ))
        (a i) ((fun j : Off i => a j.1),t) := by
    unfold k'
    rw [encodeRegister_focus v n π _ i, Function.update_self, focusEncodedRegister_update,
      focusEncodedRegister_hadamard]
  change (if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then
    (Fintype.card (BellRecord v) : ℂ)⁻¹ * ((4 : ℂ)⁻¹ *
      (encrypt π (absorbLogicalFrame π second b.1 b.2) (encodeWithTraps v (logicalHadamard φ))
        (a i) ((fun j : Off i => a j.1),r) *
          star (encrypt π (absorbLogicalFrame π second b.1 b.2) (encodeWithTraps v (logicalHadamard φ))
            (a' i) ((fun j : Off i => a' j.1),s)))) else 0) = _
  rw [← hOut a r, ← hOut a' s]

end QSampVerif.CCZInjection

end


